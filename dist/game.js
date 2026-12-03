const THREE_URL="https://cdn.jsdelivr.net/npm/three@0.187.0/build/three.module.js";
const RAPIER_URL="https://cdn.jsdelivr.net/npm/@dimforge/rapier3d-compat@0.21.0/dist/rapier.mjs";
const $=function(id){return document.getElementById(id);};
const stage=$("stage"),loading=$("loading"),loadingTitle=$("loading-title"),loadingText=$("loading-text");
const canvas=$("game-canvas"),laneLabel=$("lane-label"),walletEl=$("wallet"),coinMaxEl=document.querySelector(".coin-max"),payoutEl=$("payouts"),ticketsEl=$("tickets"),regenEl=$("regen"),regenProgress=$("regen-progress");
const eventMessage=$("event-message"),eventSub=$("event-sub"),toastEl=$("toast"),missionAlert=$("mission-alert");
const soundToggle=$("sound-toggle"),screenDialog=$("screen-dialog"),screenBody=$("screen-body"),navButtons=[...document.querySelectorAll(".nav-btn")];
let THREE,RAPIER,renderer,scene,camera,raycaster,world,eventQueue,pusherBody,pusherRig,targetRing,targetBeam,fallbackCanvas,fallbackCtx,chiikawaFabricMap=null;
let W=0,H=0,lastTime=0,accumulator=0,elapsed=0,dropX=0,dropZ=0,dropY=0,dropSurfaceLevel=0,dropOnSlope=true,toastClock=0,uiClock=0,lastDropAt=0,lastTouchEnd=0,lastImpactSoundAt=0,currentScreen="game",activeMissionEntity=null,missionAlertClock=0;
let entities=[],coinMeshes=[],materials={},audioCtx=null,soundOn=true,vibrationOn=true,booted=false,disposed=false;
const STEP=1/60,COIN_R=.34,COIN_H=.105,DROP_Z=-2.45,SLOPE_CENTER_Z=-2.55,SLOPE_CENTER_Y=1.68,SLOPE_ANGLE=24*Math.PI/180;
const names={chiikawa:"치이카와",hachiware:"하치와레",usagi:"우사기",momonga:"모몽가",kurimanju:"쿠리만쥬",rakko:"라코",shisa:"시사",furuhonya:"후루혼야(카니짱)"};
const characterIcons={chiikawa:"🐰",hachiware:"🐱",usagi:"🐰",momonga:"🐿️",kurimanju:"🌰",rakko:"🦦",shisa:"🦁",furuhonya:"📚"};
const missionKinds=["momonga","kurimanju","rakko","shisa","furuhonya"];
const voiceLines={chiikawa:["わぁ！","ありがとう！","やったぁ！"],hachiware:["わぁ！コインだ！","すごいね！","やったー！"],usagi:["ヤハ！","わーい！","ヤハハ！"],momonga:["わぁ！","やった！"],kurimanju:["おお！","ありがとう！"],rakko:["すごい！","やった！"],shisa:["わぁ！","うれしいです！"],furuhonya:["わぁ！","ありがとう！"]};
const SAVE_KEY="chiikawaDozerSave4",OLD_SAVE_KEY="chiikawaDozerSave3D",BASE_COINS=50,COIN_CAPACITY_LEVELS=[50,75,100,125,150,175,200],CAPACITY_STAMP_COSTS=[0,5,8,12,16,20,25],RECHARGE_MS=10000;
function coinCapacity(){return COIN_CAPACITY_LEVELS[clamp(Math.floor(Number(saveData.walletCapLevel)||0),0,COIN_CAPACITY_LEVELS.length-1)];}
function nextCapacity(){const next=Math.floor(Number(saveData.walletCapLevel)||0)+1;return next<COIN_CAPACITY_LEVELS.length?COIN_CAPACITY_LEVELS[next]:null;}
function nextCapacityCost(){const next=Math.floor(Number(saveData.walletCapLevel)||0)+1;return next<CAPACITY_STAMP_COSTS.length?CAPACITY_STAMP_COSTS[next]:null;}
function newSave(){const now=Date.now();return{wallet:BASE_COINS,walletCapLevel:0,payouts:0,tickets:0,collected:Object.fromEntries(Object.keys(names).map(k=>[k,0])),items:{quake:0,coin:0},drops:0,lastRechargeAt:now,nextMissionAt:0,mission:null,missionsCompleted:0,lastDailyDate:"",dailyStreak:0};}
let saveData=newSave();
try{
  const old=JSON.parse(localStorage.getItem(SAVE_KEY)||localStorage.getItem(OLD_SAVE_KEY)||"null");
  if(old){saveData.walletCapLevel=clamp(Math.floor(Number(old.walletCapLevel)||0),0,COIN_CAPACITY_LEVELS.length-1);saveData.wallet=clamp(Number(old.wallet)||0,0,coinCapacity());saveData.payouts=Math.max(0,Number(old.payouts)||0);saveData.tickets=Math.max(0,Number(old.tickets)||0);saveData.drops=Math.max(0,Number(old.drops)||0);Object.keys(names).forEach(k=>saveData.collected[k]=Math.max(0,Number(old.collected?.[k])||0));saveData.items={quake:Math.max(0,Number(old.items?.quake)||0),coin:Math.max(0,Number(old.items?.coin)||0)};saveData.lastRechargeAt=Math.max(0,Number(old.lastRechargeAt)||Date.now());saveData.nextMissionAt=Math.max(0,Number(old.nextMissionAt)||0);saveData.mission=old.mission&&missionKinds.includes(old.mission.kind)?old.mission:null;saveData.missionsCompleted=Math.max(0,Number(old.missionsCompleted)||0);saveData.lastDailyDate=String(old.lastDailyDate||"");saveData.dailyStreak=Math.max(0,Number(old.dailyStreak)||0);}
  soundOn=localStorage.getItem("chiikawaDozerSound4")!=="false";vibrationOn=localStorage.getItem("chiikawaDozerVibration4")!=="false";
}catch(e){}
function persist(){try{localStorage.setItem(SAVE_KEY,JSON.stringify(saveData));localStorage.setItem("chiikawaDozerSound4",String(soundOn));localStorage.setItem("chiikawaDozerVibration4",String(vibrationOn));}catch(e){}}
function clamp(n,a,b){return Math.max(a,Math.min(b,n));}
function applyRecharge(now=Date.now()){
  const cap=coinCapacity();if(saveData.wallet>=cap){saveData.wallet=cap;saveData.lastRechargeAt=now;return;}
  if(!saveData.lastRechargeAt||saveData.lastRechargeAt>now)saveData.lastRechargeAt=now;
  const gained=Math.floor((now-saveData.lastRechargeAt)/RECHARGE_MS);
  if(gained>0){saveData.wallet=Math.min(cap,saveData.wallet+gained);saveData.lastRechargeAt+=gained*RECHARGE_MS;if(saveData.wallet>=cap)saveData.lastRechargeAt=now;}
}
function rechargeSeconds(){if(saveData.wallet>=coinCapacity())return 0;return Math.max(0,Math.ceil((saveData.lastRechargeAt+RECHARGE_MS-Date.now())/1000));}
function showToast(text){toastEl.textContent=text;toastEl.classList.add("show");clearTimeout(toastClock);toastClock=setTimeout(()=>toastEl.classList.remove("show"),2100);}
function setEvent(title,sub,voice,burst){eventMessage.textContent=title;eventSub.textContent=sub;if(voice)playVoice(voice);if(burst)burstParticles();}
function updateUI(){
  applyRecharge();walletEl.textContent=String(saveData.wallet);if(coinMaxEl)coinMaxEl.textContent="/ "+coinCapacity();payoutEl.textContent=String(saveData.payouts);ticketsEl.textContent=String(saveData.tickets);
  if(saveData.wallet>=coinCapacity()){regenEl.textContent="최대 보유";regenProgress.style.width="100%";}else{const seconds=rechargeSeconds();regenEl.textContent=`+1 코인 · ${String(seconds).padStart(2,"0")}초`;regenProgress.style.width=`${clamp((RECHARGE_MS-seconds*1000)/RECHARGE_MS*100,0,100)}%`;}
  $("sound-icon").textContent=soundOn?"🔊":"🔇";soundToggle.setAttribute("aria-pressed",String(soundOn));soundToggle.setAttribute("aria-label",soundOn?"소리 끄기":"소리 켜기");$("engine-state").textContent=saveData.drops===0?"READY":"LIVE";
  $("mission-badge").classList.toggle("show",!!saveData.mission);
  if(screenDialog.open&&currentScreen==="missions"&&saveData.mission){const timer=$("quest-timer");if(timer){const seconds=Math.max(0,Math.ceil((saveData.mission.endsAt-Date.now())/1000));timer.textContent=String(Math.floor(seconds/60)).padStart(2,"0")+":"+String(seconds%60).padStart(2,"0");}}
  if(screenDialog.open&&currentScreen==="items"){const qc=$("quake-count"),cc=$("coin-count"),qb=$("quake-use"),cb=$("coin-use"),capacityButton=$("capacity-unlock"),capacityInfo=$("capacity-info");if(qc)qc.textContent="× "+saveData.items.quake;if(cc)cc.textContent="× "+saveData.items.coin;if(qb)qb.disabled=saveData.items.quake<1;if(cb)cb.disabled=saveData.items.coin<1||saveData.wallet>=coinCapacity();if(capacityInfo)capacityInfo.textContent=nextCapacity()?`${coinCapacity()}개 보유 중 · 다음 한도 ${nextCapacity()}개 · 스탬프 ${nextCapacityCost()}개`:`최대 한도 ${coinCapacity()}개를 모두 해금했어요.`;if(capacityButton)capacityButton.disabled=!nextCapacity()||saveData.tickets<nextCapacityCost();}
  persist();
}
function refreshOpenScreen(){if(screenDialog.open)renderScreen();}
function makeNoise(){
  if(!audioCtx)return;
  const length=Math.floor(audioCtx.sampleRate*.07),buffer=audioCtx.createBuffer(1,length,audioCtx.sampleRate),data=buffer.getChannelData(0);
  for(let i=0;i<length;i++)data[i]=(Math.random()*2-1)*(1-i/length);
  const source=audioCtx.createBufferSource(),gain=audioCtx.createGain(),filter=audioCtx.createBiquadFilter();source.buffer=buffer;filter.type="highpass";filter.frequency.value=1100;gain.gain.setValueAtTime(.035,audioCtx.currentTime);gain.gain.exponentialRampToValueAtTime(.0001,audioCtx.currentTime+.07);source.connect(filter);filter.connect(gain);gain.connect(audioCtx.destination);source.start();
}
function tone(freq,duration,volume,delay,decay){
  if(!soundOn)return;activateAudio();if(!audioCtx)return;
  const t=audioCtx.currentTime+(delay||0),o=audioCtx.createOscillator(),g=audioCtx.createGain();o.type="sine";o.frequency.setValueAtTime(freq,t);o.frequency.exponentialRampToValueAtTime(Math.max(70,freq*(decay||.7)),t+duration);g.gain.setValueAtTime(.0001,t);g.gain.exponentialRampToValueAtTime(volume||.06,t+.006);g.gain.exponentialRampToValueAtTime(.0001,t+duration);o.connect(g);g.connect(audioCtx.destination);o.start(t);o.stop(t+duration+.03);
}
function activateAudio(){if(!soundOn)return;try{const AC=window.AudioContext||window.webkitAudioContext;if(AC&&!audioCtx)audioCtx=new AC();if(audioCtx&&audioCtx.state==="suspended")audioCtx.resume();}catch(e){}}
function coinSound(){if(!soundOn)return;activateAudio();makeNoise();const f=1380+Math.random()*320;tone(f,.2,.075,0,.58);tone(f*1.52,.16,.043,.018,.68);tone(f*2.16,.1,.025,.025,.76);}
function coinImpactSound(force){
  if(!soundOn||!audioCtx)return;const now=performance.now();if(now-lastImpactSoundAt<55)return;lastImpactSoundAt=now;
  const strength=clamp((force-5)/34,.12,1),f=1420+Math.random()*260;
  tone(f,.095,.018+strength*.035,0,.54);tone(f*1.48,.13,.009+strength*.022,.008,.61);tone(f*2.13,.075,.004+strength*.012,.016,.48);
}
function prizeSound(){tone(660,.22,.07,0,1.22);tone(880,.22,.065,.12,1.13);tone(1175,.31,.055,.25,1.08);}
function playVoice(kind){
  if(!soundOn)return;activateAudio();
  if("speechSynthesis"in window&&window.SpeechSynthesisUtterance){
    try{speechSynthesis.cancel();const lines=voiceLines[kind]||voiceLines.chiikawa,u=new SpeechSynthesisUtterance(lines[Math.floor(Math.random()*lines.length)]);u.lang="ja-JP";u.rate=.86;u.pitch=1.7;u.volume=.85;const ja=speechSynthesis.getVoices().find(v=>/^ja(-|_)/i.test(v.lang));if(ja)u.voice=ja;speechSynthesis.speak(u);return;}catch(e){}
  }
  tone(920,.12,.05,0,1.3);tone(1230,.14,.04,.12,.83);
}
function burstParticles(){
  if(matchMedia("(prefers-reduced-motion: reduce)").matches)return;
  const c=["#ffd266","#ff86aa","#72dded","#a0e3c3","#c9a5ff"];
  for(let i=0;i<34;i++){const el=document.createElement("i");el.className="confetto";el.style.left=Math.random()*100+"vw";el.style.top="-18px";el.style.background=c[i%c.length];el.style.setProperty("--drift",((Math.random()-.5)*230)+"px");document.body.appendChild(el);setTimeout(()=>el.remove(),1900);}
}
function coinTexture(){
  const c=document.createElement("canvas");c.width=512;c.height=512;const x=c.getContext("2d");
  const g=x.createRadialGradient(175,145,25,256,256,280);g.addColorStop(0,"#fff5b5");g.addColorStop(.38,"#e9b84b");g.addColorStop(1,"#a95c25");
  x.fillStyle=g;x.fillRect(0,0,512,512);
  x.fillStyle="#fff7cf";x.font="bold 154px system-ui";x.textAlign="center";x.textBaseline="middle";x.fillText("✦",256,261);
  const t=new THREE.CanvasTexture(c);t.colorSpace=THREE.SRGBColorSpace;t.anisotropy=8;return t;
}
function makeSignTexture(){
  const c=document.createElement("canvas");c.width=1024;c.height=256;const x=c.getContext("2d");
  const g=x.createLinearGradient(0,0,1024,0);g.addColorStop(0,"#321a31");g.addColorStop(.5,"#4b283e");g.addColorStop(1,"#25192e");x.fillStyle=g;x.fillRect(0,0,1024,256);
  x.strokeStyle="#f3bd6b";x.lineWidth=8;x.strokeRect(14,14,996,228);
  x.fillStyle="#ffe2a1";x.textAlign="center";x.textBaseline="middle";x.font="900 76px system-ui";x.fillText("CHIikawa MEDAL ARCADE",512,102);
  x.fillStyle="#edcbef";x.font="700 31px system-ui";x.fillText("COIN DOZER  ·  PHYSICS EDITION",512,183);
  const t=new THREE.CanvasTexture(c);t.colorSpace=THREE.SRGBColorSpace;return t;
}
function mesh(geometry,material,position,parent){
  const m=new THREE.Mesh(geometry,material);if(position)m.position.set(position.x,position.y,position.z);m.castShadow=true;m.receiveShadow=true;(parent||scene).add(m);return m;
}
function addBox(w,h,d,pos,material,physics,friction){
  const m=mesh(new THREE.BoxGeometry(w,h,d),material,pos);
  if(physics){const b=world.createRigidBody(RAPIER.RigidBodyDesc.fixed().setTranslation(pos.x,pos.y,pos.z));world.createCollider(RAPIER.ColliderDesc.cuboid(w/2,h/2,d/2).setFriction(friction||.75).setRestitution(.16),b);}
  return m;
}
function addCylinderVisual(radius,height,pos,material,segments){
  return mesh(new THREE.CylinderGeometry(radius,radius,height,segments||48),material,pos);
}
function makeCoinMesh(){
  const group=new THREE.Group();
  const base=new THREE.Mesh(materials.coinGeo,materials.coinSide);base.castShadow=true;base.receiveShadow=true;group.add(base);
  const top=new THREE.Mesh(materials.faceGeo,materials.coinFace);top.position.y=COIN_H/2+.002;top.castShadow=true;group.add(top);
  return group;
}
function dropDepth(){return dropZ;}
function dropSurfaceY(z=DROP_Z){return SLOPE_CENTER_Y+.04*Math.cos(SLOPE_ANGLE)-Math.tan(SLOPE_ANGLE)*(z-(SLOPE_CENTER_Z+.04*Math.sin(SLOPE_ANGLE)));}
function createCoin(x,y,z,settled){
  const bodyDesc=RAPIER.RigidBodyDesc.dynamic().setTranslation(x,y,z).setLinearDamping(.13).setAngularDamping(.24);
  const body=world.createRigidBody(bodyDesc);body.enableCcd(true);
  const collider=RAPIER.ColliderDesc.cylinder(COIN_H/2,COIN_R).setDensity(3.8).setFriction(.48).setRestitution(.34).setActiveEvents(RAPIER.ActiveEvents.CONTACT_FORCE_EVENTS).setContactForceEventThreshold(5);
  world.createCollider(collider,body);
  const visual=makeCoinMesh();scene.add(visual);
  if(settled){body.setLinvel({x:0,y:0,z:0},true);body.setAngvel({x:0,y:0,z:0},true);}
  const e={type:"coin",body,visual,rewarded:false,removeAt:0,settled:!!settled};visual.userData.entity=e;entities.push(e);coinMeshes.push(e);return e;
}
function makePlushVisual(type){
  const palettes={chiikawa:{main:0xfffbf7,inner:0xffb4c3,accent:0xf0d7d2},hachiware:{main:0xf7f7f2,inner:0xffb4c3,accent:0x6dbce6},usagi:{main:0xffe59a,inner:0xf397ac,accent:0xe6ae39},momonga:{main:0xded9eb,inner:0xff9dbd,accent:0x8977b7},kurimanju:{main:0xd7bd9b,inner:0xffc5b0,accent:0x8b5b3d},rakko:{main:0x969ba8,inner:0xffd0b7,accent:0x504a5b},shisa:{main:0xf2a24e,inner:0xf8d46e,accent:0xd76e61},furuhonya:{main:0xe8cfaa,inner:0xffb7c9,accent:0x6e9875}};
  const root=new THREE.Group(),palette=palettes[type]||palettes.chiikawa;
  const mat=new THREE.MeshStandardMaterial({color:palette.main,roughness:.95,bumpMap:type==="chiikawa"?chiikawaFabricTexture():null,bumpScale:.012});
  const accent=new THREE.MeshStandardMaterial({color:palette.accent,roughness:.86});
  const inner=new THREE.MeshStandardMaterial({color:palette.inner,roughness:.9});
  const dark=new THREE.MeshStandardMaterial({color:0x302737,roughness:.5});
  const cheek=new THREE.MeshStandardMaterial({color:0xffa4b9,transparent:true,opacity:.8,roughness:1});
  const sphere=new THREE.SphereGeometry(1,24,18);
  function orb(material,x,y,z,sx,sy,sz){const m=new THREE.Mesh(sphere,material);m.position.set(x,y,z);m.scale.set(sx,sy,sz);m.castShadow=true;root.add(m);return m;}
  if(type==="usagi"){
    // Rounded yellow bunny with the tall pink-lined ears and expressive face from the reference.
    const faceZ=(x,y)=>.39*Math.sqrt(Math.max(.06,1-(x/.49)**2-((y-.27)/.41)**2));
    const tube=(points,radius,material)=>{const curve=new THREE.CatmullRomCurve3(points.map(([x,y,z])=>new THREE.Vector3(x,y,z)));const stroke=new THREE.Mesh(new THREE.TubeGeometry(curve,18,radius,7,false),material);root.add(stroke);return stroke;};
    orb(mat,0,-.17,.015,.29,.34,.245);
    orb(mat,-.145,-.405,.12,.14,.075,.15);orb(mat,.145,-.405,.12,.14,.075,.15);
    orb(mat,-.285,-.13,.08,.085,.16,.09).rotation.z=-.3;
    orb(mat,.17,-.055,.225,.19,.065,.075).rotation.z=-.12;
    orb(mat,0,.27,.015,.49,.41,.39);
    orb(mat,-.16,.94,.025,.092,.29,.075).rotation.z=-.045;
    orb(mat,.16,.94,.025,.092,.29,.075).rotation.z=.045;
    orb(inner,-.16,.95,.087,.041,.218,.018).rotation.z=-.045;
    orb(inner,.16,.95,.087,.041,.218,.018).rotation.z=.045;
    const eyeGlint=new THREE.MeshStandardMaterial({color:0xfffbf2,roughness:.28});
    for(const side of [-1,1]){
      const ex=side*.17,ey=.30,ez=faceZ(ex,ey)+.018;
      orb(dark,ex,ey,ez,.057,.067,.027);
      orb(eyeGlint,ex-side*.012,ey+.024,ez+.025,.025,.028,.012);
      orb(eyeGlint,ex+side*.004,ey-.029,ez+.024,.022,.012,.01);
      const bx=side*.21;
      tube([[bx-side*.075,.40,faceZ(bx-side*.075,.40)+.012],[bx-side*.025,.49,faceZ(bx-side*.025,.49)+.014],[bx+side*.035,.53,faceZ(bx+side*.035,.53)+.014],[bx+side*.09,.51,faceZ(bx+side*.09,.51)+.012]],.009,dark);
      const cx=side*.285,cy=.145,cz=faceZ(cx,cy)+.012;
      orb(cheek,cx,cy,cz,.105,.055,.018);
      for(let i=0;i<4;i++){const sx=cx+side*(-.052+i*.034),sy=cy+(i%2?-.004:.005),sz=faceZ(sx,sy)+.029;tube([[sx-side*.012,sy-.035,sz],[sx,sy,sz+.002],[sx+side*.012,sy+.035,sz]],.008,dark);}
    }
    orb(dark,0,.185,faceZ(0,.185)+.02,.026,.029,.022);
    orb(dark,0,.078,faceZ(0,.078)+.017,.047,.071,.023);
    orb(inner,0,.047,faceZ(0,.047)+.041,.023,.036,.012);
    tube([[-.095,.13,faceZ(-.095,.13)+.018],[-.057,.102,faceZ(-.057,.102)+.024],[0,.116,faceZ(0,.116)+.026],[.057,.102,faceZ(.057,.102)+.024],[.095,.13,faceZ(.095,.13)+.018]],.011,dark);
    root.traverse(o=>{if(o.isMesh){o.castShadow=true;o.receiveShadow=true;}});return root;
  }
  if(type==="chiikawa"){
    // One continuous, softly pear-shaped silhouette replaces the old two-ball snowman body.
    const profile=[[0,-.4],[.19,-.4],[.29,-.36],[.35,-.26],[.385,-.1],[.395,.12],[.38,.33],[.34,.5],[.265,.63],[.15,.7],[0,.72]].map(([r,y])=>new THREE.Vector2(r,y));
    const plush=new THREE.Mesh(new THREE.LatheGeometry(profile,40),mat);plush.castShadow=true;root.add(plush);
    orb(mat,-.23,.73,.105,.095,.22,.085).rotation.z=-.2;orb(mat,.23,.73,.105,.095,.22,.085).rotation.z=.2;
    orb(inner,-.23,.74,.183,.043,.13,.023).rotation.z=-.2;orb(inner,.23,.74,.183,.043,.13,.023).rotation.z=.2;
    orb(mat,-.32,-.015,.025,.115,.18,.12).rotation.z=-.32;orb(mat,.32,-.015,.025,.115,.18,.12).rotation.z=.32;
    orb(mat,-.16,-.35,.075,.135,.09,.15);orb(mat,.16,-.35,.075,.135,.09,.15);
    orb(dark,-.12,.29,.366,.03,.049,.025);orb(dark,.12,.29,.366,.03,.049,.025);
    const eyeGlint=new THREE.MeshStandardMaterial({color:0xffffff,roughness:.3});orb(eyeGlint,-.13,.31,.389,.008,.011,.006);orb(eyeGlint,.11,.31,.389,.008,.011,.006);
    orb(cheek,-.235,.16,.292,.083,.039,.018);orb(cheek,.235,.16,.292,.083,.039,.018);
    const wMouth=new THREE.CatmullRomCurve3([new THREE.Vector3(-.052,.145,.363),new THREE.Vector3(-.028,.122,.373),new THREE.Vector3(0,.14,.379),new THREE.Vector3(.028,.122,.373),new THREE.Vector3(.052,.145,.363)]);
    const mouth=new THREE.Mesh(new THREE.TubeGeometry(wMouth,16,.009,6,false),dark);root.add(mouth);
    root.traverse(o=>{if(o.isMesh){o.castShadow=true;o.receiveShadow=true;}});return root;
  }
  orb(mat,0,0,0,.33,.32,.28);
  orb(mat,0,.31,.015,.38,.34,.32);
  if(type==="momonga"){
    orb(mat,-.25,.59,0,.17,.2,.13);orb(mat,.25,.59,0,.17,.2,.13);
    orb(inner,-.25,.6,.105,.075,.105,.03);orb(inner,.25,.6,.105,.075,.105,.03);
    orb(mat,0,.12,-.32,.32,.32,.15);
  }else if(type==="shisa"){
    orb(mat,-.25,.62,0,.16,.25,.14);orb(mat,.25,.62,0,.16,.25,.14);
    orb(inner,-.25,.64,.105,.07,.13,.03);orb(inner,.25,.64,.105,.07,.13,.03);
    orb(accent,0,.58,.26,.25,.13,.09);
  }else if(type==="kurimanju"){
    orb(mat,-.23,.58,0,.14,.19,.13);orb(mat,.23,.58,0,.14,.19,.13);
    orb(inner,-.23,.59,.105,.05,.1,.028);orb(inner,.23,.59,.105,.05,.1,.028);
    orb(accent,0,.63,.02,.22,.15,.28);
  }else if(type==="rakko"){
    orb(mat,-.24,.62,0,.17,.26,.14);orb(mat,.24,.62,0,.17,.26,.14);
    orb(inner,-.24,.63,.11,.06,.14,.03);orb(inner,.24,.63,.11,.06,.14,.03);
    orb(accent,0,.63,.25,.35,.075,.07);
  }else if(type==="furuhonya"){
    orb(mat,-.23,.59,0,.14,.22,.13);orb(mat,.23,.59,0,.14,.22,.13);
    orb(inner,-.23,.6,.105,.05,.12,.03);orb(inner,.23,.6,.105,.05,.12,.03);
    orb(accent,0,.62,.02,.25,.14,.3);
  }else{
    orb(mat,-.23,.59,0,.13,.22,.13);orb(mat,.23,.59,0,.13,.22,.13);
    orb(inner,-.23,.6,.105,.052,.12,.03);orb(inner,.23,.6,.105,.052,.12,.03);
    if(type==="hachiware"){orb(accent,-.14,.54,.272,.25,.115,.035);}
  }
  orb(dark,-.125,.33,.312,.027,.045,.025);orb(dark,.125,.33,.312,.027,.045,.025);
  orb(cheek,-.235,.23,.283,.062,.027,.018);orb(cheek,.235,.23,.283,.062,.027,.018);
  orb(dark,0,.245,.337,.024,.018,.016);
  const mouth=new THREE.Mesh(new THREE.TorusGeometry(.045,.008,6,14,Math.PI),dark);mouth.position.set(0,.19,.335);mouth.rotation.z=Math.PI;root.add(mouth);
  root.traverse(o=>{if(o.isMesh){o.castShadow=true;o.receiveShadow=true;}});return root;
}
function chiikawaFabricTexture(){
  if(chiikawaFabricMap)return chiikawaFabricMap;
  const canvas=document.createElement("canvas");canvas.width=128;canvas.height=128;const ctx=canvas.getContext("2d");ctx.fillStyle="#181818";ctx.fillRect(0,0,128,128);
  for(let i=0;i<520;i++){const x=Math.random()*128,y=Math.random()*128,len=1+Math.random()*3;ctx.strokeStyle=`rgba(245,245,245,${.12+Math.random()*.28})`;ctx.lineWidth=.45+Math.random()*.55;ctx.beginPath();ctx.moveTo(x,y);ctx.lineTo(x+len,y+(Math.random()-.5)*1.5);ctx.stroke();}
  chiikawaFabricMap=new THREE.CanvasTexture(canvas);chiikawaFabricMap.wrapS=THREE.RepeatWrapping;chiikawaFabricMap.wrapT=THREE.RepeatWrapping;chiikawaFabricMap.repeat.set(2,2);return chiikawaFabricMap;
}
function createPlush(type,x,y,z){
  const body=world.createRigidBody(RAPIER.RigidBodyDesc.dynamic().setTranslation(x,y,z).setLinearDamping(.38).setAngularDamping(.62));
  body.enableCcd(true);
  const size=type==="usagi"?[.41,.47,.34]:[.28,.39,.27];
  world.createCollider(RAPIER.ColliderDesc.cuboid(...size).setDensity(1.7).setFriction(.62).setRestitution(.025),body);
  const visual=makePlushVisual(type);scene.add(visual);const e={type:"plush",kind:type,body,visual,rewarded:false,removeAt:0};visual.userData.entity=e;entities.push(e);return e;
}
function createWorld(){
  scene=new THREE.Scene();scene.background=new THREE.Color(0x100e19);scene.fog=new THREE.Fog(0x100e19,11,25);
  camera=new THREE.PerspectiveCamera(35,1,.1,80);camera.position.set(0,7.7,10.8);camera.lookAt(0,.7,-.15);
  raycaster=new THREE.Raycaster();dropZ=DROP_Z;dropSurfaceLevel=dropSurfaceY(dropZ);dropY=dropSurfaceLevel+.85;
  try{
    renderer=new THREE.WebGLRenderer({canvas,antialias:true,alpha:false,powerPreference:"high-performance"});
    renderer.setPixelRatio(Math.min(window.devicePixelRatio||1,1.7));renderer.outputColorSpace=THREE.SRGBColorSpace;renderer.toneMapping=THREE.ACESFilmicToneMapping;renderer.toneMappingExposure=1.12;
    renderer.shadowMap.enabled=true;renderer.shadowMap.type=THREE.PCFSoftShadowMap;
  }catch(error){
    console.warn("WebGL is unavailable; switching to the 2.5D renderer while keeping Rapier 3D physics.",error);
    fallbackCanvas=document.createElement("canvas");fallbackCanvas.setAttribute("aria-label","Rapier 3D 물리 기반 코인 도저 게임판");
    Object.assign(fallbackCanvas.style,{position:"absolute",inset:"0",zIndex:"1",width:"100%",height:"100%",display:"block",touchAction:"manipulation"});
    stage.appendChild(fallbackCanvas);fallbackCtx=fallbackCanvas.getContext("2d");if(!fallbackCtx)throw error;canvas.style.visibility="hidden";
  }
  scene.add(new THREE.HemisphereLight(0xc8e7ff,0x2a1724,2.15));
  const key=new THREE.DirectionalLight(0xffe2b5,3.5);key.position.set(-4,9,6);key.castShadow=true;key.shadow.mapSize.set(1536,1536);key.shadow.camera.left=-6;key.shadow.camera.right=6;key.shadow.camera.top=8;key.shadow.camera.bottom=-5;key.shadow.bias=-.0005;scene.add(key);
  const fill=new THREE.PointLight(0x68dff4,56,13,2);fill.position.set(4,4,1);scene.add(fill);
  const pink=new THREE.PointLight(0xff76ac,48,11,2);pink.position.set(-4,3,-1);scene.add(pink);
  const top=new THREE.PointLight(0xffd875,38,10,2);top.position.set(0,5,-3);scene.add(top);
  const coinTex=coinTexture();
  materials.coinGeo=new THREE.CylinderGeometry(COIN_R,COIN_R,COIN_H,48,1,false);
  materials.coinSide=new THREE.MeshStandardMaterial({color:0xd89936,metalness:.88,roughness:.27});
  materials.faceGeo=new THREE.CylinderGeometry(COIN_R,COIN_R,.004,48,1,false);
  materials.coinFace=new THREE.MeshStandardMaterial({map:coinTex,metalness:.75,roughness:.28});
  materials.floor=new THREE.MeshStandardMaterial({color:0x344050,metalness:.58,roughness:.36});
  materials.deck=new THREE.MeshStandardMaterial({color:0x566b78,metalness:.52,roughness:.32});
  materials.rail=new THREE.MeshStandardMaterial({color:0x372b46,metalness:.74,roughness:.26});
  materials.gold=new THREE.MeshStandardMaterial({color:0xf7bf5d,metalness:.78,roughness:.24,emissive:0x50300a,emissiveIntensity:.23});
  materials.glass=new THREE.MeshPhysicalMaterial({color:0x8be7f1,metalness:.1,roughness:.11,transparent:true,opacity:.09,side:THREE.DoubleSide,depthWrite:false});
  materials.neonPink=new THREE.MeshStandardMaterial({color:0xff8db5,emissive:0xff5d9c,emissiveIntensity:1.8,metalness:.15,roughness:.28});
  materials.neonBlue=new THREE.MeshStandardMaterial({color:0x8ceafa,emissive:0x39d6ff,emissiveIntensity:1.6,metalness:.1,roughness:.3});
  world=new RAPIER.World({x:0,y:-9.81,z:0});world.timestep=STEP;eventQueue=new RAPIER.EventQueue(true);
  buildCabinet();
  fillPlayfield();
  updateUI();resize();booted=true;loading.classList.add("hidden");
  if(renderer)renderer.setAnimationLoop(animate);else requestAnimationFrame(animate);
}
function buildCabinet(){
  const base=new THREE.MeshStandardMaterial({color:0x211a2b,metalness:.76,roughness:.26});
  const dark=new THREE.MeshStandardMaterial({color:0x15121d,metalness:.4,roughness:.4});
  // Cabinet chassis and illuminated apron
  addBox(6.9,.45,6.25,{x:0,y:-.16,z:.1},base,false);
  addBox(6.25,.14,5.45,{x:0,y:-.06,z:-.15},dark,false);
  addBox(6.62,.22,.2,{x:0,y:.12,z:-2.92},materials.rail,false);
  // One continuous bottom deck runs from the fixed rear wall to the payout lip.
  addBox(6.08,.24,5.54,{x:0,y:.1,z:-.36},materials.deck,true,.88);
  // Full-length lower rails overlap the deck and the fixed glass side walls.
  addBox(.16,.72,5.54,{x:-3.12,y:.56,z:-.36},materials.rail,true,.78);
  addBox(.16,.72,5.54,{x:3.12,y:.56,z:-.36},materials.rail,true,.78);
  // Rendered payout lip sits just before the continuous deck's front edge.
  addBox(6.12,.075,.12,{x:0,y:.22,z:2.38},materials.gold,false);
  addBox(6.34,.12,1.35,{x:0,y:-.94,z:3.0},materials.rail,true,.45);
  addBox(.12,.35,1.35,{x:-3.12,y:-.74,z:3.0},materials.gold,false);
  addBox(.12,.35,1.35,{x:3.12,y:-.74,z:3.0},materials.gold,false);
  // The rear wall, side walls, and inclined upper plate are one fixed structure.
  // The upper plate is anchored at the back and overhangs the moving shelf.
  const rearBody=world.createRigidBody(RAPIER.RigidBodyDesc.fixed().setTranslation(0,1.35,-3.2));
  world.createCollider(RAPIER.ColliderDesc.cuboid(3.06,1.35,.09).setFriction(.82).setRestitution(.14),rearBody);
  world.createCollider(RAPIER.ColliderDesc.cuboid(.04,1.35,2.98).setTranslation(-3.0,0,2.98).setFriction(.86).setRestitution(.14),rearBody);
  world.createCollider(RAPIER.ColliderDesc.cuboid(.04,1.35,2.98).setTranslation(3.0,0,2.98).setFriction(.86).setRestitution(.14),rearBody);
  const slopeRotation={x:Math.sin(SLOPE_ANGLE/2),y:0,z:0,w:Math.cos(SLOPE_ANGLE/2)};
  world.createCollider(RAPIER.ColliderDesc.cuboid(3,.04,.675).setTranslation(0,SLOPE_CENTER_Y-1.35,SLOPE_CENTER_Z+3.2).setRotation(slopeRotation).setFriction(.08).setRestitution(.18),rearBody);
  mesh(new THREE.BoxGeometry(6.12,2.7,.18),materials.rail,{x:0,y:1.35,z:-3.2});
  mesh(new THREE.BoxGeometry(.08,2.7,5.96),materials.glass,{x:-3.0,y:1.35,z:-.22});
  mesh(new THREE.BoxGeometry(.08,2.7,5.96),materials.glass,{x:3.0,y:1.35,z:-.22});
  const slopeRig=new THREE.Group();slopeRig.position.set(0,SLOPE_CENTER_Y,SLOPE_CENTER_Z);slopeRig.rotation.x=SLOPE_ANGLE;scene.add(slopeRig);
  mesh(new THREE.BoxGeometry(6,.08,1.35),materials.deck,{x:0,y:0,z:0},slopeRig);
  mesh(new THREE.BoxGeometry(5.9,.035,.025),materials.gold,{x:0,y:.05,z:.62},slopeRig);
  mesh(new THREE.BoxGeometry(5.9,.22,.11),materials.rail,{x:0,y:.13,z:-.62},slopeRig);
  // The pusher remains a separate kinematic plate beneath the fixed upper plate.
  pusherBody=world.createRigidBody(RAPIER.RigidBodyDesc.kinematicPositionBased().setTranslation(0,1.0,-2.13));
  world.createCollider(RAPIER.ColliderDesc.cuboid(2.92,.105,.98).setFriction(.82).setRestitution(.18),pusherBody);
  // Front, side, and rear skirts overlap the bottom deck, closing the under-plate path.
  world.createCollider(RAPIER.ColliderDesc.cuboid(2.92,.49,.075).setTranslation(0,-.345,.95).setFriction(.83).setRestitution(.14),pusherBody);
  [-2.915,2.915].forEach(x=>world.createCollider(RAPIER.ColliderDesc.cuboid(.035,.49,.94).setTranslation(x,-.345,-.025).setFriction(.83).setRestitution(.14),pusherBody));
  world.createCollider(RAPIER.ColliderDesc.cuboid(2.91,.49,.06).setTranslation(0,-.345,-.92).setFriction(.83).setRestitution(.14),pusherBody);
  pusherRig=new THREE.Group();scene.add(pusherRig);
  const platform=mesh(new THREE.BoxGeometry(5.9,.21,2.0),materials.rail,{x:0,y:1,z:0},pusherRig);
  const platformTop=mesh(new THREE.BoxGeometry(5.7,.035,1.83),materials.deck,{x:0,y:1.125,z:0},pusherRig);
  [-2.915,2.915].forEach(x=>mesh(new THREE.BoxGeometry(.07,.98,1.88),materials.rail,{x:x,y:.655,z:-.025},pusherRig));
  mesh(new THREE.BoxGeometry(5.82,.98,.12),materials.rail,{x:0,y:.655,z:-.92},pusherRig);
  const face=mesh(new THREE.BoxGeometry(5.88,.98,.16),materials.rail,{x:0,y:.655,z:.95},pusherRig);
  const faceStripe=mesh(new THREE.BoxGeometry(5.65,.045,.025),materials.neonPink,{x:0,y:.56,z:1.038},pusherRig);
  const lipLine=mesh(new THREE.BoxGeometry(5.76,.025,.025),materials.gold,{x:0,y:1.135,z:.83},pusherRig);
  for(let i=0;i<11;i++){const led=mesh(new THREE.SphereGeometry(.035,10,8),i%2?materials.neonBlue:materials.neonPink,{x:-2.5+i*.5,y:.66,z:1.05},pusherRig);led.scale.set(1,1,1);}
  // Side glass, uprights, front cabinet feet and metal trim.
  addBox(.035,2.55,5.55,{x:-3.28,y:1.35,z:.1},materials.glass,false);
  addBox(.035,2.55,5.55,{x:3.28,y:1.35,z:.1},materials.glass,false);
  addBox(.18,2.65,.18,{x:-3.32,y:1.3,z:-2.65},materials.gold,false);
  addBox(.18,2.65,.18,{x:3.32,y:1.3,z:-2.65},materials.gold,false);
  addBox(.18,2.65,.18,{x:-3.32,y:1.3,z:2.3},materials.gold,false);
  addBox(.18,2.65,.18,{x:3.32,y:1.3,z:2.3},materials.gold,false);
  addBox(6.72,.12,.18,{x:0,y:2.72,z:-2.6},materials.gold,false);
  const signMaterial=new THREE.MeshStandardMaterial({map:makeSignTexture(),emissive:0x32172b,emissiveIntensity:.6,roughness:.42});
  const sign=mesh(new THREE.PlaneGeometry(5.2,.92),signMaterial,{x:0,y:2.15,z:-2.91});sign.rotation.y=0;
  // Coin chute and slot glows
  addBox(1.05,.14,.5,{x:0,y:2.68,z:-.45},materials.rail,false);
  addBox(.38,.04,.1,{x:0,y:2.77,z:-.45},materials.gold,false);
  addBox(5.5,.035,.035,{x:0,y:2.49,z:-2.77},materials.neonBlue,false);
  // Deck grooves and labeled medal-return lip
  for(let x=-2.7;x<=2.71;x+=.45)addBox(.018,.006,5.25,{x:x,y:.224,z:-.36},new THREE.MeshStandardMaterial({color:0xa9c7c8,metalness:.35,roughness:.58}),false);
  addBox(5.95,.04,.045,{x:0,y:-.81,z:2.42},materials.neonBlue,false);
  // Glossy front apron and recessed return area
  addBox(6.55,.42,.22,{x:0,y:-.34,z:2.57},dark,false);
  const returnSign=new THREE.MeshStandardMaterial({color:0x201b29,emissive:0x2e142b,emissiveIntensity:.8});
  addBox(2.4,.28,.025,{x:0,y:-.31,z:2.69},returnSign,false);
  for(let i=0;i<8;i++)addCylinderVisual(.025,.018,{x:-.72+i*.2,y:-.31,z:2.71},i%2?materials.neonBlue:materials.neonPink,16);
  const ambientHalo=new THREE.Mesh(new THREE.PlaneGeometry(12,10),new THREE.MeshBasicMaterial({color:0x171320,side:THREE.DoubleSide}));
  ambientHalo.position.set(0,-1.35,.25);ambientHalo.rotation.x=-Math.PI/2;scene.add(ambientHalo);
  targetRing=mesh(new THREE.TorusGeometry(.43,.018,10,48),materials.neonBlue,{x:dropX,y:dropSurfaceLevel+.025,z:dropDepth()});targetRing.rotation.x=Math.PI/2+SLOPE_ANGLE;
  targetBeam=mesh(new THREE.CylinderGeometry(.012,.07,.55,12,1,true),new THREE.MeshBasicMaterial({color:0x72dded,transparent:true,opacity:.17}),{x:dropX,y:(dropY+dropSurfaceLevel)/2,z:dropDepth()});targetBeam.scale.y=(dropY-dropSurfaceLevel)/.55;
}
function fillPlayfield(){
  // Two shelves of flat metal coins, with deliberately visible vertical stacks.
  const xs=[-2.55,-1.82,-1.09,-.36,.36,1.09,1.82,2.55];
  const upperZ=[-2.62,-1.97,-1.62];
  upperZ.forEach((z,row)=>xs.forEach((x,col)=>{if((row*7+col)%9!==4){const y=dropSurfaceY(z)+COIN_H/2+.004;createCoin(x,y,z,true);}}));
  const lowerZ=[-.18,.49,1.16,1.79];
  lowerZ.forEach((z,row)=>xs.forEach((x,col)=>{if((row*11+col*3)%13===3)return;const stack=((row+col)%7===2)?3:((row*3+col)%11===7?2:1);for(let n=0;n<stack;n++)createCoin(x,.22+COIN_H/2+.004+n*(COIN_H+.004),z,true);}));
  // Plush prizes are physical bodies in the same simulation.
  createPlush("chiikawa",-1.45,.67,.55);createPlush("hachiware",.18,.67,1.18);createPlush("usagi",1.82,.67,.49);
  if(saveData.mission&&saveData.mission.endsAt>Date.now()){
    const e=createPlush(saveData.mission.kind,[-1.7,0,1.7][Math.floor(Math.random()*3)],2.65,.4+Math.random()*.7);e.missionCharacter=true;activeMissionEntity=e;
  }else if(saveData.mission){saveData.mission=null;saveData.nextMissionAt=Date.now()+randomMissionDelay();}
}
function randomMissionDelay(){return(90+Math.random()*120)*1000;}
function spawnMissionCharacter(){
  if(saveData.mission||saveData.drops===0)return;
  const kind=missionKinds[Math.floor(Math.random()*missionKinds.length)],x=([-2.2,-1.1,0,1.1,2.2][Math.floor(Math.random()*5)]),z=.35+Math.random()*.55,now=Date.now();
  saveData.mission={kind,startedAt:now,endsAt:now+90000};saveData.nextMissionAt=0;
  activeMissionEntity=createPlush(kind,x,2.75,z);activeMissionEntity.missionCharacter=true;
  missionAlert.hidden=false;missionAlert.textContent="✨ 희귀 캐릭터 미션: "+names[kind]+"를 구출하세요!";clearTimeout(missionAlertClock);missionAlertClock=setTimeout(()=>missionAlert.hidden=true,6000);
  setEvent("희귀 캐릭터가 떨어졌어요!",names[kind]+"를 앞쪽 출구로 밀어 구출해 주세요.",kind,true);showToast("새 미션 · "+names[kind]+" 구출");updateUI();refreshOpenScreen();
}
function failMission(message){
  const lost=activeMissionEntity;activeMissionEntity=null;saveData.mission=null;saveData.nextMissionAt=Date.now()+randomMissionDelay();
  if(lost){lost.missionCharacter=false;removeEntity(lost);}
  setEvent("미션이 끝났어요",message,null,false);showToast("희귀 캐릭터를 놓쳤어요. 다음 미션을 기다려 주세요.");updateUI();refreshOpenScreen();
}
function completeMission(e){
  const kind=e.kind;if(!saveData.mission)return;
  saveData.collected[kind]=(saveData.collected[kind]||0)+1;saveData.missionsCompleted++;saveData.tickets+=3;saveData.items.quake++;saveData.items.coin++;
  saveData.wallet=Math.min(coinCapacity(),saveData.wallet+3);if(saveData.wallet>=coinCapacity())saveData.lastRechargeAt=Date.now();
  saveData.mission=null;saveData.nextMissionAt=Date.now()+randomMissionDelay();activeMissionEntity=null;e.missionCharacter=false;e.rewarded=true;e.removeAt=performance.now()+1700;prizeSound();
  setEvent(names[kind]+" 구출 성공!","선물: 지진 아이템 ×1 · 코인 부스터 ×1 · 코인 +3",kind,true);showToast("미션 완료! 지진 아이템과 코인 부스터를 받았어요.");updateUI();refreshOpenScreen();
}
function tickMissions(now){
  if(saveData.mission){if(now>=saveData.mission.endsAt)failMission("90초 안에 출구로 보내지 못했어요.");return;}
  if(saveData.drops>0){if(!saveData.nextMissionAt)saveData.nextMissionAt=now+randomMissionDelay();if(now>=saveData.nextMissionAt)spawnMissionCharacter();}
}
function dateKey(date=new Date()){return date.getFullYear()+"-"+String(date.getMonth()+1).padStart(2,"0")+"-"+String(date.getDate()).padStart(2,"0");}
function claimDailyBonus(){
  const today=dateKey();if(saveData.lastDailyDate===today){showToast("오늘의 출석 선물은 이미 받았어요.");return;}
  const yesterday=new Date();yesterday.setDate(yesterday.getDate()-1);saveData.dailyStreak=saveData.lastDailyDate===dateKey(yesterday)?saveData.dailyStreak+1:1;saveData.lastDailyDate=today;
  const gained=Math.min(3,coinCapacity()-saveData.wallet);saveData.wallet+=gained;if(saveData.wallet>=coinCapacity())saveData.lastRechargeAt=Date.now();
  if(saveData.dailyStreak%7===0)saveData.items.quake++;
  showToast(saveData.dailyStreak%7===0?"7일 연속 출석! 지진 아이템도 받았어요.":"출석 선물 코인 +"+gained);setEvent("오늘도 놀러 와줘서 고마워요!","출석 " + saveData.dailyStreak + "일째 · 코인 +"+gained,null,false);updateUI();refreshOpenScreen();
}
function spawnCoin(){
  applyRecharge();if(saveData.wallet<1){showToast("코인이 충전될 때까지 기다려 주세요.");return;}
  // Drop from above the exact surface position selected by the player.
  if(saveData.drops===0){elapsed=0;if(!saveData.nextMissionAt)saveData.nextMissionAt=Date.now()+randomMissionDelay();}
  const wasFull=saveData.wallet>=coinCapacity();createCoin(dropX,dropY,dropDepth(),false);saveData.wallet--;if(wasFull)saveData.lastRechargeAt=Date.now();saveData.drops++;coinSound();updateUI();
}
function queueDrops(n=1){activateAudio();applyRecharge();const amount=Math.max(1,Math.floor(n));if(saveData.wallet<amount){if(Date.now()-lastDropAt>900){showToast("코인이 부족해요. 10초마다 1개씩 충전돼요.");lastDropAt=Date.now();}updateUI();return;}for(let i=0;i<amount;i++)spawnCoin();}
function addCoinReward(e){
  saveData.payouts++;saveData.wallet=Math.min(coinCapacity(),saveData.wallet+1);if(saveData.wallet>=coinCapacity())saveData.lastRechargeAt=Date.now();e.rewarded=true;e.removeAt=performance.now()+1300;
  tone(1175,.15,.048,0,.7);tone(1560,.18,.035,.045,.72);
  if(saveData.payouts%5===0){saveData.tickets++;prizeSound();setEvent("반짝 스탬프 획득!","코인 다섯 개가 실제 payout tray에 떨어졌어요.","chiikawa",true);showToast("스탬프 +1 · 보너스 코인 +1");}
  updateUI();refreshOpenScreen();
}
function addPlushReward(e){
  const kind=e.kind;saveData.collected[kind]=(saveData.collected[kind]||0)+1;saveData.tickets+=2;saveData.wallet=Math.min(coinCapacity(),saveData.wallet+8);if(saveData.wallet>=coinCapacity())saveData.lastRechargeAt=Date.now();e.rewarded=true;e.removeAt=performance.now()+1750;prizeSound();
  setEvent(names[kind]+" 인형 획득!","스탬프 +2 · 보너스 코인 +8",kind,true);showToast(names[kind]+" 인형을 모았어요!");
  setTimeout(()=>{if(entities.filter(a=>a.type==="plush"&&!a.rewarded&&!a.missionCharacter).length<3){const k=["chiikawa","hachiware","usagi"][Math.floor(Math.random()*3)];createPlush(k,[-1.55,0,1.55][Math.floor(Math.random()*3)],.72,.48+Math.random()*.9);}},1700);
  updateUI();refreshOpenScreen();
}
function removeEntity(e){
  try{world.removeRigidBody(e.body);}catch(err){}
  if(e.visual.parent)e.visual.parent.remove(e.visual);
  const a=entities.indexOf(e);if(a>=0)entities.splice(a,1);
  const b=coinMeshes.indexOf(e);if(b>=0)coinMeshes.splice(b,1);
}
function syncBodies(){
  const now=performance.now();
  for(let i=entities.length-1;i>=0;i--){
    const e=entities[i],p=e.body.translation(),q=e.body.rotation();
    e.visual.position.set(p.x,p.y,p.z);e.visual.quaternion.set(q.x,q.y,q.z,q.w);
    if(!e.rewarded&&p.z>2.05&&p.y<-.28){
      if(e.type==="coin")addCoinReward(e);else if(e.missionCharacter)completeMission(e);else addPlushReward(e);
    }
    if(e.rewarded&&now>e.removeAt){removeEntity(e);continue;}
    if(!e.rewarded&&(p.y<-2.1||Math.abs(p.x)>3.6||p.z>4.25||p.z<-4.1)){if(e.missionCharacter){failMission("캐릭터가 판 밖으로 떨어졌어요.");continue;}removeEntity(e);continue;}
  }
}
function updatePusher(t){
  if(saveData.drops===0){pusherBody.setNextKinematicTranslation({x:0,y:1,z:-2.12});pusherRig.position.set(0,0,-2.12);return;}
  const cycle=(t%3.35)/3.35,forward=(1-Math.cos(cycle*Math.PI*2))*.5;
  const z=-2.12+forward*1.0;
  pusherBody.setNextKinematicTranslation({x:0,y:1,z:z});
  pusherRig.position.set(0,0,z);
}
function physicsStep(){
  elapsed+=STEP;updatePusher(elapsed);world.step(eventQueue);eventQueue.drainContactForceEvents(event=>coinImpactSound(event.totalForceMagnitude()));syncBodies();
}
function resize(){
  if(!camera)return;const rect=stage.getBoundingClientRect();W=rect.width;H=rect.height;
  if(renderer){renderer.setPixelRatio(Math.min(window.devicePixelRatio||1,W<600?1.25:1.7));renderer.setSize(W,H,false);}
  else if(fallbackCanvas&&fallbackCtx){const dpr=Math.min(window.devicePixelRatio||1,1.5);fallbackCanvas.width=Math.round(W*dpr);fallbackCanvas.height=Math.round(H*dpr);fallbackCtx.setTransform(dpr,0,0,dpr,0,0);}
  const aspect=W/H,portrait=aspect<.9;camera.aspect=aspect;camera.fov=portrait?58:35;
  const viewDistance=portrait?clamp(6.9/(2*Math.tan(THREE.MathUtils.degToRad(camera.fov/2))*aspect),12.5,22):12.9;
  camera.position.set(0,.7+viewDistance*.53,-.15+viewDistance*.848);camera.lookAt(0,.7,-.15);camera.updateProjectionMatrix();
}
function animate(time){
  if(disposed||!world)return;
  const now=time*.001;let dt=lastTime?Math.min(.05,now-lastTime):STEP;lastTime=now;accumulator=Math.min(accumulator+dt,.16);
  while(accumulator>=STEP){physicsStep();accumulator-=STEP;}
  uiClock+=dt;if(uiClock>=.5){uiClock=0;applyRecharge();tickMissions(Date.now());updateUI();}
  if(renderer)renderer.render(scene,camera);else{drawFallback();requestAnimationFrame(animate);}
}
function drawFallback(){
  if(!fallbackCtx||!W||!H)return;const c=fallbackCtx,sx=W/8.5,sy=H/6.3,sz=H/12;
  const p=(x,y,z)=>({x:W*.5+x*sx,y:H*.5-y*sy+z*sz});
  const poly=(pts,fill,stroke,line=1)=>{c.beginPath();pts.forEach((q,i)=>{const a=p(q[0],q[1],q[2]);if(i)c.lineTo(a.x,a.y);else c.moveTo(a.x,a.y);});c.closePath();if(fill){c.fillStyle=fill;c.fill();}if(stroke){c.strokeStyle=stroke;c.lineWidth=line;c.lineJoin="round";c.stroke();}};
  const line=(pts,color,width)=>{c.beginPath();pts.forEach((q,i)=>{const a=p(q[0],q[1],q[2]);if(i)c.lineTo(a.x,a.y);else c.moveTo(a.x,a.y);});c.strokeStyle=color;c.lineWidth=width;c.lineCap="round";c.lineJoin="round";c.stroke();};
  const bg=c.createLinearGradient(0,0,0,H);bg.addColorStop(0,"#171324");bg.addColorStop(.55,"#201a2b");bg.addColorStop(1,"#0d111b");c.fillStyle=bg;c.fillRect(0,0,W,H);
  const glow=c.createRadialGradient(W*.52,H*.48,12,W*.52,H*.48,Math.max(W,H)*.7);glow.addColorStop(0,"#49334a55");glow.addColorStop(1,"#100d1900");c.fillStyle=glow;c.fillRect(0,0,W,H);
  poly([[-3.06,0,-3.2],[3.06,0,-3.2],[3.06,2.7,-3.2],[-3.06,2.7,-3.2]],"#30293d","#d39e54",2);
  poly([[-3.02,0,-3.2],[-2.98,0,-3.2],[-2.98,2.7,2.76],[-3.02,2.7,2.76]],"#8be7f116","#8be7f088",2);
  poly([[2.98,0,-3.2],[3.02,0,-3.2],[3.02,2.7,2.76],[2.98,2.7,2.76]],"#8be7f116","#8be7f088",2);
  // Cabinet silhouette and the marquee remain readable even on devices without WebGL.
  const mx=W*.12,my=H*.035,mw=W*.76,mh=Math.max(40,H*.095);const marquee=c.createLinearGradient(mx,my,mx+mw,my+mh);marquee.addColorStop(0,"#3b2039");marquee.addColorStop(.5,"#60334b");marquee.addColorStop(1,"#291b34");
  c.fillStyle=marquee;c.fillRect(mx,my,mw,mh);c.strokeStyle="#f3bd6b";c.lineWidth=2;c.strokeRect(mx+3,my+3,mw-6,mh-6);c.textAlign="center";c.textBaseline="middle";c.fillStyle="#ffe2a1";c.font=`900 ${Math.max(13,Math.min(24,W*.023))}px system-ui`;c.fillText("CHIIKAWA  ·  MEDAL ARCADE",W*.5,my+mh*.40);c.fillStyle="#edcbef";c.font=`800 ${Math.max(8,Math.min(11,W*.011))}px system-ui`;c.fillText("COIN DOZER  /  RAPIER 3D PHYSICS",W*.5,my+mh*.76);
  // Cabinet base and tilted playfield.
  poly([[-3.25,-.35,-.92],[3.25,-.35,-.92],[3.45,-.68,3.78],[-3.45,-.68,3.78]],"#181622","#d39e54",2);
  poly([[-3.07,.1,-3.13],[3.07,.1,-3.13],[3.07,.1,2.41],[-3.07,.1,2.41]],"#425663","#8ba3a8",1.5);
  const deckShade=c.createLinearGradient(0,H*.28,0,H*.7);deckShade.addColorStop(0,"#697b80");deckShade.addColorStop(.5,"#52656d");deckShade.addColorStop(1,"#394b58");poly([[-2.98,.225,-3.13],[2.98,.225,-3.13],[2.98,.225,2.41],[-2.98,.225,2.41]],deckShade,"#9ab0ad",1.2);
  for(let x=-2.7;x<=2.71;x+=.45)line([[x,.233,-3.02],[x,.233,2.2]],"#d5e4d522",1);
  const rampBackZ=SLOPE_CENTER_Z-.675*Math.cos(SLOPE_ANGLE)+.04*Math.sin(SLOPE_ANGLE),rampFrontZ=SLOPE_CENTER_Z+.675*Math.cos(SLOPE_ANGLE)+.04*Math.sin(SLOPE_ANGLE);
  const rampBackY=SLOPE_CENTER_Y+.675*Math.sin(SLOPE_ANGLE)+.04*Math.cos(SLOPE_ANGLE),rampFrontY=SLOPE_CENTER_Y-.675*Math.sin(SLOPE_ANGLE)+.04*Math.cos(SLOPE_ANGLE);
  poly([[-3,rampBackY,rampBackZ],[3,rampBackY,rampBackZ],[3,rampFrontY,rampFrontZ],[-3,rampFrontY,rampFrontZ]],"#536c75","#f1c16d",2);
  line([[-2.98,rampBackY+.12,rampBackZ],[ -2.98,rampFrontY+.12,rampFrontZ]],"#e4b960",3);line([[2.98,rampBackY+.12,rampBackZ],[2.98,rampFrontY+.12,rampFrontZ]],"#e4b960",3);
  line([[-3,rampBackY,rampBackZ],[3,rampBackY,rampBackZ]],"#f6d184",3);
  poly([[-3.02,-.87,2.35],[3.02,-.87,2.35],[3.02,-.87,3.67],[-3.02,-.87,3.67]],"#282336","#e7bd73",2);
  poly([[-2.9,-.80,2.48],[2.9,-.80,2.48],[2.9,-.80,3.5],[-2.9,-.80,3.5]],"#3a3448","#858097",1);
  line([[-3.04,.27,2.31],[3.04,.27,2.31]],"#ffda79",4);
  // Glass sides, frame uprights and rear wall.
  line([[-3.15,.28,-3.16],[-3.15,.28,2.34]],"#91e7f088",3);line([[3.15,.28,-3.16],[3.15,.28,2.34]],"#91e7f088",3);
  line([[-3.28,2.55,-2.6],[-3.28,.27,2.38]],"#e8b863",4);line([[3.28,2.55,-2.6],[3.28,.27,2.38]],"#e8b863",4);
  line([[-3.08,.23,-3.12],[3.08,.23,-3.12]],"#edbc69",4);
  const z=pusherBody?pusherBody.translation().z:-2.12;
  poly([[-2.95,.165,z-.965],[-2.88,.165,z-.965],[-2.88,1.145,z+.915],[-2.95,1.145,z+.915]],"#3c3344","#cfad6b",1);
  poly([[2.88,.165,z-.965],[2.95,.165,z-.965],[2.95,1.145,z+.915],[2.88,1.145,z+.915]],"#3c3344","#cfad6b",1);
  poly([[-2.91,.165,z-.98],[2.91,.165,z-.98],[2.91,1.145,z-.86],[-2.91,1.145,z-.86]],"#332b3b","#c5a363",1);
  poly([[-2.9,1.105,z-1],[2.9,1.105,z-1],[2.9,1.105,z+1],[-2.9,1.105,z+1]],"#687a82","#d6ad68",1.5);
  poly([[-2.94,.165,z+.95],[2.94,.165,z+.95],[2.94,1.145,z+.95],[-2.94,1.145,z+.95]],"#30293d","#ff91b8",2);
  line([[-2.75,.61,z+1.02],[2.75,.61,z+1.02]],"#ff8db5",3);
  for(let i=0;i<11;i++){const q=p(-2.5+i*.5,.66,z+1.04);c.beginPath();c.arc(q.x,q.y,Math.max(2,W*.003),0,Math.PI*2);c.fillStyle=i%2?"#72dded":"#ff8db5";c.shadowColor=c.fillStyle;c.shadowBlur=9;c.fill();c.shadowBlur=0;}
  const markerTop=p(dropX,dropY,dropDepth()),markerBase=p(dropX,dropSurfaceLevel,dropDepth()),markerRadius=.43*sx;
  const beam=c.createLinearGradient(markerTop.x,markerTop.y,markerBase.x,markerBase.y);beam.addColorStop(0,"#72dded00");beam.addColorStop(1,"#72dded52");c.fillStyle=beam;c.beginPath();c.moveTo(markerTop.x-markerRadius*.28,markerTop.y);c.lineTo(markerTop.x+markerRadius*.28,markerTop.y);c.lineTo(markerBase.x+markerRadius*.18,markerBase.y);c.lineTo(markerBase.x-markerRadius*.18,markerBase.y);c.closePath();c.fill();
  c.beginPath();c.ellipse(markerBase.x,markerBase.y,markerRadius,markerRadius*.27,0,0,Math.PI*2);c.strokeStyle="#72dded";c.lineWidth=2;c.shadowColor="#72dded";c.shadowBlur=12;c.stroke();c.shadowBlur=0;
  // Draw actual Rapier bodies; the fallback changes only rendering, never collision or motion.
  const sorted=entities.slice().sort((a,b)=>{const pa=a.body.translation(),pb=b.body.translation();return (pa.z-pa.y*.15)-(pb.z-pb.y*.15);});
  sorted.forEach(e=>{
    const b=e.body.translation(),q=e.body.rotation(),at=p(b.x,b.y,b.z);
    if(e.type==="coin"){
      const r=COIN_R*sx,normalY=Math.abs(1-2*(q.x*q.x+q.z*q.z)),flatten=.13+Math.min(.56,normalY*.5),thick=Math.max(2.5,H*.004);
      c.save();c.translate(at.x,at.y);c.fillStyle="#0006";c.beginPath();c.ellipse(2,thick+2,r*.98,Math.max(2,r*flatten),0,0,Math.PI*2);c.fill();
      c.beginPath();c.ellipse(0,thick,r,Math.max(3,r*flatten),0,0,Math.PI*2);const edge=c.createLinearGradient(0,-r,0,r);edge.addColorStop(0,"#fff0a0");edge.addColorStop(.48,"#d99a34");edge.addColorStop(1,"#8f5123");c.fillStyle=edge;c.fill();
      c.beginPath();c.ellipse(0,0,r,Math.max(3,r*flatten),0,0,Math.PI*2);const gold=c.createRadialGradient(-r*.35,-r*.45,2,0,0,r);gold.addColorStop(0,"#fff6c4");gold.addColorStop(.33,"#eec355");gold.addColorStop(1,"#ae6728");c.fillStyle=gold;c.fill();
      c.fillStyle="#fff7d7";c.font=`900 ${Math.max(9,r*.8)}px system-ui`;c.textAlign="center";c.textBaseline="middle";c.fillText("✦",0,1);c.restore();
    }else{
      const colors={
        chiikawa:{main:"#fffdfa",inner:"#ffb4c3",accent:"#eaded8"},
        hachiware:{main:"#faf9f4",inner:"#ffb4c3",accent:"#72bfe8"},
        usagi:{main:"#ffe59a",inner:"#f397ac",accent:"#e8b948"},
        momonga:{main:"#ded9eb",inner:"#ff9dbd",accent:"#8977b7"},
        kurimanju:{main:"#d7bd9b",inner:"#ffc5b0",accent:"#8b5b3d"},
        rakko:{main:"#969ba8",inner:"#ffd0b7",accent:"#504a5b"},
        shisa:{main:"#f2a24e",inner:"#f8d46e",accent:"#d76e61"},
        furuhonya:{main:"#e8cfaa",inner:"#ffb7c9",accent:"#6e9875"}
      }[e.kind]||{main:"#fffdfa",inner:"#ffb4c3",accent:"#eaded8"};
      const rx=.33*sx,headY=at.y-.49*sy,hrx=(e.kind==="usagi"?.47:.37)*sx,hry=(e.kind==="usagi"?.40:.33)*sy;
      c.save();c.fillStyle="#0005";c.beginPath();c.ellipse(at.x,at.y+4,rx*1.25,Math.max(5,rx*.34),0,0,Math.PI*2);c.fill();
      if(e.kind==="chiikawa"){
        [-1,1].forEach(side=>{const ex=at.x+side*.22*sx,ey=headY-.35*sy;c.beginPath();c.ellipse(ex,ey,.095*sx,.22*sy,side*-.2,0,Math.PI*2);c.fillStyle=colors.main;c.fill();c.strokeStyle="#eadde0";c.lineWidth=1;c.stroke();c.beginPath();c.ellipse(ex,ey,.043*sx,.13*sy,side*-.2,0,Math.PI*2);c.fillStyle=colors.inner;c.fill();});
        [-1,1].forEach(side=>{c.beginPath();c.ellipse(at.x+side*.34*sx,at.y+.005*sy,.09*sx,.14*sy,side*-.28,0,Math.PI*2);c.fillStyle=colors.main;c.fill();});
        c.beginPath();c.moveTo(at.x,headY-.34*sy);c.bezierCurveTo(at.x+.23*sx,headY-.34*sy,at.x+.37*sx,headY-.18*sy,at.x+.37*sx,headY+.015*sy);c.bezierCurveTo(at.x+.39*sx,at.y-.03*sy,at.x+.32*sx,at.y+.19*sy,at.x+.15*sx,at.y+.25*sy);c.bezierCurveTo(at.x+.06*sx,at.y+.29*sy,at.x-.06*sx,at.y+.29*sy,at.x-.15*sx,at.y+.25*sy);c.bezierCurveTo(at.x-.32*sx,at.y+.19*sy,at.x-.39*sx,at.y-.03*sy,at.x-.37*sx,headY+.015*sy);c.bezierCurveTo(at.x-.37*sx,headY-.18*sy,at.x-.23*sx,headY-.34*sy,at.x,headY-.34*sy);c.closePath();c.fillStyle=colors.main;c.fill();c.strokeStyle="#eadde0";c.lineWidth=1;c.stroke();
        c.save();c.clip();for(let i=0;i<24;i++){const fx=at.x+Math.sin(i*7.31)*.23*sx,fy=at.y-.05*sy+Math.cos(i*4.17)*.22*sy;c.beginPath();c.moveTo(fx,fy);c.lineTo(fx+2,fy-1);c.strokeStyle="#e9e2e466";c.lineWidth=1;c.stroke();}c.restore();
      }else if(e.kind==="usagi"){
        const bodyGrad=c.createRadialGradient(at.x-.08*sx,at.y-.25*sy,2,at.x,at.y-.13*sy,.44*sy);bodyGrad.addColorStop(0,"#fff0bd");bodyGrad.addColorStop(.55,colors.main);bodyGrad.addColorStop(1,"#e7c86f");
        c.fillStyle=bodyGrad;c.beginPath();c.ellipse(at.x,at.y-.15*sy,.285*sx,.31*sy,0,0,Math.PI*2);c.fill();
        [-1,1].forEach(side=>{c.beginPath();c.ellipse(at.x+side*.145*sx,at.y+.105*sy,.13*sx,.065*sy,side*-.08,0,Math.PI*2);c.fillStyle=colors.main;c.fill();});
        c.beginPath();c.ellipse(at.x-.24*sx,at.y-.18*sy,.08*sx,.15*sy,-.28,0,Math.PI*2);c.fillStyle=colors.main;c.fill();
        c.beginPath();c.ellipse(at.x+.12*sx,at.y-.25*sy,.18*sx,.065*sy,-.12,0,Math.PI*2);c.fillStyle=colors.main;c.fill();
        [-1,1].forEach(side=>{const ex=at.x+side*.19*sx,ey=headY-.46*sy,angle=side*-.035;c.beginPath();c.ellipse(ex,ey,.084*sx,.30*sy,angle,0,Math.PI*2);c.fillStyle=colors.main;c.fill();c.strokeStyle="#e5c775";c.lineWidth=1;c.stroke();c.beginPath();c.ellipse(ex,ey,.038*sx,.225*sy,angle,0,Math.PI*2);c.fillStyle=colors.inner;c.fill();});
        const headGrad=c.createRadialGradient(at.x-.13*sx,headY-.16*sy,3,at.x,headY,hrx*1.8);headGrad.addColorStop(0,"#fff0bd");headGrad.addColorStop(.58,colors.main);headGrad.addColorStop(1,"#e8cb77");
        c.beginPath();c.ellipse(at.x,headY,hrx,hry,0,0,Math.PI*2);c.fillStyle=headGrad;c.fill();c.strokeStyle="#e7cc82";c.lineWidth=1;c.stroke();
      }else{
        c.fillStyle=colors.main;c.beginPath();c.ellipse(at.x,at.y-.17*sy,rx,Math.max(8,.31*sy),0,0,Math.PI*2);c.fill();
        if(e.kind==="momonga"){
          [-1,1].forEach(side=>{c.beginPath();c.ellipse(at.x+side*.19*sx,headY-.25*sy,.105*sx,.37*sy,side*-.15,0,Math.PI*2);c.fillStyle=colors.main;c.fill();c.beginPath();c.ellipse(at.x+side*.19*sx,headY-.25*sy,.045*sx,.22*sy,side*-.15,0,Math.PI*2);c.fillStyle=colors.inner;c.fill();});
        }else{
          [-1,1].forEach(side=>{c.beginPath();c.ellipse(at.x+side*.22*sx,headY-.12*sy,.13*sx,.22*sy,side*-.25,0,Math.PI*2);c.fillStyle=colors.main;c.fill();});
        }
        c.beginPath();c.ellipse(at.x,headY,hrx,hry,0,0,Math.PI*2);c.fillStyle=colors.main;c.fill();c.strokeStyle="#eadde0";c.lineWidth=1;c.stroke();
      }
      if(e.kind==="hachiware"){c.beginPath();c.moveTo(at.x-hrx*.85,headY-.03*sy);c.quadraticCurveTo(at.x-hrx*.55,headY-hry*.95,at.x,headY-hry*.45);c.quadraticCurveTo(at.x+hrx*.55,headY-hry*.95,at.x+hrx*.85,headY-.03*sy);c.quadraticCurveTo(at.x,headY-.28*sy,at.x-hrx*.85,headY-.03*sy);c.fillStyle=colors.accent;c.fill();}
      if(e.kind==="shisa"){[-1,1].forEach(side=>{c.beginPath();c.moveTo(at.x+side*.11*sx,headY-hry*.72);c.lineTo(at.x+side*.28*sx,headY-hry*1.38);c.lineTo(at.x+side*.39*sx,headY-hry*.55);c.closePath();c.fillStyle=colors.accent;c.fill();});}
      if(e.kind==="kurimanju"){c.beginPath();c.ellipse(at.x,headY-hry*.72,hrx*.62,hry*.31,0,Math.PI,Math.PI*2);c.fillStyle=colors.accent;c.fill();}
      if(e.kind==="rakko"){c.beginPath();c.ellipse(at.x,headY+hry*.57,hrx*.48,hry*.18,0,0,Math.PI*2);c.fillStyle=colors.accent;c.fill();}
      if(e.kind==="furuhonya"){c.beginPath();c.roundRect(at.x-hrx*.55,headY-hry*1.02,hrx*1.1,hry*.25,4);c.fillStyle=colors.accent;c.fill();}
      if(e.kind==="usagi"){
        c.strokeStyle="#46363a";c.lineWidth=Math.max(2,sx*.012);c.lineCap="round";
        [-1,1].forEach(side=>{c.beginPath();if(side<0){c.moveTo(at.x-.34*sx,headY-.12*sy);c.quadraticCurveTo(at.x-.27*sx,headY-.34*sy,at.x-.13*sx,headY-.34*sy);}else{c.moveTo(at.x+.13*sx,headY-.34*sy);c.quadraticCurveTo(at.x+.27*sx,headY-.34*sy,at.x+.34*sx,headY-.12*sy);}c.stroke();});
        [-1,1].forEach(side=>{const ex=at.x+side*.17*sx,ey=headY+.015*sy;c.beginPath();c.ellipse(ex,ey,.055*sx,.072*sy,0,0,Math.PI*2);c.fillStyle="#352d31";c.fill();c.beginPath();c.ellipse(ex-side*.009*sx,ey-.026*sy,.024*sx,.028*sy,0,0,Math.PI*2);c.fillStyle="#fffaf0";c.fill();c.beginPath();c.ellipse(ex,ey+.043*sy,.023*sx,.013*sy,0,0,Math.PI*2);c.fill();});
        [-1,1].forEach(side=>{const cx=at.x+side*.29*sx,cy=headY+.12*sy;c.beginPath();c.ellipse(cx,cy,.108*sx,.062*sy,0,0,Math.PI*2);c.fillStyle=colors.inner;c.fill();for(let i=0;i<4;i++){const lx=cx+side*(-.051+i*.034)*sx,ly=cy+(i%2?-.004:.004)*sy;c.beginPath();c.moveTo(lx-side*.012*sx,ly+.032*sy);c.lineTo(lx+side*.012*sx,ly-.032*sy);c.strokeStyle="#49383b";c.lineWidth=Math.max(2,sx*.012);c.stroke();}});
        c.beginPath();c.ellipse(at.x,headY+.19*sy,.026*sx,.027*sy,0,0,Math.PI*2);c.fillStyle="#49383b";c.fill();
        c.beginPath();c.ellipse(at.x,headY+.27*sy,.047*sx,.07*sy,0,0,Math.PI*2);c.fillStyle="#49383b";c.fill();
        c.beginPath();c.ellipse(at.x,headY+.295*sy,.024*sx,.034*sy,0,0,Math.PI*2);c.fillStyle=colors.inner;c.fill();
        c.beginPath();c.moveTo(at.x-.10*sx,headY+.20*sy);c.quadraticCurveTo(at.x-.055*sx,headY+.24*sy,at.x,headY+.21*sy);c.quadraticCurveTo(at.x+.055*sx,headY+.24*sy,at.x+.10*sx,headY+.20*sy);c.strokeStyle="#49383b";c.lineWidth=Math.max(2,sx*.012);c.stroke();
      }else{
        c.fillStyle="#392e4a";[-1,1].forEach(side=>{c.beginPath();c.ellipse(at.x+side*.125*sx,headY+.02*sy,Math.max(2,sx*.025),Math.max(3,sy*.03),0,0,Math.PI*2);c.fill();});
        c.fillStyle=colors.inner;[-1,1].forEach(side=>{c.beginPath();c.ellipse(at.x+side*.24*sx,headY+.09*sy,.06*sx,.025*sy,0,0,Math.PI*2);c.fill();});
        c.beginPath();if(e.kind==="chiikawa"){c.moveTo(at.x-.052*sx,headY+.15*sy);c.quadraticCurveTo(at.x-.026*sx,headY+.19*sy,at.x,headY+.15*sy);c.quadraticCurveTo(at.x+.026*sx,headY+.19*sy,at.x+.052*sx,headY+.15*sy);}else c.arc(at.x,headY+.12*sy,Math.max(2,sx*.025),0,Math.PI);c.strokeStyle="#604e5c";c.lineWidth=2;c.stroke();
      }c.restore();
    }
  });
  // Soft vignette and lens-like highlight sell the glass-front cabinet view.
  const vignette=c.createRadialGradient(W*.5,H*.46,Math.min(W,H)*.22,W*.5,H*.48,Math.max(W,H)*.78);vignette.addColorStop(.68,"#0000");vignette.addColorStop(1,"#08071088");c.fillStyle=vignette;c.fillRect(0,0,W,H);
}
function setDropPosition(clientX,clientY){
  const rect=stage.getBoundingClientRect();if(!rect.width||!rect.height)return false;
  const candidates=[];
  if(renderer&&raycaster&&camera){
    const ndc=new THREE.Vector2(((clientX-rect.left)/rect.width)*2-1,1-((clientY-rect.top)/rect.height)*2);
    raycaster.setFromCamera(ndc,camera);
    const addHit=(plane,type,contains,surfaceY)=>{const point=raycaster.ray.intersectPlane(plane,new THREE.Vector3());if(!point||!contains(point))return;candidates.push({x:clamp(point.x,-2.62,2.62),z:point.z,y:surfaceY(point),type,distance:raycaster.ray.origin.distanceTo(point)});};
    raycaster.intersectObjects(entities.map(e=>e.visual),true).forEach(hit=>{
      let root=hit.object;while(root&&!root.userData.entity)root=root.parent;const entity=root&&root.userData.entity;if(!entity||Math.abs(hit.point.x)>2.62)return;
      const position=entity.body.translation();let surfaceY;
      if(entity.type==="coin"){const q=entity.body.rotation(),axisY=Math.abs(1-2*(q.x*q.x+q.z*q.z));surfaceY=position.y+COIN_H*.5*axisY+COIN_R*Math.sqrt(Math.max(0,1-axisY*axisY));}
      else surfaceY=position.y+.39;
      candidates.push({x:clamp(hit.point.x,-2.62,2.62),z:hit.point.z,y:surfaceY,type:entity.type,distance:hit.distance});
    });
    const slopeNormal=new THREE.Vector3(0,Math.cos(SLOPE_ANGLE),Math.sin(SLOPE_ANGLE));
    const slopePoint=new THREE.Vector3(0,SLOPE_CENTER_Y+.04*Math.cos(SLOPE_ANGLE),SLOPE_CENTER_Z+.04*Math.sin(SLOPE_ANGLE));
    const slopePlane=new THREE.Plane().setFromNormalAndCoplanarPoint(slopeNormal,slopePoint);
    addHit(slopePlane,"slope",p=>Math.abs(p.x)<=2.62&&Math.abs((p.z-SLOPE_CENTER_Z)*Math.cos(SLOPE_ANGLE)-(p.y-SLOPE_CENTER_Y)*Math.sin(SLOPE_ANGLE))<=.32,p=>dropSurfaceY(p.z));
    if(pusherBody){const push=pusherBody.translation(),topY=push.y+.105,pushPlane=new THREE.Plane().setFromNormalAndCoplanarPoint(new THREE.Vector3(0,1,0),new THREE.Vector3(0,topY,0));addHit(pushPlane,"pusher",p=>Math.abs(p.x)<=2.62&&Math.abs(p.z-push.z)<=.64,()=>topY);}
    const deckY=.22,deckPlane=new THREE.Plane().setFromNormalAndCoplanarPoint(new THREE.Vector3(0,1,0),new THREE.Vector3(0,deckY,0));
    addHit(deckPlane,"deck",p=>Math.abs(p.x)<=2.62&&p.z>=-2.79&&p.z<=2.07,()=>deckY);
    candidates.sort((a,b)=>a.distance-b.distance);
  }else{
    // The 2.5D fallback uses an affine projection, so invert its board projection directly.
    const sx=W/8.5,sy=H/6.3,sz=H/12,screenX=clientX-rect.left-W/2,screenY=clientY-rect.top-H/2,x=screenX/sx;
    if(Math.abs(x)<=2.62){
      const sorted=entities.slice().sort((a,b)=>{const pa=a.body.translation(),pb=b.body.translation();return (pa.z-pa.y*.15)-(pb.z-pb.y*.15);});
      for(let i=sorted.length-1;i>=0;i--){
        const e=sorted[i],bodyPos=e.body.translation(),atX=W*.5+bodyPos.x*sx,atY=H*.5-bodyPos.y*sy+bodyPos.z*sz,layer=sorted.length-1-i;
        if(e.type==="coin"){
          const q=e.body.rotation(),normalY=Math.abs(1-2*(q.x*q.x+q.z*q.z)),flatten=.13+Math.min(.56,normalY*.5),rx=COIN_R*sx,ry=Math.max(3,rx*flatten),dx=(clientX-rect.left-atX)/rx,dy=(clientY-rect.top-atY)/ry;
          if(dx*dx+dy*dy>1)continue;
          const topY=bodyPos.y+COIN_H*.5*normalY+COIN_R*Math.sqrt(Math.max(0,1-normalY*normalY));let hx=screenX/sx,hz=(screenY+topY*sy)/sz,ox=hx-bodyPos.x,oz=hz-bodyPos.z,radial=Math.hypot(ox,oz);
          if(radial>COIN_R){const scale=COIN_R/radial;hx=bodyPos.x+ox*scale;hz=bodyPos.z+oz*scale;}
          candidates.push({x:clamp(hx,-2.62,2.62),z:hz,y:topY,type:"coin",distance:-100+layer*.001});
          break;
        }
        const halfWidth=e.kind==="usagi"?.49:.42,topExtent=e.kind==="usagi"?1.3:.82;
        if(Math.abs(clientX-rect.left-atX)>halfWidth*sx||clientY-rect.top<atY-topExtent*sy||clientY-rect.top>atY+.12*sy)continue;
        candidates.push({x:clamp(x,bodyPos.x-.3,bodyPos.x+.3),z:bodyPos.z,y:bodyPos.y+(e.kind==="usagi"?.48:.39),type:"plush",distance:-100+layer*.001});break;
      }
      const addFallback=(z,y,type,valid)=>{if(valid(z))candidates.push({x:clamp(x,-2.62,2.62),z,y,type,distance:-(y*.53+z*.848)});};
      const deckY=.22,deckZ=(screenY+deckY*sy)/sz;addFallback(deckZ,deckY,"deck",z=>z>=-2.79&&z<=2.07);
      if(pusherBody){const push=pusherBody.translation(),topY=push.y+.105,pushZ=(screenY+topY*sy)/sz;addFallback(pushZ,topY,"pusher",z=>Math.abs(z-push.z)<=.64);}
      const slopeDen=sz+Math.tan(SLOPE_ANGLE)*sy,slopeZ=(screenY+(SLOPE_CENTER_Y+.04*Math.cos(SLOPE_ANGLE))*sy+Math.tan(SLOPE_ANGLE)*(SLOPE_CENTER_Z+.04*Math.sin(SLOPE_ANGLE))*sy)/slopeDen;
      const slopeY=dropSurfaceY(slopeZ),slopeLocal=(slopeZ-SLOPE_CENTER_Z)*Math.cos(SLOPE_ANGLE)-(slopeY-SLOPE_CENTER_Y)*Math.sin(SLOPE_ANGLE);
      addFallback(slopeZ,slopeY,"slope",z=>Math.abs(slopeLocal)<=.32);
      candidates.sort((a,b)=>a.distance-b.distance);
    }
  }
  const target=candidates[0];if(!target){showToast("게임판 안쪽을 눌러 주세요.");return false;}
  dropX=target.x;dropZ=target.z;dropSurfaceLevel=target.y;dropY=dropSurfaceLevel+.85;dropOnSlope=target.type==="slope";
  const laneN=clamp((dropX+2.5)/5,.02,.98),lane=clamp(Math.floor(laneN*5)+1,1,5);laneLabel.textContent=String(lane).padStart(2,"0");
  if(targetRing){targetRing.position.set(dropX,dropSurfaceLevel+.025,dropZ);targetRing.rotation.x=dropOnSlope?Math.PI/2+SLOPE_ANGLE:Math.PI/2;}
  if(targetBeam){targetBeam.position.set(dropX,(dropY+dropSurfaceLevel)/2,dropZ);targetBeam.scale.y=(dropY-dropSurfaceLevel)/.55;}
  return true;
}
function openScreen(name){
  currentScreen=name;navButtons.forEach(b=>b.classList.toggle("active",b.dataset.screen===name));
  if(name==="game"){if(screenDialog.open)screenDialog.close();return;}
  if(!screenDialog.open)screenDialog.showModal();renderScreen();
}
function renderScreen(){
  const title=$("screen-title"),eyebrow=$("screen-eyebrow");if(!title||!screenBody)return;
  if(currentScreen==="missions"){
    title.textContent="미션 & 출석";eyebrow.textContent="RARE DROP QUESTS";
    const m=saveData.mission,remaining=m?Math.max(0,Math.ceil((m.endsAt-Date.now())/1000)):0,mm=String(Math.floor(remaining/60)).padStart(2,"0"),ss=String(remaining%60).padStart(2,"0");
    const quest=m?`<div class="screen-card"><div class="quest-top"><span class="rarity-pill">VERY RARE · 90초</span><span class="quest-timer" id="quest-timer">${mm}:${ss}</span></div><h3>${names[m.kind]} 구출 미션</h3><p>떨어진 ${names[m.kind]}를 코인 더미에 밀어 전면 payout tray까지 보내세요.</p><p class="reward-line">보상 · 지진 아이템 ×1 · 코인 부스터 ×1 · 코인 +3</p></div>`:
      `<div class="screen-card"><div class="quest-top"><span class="rarity-pill">희귀 등장</span><span class="quest-timer" id="quest-timer">${saveData.drops?"대기 중":"게임 시작 대기"}</span></div><h3>${saveData.drops?"다음 희귀 캐릭터를 기다리는 중":"코인을 넣어 기계를 시작하세요"}</h3><p>${saveData.drops?"특별 캐릭터가 아주 가끔 판 위로 떨어집니다. 등장하면 90초 안에 출구로 보내세요.":"첫 코인을 넣으면 밀판과 희귀 미션 타이머가 시작됩니다."}</p></div>`;
    const today=dateKey(),claimed=saveData.lastDailyDate===today;
    const daily=`<div class="screen-card"><div class="quest-top"><h3>오늘의 출석 선물</h3><span class="rarity-pill">연속 ${saveData.dailyStreak}일</span></div><p>매일 방문해 코인 3개를 받으세요. 7일 연속 출석하면 지진 아이템을 추가로 드려요.</p><button class="action-btn ${claimed?"secondary":""}" data-action="daily" ${claimed?"disabled":""}>${claimed?"오늘 선물을 받았어요":"출석 보상 · 코인 +3"}</button></div>`;
    const collection=Object.keys(names).map(k=>`<div class="collection-item ${(saveData.collected[k]||0)>0?"has":""}"><div class="collection-icon">${characterIcons[k]}</div><div class="collection-name">${names[k]}</div><div class="collection-count">${saveData.collected[k]||0}마리</div></div>`).join("");
    screenBody.innerHTML=quest+daily+`<div class="screen-card"><h3>친구 도감</h3><p>기계를 타고 떨어지는 친구를 모아 보세요.</p><div class="collection-grid">${collection}</div></div>`;
  }else if(currentScreen==="items"){
    title.textContent="아이템 보관함";eyebrow.textContent="MISSION REWARDS";
    const cap=coinCapacity(),next=nextCapacity(),cost=nextCapacityCost();
    screenBody.innerHTML=`<div class="screen-card"><div class="item-row"><div><h3>🌋 지진 발생기</h3><p>사용하면 판 위의 코인과 인형을 흔들어 밀어냅니다.</p></div><span class="item-count" id="quake-count">× ${saveData.items.quake}</span></div><button class="action-btn" id="quake-use" data-action="quake" ${saveData.items.quake<1?"disabled":""}>지진 아이템 사용</button></div><div class="screen-card"><div class="item-row"><div><h3>🪙 코인 부스터</h3><p>코인 5개를 즉시 충전합니다. 현재 보유 한도는 ${cap}개예요.</p></div><span class="item-count" id="coin-count">× ${saveData.items.coin}</span></div><button class="action-btn" id="coin-use" data-action="coin" ${saveData.items.coin<1||saveData.wallet>=cap?"disabled":""}>코인 부스터 사용</button></div><div class="screen-card"><div class="item-row"><div><h3>📦 코인 보관 한도 확장</h3><p id="capacity-info">${next?`${cap}개 보유 중 · 다음 한도 ${next}개 · 스탬프 ${cost}개`:`최대 한도 ${cap}개를 모두 해금했어요.`}</p></div><span class="item-count">× ${saveData.tickets} 스탬프</span></div><button class="action-btn" id="capacity-unlock" data-action="capacity" ${!next||saveData.tickets<cost?"disabled":""}>${next?`${next}개 한도 해금 · 스탬프 ${cost}개`:`최대 한도 해금 완료`}</button></div><div class="screen-card"><p class="muted">한도 확장은 단계별로 해금합니다. 늘어난 한도까지 코인이 10초마다 1개씩 자동 충전됩니다. 스탬프는 인형을 모으거나 payout을 달성해 얻을 수 있어요.</p></div>`;
  }else{
    title.textContent="설정";eyebrow.textContent="GAME SETTINGS";
    screenBody.innerHTML=`<div class="screen-card"><div class="setting-row"><div><h3>효과음 · 일본어 음성</h3><p>동전 소리와 캐릭터 이벤트 음성</p></div><input class="toggle-switch" type="checkbox" data-setting="sound" ${soundOn?"checked":""} aria-label="효과음 켜기"></div><div class="setting-row"><div><h3>진동</h3><p>게임판을 탭할 때 짧게 진동</p></div><input class="toggle-switch" type="checkbox" data-setting="vibration" ${vibrationOn?"checked":""} aria-label="진동 켜기"></div></div><div class="screen-card"><h3>게임 방법</h3><p>게임판을 탭한 위치로 코인이 떨어집니다. 밀판이 코인 더미를 실제로 밀고, 전면 출구로 떨어진 코인만 payout 됩니다.</p><p>기본 한도는 50개이며, 아이템 화면에서 스탬프로 최대 ${COIN_CAPACITY_LEVELS[COIN_CAPACITY_LEVELS.length-1]}개까지 확장할 수 있습니다. 현재 한도까지 10초마다 1개씩 자동 충전됩니다.</p></div><div class="screen-card"><h3>저장 데이터</h3><p>코인·수집·미션 기록은 이 브라우저에 저장됩니다.</p><button class="action-btn secondary" data-action="reset">게임 데이터 초기화</button></div>`;
  }
}
function useEarthquake(){
  if(saveData.items.quake<1){showToast("지진 아이템이 없어요.");return;}
  saveData.items.quake--;entities.forEach(e=>{if(e.rewarded)return;e.body.applyImpulse({x:(Math.random()-.5)*1.7,y:.35+Math.random()*.85,z:(Math.random()-.5)*2.2},true);});
  stage.classList.remove("shake");void stage.offsetWidth;stage.classList.add("shake");setTimeout(()=>stage.classList.remove("shake"),700);
  setEvent("지진 발생!","코인 더미가 흔들렸어요. 앞쪽 payout을 노려보세요.","usagi",false);showToast("지진 아이템을 사용했어요.");updateUI();refreshOpenScreen();
}
function useCoinBooster(){
  if(saveData.items.coin<1||saveData.wallet>=coinCapacity()){showToast("코인 부스터를 사용할 수 없어요.");return;}
  saveData.items.coin--;const gained=Math.min(5,coinCapacity()-saveData.wallet);saveData.wallet+=gained;if(saveData.wallet>=coinCapacity())saveData.lastRechargeAt=Date.now();setEvent("코인 부스터 사용!","코인 +"+gained+" · 보유 한도 "+coinCapacity()+"개",null,false);showToast("코인 +"+gained);updateUI();refreshOpenScreen();
}
function unlockCoinCapacity(){
  const next=nextCapacity(),cost=nextCapacityCost();if(!next){showToast("더 확장할 수 있는 보관 한도가 없어요.");return;}
  if(saveData.tickets<cost){showToast(`스탬프가 부족해요. ${cost}개가 필요합니다.`);return;}
  saveData.tickets-=cost;saveData.walletCapLevel++;setEvent("코인 보관 한도 확장!",`최대 보유량이 ${coinCapacity()}개로 늘었어요.`,"chiikawa",true);showToast(`코인 한도 ${coinCapacity()}개 해금`);updateUI();refreshOpenScreen();
}
function setupUI(){
  stage.addEventListener("pointerdown",e=>{if(!booted||!loading.classList.contains("hidden")||!e.isPrimary||e.button!==0||e.target.closest("button"))return;e.preventDefault();if(!setDropPosition(e.clientX,e.clientY))return;if(vibrationOn&&navigator.vibrate&&!matchMedia("(prefers-reduced-motion: reduce)").matches)navigator.vibrate(10);queueDrops(1);});
  navButtons.forEach(b=>b.addEventListener("click",()=>openScreen(b.dataset.screen)));
  $("close-screen").addEventListener("click",()=>openScreen("game"));screenDialog.addEventListener("click",e=>{if(e.target===screenDialog)openScreen("game");});screenDialog.addEventListener("close",()=>{if(currentScreen!=="game"){currentScreen="game";navButtons.forEach(b=>b.classList.toggle("active",b.dataset.screen==="game"));}});
  screenBody.addEventListener("click",e=>{const action=e.target.closest("[data-action]")?.dataset.action;if(!action)return;if(action==="daily")claimDailyBonus();if(action==="quake")useEarthquake();if(action==="coin")useCoinBooster();if(action==="capacity")unlockCoinCapacity();if(action==="reset"){
    if(!confirm("코인과 수집 기록을 처음부터 다시 시작할까요?"))return;
    entities.slice().forEach(removeEntity);saveData=newSave();activeMissionEntity=null;elapsed=0;fillPlayfield();setEvent("새 게임을 시작했어요!","코인 50개로 다시 시작합니다. 화면을 탭해 플레이하세요.",null,false);showToast("게임 데이터를 초기화했어요.");updateUI();refreshOpenScreen();
  }});
  screenBody.addEventListener("change",e=>{const setting=e.target.dataset.setting;if(setting==="sound"){soundOn=e.target.checked;if(!soundOn&&"speechSynthesis"in window)speechSynthesis.cancel();}if(setting==="vibration")vibrationOn=e.target.checked;updateUI();});
  soundToggle.addEventListener("click",()=>{soundOn=!soundOn;if(soundOn){activateAudio();coinSound();}else if("speechSynthesis"in window)speechSynthesis.cancel();updateUI();showToast(soundOn?"소리를 켰어요.":"소리를 껐어요.");});
  window.addEventListener("keydown",e=>{if((e.code==="Space"||e.key.toLowerCase()==="c")&&!/button|input/i.test(document.activeElement.tagName)){e.preventDefault();queueDrops(1);}});
  document.addEventListener("touchend",e=>{const now=Date.now();if(now-lastTouchEnd<320&&e.target.closest(".stage,.bottom-nav,.icon-btn"))e.preventDefault();lastTouchEnd=now;},{passive:false});
  new ResizeObserver(resize).observe(stage);window.addEventListener("resize",resize);
}
async function start(){
  setupUI();
  try{
    $("engine-state").textContent="LOADING";
    const loaded=await Promise.all([import(THREE_URL),import(RAPIER_URL)]);THREE=loaded[0];RAPIER=loaded[1].default||loaded[1];
    await RAPIER.init();
    createWorld();
  }catch(error){
    console.error("3D game initialization failed",error);
    const message=String(error&&error.message||error);
    loading.classList.add("error");
    if(/fetch dynamically imported module|Failed to fetch/i.test(message)){
      loadingTitle.textContent="물리엔진을 불러오지 못했어요";
      loadingText.textContent="Rapier 3D 모듈을 받지 못했습니다. 인터넷 연결을 확인하고 다시 열어주세요.";
    }else{
      loadingTitle.textContent="게임을 시작하지 못했어요";
      loadingText.textContent="브라우저를 새로고침해 주세요. 문제가 계속되면 다른 최신 브라우저에서 열어보세요.";
    }
    loading.classList.remove("hidden");$("engine-state").textContent="OFFLINE";
  }
}
start();

