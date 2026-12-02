import*as fs from'node:fs'
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output',X={},E=c=>X[c]??={e:c},er=v=>v!=null&&v.e,VA='#VALUE!',NA='#N/A',NU='#NUM!',DZ='#DIV/0!',ty=v=>typeof v,K=v=>ty(v)=='number'?0:ty(v)=='string'?1:2,CM='= <> < > <= >='.split(' ')
let S,t,p,L,m,u,z
const N=v=>ty(v)=='number'?v:v==null?0:er(v)?v:ty(v)=='boolean'?+v:(m=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/.exec(v))?m[1]/(m[2]?100:1):E(VA),
T=v=>ty(v)=='string'?v:v==null?'':er(v)?v:ty(v)=='boolean'?v?'TRUE':'FALSE':v?''+ +v.toPrecision(15):'0',
B=v=>ty(v)=='boolean'||er(v)?v:v==null?!1:ty(v)=='number'?v!=0:(u=v.toUpperCase())=='TRUE'||(u=='FALSE'?!1:E(VA)),
In=v=>er(v=N(v))?v:Math.trunc(v),
fin=x=>isFinite(x)?x:E(NU),
C=(a,b)=>{if(a==null&&b==null)return 0
if(a==null)a=[0,'',!1][K(b)]
if(b==null)b=[0,'',!1][K(a)]
let x=K(a),y=K(b)
if(x!=y)return x<y?-1:1
x==1?(a=a.toLowerCase(),b=b.toLowerCase()):(a=+a,b=+b)
return a<b?-1:a>b?1:0},
Bi=(o,a,b)=>{let x,y,i=CM.indexOf(o)
if(o=='&')return er(x=T(a))?x:er(y=T(b))?y:x+y
if(i>=0)return er(a)?a:er(b)?b:(x=C(a,b),[!x,!!x,x<0,x>0,x<1,x>-1][i])
if(er(x=N(a)))return x
if(er(y=N(b)))return y
if(o=='/'&&!y)return E(DZ)
if(o=='^'&&!x&&y<=0)return E(y?DZ:NU)
return fin(o=='+'?x+y:o=='-'?x-y:o=='*'?x*y:o=='/'?x/y:Math.pow(x,y))},
V=(c,r,x=S[r*32+c])=>!x?null:!x.f?x.v:x.o?E('#CIRC!'):'v'in x?x.v:x.v=x.f()??0,
Q=q=>{let o=[],r=q[1],c
for(;r<=q[3];r++)for(c=q[0];c<=q[2];)o.push(V(c++,r))
return o},
Ns=A=>{let o=[],v
for(let a of A)if(a.q){for(v of Q(a.q)){if(er(v))return v
ty(v)=='number'&&o.push(v)}}else{if(er(v=N(a())))return v
o.push(v)}return o},
sm=x=>x.reduce((s,y)=>s+y,0),
Lk=(v,l,t)=>{let f=-1,k=0,o,x
for(;k<l.length;k++){x=l[k]
if(x==null||er(x)||K(x)!=K(v))continue
o=C(x,v)
if(!t){if(!o)return k}else if(t>0?o<=0:o>=0)f=k
else break}return f},
ar=(A,a,b)=>A.length<a||A.length>b,
lk=A=>(z=A[0](),er(z)?z:z==null?E(NA):A[1].q?[z,A[1].q]:E(VA)),
sd=(A,l)=>{if(ar(A,1,2))return E(VA)
let s=T(A[0]()),n
return er(s)?s:er(n=A[1]?In(A[1]()):1)?n:n<0?E(VA):l?s.slice(0,n):n?s.slice(-n):''},
pt=(A,k)=>{if(ar(A,1,1))return E(VA)
let n=N(A[0]())
if(er(n))return n
n=Math.floor(n)
if(n<61||n>2958465)return E(NU)
n=new Date((n-25569)*864e5)
return[n.getUTCFullYear(),n.getUTCMonth()+1,n.getUTCDate()][k]},
F={SUM:A=>er(z=Ns(A))?z:fin(sm(z)),
AVERAGE:A=>er(z=Ns(A))?z:z.length?fin(sm(z)/z.length):E(DZ),
MIN:A=>er(z=Ns(A))?z:z.length?Math.min(...z):0,
MAX:A=>er(z=Ns(A))?z:z.length?Math.max(...z):0,
COUNT:A=>{let n=0,v
for(let a of A)if(a.q)for(v of Q(a.q))n+=ty(v)=='number'
else v=a(),n+=ty(v)=='number'||ty(v)=='boolean'||ty(v)=='string'&&!er(N(v))
return n},
IF:A=>{if(ar(A,2,3))return E(VA)
let c=B(A[0]())
return er(c)?c:c?A[1]():A[2]?A[2]():!1},
VLOOKUP:A=>{if(ar(A,3,4))return E(VA)
let w=lk(A),q,c,a,k
if(!w.map)return w
q=w[1]
if(er(c=In(A[2]())))return c
if(er(a=A[3]?B(A[3]()):!0))return a
if(c<1)return E(VA)
if(c>q[2]-q[0]+1)return E('#REF!')
k=Lk(w[0],Q([q[0],q[1],q[0],q[3]]),a?1:0)
return k<0?E(NA):V(q[0]+c-1,q[1]+k)},
INDEX:A=>{if(ar(A,2,3))return E(VA)
let q=A[0].q,r,c=1
if(!q)return E(VA)
if(er(r=In(A[1]())))return r
if(A[2]){if(er(c=In(A[2]())))return c}else if(q[1]==q[3]&&q[2]>q[0])c=r,r=1
return r<1||c<1?E(VA):r>q[3]-q[1]+1||c>q[2]-q[0]+1?E('#REF!'):V(q[0]+c-1,q[1]+r-1)},
MATCH:A=>{if(ar(A,2,3))return E(VA)
let w=lk(A),q,y=1,k
if(!w.map)return w
q=w[1]
if(A[2]){if(er(y=In(A[2]())))return y
y=Math.sign(y)}
if(q[1]!=q[3]&&q[0]!=q[2])return E(NA)
k=Lk(w[0],Q(q),y)
return k<0?E(NA):k+1},
CONCAT:A=>{let s='',v,x
for(let a of A)for(v of a.q?Q(a.q):[a()]){if(er(x=T(v)))return x
s+=x}return s},
LEFT:A=>sd(A,1),
RIGHT:A=>sd(A,0),
LEN:A=>ar(A,1,1)?E(VA):er(z=T(A[0]()))?z:z.length,
DATE:A=>{if(ar(A,3,3))return E(VA)
let d=[],v,s
for(let a of A){if(er(v=In(a())))return v
d.push(v)}if(d[0]<1900||d[0]>9999)return E(NU)
s=Date.UTC(d[0],d[1]-1,d[2])/864e5+25569
return s>=61&&s<=2958465?s:E(NU)},
YEAR:A=>pt(A,0),
MONTH:A=>pt(A,1),
DAY:A=>pt(A,2)},
TR=/\s*(?:(\d+(?:\.\d+)?)|"((?:[^"]|"")*)"|(\$?[A-Z]\$?[1-9]\d{0,2})(?::(\$?[A-Z]\$?[1-9]\d{0,2}))?(?![\w.(])|([A-Za-z_][\w.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y,
is=v=>t[p]?.[0]==6&&t[p][1]==v,
cr=s=>(s=s.replaceAll('$',''),[s.charCodeAt(0)-64,+s.slice(1)]),
bn=(nx,os)=>()=>{let a=nx()
while(t[p]?.[0]==6&&os.includes(t[p][1])){let o=t[p++][1],x=a,y=nx()
a=()=>Bi(o,x(),y())}return a},
P=()=>{let[k,v,w]=t[p++],f,a,b,A
if(k==1)return v=+v,()=>v
if(k==2)return v=v.replaceAll('""','"'),()=>v
if(k==3){a=cr(v),b=w?cr(w):a
L.push(v=[Math.min(a[0],b[0]),Math.min(a[1],b[1]),Math.max(a[0],b[0]),Math.max(a[1],b[1])])
f=w?()=>E(VA):()=>V(...a)
return f.q=v,f}
if(k==5){v=v.toUpperCase()
if(is('(')){p++,A=[]
if(!is(')'))for(A.push(Cm());is(',');p++,A.push(Cm()));p++
return(f=F[v])?()=>f(A):()=>E('#NAME?')}
return v=='TRUE'||v=='FALSE'?(v=v=='TRUE',()=>v):()=>E('#NAME?')}
return a=Cm(),p++,a},
U=()=>{if(is('-')||is('+')){let o=t[p++][1],a=U()
return o=='+'?()=>a():()=>(z=N(a()),er(z)?z:z?-z:0)}return P()},
Pc=()=>{let a=U()
while(is('%')){p++
let b=a
a=()=>(z=N(b()),er(z)?z:z/100)}return a},
Cm=bn(bn(bn(bn(bn(Pc,['^']),['*','/']),['+','-']),['&']),CM),
fm=v=>er(v)?v.e:ty(v)=='boolean'?v?'TRUE':'FALSE':ty(v)=='string'?JSON.stringify(v):''+(v||0)
for(let id of fs.readdirSync(I).sort()){let Fm=[],o='',x,y,s,st,g
S={}
for(let l of fs.readFileSync(I+'/'+id+'/workbook.txt','utf8').split('\n')){if(!l)continue
let i=l.indexOf('\t'),v=l.slice(i+1)
x={c:l.charCodeAt(0)-64,r:+l.slice(1,i),n:l.slice(0,i)}
S[x.r*32+x.c]=x
if(v[0]=='='){L=[],t=[],p=0,v=v.slice(1)
while(g=TR.exec(v)){let k=g.findIndex((q,j)=>j&&q!=null)
t.push([k,g[k],g[4]])}x.f=Cm(),x.L=L,Fm.push(x)}else x.v=v[0]=="'"?v.slice(1):v=='TRUE'||(v=='FALSE'?!1:/^-?\d+(\.\d+)?$/.test(v)?+v:v)}
for(x of Fm)x.d=Fm.filter(y=>x.L.some(q=>y.c>=q[0]&&y.c<=q[2]&&y.r>=q[1]&&y.r<=q[3]))
for(x of Fm)for(s=new Set,st=[...x.d];st.length;){y=st.pop()
if(y==x){x.o=1;break}s.has(y)||(s.add(y),st.push(...y.d))}
for(x of Fm)o+=x.n+'\t'+fm(V(x.c,x.r))+'\n'
fs.mkdirSync(O+'/'+id,{recursive:!0})
fs.writeFileSync(O+'/'+id+'/values.txt',o)}
