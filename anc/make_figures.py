import numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch, Circle, Polygon
plt.rcParams.update({'font.size':8,'font.family':'serif','mathtext.fontset':'cm',
                     'axes.edgecolor':'#666666','axes.labelcolor':'#191919',
                     'xtick.color':'#666666','ytick.color':'#666666','axes.linewidth':0.6})
C1,C2,C3,INK,INK2,GRID='#257de0','#f47230','#00b894','#191919','#666666','#d9d9d9'
# ---------------- Fig. 2: tensor-mode dispersion (data: Table IV) -------------
q=np.array([0.2,0.4,0.6])*np.pi
# centroid and rms spread of the tensor spectral weight (dynamics notebook, Table IV)
B2=np.array([0.619,1.196,1.613]); B2e=np.array([0.014,0.055,0.082]); B1=np.array([0.611,1.242,1.601]); B1e=np.array([0.027,0.057,0.041])
B2c=np.array([0.725,1.201,1.628]); B2ce=np.array([0.060,0.022,0.011]); B1c=np.array([0.764,1.214,1.636]); B1ce=np.array([0.068,0.013,0.008])
qq=np.linspace(0,0.7*np.pi,200)
fig,ax=plt.subplots(figsize=(3.4,2.5))
ax.plot(qq/np.pi,2*np.sin(qq/2),color=INK2,lw=1.2,zorder=1)
ax.text(0.47,1.12,r'$\omega=2\sin(q/2)$',color=INK2,ha='left',va='top',fontsize=7.5)
ekw=dict(elinewidth=0.8,capsize=1.5,lw=0)
ax.errorbar(q/np.pi-0.012,B2,yerr=B2e,fmt='o',ms=5.5,color=C1,mec='white',mew=0.8,zorder=4,label=r'$B_2$, closure + reversal',**ekw)
ax.errorbar(q/np.pi,B1,yerr=B1e,fmt='s',ms=5,color=C2,mec='white',mew=0.8,zorder=4,label=r'$B_1$, closure + reversal',**ekw)
ax.errorbar(q/np.pi+0.014,B2c,yerr=B2ce,fmt='o',ms=5.5,mfc='white',mec=C1,ecolor=C1,mew=1.1,zorder=3,label=r'$B_2$, closure only',**ekw)
ax.errorbar(q/np.pi+0.028,B1c,yerr=B1ce,fmt='s',ms=5,mfc='white',mec=C2,ecolor=C2,mew=1.1,zorder=3,label=r'$B_1$, closure only',**ekw)
ax.set_xlabel(r'$q/\pi$ (lattice units, $\mathbf{q}\parallel\hat{z}$)'); ax.set_ylabel(r'$\omega$ (lattice units)')
ax.set_xlim(0,0.7); ax.set_ylim(0,1.9)
ax.grid(color=GRID,lw=0.4); ax.set_axisbelow(True)
for s in ['top','right']: ax.spines[s].set_visible(False)
ax.legend(frameon=False,fontsize=6.8,loc='upper left',handletextpad=0.3,borderaxespad=0.2)
fig.tight_layout(pad=0.3); fig.savefig('fig_tensor_dispersion.pdf'); fig.savefig('fig_tensor_dispersion.png',dpi=200)
# ---------------- Fig. 1: overview schematic -----------------------------------
fig,ax=plt.subplots(figsize=(7.0,2.2)); ax.set_xlim(0,10); ax.set_ylim(0,3.1); ax.set_aspect('equal'); ax.axis('off')
def box(x,title,body):
    ax.add_patch(FancyBboxPatch((x,0.18),1.78,2.72,boxstyle='round,pad=0.02,rounding_size=0.08',fc='#f7f7f7',ec='#bdbdbd',lw=0.6))
    ax.text(x+0.89,2.72,title,ha='center',va='top',fontsize=7.6,color=INK,weight='bold')
    ax.text(x+0.89,0.30,body,ha='center',va='bottom',fontsize=6.0,color=INK2,linespacing=1.12)
xs=[0.05,2.07,4.09,6.11,8.13]
box(xs[0],'(a) Atoms','fermionic spinors\npairing $\\epsilon_{AB}$\ntint: $\\mathbf{4}$ and $\\bar{\\mathbf{4}}$ of $U(4)$')
box(xs[1],'(b) Molecule','$X=/\\backslash$ is null;\n$\\eta$ built from\n$\\epsilon_{AB}\\epsilon_{A^\\prime B^\\prime}$')
box(xs[2],'(c) Patch','light cone fixed;\nonly the scale\n$\\Omega^2$ is free')
box(xs[3],'(d) Links','bond molecule = edge\nholonomy = curvature\nclosure = no torsion')
box(xs[4],'(e) Wave','two massless\ntensor modes\nwhen links close')
for i in range(4):
    ax.add_patch(FancyArrowPatch((xs[i]+1.80,1.55),(xs[i+1]-0.02,1.55),arrowstyle='-|>',mutation_scale=8,color=INK2,lw=0.8))
# (a) two atoms
cx=xs[0]+0.89
ax.text(cx-0.35,1.7,'$/$',fontsize=17,ha='center',va='center',color=C1)
ax.text(cx+0.35,1.7,'$\\backslash$',fontsize=17,ha='center',va='center',color=C2)
# (b) light cone with a null molecule
cx=xs[1]+0.89; cy=1.62
ax.add_patch(Polygon([[cx,cy],[cx-0.42,cy+0.42],[cx+0.42,cy+0.42]],closed=True,fc='#e8f1fc',ec=C1,lw=0.6))
ax.add_patch(Polygon([[cx,cy],[cx-0.42,cy-0.42],[cx+0.42,cy-0.42]],closed=True,fc='#e8f1fc',ec=C1,lw=0.6))
ax.annotate('',xy=(cx+0.38,cy+0.38),xytext=(cx,cy),arrowprops=dict(arrowstyle='-|>',color=C2,lw=1.1,mutation_scale=7))
ax.text(cx+0.42,cy+0.20,'$X$',color=INK,fontsize=7)
# (c) patch with tetrad legs
cx=xs[2]+0.89
ax.add_patch(Circle((cx,cy),0.42,fc='white',ec='#bdbdbd',lw=0.6))
for ang,c in [(90,C2),(210,C1),(330,C1),(30,C3)]:
    a=np.radians(ang); ax.annotate('',xy=(cx+0.38*np.cos(a),cy+0.38*np.sin(a)),xytext=(cx,cy),arrowprops=dict(arrowstyle='-|>',color=c,lw=0.9,mutation_scale=6))
ax.text(cx+0.03,cy+0.43,'$T$',fontsize=6.5,color=INK,ha='left',va='bottom')
# (d) plaquette
cx=xs[3]+0.89; s=0.36
P=[(cx-s,cy-s),(cx+s,cy-s),(cx+s,cy+s),(cx-s,cy+s)]
for i in range(4):
    a,b=P[i],P[(i+1)%4]
    ax.annotate('',xy=b,xytext=a,arrowprops=dict(arrowstyle='-|>',color=C1,lw=0.9,mutation_scale=6,shrinkA=3,shrinkB=3))
for p in P: ax.add_patch(Circle(p,0.06,fc=INK2,ec='none'))
ax.text(cx,cy,'$W_p$',ha='center',va='center',fontsize=7,color=INK)
# (e) wave
cx=xs[4]+0.89; t=np.linspace(-0.62,0.62,100)
ax.plot(cx+t,cy+0.22*np.sin(2*np.pi*t/0.7),color=C1,lw=1.0)
ax.plot(cx+t,cy-0.22*np.sin(2*np.pi*t/0.7),color=C2,lw=1.0)
fig.savefig('fig_overview.pdf',bbox_inches='tight',pad_inches=0.02); fig.savefig('fig_overview.png',dpi=200,bbox_inches='tight')
print('ok')
