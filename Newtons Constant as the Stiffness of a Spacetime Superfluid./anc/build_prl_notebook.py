"""Builds the ancillary notebook  newtons_constant_stiffness_ancillary.ipynb  for the Letter
"Newton's Constant as the Stiffness of a Spacetime Superfluid" (H. F. Farmer).
Run:  python build_prl_notebook.py  &&  jupyter nbconvert --execute --to notebook --inplace newtons_constant_stiffness_ancillary.ipynb
"""
import nbformat as nbf

nb = nbf.v4.new_notebook()
C = []
md = lambda s: C.append(nbf.v4.new_markdown_cell(s.strip("\n")))
code = lambda s: C.append(nbf.v4.new_code_cell(s.strip("\n")))

md(r"""
# Ancillary notebook: *Newton's Constant as the Stiffness of a Spacetime Superfluid*

H. F. Farmer, Department of Chemistry, Physics and Engineering, Chicago State University (hfarmer@csu.edu)

This notebook is the ancillary file for the Letter. It recomputes every numerical statement, writes both figures (`figures/fig1_residue.pdf`, `figures/fig2_angles.pdf`), and writes every number quoted in the text to `generated/prl_numbers.json`. The model, conventions and equation numbering of the companion paper [H. F. Farmer, *Spacetime Molecules and the Superfluid Continuum: Gravitation and Observational Predictions*] are used unchanged. Citations of the form "companion Eq. (13)" or "companion Prop. 17" refer to that paper.

**Requirements.** Python ≥ 3.10, `numpy`, `sympy`, `jax` (64-bit enabled below), `matplotlib`. No network access is needed and no external data are used. Random draws use fixed seeds.
**Runtime.** About 4–6 minutes on one CPU core. The first cubic-vertex evaluation includes a one-time JIT compilation of about 1 minute.
**Verification.** Every statement used in the Letter is an assertion `check(tag, kind, text, ok)`, with kind one of `NUM` (numerics) and `SYM` (computer algebra). §N9 lists all of them and stops the notebook if any fails.

| Letter | Notebook |
|---|---|
| Eq. (1) closure, Eq. (2) link action; normalization $g_{\rm std}^2=2g^2$ | N2 |
| GR benchmark: forward pole $8\pi Gs^2/(-t)$ (Introduction) | N1 |
| Proposition 1 (no intrinsic scale) | N3 |
| Lemma 2 (what is exchanged) | N4 |
| Eq. (3), forward residue; Fig. 1; Yang–Mills validation | N5.1–N5.3 |
| Fig. 2, angle laws | N5.4 |
| Eq. (4), spin charge per quantum; tensor charge; unpolarized residue | N6.1–N6.2 |
| Cubic-anisotropy charge and $G_{\rm eff}$ | N6.3 |
| Size of an unscreened spin force | N7 |
| Eqs. (5)–(7), induced Einstein–Cartan term; mass-matrix decomposition; $G=\zeta g^2/8\pi m_\omega^2$ ($\zeta$: dimensionless order-one coefficient, not the speed of light) | N8 |
| "Why one charge survives" and "What the Einstein term is" (screening and stiffness interpretation; no new numbers, uses Eq. (6), checked in N8) | N8 |
| Numbers quoted in the text; assertion ledger | N9 |
""")

md(r"""
## N0. Environment and conventions
* Lattice units: spacing $a=1$, $\hbar=c=1$. The background edge length $y$ drops out (N3).
* Link on $x\to x+\hat\mu$: rotation vector $\theta_\mu(x)$, $W=\exp(-i\theta\cdot\sigma/2)$, with SO(3) image $\Lambda$ satisfying $\Lambda v\simeq v+\theta\times v$.
* Letter Eq. (2), the Kogut–Susskind link action, as in companion Sec. VI B: $L=\frac1{2g^2}\sum{\rm tr}|\dot W|^2-\frac1{g^2}\sum_p(2-{\rm Re\,tr}W_p)=\frac1{4g^2}\left[|\dot\theta|^2-\sum_p|\Theta_p|^2\right]+O(\theta^3)$. Comparing with $\frac1{2g^2_{\rm std}}(E^2-B^2)$ gives $g_{\rm std}^2=2g^2$.
* Canonical fields $\theta=\sqrt2\,g\,\theta_c$. Amplitudes use relativistic normalization, with the sign chosen so that $M>0$ is attractive, as in GR's $8\pi Gs^2/(-t)$. All tabulated residues are given with the factor $g^2$ removed.
""")
code(r"""import itertools as it, math, time, json
import numpy as np, sympy as sp
import jax, jax.numpy as jnp
import matplotlib.pyplot as plt
jax.config.update("jax_enable_x64", True)
np.set_printoptions(precision=5, suppress=True)
LEDGER = []
def check(tag, kind, text, ok):
    ok = bool(ok); LEDGER.append((tag, kind, text, ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {tag} ({kind}) {text}")
    return ok
print("jax", jax.__version__, "| sympy", sp.__version__, "| numpy", np.__version__)
import os, platform
os.makedirs('figures', exist_ok=True); os.makedirs('generated', exist_ok=True)
NUMBERS = {}
print("python", platform.python_version())
""")

md(r"""
## N1. Benchmark: Newton's constant as a forward-scattering residue (Letter, Introduction)
For the four-graviton tree amplitude, $M=8\pi G\,s^4/(stu)$ (DeWitt 1967; Sannan 1986). Its forward pole is $8\pi Gs^2/(-t)$, the same for every helicity. Head-on in the centre-of-mass frame ($s=4E^2$, $t=-Q^2$) this gives $Q^2M\to128\pi GE^4$.
""")
code(r"""G, s, t, u, E, Q, Mpl, ell = sp.symbols('G s t u E Q M_Pl ell', positive=True)
M_GR = 8*sp.pi*G*s**4/(s*t*u)
fwd = sp.limit(sp.simplify(M_GR.subs(u, -s-t)*t), t, 0)       # residue of the t-pole
print("residue of t-pole:", fwd, " -> M ~ 8 pi G s^2/(-t)")
res_GR_headon = sp.simplify((-fwd).subs(s, 4*E**2))            # coefficient of 1/Q^2
print("head-on CM:  Q^2 M_GR =", res_GR_headon)
check('1.1', 'SYM', 'forward GR residue: Q^2 M = 128 pi G E^4 (helicity independent)', sp.simplify(res_GR_headon - 128*sp.pi*G*E**4) == 0)
# dimensionless self-coupling G s reaches 1 at sqrt(s) = M_Pl = G^{-1/2}
print("G s = 1  at  E_cm =", sp.solve(sp.Eq(G*s, 1), s)[0]**sp.Rational(1,2))""")

md(r"""
## N2. Model: exact nonlinear link action and closure (Letter Eqs. 1–2); checks against the companion paper
The link functions are power series in $\theta\cdot\theta$ that are holomorphic in the field components. Complex plane waves can therefore be inserted, and multilinear vertices are read off by nested forward-mode differentiation, which is exact. For conserved momenta the vertex is the number of sites times the Lagrangian of one unit cell (three links and three plaquettes). Lattice momenta are arbitrary real numbers, so $Q\to0$ can be taken directly. At each momentum we form $T=\{\theta: A_\theta\theta\in{\rm Im}A_e\}$ (linearized closure), $G$ (gauge directions), and ${\rm Phys}=T\cap G^\perp$.
""")
code(r'''PL = [(0, 1), (0, 2), (1, 2)]
NSER = 18
_fact = np.array([float(math.factorial(n)) for n in range(2*NSER + 3)])
def _cos_half(u):  return sum(((-u/4.0)**n)/_fact[2*n] for n in range(NSER))          # cos(|th|/2)
def _sinc_half(u): return 0.5*sum(((-u/4.0)**n)/_fact[2*n+1] for n in range(NSER))    # sin(|th|/2)/|th|
def quat(theta):
    u = jnp.sum(theta*theta, axis=-1); return _cos_half(u), _sinc_half(u)[..., None]*theta
def qmul(a, b):
    (w1, r1), (w2, r2) = a, b
    return (w1*w2 - jnp.sum(r1*r2, -1), w1[..., None]*r2 + w2[..., None]*r1 + jnp.cross(r1, r2))
def qconj(a): return (a[0], -a[1])
def qrot(a, v):
    w, r = a; t_ = jnp.cross(r, v); return v + 2.0*w[..., None]*t_ + 2.0*jnp.cross(r, t_)

def cell_lagrangian(theta_at, thetadot_at, g=1.0):
    """Lagrangian of one unit cell: kinetic (1/g^2)|q_dot|^2 on 3 links, minus (1/g^2)(2 - 2 Re q_p) on 3 plaquettes."""
    o = (0, 0, 0); kin = 0.0
    for mu in range(3):
        f = lambda t_: jnp.concatenate([quat(t_)[0][None], quat(t_)[1]])
        _, qd = jax.jvp(f, (theta_at(o, mu),), (thetadot_at(o, mu),)); kin = kin + jnp.sum(qd*qd)
    mag = 0.0
    for (mu, nu) in PL:
        emu = tuple(int(i == mu) for i in range(3)); enu = tuple(int(i == nu) for i in range(3))
        Wp = qmul(qmul(qmul(quat(theta_at(o, mu)), quat(theta_at(emu, nu))), qconj(quat(theta_at(enu, mu)))), qconj(quat(theta_at(o, nu))))
        mag = mag + (2.0 - 2.0*Wp[0])
    return (kin - mag)/g**2

class Wave:
    """theta_mu(x,t) = eps[mu] exp(i(k.x - w t)), eps of shape (3 links, 3 colours)."""
    def __init__(s, eps, k, w): s.eps = jnp.asarray(eps, complex); s.k = jnp.asarray(k, float); s.w = w
    def at(s, n, mu): return s.eps[mu]*jnp.exp(1j*jnp.dot(s.k, jnp.asarray(n, float)))
    def dot_at(s, n, mu): return -1j*s.w*s.at(n, mu)

def multilinear(F, waves):
    m = len(waves)
    def f(a):
        th = lambda n, mu: sum(a[j]*waves[j].at(n, mu) for j in range(m))
        thd = lambda n, mu: sum(a[j]*waves[j].dot_at(n, mu) for j in range(m))
        return F(th, thd)
    fun = f
    for j in range(m):
        fun = (lambda fn, jj: (lambda a: jax.jvp(fn, (a,), (jnp.eye(m)[jj],))[1]))(fun, j)
    return fun(jnp.zeros(m))

def _V3(e1, k1, w1, e2, k2, w2, e3, k3, w3):
    return multilinear(lambda th, thd: cell_lagrangian(th, thd), [Wave(e1, k1, w1), Wave(e2, k2, w2), Wave(e3, k3, w3)])
_V3j = jax.jit(_V3)
def V3c(waves):
    """canonical cubic vertex (theta = sqrt2 g theta_c), factor g stripped: true vertex = g * V3c."""
    a = []
    for W in waves: a += [W.eps, W.k, W.w]
    return complex(_V3j(*a))*2*np.sqrt(2)
def V2(waves):
    return complex(multilinear(lambda th, thd: cell_lagrangian(th, thd), waves))

# ---- linearised closure (Eq. 8) at momentum k, background tetrad E0 (default y*1)
LC3 = np.zeros((3, 3, 3))
for (i_, j_, k_), s_ in [((0,1,2),1),((1,2,0),1),((2,0,1),1),((0,2,1),-1),((2,1,0),-1),((1,0,2),-1)]: LC3[i_, j_, k_] = s_
def closure_blocks(k, E0=None):
    E0 = np.eye(3) if E0 is None else E0
    P = np.exp(1j*np.asarray(k, float)) - 1
    Ae = np.zeros((9, 9), complex); At = np.zeros((9, 9), complex); Fc = np.zeros((9, 9), complex)
    for p_, (mu, nu) in enumerate(PL):
        for i in range(3):
            r = p_*3 + i
            Ae[r, nu*3+i] += P[mu]; Ae[r, mu*3+i] -= P[nu]; Fc[r, nu*3+i] += P[mu]; Fc[r, mu*3+i] -= P[nu]
            for a in range(3):
                At[r, mu*3+a] += LC3[i, a] @ E0[:, nu]; At[r, nu*3+a] -= LC3[i, a] @ E0[:, mu]
    return Ae, At, Fc
def _null(M, tol=1e-10):
    u, s_, vh = np.linalg.svd(M); r = int(np.sum(s_ > tol*max(1.0, s_.max()))); return vh[r:].conj().T
def _orth(M, tol=1e-10):
    u, s_, vh = np.linalg.svd(M, full_matrices=False); return u[:, s_ > tol*max(1.0, s_.max())]
def subspaces(k, E0=None):
    Ae, At, Fc = closure_blocks(k, E0)
    Cc = _null(Ae.conj().T).conj().T; T = _null(Cc @ At)
    P = np.exp(1j*np.asarray(k, float)) - 1
    Gm = np.zeros((9, 3), complex)
    for mu in range(3):
        for a in range(3): Gm[mu*3+a, a] = P[mu]
    G_ = _orth(Gm); Ph = _orth(T - G_ @ (G_.conj().T @ T))
    return T, G_, Ph
def theta_from_de(k, de, E0=None):
    Ae, At, _ = closure_blocks(k, E0); return -np.linalg.solve(At, Ae @ np.asarray(de, complex).reshape(9))
dsq = lambda k: float(np.sum(4*np.sin(np.asarray(k, float)/2)**2))
omega = lambda k: np.sqrt(dsq(k))
print("machinery loaded")''')
code(r"""# Eq. (13): theta_mu = (e^{iq}-1)/y  z x delta e_mu  for q along z  (y = 1)
q0 = 0.7; de = np.diag([1., -1., 0.])
th = theta_from_de([0, 0, q0], de).reshape(3, 3)
check('2.1', 'NUM', 'linearised closure reproduces Eq. (13)',
      np.allclose(th, [np.cross([0, 0, 1], de[mu])*(np.exp(1j*q0) - 1) for mu in range(3)]))
# Prop. 17: dim T = 6, three gauge zero modes, three physical modes at |d(k)|^2, for any k and any uniform tetrad
rng = np.random.default_rng(7); ok = True
for trial in range(20):
    k = rng.uniform(-np.pi, np.pi, 3); E0 = rng.uniform(0.3, 2)*(np.eye(3) + 0.3*rng.normal(size=(3, 3)))
    T, G_, Ph = subspaces(k, E0); _, _, Fc = closure_blocks(k); B = Fc.conj().T @ Fc
    ok &= (T.shape[1], G_.shape[1], Ph.shape[1]) == (6, 3, 3)
    ok &= np.allclose(np.linalg.eigvalsh(Ph.conj().T @ B @ Ph), dsq(k)) and np.allclose(G_.conj().T @ B @ G_, 0)
check('2.2', 'NUM', 'Prop. 17: 3 gauge + 3 physical modes at |d|^2 for random k and random uniform tetrads', ok)
# quadratic kernel from the full nonlinear action:  d^2 L / da db = (1/2)(w^2 - lambda) for unit modes (g = 1)
k = np.array([0.3, -0.5, 0.9]); T, G_, Ph = subspaces(k); ok = True
for vec, lam in [(Ph[:, 0], dsq(k)), (Ph[:, 2], dsq(k)), (G_[:, 1], 0.0)]:
    for w in (0.4, 1.3):
        v = V2([Wave(vec.reshape(3, 3), k, w), Wave(vec.conj().reshape(3, 3), -k, -w)])
        ok &= abs(v - 0.5*(w**2 - lam)) < 1e-12
check('2.3', 'NUM', 'nonlinear action gives L2 = (1/4g^2)(|theta_dot|^2 - |d|^2|theta|^2) on Phys, kinetic only on gauge', ok)""")

md(r"""
## N3. Proposition 1: no intrinsic scale
(i) Closure, Letter Eq. (1), is linear and homogeneous in the edge vectors, so the slaved connection is unchanged by $e\to\lambda e$. (ii) The action is $g^{-2}$ times a functional that does not contain $g$. Hence the tree-level $n$-point amplitudes are $g^{n-2}F_n(k_ia)$. (iii) In terms of $\theta$, the cubic vertex has one derivative, so the coupling is marginal.
""")
code(r"""# (i) y-independence of the slaved connection for delta e = y h
k = np.array([0.4, 1.1, -0.7]); h = rng.normal(size=(3, 3))
ths = [theta_from_de(k, y*h, y*np.eye(3)) for y in (0.2, 1.0, 3.7)]
check('3.1', 'NUM', 'closure connection for delta e = y h is independent of y (Prop. A i)', np.allclose(ths[0], ths[1]) and np.allclose(ths[0], ths[2]))
# (iii) marginality: the cubic vertex in theta variables scales linearly with momentum (one derivative)
k1 = np.array([0.3, -0.2, 0.5]); k2 = np.array([-0.1, 0.4, 0.2]); k3 = -(k1 + k2)
w1, w2 = 0.37, -0.21; w3 = -(w1 + w2)
E1, E2_, E3 = [rng.normal(size=(3, 3)) + 1j*rng.normal(size=(3, 3)) for _ in range(3)]
lams = [1e-2, 5e-3, 2.5e-3]
vals = [V3c([Wave(E1, l*k1, l*w1), Wave(E2_, l*k2, l*w2), Wave(E3, l*k3, l*w3)]) for l in lams]
ratios = [abs(vals[i]/vals[i+1]) for i in range(2)]
print("V3(lambda)/V3(lambda/2):", np.round(ratios, 5))
check('3.2', 'NUM', 'cubic vertex ~ lambda^1 at small momenta (marginal, Yang-Mills-like coupling)', np.allclose(ratios, 2.0, atol=2e-3))""")

md(r"""
## N4. Lemma 2: what may be exchanged
By companion Prop. 17, the magnetic form equals $|d|^2\mathbb 1$ on the six-dimensional gauge complement. An on-shell physical wave is therefore orthogonal, in the quadratic form $B$, to every connection. As a result, network displacements (which have $\theta_1=0$) decouple from pairs of on-shell gravitons, and the curvature of the closure manifold enters only through contact terms. The $1/Q^2$ residue is thus determined by exchange over $T=G\oplus{\rm Phys}$ alone.
""")
code(r"""k = np.array([0.2, -0.6, 0.45]); T, G_, Ph = subspaces(k); w = omega(k); ok = True
for i in range(3):
    for trial in range(5):
        X = (rng.normal(size=9) + 1j*rng.normal(size=9)).reshape(3, 3)
        ok &= abs(V2([Wave(Ph[:, i].reshape(3, 3), k, w), Wave(X, -k, -w)])) < 1e-12
check('4.1', 'NUM', 'Lemma B: on-shell physical wave is B-orthogonal to arbitrary connections', ok)
# lattice displacement delta e(x,mu) = xi(x+mu) - xi(x) -> theta_1 = 0 exactly
xi = rng.normal(size=3); de_disp = np.array([(np.exp(1j*k[mu]) - 1)*xi for mu in range(3)])
check('4.2', 'NUM', 'network displacements have zero linear closure connection (decouple by Lemma B)', np.allclose(theta_from_de(k, de_disp), 0))""")

md(r"""
## N5. Forward residue of graviton–graviton scattering (Letter Eq. 3, Figs. 1–2)
**Kinematics.** Waves 1 and 2 travel in the $xz$-plane with momentum transfer $Q\hat y$. Lattice reflection $y\to-y$ gives zero energy transfer.

**Exchange.** Physical modes contribute $\sum_mV_{13m}V_{24\bar m}/|d(Q)|^2$. The gauge block, in temporal gauge, contributes $-\lim_{\Omega\to0}V_{13g}V_{24\bar g}/\Omega^2$. This is the Coulomb interaction of the spin Gauss law (companion Sec. VI B). Energy is conserved at both vertices throughout.

**Extraction.** Richardson extrapolation from two values of $Q\ll K$.

**Helicity.** Defined relative to each wave's own momentum, using the right-handed triad $(\hat y\times\hat n,\hat y,\hat n)$.
""")
code(r'''def tt_basis_dir(k, e1, e2):
    """physical polarisations at k, labelled from delta-e tensors on transverse unit vectors e1, e2."""
    T, G_, Ph = subspaces(k); refs = []
    for M in (np.outer(e1, e1) - np.outer(e2, e2), np.outer(e1, e2) + np.outer(e2, e1), np.outer(e1, e1) + np.outer(e2, e2)):
        th_ = theta_from_de(k, M); th_ = th_ - G_ @ (G_.conj().T @ th_); refs.append(th_/np.linalg.norm(th_))
    V = np.stack([Ph @ (Ph.conj().T @ v) for v in refs], axis=1)
    wS, U = np.linalg.eigh(V.conj().T @ V); B = V @ (U @ np.diag(wS**-0.5) @ U.conj().T)    # Lowdin: keep labels continuous
    return {n_: B[:, i].reshape(3, 3) for i, n_ in enumerate(['plus', 'cross', 'breath'])}
circ = lambda P_, h: (P_['plus'] + 1j*h*P_['cross'])/np.sqrt(2)
POL = {'R': lambda P_: circ(P_, +1), 'L': lambda P_: circ(P_, -1),
       '+': lambda P_: P_['plus'], 'x': lambda P_: P_['cross'], 'b': lambda P_: P_['breath']}

def t_channel(K, Q, n1, n2, pol1, pol2, delta=1e-6, ym=False):
    """forward elastic t-channel pieces (M_phys, M_gauge) for 1(n1) + 2(n2) -> 1' + 2'.
    ym=True: exchange over all six non-gauge directions (unconstrained Yang-Mills) - validation."""
    ey = np.array([0, 1., 0]); n1 = np.asarray(n1, float)/np.linalg.norm(n1); n2 = np.asarray(n2, float)/np.linalg.norm(n2)
    t1, t2 = np.cross(ey, n1), np.cross(ey, n2)
    k1, k3, k2, k4 = K*n1 - Q/2*ey, K*n1 + Q/2*ey, K*n2 + Q/2*ey, K*n2 - Q/2*ey
    B = lambda k, t_: tt_basis_dir(k, t_, ey)
    e1, e3, e2, e4 = pol1(B(k1, t1)), pol1(B(k3, t1)), pol2(B(k2, t2)), pol2(B(k4, t2))
    w1, w3, w2, w4 = map(omega, (k1, k3, k2, k4))
    Qv, Om = k3 - k1, w3 - w1
    T, G_, Ph = subspaces(Qv)
    if ym:
        u_, s_, vh_ = np.linalg.svd(np.eye(9) - G_ @ G_.conj().T); Ph = u_[:, :6]
    Mp = 0
    for i in range(Ph.shape[1]):
        em = Ph[:, i].reshape(3, 3)
        v13 = V3c([Wave(e1, k1, w1), Wave(e3.conj(), -k3, -w3), Wave(em, Qv, Om)])
        v24 = V3c([Wave(e2, k2, w2), Wave(e4.conj(), -k4, -w4), Wave(em.conj(), -Qv, -Om)])
        Mp += v13*v24/(dsq(Qv) - Om**2)
    Mg = 0
    for a in range(3):
        r13, r24 = [], []
        for sgn in (+1, -1):
            k3d, k4d = k3 + sgn*delta*n1, k4 + sgn*delta*n2
            e3d, e4d = pol1(B(k3d, t1)), pol2(B(k4d, t2)); w3d, w4d = omega(k3d), omega(k4d)
            Q13, O13, Q24, O24 = k3d - k1, w3d - w1, k2 - k4d, w2 - w4d          # O24 = -O13: energy conserved at both vertices
            def eg(Qx):
                P = np.exp(1j*Qx) - 1; e_ = np.zeros((3, 3), complex); e_[:, a] = P; return e_/np.linalg.norm(e_)
            v13 = V3c([Wave(e1, k1, w1), Wave(e3d.conj(), -k3d, -w3d), Wave(eg(Q13), Q13, O13)])
            v24 = V3c([Wave(e2, k2, w2), Wave(e4d.conj(), -k4d, -w4d), Wave(eg(Q24).conj(), -Q24, -O24)])
            r13.append(v13/(-1j*O13)); r24.append(v24/(1j*O24))
        Mg += -(np.mean(r13)*np.mean(r24))
    return Mp, Mg

def residue(K, n1, n2, a, b, ym=False, Qs=None):
    """Richardson-extrapolated lim Q^2 M (phys, gauge), overall factor g^2 stripped."""
    Qs = Qs or (min(0.02, K/15), min(0.01, K/30))
    out = [t_channel(K, Q, n1, n2, POL[a], POL[b], ym=ym) for Q in Qs]
    r = Qs[0]/Qs[1]
    return [((r**2*out[1][i]*Qs[1]**2 - out[0][i]*Qs[0]**2)/(r**2 - 1)).real for i in range(2)]
t0 = time.time(); _ = residue(0.3, [0, 0, 1], [0, 0, -1], 'R', 'R'); print(f"compiled and ran one residue in {time.time()-t0:.0f} s")''')
md(r"""
### N5.1 Validation: unconstrained lattice Yang–Mills
For head-on charges, the Coulomb and transverse channels are equal, $4E^2g_{\rm std}^2|\vec q|^2$ each, as in scalar QED.
""")
code(r"""K = 0.3; E2 = dsq([0, 0, K]); v2 = np.cos(K/2)**2
pY, gY = residue(K, [0, 0, 1], [0, 0, -1], 'R', 'R', ym=True)
print(f"YM head-on RR: Coulomb/E^2 = {gY/E2:.5f}   transverse/(E^2 v^2) = {pY/E2/v2:.5f}")
check('5.1', 'NUM', 'YM: Coulomb = 8 g^2 E^2 = 4E^2 g_std^2 (unit charge per quantum), transverse = 8 g^2 E^2 v^2 (Lorentz-like current-current)',
      abs(gY/E2 - 8) < 1e-4 and abs(pY/E2/v2 - 8) < 1e-4)
NUMBERS['YM_coulomb_over_E2'] = gY/E2; NUMBERS['YM_transverse_over_E2v2'] = pY/E2/v2
""")
md(r"""
### N5.2 Closure-constrained link sector: head-on scan over the Brillouin zone
""")
code(r"""rows = []; t0 = time.time()
for K in (0.6, 1.0, 1.4, 2.0):
    E2 = dsq([0, 0, K])
    for a, b in [('R','R'), ('R','L'), ('+','+'), ('x','x'), ('+','x'), ('b','b'), ('+','b'), ('R','+'), ('R','b')]:
        p, g_ = residue(K, [0, 0, 1], [0, 0, -1], a, b)
        rows.append((K, a+b, g_, p, E2))
print(f"{'K':>4} {'pol':>4} {'Coulomb/(8E^2)':>15} {'phys/(4 sin^2 K)':>17} {'total':>10}   ({time.time()-t0:.0f}s)")
for K, ab, g_, p, E2 in rows:
    print(f"{K:4.1f} {ab:>4} {g_/(8*E2):15.5f} {p/(4*np.sin(K)**2):17.5f} {g_+p:10.5f}")
hel = {'RR': 1, 'RL': -1}
ok_c = all(abs(g_/(8*E2) - hel[ab]) < 1e-5 and abs(p/(4*np.sin(K)**2) - hel[ab]) < 1e-5 for K, ab, g_, p, E2 in rows if ab in hel)
ok_0 = all(abs(g_) + abs(p) < 1e-5 for K, ab, g_, p, E2 in rows if ab not in hel)
check('5.2', 'NUM', 'head-on: Coulomb = 8 g^2 E^2 h1 h2, phys = 4 g^2 sin^2K h1 h2 = 4 g^2 E^2 v^2 h1 h2 (exact lattice forms)', ok_c)
check('5.3', 'NUM', 'linear (+,x), breathing, and mixed circular-linear pairs: forward residue = 0 (all K)', ok_0)
NUMBERS['headon_max_rel_dev_coulomb'] = max(abs(abs(g_/(8*E2)) - 1) for K, ab, g_, p, E2 in rows if ab in hel)
NUMBERS['headon_max_rel_dev_phys'] = max(abs(abs(p/(4*np.sin(K)**2)) - 1) for K, ab, g_, p, E2 in rows if ab in hel)
NUMBERS['headon_max_abs_linear'] = max(abs(g_) + abs(p) for K, ab, g_, p, E2 in rows if ab not in hel)
""")
md(r"""
### N5.3 Figure 1
""")
code(r"""
Ks = np.linspace(0.12, 2.6, 14); cou = []; ph = []
for K in Ks:
    p, g_ = residue(K, [0, 0, 1], [0, 0, -1], 'R', 'R'); cou.append(g_); ph.append(p)
cou, ph = np.array(cou), np.array(ph); E2s = np.array([dsq([0, 0, K]) for K in Ks])
np.savetxt('generated/fig1_data.csv', np.c_[Ks, E2s, cou, ph], delimiter=',', header='K,E2,coulomb_residue,phys_residue (units g^2, head-on RR)')
check('5.6', 'NUM', 'head-on RR total residue = g^2 (12 E^2 - E^4) over the Brillouin zone', np.allclose(cou + ph, 12*E2s - E2s**2, rtol=1e-4))
plt.rcParams.update({'font.family': 'serif', 'font.size': 8, 'axes.labelsize': 8, 'legend.fontsize': 7, 'mathtext.fontset': 'cm'})
fig, ax = plt.subplots(2, 1, figsize=(3.4, 4.2), sharex=True)
Ef = np.linspace(0, 4, 200)
ax[0].plot(Ef, 8 + 0*Ef, 'k-', lw=.7); ax[0].plot(Ef, 4 - Ef, 'k--', lw=.7)
ax[0].plot(E2s, cou/E2s, 'o', ms=3.5, label='Coulomb (spin Gauss law)')
ax[0].plot(E2s, ph/E2s, 's', ms=3.5, label='closure modes')
ax[0].set_ylabel(r'$Q^2M/(g^2E^2)$'); ax[0].legend(frameon=False, loc='center right'); ax[0].set_ylim(-0.3, 10)
ax[0].text(0.97, 0.96, '(a)', transform=ax[0].transAxes, va='top', ha='right')
ax[1].plot(Ef[1:], (12*Ef[1:] - Ef[1:]**2)/Ef[1:]**2, 'k-', lw=.7, label=r'$12/E^2-1$')
ax[1].plot(E2s, (cou + ph)/E2s**2, 'o', ms=3.5, label=r'link sector, $h_1h_2=+1$')
ax[1].plot(E2s, -(cou + ph)/E2s**2, 'v', ms=3.5, label=r'link sector, $h_1h_2=-1$')
ax[1].axhline(0, color='0.5', lw=.5)
ax[1].set_yscale('symlog', linthresh=1); ax[1].set_xlabel(r'$E^2=|d(K)|^2$'); ax[1].set_ylabel(r'$Q^2M/(g^2E^4)$')
ax[1].legend(frameon=False, loc='center right'); ax[1].text(0.97, 0.96, '(b)', transform=ax[1].transAxes, va='top', ha='right')
ax[1].set_xlim(0, 3.9)
plt.tight_layout(h_pad=0.3); plt.savefig('figures/fig1_residue.pdf'); plt.show()
""")
md(r"""
### N5.4 Angle laws and Figure 2
""")
code(r"""ang_rows = []
for K in (0.15, 0.5):
    E2 = dsq([0, 0, K]); v2 = np.cos(K/2)**2
    for ang in (150, 120, 90, 60, 30):
        th_ = np.radians(ang); n2 = [np.sin(th_), 0, np.cos(th_)]
        for ab, h in (('RR', 1), ('RL', -1)):
            p, g_ = residue(K, [0, 0, 1], n2, ab[0], ab[1])
            ang_rows.append((K, ang, ab, g_/E2, -8*h*np.cos(th_), p/E2, 4*v2*h*np.cos(2*th_)))
print(f"{'K':>5} {'angle':>5} {'pol':>4} {'Coul/E^2':>9} {'pred':>8} {'phys/E^2':>9} {'pred':>8}")
for r_ in ang_rows: print(f"{r_[0]:5.2f} {r_[1]:5d} {r_[2]:>4} {r_[3]:9.4f} {r_[4]:8.4f} {r_[5]:9.4f} {r_[6]:8.4f}")
dev = lambda K: max(max(abs(r_[3]-r_[4]), abs(r_[5]-r_[6])) for r_ in ang_rows if r_[0] == K)
print("max deviation from continuum laws:  K=0.15:", round(dev(0.15), 4), "  K=0.5:", round(dev(0.5), 4))
check('5.4', 'NUM', 'angle laws Coulomb = -8 g^2E^2 h1h2 k1.k2, phys = 4 g^2E^2v^2 h1h2 cos(2 theta): deviation shrinks like K^2 (lattice anisotropy)',
      dev(0.15) < 0.15*dev(0.5))
check('5.5', 'NUM', 'helicity factorisation RL = -RR at every angle (to the Q-extrapolation error)', all(abs(a_[3] + b_[3]) < 2e-3*max(1, abs(a_[3])) and abs(a_[5] + b_[5]) < 2e-3*max(1, abs(a_[5])) for a_, b_ in zip(ang_rows[0::2], ang_rows[1::2])))
NUMBERS['angle_dev_K015'] = dev(0.15); NUMBERS['angle_dev_K05'] = dev(0.5)
""")
code(r"""
K = 0.15; E2 = dsq([0, 0, K]); v2 = np.cos(K/2)**2; fig2 = []
for ang in np.arange(15, 181, 15):
    th_ = np.radians(ang); n2 = [np.sin(th_), 0, np.cos(th_)]
    p, g_ = residue(K, [0, 0, 1], n2, 'R', 'R'); fig2.append((ang, g_/E2, p/E2))
fig2 = np.array(fig2); np.savetxt('generated/fig2_data.csv', fig2, delimiter=',', header='angle_deg,coulomb/E2,phys/E2 (K=0.15, RR, units g^2)')
tt = np.linspace(0, 180, 300); tr = np.radians(tt)
fig, ax = plt.subplots(figsize=(3.4, 2.3))
ax.plot(tt, -8*np.cos(tr), 'k-', lw=.7); ax.plot(tt, 4*v2*np.cos(2*tr), 'k--', lw=.7)
ax.plot(fig2[:, 0], fig2[:, 1], 'o', ms=3.5, label=r'Coulomb, $-8\,\hat k_1\!\cdot\hat k_2$')
ax.plot(fig2[:, 0], fig2[:, 2], 's', ms=3.5, label=r'closure modes, $4v^2\cos2\theta_{12}$')
ax.set_xlabel(r'$\theta_{12}$ (deg)'); ax.set_ylabel(r'$Q^2M/(g^2E^2h_1h_2)$'); ax.set_xlim(0, 182)
ax.legend(frameon=False, loc='upper left'); plt.tight_layout(); plt.savefig('figures/fig2_angles.pdf'); plt.show()
check('5.7', 'NUM', 'Fig. 2 points (K = 0.15) follow the continuum angle laws to 1.5e-2', np.allclose(fig2[:, 1], -8*np.cos(np.radians(fig2[:, 0])), atol=1.5e-2) and np.allclose(fig2[:, 2], 4*v2*np.cos(2*np.radians(fig2[:, 0])), atol=1.5e-2))
""")

md(r"""
## N6. What the graviton candidates couple to (Letter Eq. 4)
### N6.1–N6.2 Spin charge per quantum; unpolarized residue
Under local SU(2) frame rotations, the Gauss-law charge density is $\rho=\frac1{2g^2}\sum_\mu\theta_\mu\times\dot\theta_\mu$. For a circular TT wave, $\theta_x$ and $\theta_y$ rotate in the plane transverse to $\hat k$, in the same sense, and $\rho/(\mathcal E/\omega)=h\hat k$.
""")
code(r"""def charge_per_quantum(eps, w=1.0, g=1.0):
    ts = np.linspace(0, 2*np.pi, 96, endpoint=False); q = np.zeros(3); Ekin = 0.
    for t_ in ts:
        th_ = np.real(eps*np.exp(-1j*t_)); thd = np.real(-1j*w*eps*np.exp(-1j*t_))
        q += sum(np.cross(th_[mu], thd[mu]) for mu in range(3))/(2*g**2); Ekin += np.sum(thd**2)/(4*g**2)
    q /= len(ts); Etot = 2*Ekin/len(ts)                     # on shell: magnetic = kinetic
    return q/(Etot/w)
ey = np.array([0, 1., 0]); ok = True
for n_ in ([0, 0, 1], [0, 0, -1], [np.sin(.8), 0, np.cos(.8)]):
    n_ = np.array(n_); B_ = tt_basis_dir(0.3*n_, np.cross(ey, n_), ey)
    for lbl, h in (('R', 1), ('L', -1)):
        qv = charge_per_quantum(POL[lbl](B_)); ok &= np.allclose(qv, h*n_, atol=2e-2)
        print(f"n={np.round(n_,3)}  {lbl}: charge per quantum = {np.round(qv,4)}")
    if abs(n_[0]) < 1e-12:
        for lbl in ('+', 'x', 'b'): ok &= np.allclose(charge_per_quantum(POL[lbl](B_)), 0, atol=1e-12)
check('6.1', 'NUM', 'spin-SU(2) charge per quantum = h k_hat (|q| = 1, to O(ka) off-axis); linear and breathing neutral along axes', ok)
# unpolarised average of the forward residue (trace over the full physical polarisation space, 3 x 3 states)
K = 0.8; tot = 0
for a in ('+', 'x', 'b'):
    for b in ('+', 'x', 'b'):
        p, g_ = residue(K, [0, 0, 1], [np.sin(2.), 0, np.cos(2.)], a, b); tot += p + g_
check('6.2', 'NUM', 'unpolarised forward residue = 0 when one wave is along a lattice axis (no helicity-blind 1/t pole)', abs(tot) < 1e-6)""")
md(r"""
### N6.3 Cubic-anisotropy charge and the closest analogue of $G\sim g^2a^2$
""")
code(r"""ey = np.array([0, 1., 0])
print("helicity-blind charge of a '+' quantum travelling at angle phi in the xz-plane (q_y / K):")
qa = {}
for K in (0.2, 0.05):
    for phi in (0.262, 0.524, np.pi/4, 1.047):
        n_ = np.array([np.sin(phi), 0, np.cos(phi)]); qa[(K, phi)] = charge_per_quantum(tt_basis_dir(K*n_, np.cross(ey, n_), ey)['plus'])[1]/K
    print(f"  K={K}: ", "  ".join(f"phi={p:.3f}: {qa[(K,p)]:+.5f}" for p in (0.262, 0.524, np.pi/4, 1.047)))
check('6.3', 'NUM', 'anisotropy charge is O(ka) (q_y/K ~ constant as K -> 0), vanishes on the diagonal, |q_y/K| < 0.1', abs(qa[(0.05, np.pi/4)]) < 1e-9 and all(abs(qa[(0.05, p)]) < 0.1 for p in (0.262, 0.524, 1.047)) and abs(qa[(0.2, 0.262)]/qa[(0.05, 0.262)] - 1) < 0.05)
def blind_residue(K, n1, n2):
    tot = 0
    for a in ('+', 'x', 'b'):
        for b in ('+', 'x', 'b'):
            p, g_ = residue(K, n1, n2, a, b); tot += (p + g_)/9
    return tot
K = 0.8; out = []
for n1, n2 in [([np.sin(.262), 0, np.cos(.262)], [np.sin(2.88), 0, np.cos(2.88)]),
               ([np.sin(.262), 0, np.cos(.262)], [-np.sin(.262), 0, -np.cos(.262)])]:
    n1, n2 = np.array(n1), np.array(n2)
    r_ = blind_residue(K, n1, n2)
    q1 = charge_per_quantum(tt_basis_dir(K*n1, np.cross(ey, n1), ey)['plus']); q2 = charge_per_quantum(tt_basis_dir(K*n2, np.cross(ey, n2), ey)['plus'])
    pred = -8*np.sqrt(dsq(K*n1)*dsq(K*n2))*q1[1]*q2[1]
    Geff = r_/(128*np.pi*dsq(K*n1)*dsq(K*n2))
    out.append((r_, pred, Geff)); print(f"unpolarised residue {r_:+.6f}  (Coulomb of aniso charges: {pred:+.6f})   G_eff/(g^2 a^2) = {Geff:+.2e}")
check('6.4', 'NUM', 'helicity-blind residue = Coulomb interaction of the anisotropy charges; its sign depends on orientation (not universal gravity)',
      all(abs(r_ - p_) < 2e-5 for r_, p_, _ in out) and out[0][0]*out[1][0] < 0 and max(abs(o[2]) for o in out) < 1e-3)
NUMBERS['aniso_qy_over_K_max'] = max(abs(v) for v in qa.values())
NUMBERS['aniso_Geff_over_g2a2'] = [o[2] for o in out]
""")

md(r"""
## N7. Size of an unscreened spin force
Head-on, same helicity, continuum limit: $Q^2M_{\rm link}=12g^2E^2$ against $Q^2M_{\rm GR}=128\pi GE^4$. The ratio is $3g^2/(32\pi GE^2)$.
""")
code(r"""Mpl_eV = 1.22089e28; hbar_eVs = 6.582119569e-16
for name, f in [('LIGO 100 Hz', 100.), ('LISA 1 mHz', 1e-3), ('CMB-scale 1e-17 Hz', 1e-17)]:
    E_eV = 2*np.pi*hbar_eVs*f; ratio = 3/(32*np.pi*(E_eV/Mpl_eV)**2)
    print(f"{name:20s} E = {E_eV:.2e} eV   |M_link/M_GR| = {ratio:.1e} x g^2")
NUMBERS['ratio_LIGO_100Hz_over_g2'] = 3/(32*np.pi*((2*np.pi*hbar_eVs*100.)/Mpl_eV)**2)
""")

md(r"""
## N8. Induced Einstein–Cartan term: connection mass and Newton's constant (Letter Eqs. 5–7)
The second-order Baker–Campbell–Hausdorff part of the plaquette holonomy in $\epsilon^{ijk}\epsilon_{abc}e^a_i(\Lambda_p-1)^{bc}$ gives $y[({\rm tr}\theta)^2-{\rm tr}(\theta\theta)]$, where $\theta$ is treated as the $3\times3$ matrix $\theta_i^{\ a}$. Below we decompose it into trace, symmetric-traceless and antisymmetric parts (Letter Eq. 5), and check the relation $G=\zeta g^2/8\pi m_\omega^2$ (Letter Eqs. 6–7). Here $\zeta$ is the dimensionless order-one coefficient in $m_\omega^2=\zeta g^2M_*^2$; it is not the speed of light, which is 1 in these units. In SI units the relation reads $G=\zeta g^2\hbar c/8\pi m_\omega^2$.
""")
code(r"""th_ = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f't{i}{j}'))
S_ = (th_ + th_.T)/2 - sp.eye(3)*th_.trace()/3; A_ = (th_ - th_.T)/2; tau = th_.trace()
lhs = th_.trace()**2 - (th_*th_).trace()
rhs = sp.Rational(2, 3)*tau**2 - (S_*S_.T).trace() + (A_*A_.T).trace()
check('8.1', 'SYM', 'spatial EC BCH term: (tr th)^2 - tr(th th) = (2/3) tau^2 - |S|^2 + |A|^2 (indefinite: boost sector needed)', sp.expand(lhs - rhs) == 0)
gg, zeta, m, Ms = sp.symbols('g zeta m_omega M_star', positive=True)
G_rel = sp.solve(sp.Eq(m**2, zeta*gg**2*Ms**2), Ms**2)[0]
G_expr = sp.simplify(1/(8*sp.pi*G_rel))
print("G =", G_expr, "   (with M_*^2 = 1/(8 pi G), m_omega^2 = zeta g^2 M_*^2)")
check('8.2', 'SYM', 'Fermi-type relation G = zeta g^2 / (8 pi m_omega^2)', sp.simplify(G_expr - zeta*gg**2/(8*sp.pi*m**2)) == 0)
print("\nillustrative ell_P/a = sqrt(kappa) = sqrt(zeta g^2 / 8 pi) / (m_omega a), zeta = 1:")
for gv in (0.5, 1.0, 2.0):
    print(f"  g = {gv}:  ", "  ".join(f"m_omega a = {ma}: ell_P/a = {np.sqrt(gv**2/(8*np.pi))/ma:.3f}" for ma in (0.3, 1.0, 3.0)))""")

md(r"""
## N9. Numbers quoted in the Letter, and the assertion ledger
""")
code(r"""
NUMBERS['n_checks'] = len(LEDGER); NUMBERS['n_passed'] = sum(1 for r_ in LEDGER if r_[3])
NUMBERS['versions'] = {'python': platform.python_version(), 'jax': jax.__version__, 'numpy': np.__version__, 'sympy': sp.__version__}
with open('generated/prl_numbers.json', 'w') as f: json.dump(NUMBERS, f, indent=1, default=float)
print(json.dumps(NUMBERS, indent=1, default=float))
""")
code(r"""n_pass = sum(1 for r_ in LEDGER if r_[3]); print(f"{n_pass}/{len(LEDGER)} checks passed")
for r_ in LEDGER:
    if not r_[3]: print("FAILED:", r_)
assert n_pass == len(LEDGER)""")

md(r"""
## References
* B. S. DeWitt, Phys. Rev. **162**, 1239 (1967). S. Sannan, Phys. Rev. D **34**, 1749 (1986).
* S. Weinberg, Phys. Rev. **135**, B1049 (1964). S. Weinberg and E. Witten, Phys. Lett. B **96**, 59 (1980).
* J. Kogut and L. Susskind, Phys. Rev. D **11**, 395 (1975).
* K. S. Stelle and P. C. West, Phys. Rev. D **21**, 1466 (1980). E. Sezgin and P. van Nieuwenhuizen, Phys. Rev. D **21**, 3269 (1980).
* F. W. Hehl, P. von der Heyde, G. D. Kerlick, J. M. Nester, Rev. Mod. Phys. **48**, 393 (1976). F. W. Hehl and B. K. Datta, J. Math. Phys. **12**, 1334 (1971).
* B. R. Heckel *et al.*, Phys. Rev. D **78**, 092006 (2008).
* H. F. Farmer, *Spacetime Molecules and the Superfluid Continuum: Gravitation and Observational Predictions* (companion paper and its ancillary notebook).
""")

nb["cells"] = C
nb["metadata"]["kernelspec"] = {"name": "python3", "display_name": "Python 3", "language": "python"}
nb["metadata"]["language_info"] = {"name": "python"}
nbf.write(nb, "newtons_constant_stiffness_ancillary.ipynb")
print("written", len(C), "cells")
