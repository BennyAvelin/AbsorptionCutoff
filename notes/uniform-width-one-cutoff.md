# Vanishing-mesh absorption cutoff for width-one uniform weights

This note gives a scalar analogue of the fixed-width Gaussian result in
[Theorem 1.4 and §3 of *Absorption cutoff and stationary singularities for rounded Gaussian random dynamical systems*](https://arxiv.org/html/2608.15914v1#S3).
It concerns the width-one tanh and Swish models of
[Avelin–Karlsson, §7.1, Figures 2–3](https://www.jmlr.org/papers/volume23/21-0431/21-0431.pdf#page=16),
with nearest-grid rounding specified below. It does not identify the historical
implementation's rounding rule. This is a mathematical note, not a Lean formalization.

## Proposition

Let $Q_\rho$ round to the nearest point of $\rho\mathbb Z$ (with any fixed tie
rule). Let $W_j$ be i.i.d. uniform on $[-1,1]$, fix $0<|x|\le1$, and set

$$
X_0=Q_\rho(x),\qquad X_j=Q_\rho(f(W_jX_{j-1})),\qquad
\tau_\rho=\inf\{j\ge0:X_j=0\}.
$$

For $f(z)=\tanh z$ set $\mu=1$; for Swish, $f(z)=z/(1+e^{-z})$, set
$\mu=1+\log 2$. With $L=\log(1/\rho)$, for every $a\in\mathbb R$,

$$
\lim_{\rho\downarrow0}\mathbb P\!\left(
\tau_\rho>\left\lfloor L/\mu+a\,\mu^{-3/2}\sqrt L\right\rfloor
\right)=\Phi(-a),
$$

where $\Phi$ is the standard normal cdf. Since zero is absorbing, the
probability on the left is the total variation distance from the time-$t$
law to $\delta_0$, with $d_{\mathrm{TV}}(\nu,\pi)=\sup_A|\nu(A)-\pi(A)|$.
The cutoff is in the vanishing-mesh regime: width and weight law are fixed,
while the center $L/\mu$ diverges and the window $\mu^{-3/2}\sqrt L$ is
little-o of the center.

## Proof

Write $R_j=|X_j|$, $U_j=|W_j|$, and $Y_j=|f(W_jX_{j-1})|$ for the
pre-rounding radius. Both activations satisfy $|f(z)|\le |z|$. Consequently
$Y_j\le U_jR_{j-1}\le R_{j-1}$, and $R_j\le R_{j-1}$ because $R_{j-1}$
is a grid point. With $\mathcal F_j=\sigma(W_1,\ldots,W_j)$,

$$
\mathbb E[R_j\mid\mathcal F_{j-1}]\le \tfrac12 R_{j-1}+\tfrac12\rho,
\qquad
\mathbb E\sum_{j=1}^t R_{j-1}\le 2R_0+t\rho.
$$

### 1. The log-radius increments

Put $c=f'(0)$ and $\xi_j=-\log U_j-\log c$. On any step starting with
positive radius, almost surely,

$$
\log(Y_j/R_{j-1})=-\xi_j+e_j,\qquad
e_j=\log\frac{|f(W_jX_{j-1})|}{c|W_jX_{j-1}|}.
$$

The $\xi_j$ are i.i.d. and positive, with mean $\mu$ and variance $1$,
since $-\log U_j$ is exponential of rate $1$. For tanh, a Taylor
expansion at zero gives $|e_j|\le C R_{j-1}^2$ on the bounded range in
question. For Swish the log ratio is
$z\mapsto\log(2/(1+e^{-z}))$ evaluated at $z=W_jX_{j-1}$; this
function vanishes at zero and is 1-Lipschitz. Set $e_j=0$ on steps
starting at zero. Since $R_j\le R_0$, the preceding mean bound gives
$E_t:=\sum_{j=1}^t |e_j|=O_{\mathbb P}(1)$ for $t=O(L)$.

### 2. First crossing of a buffer above the mesh

Let $b=\rho L^2$, $T_b=\inf\{j:R_j\le b\}$, $H=\log(R_0/b)$,
and $S_t=\sum_{j=1}^t\xi_j$. For small enough $\rho$, $R_0>b$.
On a step ending above $b$, the error in replacing $\log Y_j$ by
$\log R_j$ is at most $(\rho/2)/(b-\rho/2)$, by the mean-value bound.
For $t=O(L)$ the sum of those errors before the first crossing is $O(L^{-1})$.

If $T_b>t$, summing the rounded log increments gives
$S_t<H+E_t+O(L^{-1})$. If $T_b=s\le t$, sum the rounded increments
through $s-1$, then use the pre-rounding value $Y_s\le b+\rho/2$ at the
final step. This gives
$S_s\ge H-E_t-O(L^{-1})$, and the same lower bound holds for $S_t$ by
positivity of the increments. In particular, the calculation never
takes the logarithm of a rounded zero.

Now $H=L-2\log L+O(1)$. Choose $D_L=2\log L$; on the event
$E_t\le\log L$, the two bounds imply, for all sufficiently large $L$,

$$
\{S_t\ge H+D_L\}\ \subseteq\ \{T_b\le t\}\
\subseteq\ \{S_t\ge H-D_L\},
$$

with the inclusions understood on that event. Its complement has
probability tending to zero. At
$t=\lfloor L/\mu+a\mu^{-3/2}\sqrt L\rfloor$,
both standardized thresholds $(H\pm D_L-\mu t)/\sqrt t$ tend to $-a$.
The ordinary CLT therefore gives $\mathbb P(T_b\le t)\to\Phi(a)$.
The same reasoning applies to a shift of $t$ by any deterministic
$o(\sqrt L)$.

### 3. From the buffer to zero

For each fixed sufficiently small $\rho$, $T_b$ is finite almost
surely: a weight with $U_j<\rho/(2R_0)$ absorbs from any attainable
radius, and this event has positive probability at each step.
Restart at $T_b$. By independence of the future weights and the
conditional mean bound, after $k=\lceil 2\log_2 L\rceil$ steps the
conditional mean radius is at most $2^{-k}b+\rho\le 2\rho$. With
$K=\sqrt{\log L}$, the probability of radius greater than $K\rho$
then is at most $2/K$. Once the radius is at most $K\rho$, it cannot
increase, and any step with $U_j<1/(2K)$ absorbs. Hence for
$m=\lceil\log L\rceil$,

$$
\mathbb P(\tau_\rho-T_b>k+m)
\le 2/K+(1-1/(2K))^m=o(1).
$$

Since $T_b\le\tau_\rho$ and $k+m=o(\sqrt L)$, sandwiching
$\mathbb P(\tau_\rho\le t)$ between the entrance probabilities at
$t-k-m$ and $t$, up to $o(1)$, proves the proposition.

## Comparison with the Gaussian proof

The center and window have the same drift–variance form as in Theorem 1.4.
In the Gaussian proof, the increments $-\log((A/\sqrt N)\chi_N)$ can
be negative, so Proposition 3.2 uses a first-passage CLT. Here positivity
reduces the comparison to a CLT for $S_t$ itself. The direct stopped
log estimate replaces the rounded/unrounded coupling in Lemma 3.3.
Finally, monotonicity of the scalar rounded radius replaces the
return-time argument in Lemma 3.4: there are no excursions back out
of the small interval after reaching it. The argument does not establish
a result for uniform weights in width two or for other gain normalizations.
