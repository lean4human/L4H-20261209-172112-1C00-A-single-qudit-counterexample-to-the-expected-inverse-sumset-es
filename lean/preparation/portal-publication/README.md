# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A single-qudit counterexample to the expected inverse sumset estimate

## Original statement

    Setting: $d$ an odd prime, $s,t\in\mathbb F_d\setminus\{0\}$ with $s^2+t^2=1$, $U_{s,t}|i,j\rangle=|si+tj,-ti+sj\rangle$, and $\rho\boxtimes\sigma=\mathrm{Tr}_2[U_{s,t}(\rho\otimes\sigma)U_{s,t}^*]$. $S$ is von Neumann entropy (natural log), $D(\rho\Vert\sigma)=\mathrm{Tr}\rho(\log\rho-\log\sigma)$ when $\mathrm{supp}\rho\subseteq\mathrm{supp}\sigma$ and $+\infty$ otherwise. With $\omega=e^{2\pi i/d}$, $w(p,q)=\omega^{-pq/2}Z^pX^q$ and $\Xi_\rho(p,q)=\mathrm{Tr}(\rho\,w(-p,-q))$, the mean state is $\mathcal M(\rho)=d^{-1}\sum_{|\Xi_\rho(x)|=1}\Xi_\rho(x)w(x)$, $R=\mathrm{rank}\,\mathcal M(\rho)$, $\mathrm{MG}(\rho)=1-\max_{0<|\Xi_\rho(x)|<1}|\Xi_\rho(x)|$ (0 if the set is empty), $\lambda=(1-\mathrm{MG})^2$, $\delta_q[\rho]=\exp(S(\rho\boxtimes\rho)-S(\rho))$. The expected estimate (58), for $1<\delta_q[\rho]\le C$, reads $D(\rho\Vert\mathcal M(\rho))\le\frac{\log R}{\log R-\log[1+\lambda(R\,\mathrm{Tr}\rho^2-1)]}\log C$. Take $d=7$, $s=t=2$ (so $s^2+t^2=8=1$ in $\mathbb F_7$), $\rho=\tfrac12(|0\rangle\langle0|+|1\rangle\langle1|)$, $C=\sqrt2$. Then $1<\delta_q[\rho]\le\sqrt2$; $D(\rho\Vert\mathcal M(\rho))=\log(7/2)$; for every $\ell\in[0,1]$ the right-hand side of (58) with $\lambda$ replaced by $\ell$ is at most $\tfrac12\log 7$; and $\log(7/2)>\tfrac12\log7$. Hence (58) fails for this $\rho$ and $C$.

## Source or original work

    Mathesis: bu-gu-jaffe-2025-mixed-state-inverse-sumset, version 2.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23885950-a-counterexample-to-bu-gu-jaffe-s-expected-mixed-state-inverse-sumset/blob/f37fdda920a33f8aff217ad4157d568b8bf0555f/versions/v2/manuscript/mixed-state-inverse-sumset/note.tex
    Statement location: quote_1: bytes 4225..4534 sha256 eb7d607faa85265bce37fe3b36dac7457f1a855a74dcd584fe9af38b8c59b079; quote_2: bytes 3155..3210 sha256 0d77e1d1a641dfc3fedabb949622aa43bcf130d5b8aa7287f4b6c737120855a2
    Mathesis target: mathesis-papers/10.5281-zenodo.23885950-a-counterexample-to-bu-gu-jaffe-s-expected-mixed-state-inverse-sumset/direct-cd13b43c04780a8a72ec17c7
    Source SHA-256: ec34d7f7a5194a6853c3e3e0e88a634a35ab88572950612704051879efb07bab
    Target SHA-256: 8ef07b5c4bad5507f2c62f94c32d883ed6c238a56cc055e583fc7c7520d3386a
    Public package SHA-256: f85b5e88f58564ea4dba43cf60de3a00d55ff46206bff518a51388985ef5bfdc

## Definitions and assumptions

    definitions: All conventions are from §1 of the note (following BGJ). Qudit dimension $d$ (odd prime), $s,t\in\mathbb F_d\setminus\{0\}$ with $s^2+t^2=1$. $U_{s,t}|i,j\rangle=|si+tj,-ti+sj\rangle$ and $\rho\boxtimes_{s,t}\sigma=\mathrm{Tr}_2[U_{s,t}(\rho\otimes\sigma)U_{s,t}^*]$. $S(\rho)=-\mathrm{Tr}\rho\log\rho$ (natural log, $0\log0=0$). $D(\rho\Vert\sigma)=\mathrm{Tr}\rho(\log\rho-\log\sigma)$ if $\mathrm{supp}\rho\subseteq\mathrm{supp}\sigma$, else $+\infty$. $Z|j\rangle=\omega^j|j\rangle$, $X|j\rangle=|j+1\rangle$, $\omega=e^{2\pi i/d}$, $w(p,q)=\omega^{-pq/2}Z^pX^q$ (with $1/2$ meaning $2^{-1}\in\mathbb F_d$); characteristic function $\Xi_\rho(p,q)=\mathrm{Tr}(\rho\,w(-p,-q))$. Mean state $\mathcal M(\rho)=d^{-1}\sum_{|\Xi_\rho(x)|=1}\Xi_\rho(x)w(x)$ (retain exactly the characteristic coefficients of modulus one). $R(\rho)=\mathrm{rank}\,\mathcal M(\rho)$; $\mathrm{MG}(\rho)=1-\max_{0<|\Xi_\rho(x)|<1}|\Xi_\rho(x)|$ ($=0$ if the set is empty); $\lambda=(1-\mathrm{MG}(\rho))^2$; $\delta_q[\rho]=\exp(S(\rho\boxtimes\rho)-S(\rho))$. The expected estimate (BGJ 58), when $1<\delta_q[\rho]\le C$: $D(\rho\Vert\mathcal M(\rho))\le \frac{\log R}{\log R-\log[1+\lambda(R\,\mathrm{Tr}\rho^2-1)]}\log C$.
    
    domains: $d=7$, $s=t=2\in\mathbb F_7$; $\rho$ is the $7\times7$ complex density matrix $\frac12(|0\rangle\langle0|+|1\rangle\langle1|)$; $C=\sqrt2\in\mathbb R$; $\ell\in[0,1]\subset\mathbb R$.
    
    quantifiers: A single fixed instance; the only quantifier is $\forall\ell\in[0,1]$ in the bound on the right-hand side.
    
    assumptions: None beyond the explicit choice $d=7$, $s=t=2$, $\rho$ as above, $C=\sqrt2$.
    
    boundaries: Endpoints $\ell=0$ and $\ell=1$ included. In fact $\delta_q[\rho]=\sqrt2$ exactly, so $C=\sqrt2$ is the equality endpoint of $\delta_q\le C$.
    
    nonvacuity: The statement concerns one explicit state; the note verifies $2^2+2^2=8=1$ in $\mathbb F_7$, so the parameters are admissible, and computes $\rho\boxtimes\rho=\frac14|0\rangle\langle0|+\frac12|2\rangle\langle2|+\frac14|4\rangle\langle4|$, $\mathcal M(\rho)=I_7/7$, $R=7$, $\lambda=\cos^2(\pi/7)$, all denominators positive.
    
    prerequisites: Definitions of BGJ (Defs. 6–8, 10); characteristic-function inversion; elementary entropy computations and $\cos$ evaluation of $|\Xi_\rho(p,0)|=|\cos(\pi p/7)|$.
