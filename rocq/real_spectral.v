(* real_spectral.v

   Spectral theorem for real symmetric matrices.  If A is symmetric, there are
   an orthogonal matrix U and a row vector d such that  A = U^T diag(d) U.
   The rows of U are eigenvectors of A, and the entries of d are its
   eigenvalues.

   R is any real closed field (rcfType), which includes the real numbers.

   Proof, by induction on the dimension:
     1. A has a real eigenvalue a, with an eigenvector q of norm 1
        (sym_eigen, unit_eigen);
     2. a reflection H maps the first basis vector e to q (reflection);
     3. H A H^T = [a 0; 0 A'] with A' symmetric, and the induction hypothesis
        applies to A' (sym_orthogonal_diag).

   Requires MathComp and mathcomp-real-closed (the complex numbers R[i], used
   in step 1 only).

   Check with: rocq compile real_spectral.v
   Print Assumptions reports no axiom. *)

From mathcomp Require Import all_ssreflect all_algebra.
From mathcomp.real_closed Require Import complex.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section RealSpectral.

Variable R : rcfType.

(* ---- The dot product of two row vectors ---- *)

Definition dot m (u v : 'rV[R]_m) : R := (u *m v^T) 0 0.

(* u v^T is the 1 x 1 matrix with entry u . v *)
Lemma dotE m (u v : 'rV[R]_m) : u *m v^T = (dot u v)%:M.
Proof. by rewrite [LHS]mx11_scalar. Qed.

Lemma dotC m (u v : 'rV[R]_m) : dot u v = dot v u.
Proof. by rewrite /dot -[u *m v^T]trmxK trmx_mul trmxK mxE. Qed.

Lemma dotBr m (u v w : 'rV[R]_m) : dot u (v - w) = dot u v - dot u w.
Proof. by rewrite /dot linearB /= mulmxBr !mxE. Qed.

Lemma dot_sum m (u v : 'rV[R]_m) : dot u v = \sum_k u 0 k * v 0 k.
Proof. by rewrite /dot mxE; apply: eq_bigr => k _; rewrite mxE. Qed.

Lemma dot_ge0 m (u : 'rV[R]_m) : 0 <= dot u u.
Proof. by rewrite dot_sum sumr_ge0// => k _; rewrite -expr2 sqr_ge0. Qed.

(* u . u = 0 only for u = 0 *)
Lemma dot_eq0 m (u : 'rV[R]_m) : (dot u u == 0) = (u == 0).
Proof.
have sq_ge0 : forall k : 'I_m, xpredT k -> 0 <= u 0 k * u 0 k.
  by move=> k _; rewrite -expr2 sqr_ge0.
apply/idP/eqP => [|->]; last by rewrite dot_sum big1// => k _; rewrite mxE mul0r.
rewrite dot_sum => /eqP/(psumr_eq0P sq_ge0) sq0.
apply/rowP => k; rewrite mxE.
by have /eqP := sq0 k isT; rewrite -expr2 sqrf_eq0 => /eqP.
Qed.

(* Step 1: a real eigenvalue *)

(* C: the complex numbers over R;  toC A: the matrix A with complex entries *)
Local Notation C := R[i].
Local Notation toC := (map_mx (real_complex R)).

(* a real number is its own conjugate *)
Lemma conj_real (x : R) : (real_complex R x)^* = real_complex R x.
Proof. by apply/eqP; rewrite -CrealE; apply/complex_realP; exists x. Qed.

(* A symmetric matrix has a real eigenvalue.
   Over C, A has an eigenvalue l with an eigenvector v.  Computing
   sum_jk conj(v_k) A_kj v_j in two ways gives  conj(l) N = l N,  where
   N = sum_j |v_j|^2 is not zero.  So l is real: l = a.  Then a is a root of
   the characteristic polynomial of A, hence an eigenvalue of A over R. *)
Lemma sym_eigen n (A : 'M[R]_n.+1) : A^T = A ->
  exists (a : R) (u : 'rV[R]_n.+1), u != 0 /\ u *m A = a *: u.
Proof.
move=> Asym.
(* a complex eigenvalue l, with eigenvector v *)
have [l l_root] : exists l : C, root (char_poly (toC A)) l.
  by apply/closed_rootP; rewrite size_char_poly.
have /eigenvalueP[v vA v_neq0] : eigenvalue (toC A) l.
  by rewrite eigenvalue_root_char.
(* entry j of  v A = l v *)
have vAj j : \sum_k v 0 k * toC A k j = l * v 0 j.
  by have := congr1 (fun M : 'rV[C]_n.+1 => M 0 j) vA; rewrite !mxE.
(* the entries of A are real, and A is symmetric *)
have Areal k j : (toC A k j)^* = toC A k j by rewrite mxE conj_real.
have Asymkj k j : toC A k j = toC A j k by rewrite !mxE -[in LHS]Asym mxE.
(* conjugation commutes with products and with sums *)
have conjM (x y : C) : (x * y)^* = x^* * y^* by exact: rmorphM.
have conj_sum (F : 'I_n.+1 -> C) : (\sum_k F k)^* = \sum_k (F k)^*.
  exact: rmorph_sum.
(* entry j of  conj(v) A = conj(l) conj(v) *)
have wAj j : \sum_k (v 0 k)^* * toC A k j = l^* * (v 0 j)^*.
  rewrite -conjM -vAj conj_sum; apply: eq_bigr => k _.
  by rewrite conjM Areal.
(* N = sum_j |v_j|^2 is not zero, because v is not zero *)
pose N : C := \sum_j (v 0 j)^* * v 0 j.
have N_neq0 : N != 0.
  have sq_ge0 : forall j : 'I_n.+1, xpredT j -> 0 <= (v 0 j)^* * v 0 j.
    by move=> j _; rewrite mulrC mul_conjC_ge0.
  apply: contraNneq v_neq0 => /(psumr_eq0P sq_ge0) sq0.
  apply/eqP/rowP => j; rewrite mxE; apply/eqP.
  by rewrite -mul_conjC_eq0 mulrC sq0.
(* conj(l) N = l N: both sides are  sum_jk conj(v_k) A_kj v_j *)
have lN : l^* * N = l * N.
  transitivity (\sum_j (\sum_k (v 0 k)^* * toC A k j) * v 0 j).
    by rewrite /N mulr_sumr; apply: eq_bigr => j _; rewrite wAj mulrA.
  transitivity (\sum_k \sum_j (v 0 k)^* * toC A k j * v 0 j).
    by rewrite exchange_big; apply: eq_bigr => j _; rewrite mulr_suml.
  rewrite /N mulr_sumr; apply: eq_bigr => k _.
  rewrite mulrCA -vAj mulr_sumr; apply: eq_bigr => j _.
  by rewrite -mulrA [toC A k j * _]mulrC Asymkj.
(* so l is a real number a *)
have /complex_realP[a la] : l \is Num.real.
  by rewrite CrealE; apply/eqP; apply: (mulIf N_neq0).
(* a is a root of the characteristic polynomial of A, over R *)
have : root (char_poly A) a.
  rewrite -(fmorph_root (real_complex R)) map_char_poly.
  by move: l_root; rewrite la.
rewrite -eigenvalue_root_char => /eigenvalueP[u uA u_neq0].
by exists a, u.
Qed.

(* the eigenvector can be taken of norm 1: divide it by its norm *)
Lemma unit_eigen n (A : 'M[R]_n.+1) : A^T = A ->
  exists (a : R) (q : 'rV[R]_n.+1), q *m q^T = 1%:M /\ q *m A = a *: q.
Proof.
move=> /sym_eigen[a [u [u_neq0 uA]]].
have k_neq0 : dot u u != 0 by rewrite dot_eq0.
have k_ge0 : 0 <= dot u u := dot_ge0 u.
pose c := (Num.sqrt (dot u u))^-1.
exists a, (c *: u); split; last by rewrite -scalemxAl uA !scalerA mulrC.
rewrite linearZ /= -scalemxAl -scalemxAr scalerA dotE scale_scalar_mx.
by rewrite /c -invfM -expr2 sqr_sqrtr// mulVf.
Qed.

(* Step 2: a reflection *)

(* For two vectors p and q of norm 1, there is an orthogonal matrix H that
   maps p to q:  H = 1 - (2 / (v . v)) v^T v,  with v = q - p. *)
Lemma reflection m (p q : 'rV[R]_m) : p *m p^T = 1%:M -> q *m q^T = 1%:M ->
  exists H : 'M[R]_m, H *m H^T = 1%:M /\ p *m H = q.
Proof.
move=> pp qq.
(* if p = q, the identity matrix works *)
have [->|p_neq_q] := eqVneq p q; first by exists 1%:M; rewrite trmx1 !mulmx1.
have pp1 : dot p p = 1 by rewrite /dot pp mxE eqxx.
have qq1 : dot q q = 1 by rewrite /dot qq mxE eqxx.
(* k = v . v is not zero, and k = 2 (1 - c) with c = p . q *)
pose v := q - p; pose k := dot v v; pose c := dot p q.
have k_neq0 : k != 0 by rewrite /k dot_eq0 subr_eq0 eq_sym.
have kE : k = (1 - c) + (1 - c).
  by rewrite /k /v dotBr ![dot (q - p) _]dotC !dotBr qq1 pp1 [dot q p]dotC opprB.
(* z = 2 / k, so that  z k = 2  and  z (p . v) = -1 *)
pose z := 2%:R / k.
have zk : z * k = 2%:R by rewrite /z divfK.
have zpv : z * dot p v = -1.
  by rewrite /v dotBr pp1 -/c -opprB mulrN /z mulrAC mulr_natl mulr2n -kE divff.
(* H = 1 - P with P = z v^T v, and  P P = 2 P *)
pose P := z *: (v^T *m v).
have PP : P *m P = P + P.
  rewrite /P -scalemxAl -scalemxAr scalerA mulmxA -(mulmxA v^T) dotE.
  rewrite mul_mx_scalar -scalemxAl scalerA -/k -mulrA zk mulr_natr mulr2n.
  by rewrite scalerDl.
exists (1%:M - P); split.
  (* H is symmetric, and  H H = 1 - 2 P + P P = 1 *)
  have -> : (1%:M - P)^T = 1%:M - P.
    by rewrite linearB /= trmx1 /P linearZ /= trmx_mul trmxK.
  by rewrite mulmxBl mul1mx mulmxBr mulmx1 PP opprB addrK subrK.
(* p H = p - z (p . v) v = p + v = q *)
rewrite mulmxBr mulmx1 /P -scalemxAr mulmxA dotE mul_scalar_mx scalerA zpv.
by rewrite scaleN1r opprK /v addrC subrK.
Qed.

(* Step 3: induction on the dimension *)

(* For a symmetric A, there is an orthogonal Q such that Q A Q^T is diagonal. *)
Lemma sym_orthogonal_diag n (A : 'M[R]_n) : A^T = A ->
  exists Q : 'M[R]_n, Q *m Q^T = 1%:M /\ is_diag_mx (Q *m A *m Q^T).
Proof.
elim: n A => [|n IHn] A Asym.
  (* dimension 0: nothing to prove *)
  by exists 1%:M; split; [rewrite mul1mx trmx1 | apply/is_diag_mxP; case].
(* dimension 1 + n, written this way so that matrices split into blocks *)
move: A Asym; rewrite -[n.+1]/(1 + n) => A Asym.
(* a real eigenvalue a with unit eigenvector q, and e = (1, 0, ..., 0) *)
have [a [q [qq qA]]] := unit_eigen Asym.
pose e : 'rV[R]_(1 + n) := usubmx 1%:M.
have eE : e = row_mx 1%:M 0 by rewrite /e scalar_mx_block /block_mx col_mxKu.
have ee : e *m e^T = 1%:M.
  by rewrite eE tr_row_mx mul_row_col trmx1 trmx0 mulmx1 mulmx0 addr0.
(* H is orthogonal and maps e to q;  B = H A H^T is symmetric *)
have [H [HH eH]] := reflection ee qq.
pose B : 'M[R]_(1 + n) := H *m A *m H^T.
have Bsym : B^T = B by rewrite /B !trmx_mul trmxK Asym mulmxA.
(* the first row of B is a e, so B = [a 0; 0 A'] with A' symmetric *)
have eB : usubmx B = a *: e.
  rewrite -[B]mul1mx -mul_usub_mx -/e /B !mulmxA eH qA -!scalemxAl.
  by rewrite -eH -mulmxA HH mulmx1.
have Bul : ulsubmx B = a%:M.
  by rewrite /ulsubmx eB eE scale_row_mx row_mxKl scalemx1.
have Bur : ursubmx B = 0.
  by rewrite /ursubmx eB eE scale_row_mx row_mxKr scaler0.
have Bdl : dlsubmx B = 0 by rewrite -Bsym -trmx_ursub Bur trmx0.
pose A' : 'M[R]_n := drsubmx B.
have A'sym : A'^T = A' by rewrite /A' trmx_drsub Bsym.
have BE : B = block_mx a%:M 0 0 A' by rewrite -[LHS]submxK Bul Bur Bdl.
(* induction hypothesis: Q' A' Q'^T is diagonal.  Take Q = [1 0; 0 Q'] H *)
have [Q' [Q'Q' Q'diag]] := IHn A' A'sym.
pose P : 'M[R]_(1 + n) := block_mx 1%:M 0 0 Q'.
exists (P *m H); split.
  (* Q Q^T = [1 0; 0 Q' Q'^T] = 1 *)
  rewrite trmx_mul mulmxA -(mulmxA P) HH mulmx1 /P tr_block_mx trmx1 !trmx0.
  rewrite mulmx_block !(mulmx0, mul0mx, addr0, add0r) mulmx1 Q'Q'.
  by rewrite -scalar_mx_block.
(* Q A Q^T = [a 0; 0 Q' A' Q'^T], which is diagonal *)
have -> : P *m H *m A *m (P *m H)^T = P *m B *m P^T.
  by rewrite /B trmx_mul !mulmxA.
rewrite BE /P tr_block_mx trmx1 !trmx0 !mulmx_block.
rewrite !(mulmx0, mul0mx, addr0, add0r) mul1mx mulmx1.
by rewrite is_diag_block_mx // !eqxx scalar_mx_is_diag.
Qed.

(* The spectral theorem *)

Theorem real_spectral n (A : 'M[R]_n) : A^T = A ->
  exists (U : 'M[R]_n) (d : 'rV[R]_n),
    [/\ U *m U^T = 1%:M, U^T *m U = 1%:M & A = U^T *m diag_mx d *m U].
Proof.
move=> /sym_orthogonal_diag[U [UUt /diag_mxP[d UAUt]]].
have UtU : U^T *m U = 1%:M by apply: mulmx1C.
exists U, d; split=> //.
by rewrite -UAUt !mulmxA UtU mul1mx -mulmxA UtU mulmx1.
Qed.

End RealSpectral.

Print Assumptions real_spectral.