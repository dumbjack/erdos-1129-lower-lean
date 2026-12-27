module

public import Mathlib

@[expose] public section

namespace Erdos1129

/-! ## Section 1: Shared Definitions and Basic Lagrange / Lebesgue API -/

/-- A node set: $n$ points $-1\le x_1<\dots<x_n\le 1$, written as a strictly increasing map
`Fin n → ℝ` with values in $[-1,1]$. -/
def IsNodeSet {n : ℕ} (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1

/-- The Lebesgue function $L_x(t)=\sum_k\lvert l_k(t)\rvert$ of the nodes `x`, where
$l_k(t)=\prod_{i\ne k}\frac{t-x_i}{x_k-x_i}$ is the Lagrange basis polynomial `Lagrange.basis`. -/
noncomputable def lebesgueFunction {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ k, |(Lagrange.basis Finset.univ x k).eval t|

/-- The Lebesgue constant $\Lambda(x)=\max_{t\in[-1,1]}L_x(t)$ of the nodes `x`. -/
noncomputable def lebesgueConstant {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  sSup (lebesgueFunction x '' Set.Icc (-1 : ℝ) 1)

private lemma lebesgueFunction_continuous {n : ℕ} (x : Fin n → ℝ) :
    Continuous (lebesgueFunction x) := by
  unfold lebesgueFunction
  fun_prop

private lemma lebesgueFunction_le_lebesgueConstant {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    lebesgueFunction x t ≤ lebesgueConstant x := by
  unfold lebesgueConstant
  apply le_csSup
  · exact (isCompact_Icc.image (lebesgueFunction_continuous x)).bddAbove
  · exact ⟨t, ht, rfl⟩

private lemma lebesgueFunction_eq_prod {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    lebesgueFunction x t =
      ∑ k, |∏ i ∈ Finset.univ.erase k, (t - x i) / (x k - x i)| := by
  simp only [lebesgueFunction, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_eq_inv_mul]

private lemma one_le_lebesgueConstant {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : IsNodeSet x) :
    1 ≤ lebesgueConstant x := by
  let i0 : Fin n := ⟨0, by omega⟩
  have hle := lebesgueFunction_le_lebesgueConstant x (hx.2 i0)
  have hval : lebesgueFunction x (x i0) = 1 := by
    rw [lebesgueFunction]
    rw [Finset.sum_eq_single i0]
    · rw [Lagrange.eval_basis_self hx.1.injective.injOn (Finset.mem_univ i0)]
      norm_num
    · intro k _ hki
      rw [Lagrange.eval_basis_of_ne hki (Finset.mem_univ i0)]
      norm_num
    · intro h; exact absurd (Finset.mem_univ i0) h
  linarith

/-- Negating and reversing a node set preserves `IsNodeSet`. -/
private def negRevNodes {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => -x i.rev

private lemma isNodeSet_negRev {n : ℕ} {x : Fin n → ℝ} (hx : IsNodeSet x) :
    IsNodeSet (negRevNodes x) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    simp only [negRevNodes, neg_lt_neg_iff]
    exact hx.1 (Fin.rev_lt_rev.mpr hij)
  · intro i
    have h := hx.2 i.rev
    simp only [negRevNodes, Set.mem_Icc] at h ⊢
    constructor <;> linarith

private lemma lebesgueFunction_negRev {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    lebesgueFunction (negRevNodes x) t = lebesgueFunction x (-t) := by
  rw [lebesgueFunction_eq_prod, lebesgueFunction_eq_prod]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
  congr 1
  have hbij : ∀ i ∈ Finset.univ.erase k,
      (t - negRevNodes x i) / (negRevNodes x k - negRevNodes x i) =
        (-t - x i.rev) / (x k.rev - x i.rev) := by
    intro i _
    simp only [negRevNodes]
    have h1 : t - -x i.rev = -(-t - x i.rev) := by ring
    have h2 : -x k.rev - -x i.rev = -(x k.rev - x i.rev) := by ring
    rw [h1, h2, neg_div_neg_eq]
  rw [Finset.prod_congr rfl hbij]
  refine Finset.prod_nbij Fin.rev ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
    exact fun h => hi (Fin.rev_injective h)
  · intro i _ j _ h; exact Fin.rev_injective h
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hj
    refine ⟨j.rev, ?_, Fin.rev_rev j⟩
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    intro h
    apply hj
    simpa using congrArg Fin.rev h
  · intro _ _; rfl

private lemma lebesgueConstant_negRev {n : ℕ} (x : Fin n → ℝ) :
    lebesgueConstant (negRevNodes x) = lebesgueConstant x := by
  unfold lebesgueConstant
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    exact ⟨-t, ⟨by linarith, by linarith⟩, (lebesgueFunction_negRev x t).symm⟩
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨-t, ⟨by linarith, by linarith⟩, ?_⟩
    rw [lebesgueFunction_negRev, neg_neg]

/-- The monic nodal polynomial $\omega(X) = \prod_i (X - x_i)$. -/
private noncomputable def nodalPoly {n : ℕ} (x : Fin n → ℝ) : Polynomial ℝ :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (x i))

private lemma nodalPoly_natDegree {n : ℕ} (x : Fin n → ℝ) :
    (nodalPoly x).natDegree = n := by
  unfold nodalPoly
  rw [Polynomial.natDegree_prod_of_monic]
  · simp
  · intro i _; exact Polynomial.monic_X_sub_C (x i)

private lemma nodalPoly_monic {n : ℕ} (x : Fin n → ℝ) :
    (nodalPoly x).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (x i)

private lemma nodalPoly_eval {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    (nodalPoly x).eval t = ∏ i : Fin n, (t - x i) := by
  simp [nodalPoly, Polynomial.eval_prod]

private lemma nodalPoly_deriv_eval {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    (Polynomial.derivative (nodalPoly x)).eval (x k) =
      ∏ i ∈ Finset.univ.erase k, (x k - x i) := by
  have hdecomp : nodalPoly x = (Polynomial.X - Polynomial.C (x k)) *
      ∏ i ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (x i)) := by
    unfold nodalPoly
    exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)).symm
  rw [hdecomp, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
  simp [Polynomial.eval_prod]

private lemma lagrange_basis_eval_eq_nodal {n : ℕ} (x : Fin n → ℝ) (k : Fin n) {t : ℝ}
    (ht : t ≠ x k) :
    (Lagrange.basis Finset.univ x k).eval t =
      (nodalPoly x).eval t / ((Polynomial.derivative (nodalPoly x)).eval (x k) * (t - x k)) := by
  have hprod : (Lagrange.basis Finset.univ x k).eval t =
      (∏ i ∈ Finset.univ.erase k, (t - x i)) / (∏ i ∈ Finset.univ.erase k, (x k - x i)) := by
    rw [Lagrange.basis, Polynomial.eval_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Lagrange.basisDivisor, div_eq_inv_mul]
  rw [hprod, nodalPoly_deriv_eval, nodalPoly_eval]
  have hmul : ∏ i : Fin n, (t - x i) = (t - x k) * ∏ i ∈ Finset.univ.erase k, (t - x i) :=
    (Finset.mul_prod_erase Finset.univ (fun i => t - x i) (Finset.mem_univ k)).symm
  rw [hmul]
  have hne : t - x k ≠ 0 := sub_ne_zero.mpr ht
  field_simp [hne]

private lemma lagrange_interpolation_eval {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (G : Polynomial ℝ) (hdeg : G.natDegree < n) (z : ℝ) :
    G.eval z = ∑ k : Fin n, G.eval (x k) * (Lagrange.basis Finset.univ x k).eval z := by
  have hinj : Set.InjOn x (Finset.univ : Finset (Fin n)) := hx.injective.injOn
  have hlt : G.degree < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hdeg)
  have heq := Lagrange.eq_interpolate hinj hlt
  have heval := congrArg (fun p : Polynomial ℝ => p.eval z) heq
  rw [Lagrange.interpolate] at heval
  simp only [LinearMap.coe_mk, AddHom.coe_mk] at heval
  rw [heval, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Polynomial.eval_mul, Polynomial.eval_C]

/-! ## Section 2: Trigonometric Polynomials, Zero-Counting, Bernstein, Markov, M. Riesz -/

/-- A real trigonometric polynomial of degree at most `d`:
`f(θ) = ∑ k ∈ range (d + 1), (a k * cos (k * θ) + b k * sin (k * θ))`. -/
private def IsTrigPoly (d : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ (a b : ℕ → ℝ), ∀ θ : ℝ,
    f θ = ∑ k ∈ Finset.range (d + 1), (a k * Real.cos (k * θ) + b k * Real.sin (k * θ))

private lemma isTrigPoly_continuous {d : ℕ} {f : ℝ → ℝ} (hf : IsTrigPoly d f) :
    Continuous f := by
  rcases hf with ⟨a, b, hf⟩
  have : f = fun θ => ∑ k ∈ Finset.range (d + 1), (a k * Real.cos (k * θ) + b k * Real.sin (k * θ)) :=
    funext hf
  rw [this]
  fun_prop

private lemma isTrigPoly_periodic {d : ℕ} {f : ℝ → ℝ} (hf : IsTrigPoly d f) (θ : ℝ) :
    f (θ + 2 * Real.pi) = f θ := by
  rcases hf with ⟨a, b, hf⟩
  rw [hf, hf]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : (k : ℝ) * (θ + 2 * Real.pi) = (k : ℝ) * θ + (k : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [h1, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma isTrigPoly_add {d : ℕ} {f g : ℝ → ℝ} (hf : IsTrigPoly d f) (hg : IsTrigPoly d g) :
    IsTrigPoly d (fun θ => f θ + g θ) := by
  rcases hf with ⟨a₁, b₁, hf⟩
  rcases hg with ⟨a₂, b₂, hg⟩
  refine ⟨fun k => a₁ k + a₂ k, fun k => b₁ k + b₂ k, fun θ => ?_⟩
  dsimp only
  rw [hf, hg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma isTrigPoly_smul {d : ℕ} {f : ℝ → ℝ} (c : ℝ) (hf : IsTrigPoly d f) :
    IsTrigPoly d (fun θ => c * f θ) := by
  rcases hf with ⟨a, b, hf⟩
  refine ⟨fun k => c * a k, fun k => c * b k, fun θ => ?_⟩
  dsimp only
  rw [hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma isTrigPoly_sub {d : ℕ} {f g : ℝ → ℝ} (hf : IsTrigPoly d f) (hg : IsTrigPoly d g) :
    IsTrigPoly d (fun θ => f θ - g θ) := by
  have h := isTrigPoly_add hf (isTrigPoly_smul (-1) hg)
  simpa [sub_eq_add_neg] using h

private lemma isTrigPoly_cos_shift (d : ℕ) (β : ℝ) :
    IsTrigPoly d (fun θ => Real.cos (d * (θ - β))) := by
  refine ⟨fun k => if k = d then Real.cos (d * β) else 0,
    fun k => if k = d then Real.sin (d * β) else 0, fun θ => ?_⟩
  rw [Finset.sum_eq_single d]
  · simp only [ite_true]
    have : (d : ℝ) * (θ - β) = (d : ℝ) * θ - (d : ℝ) * β := by ring
    rw [this, Real.cos_sub]
    ring
  · intro k _ hkd; simp [hkd]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h

private lemma isTrigPoly_deriv {d : ℕ} {f : ℝ → ℝ} (hf : IsTrigPoly d f) :
    IsTrigPoly d (deriv f) ∧ Differentiable ℝ f := by
  rcases hf with ⟨a, b, hf⟩
  have hfun : f = fun θ => ∑ k ∈ Finset.range (d + 1),
      (a k * Real.cos (k * θ) + b k * Real.sin (k * θ)) := funext hf
  have hhas : ∀ θ : ℝ, HasDerivAt f
      (∑ k ∈ Finset.range (d + 1),
        ((k : ℝ) * b k * Real.cos (k * θ) + (-(k : ℝ) * a k) * Real.sin (k * θ))) θ := by
    intro θ
    rw [hfun]
    have hterm : ∀ k ∈ Finset.range (d + 1), HasDerivAt
        (fun x => a k * Real.cos ((k : ℝ) * x) + b k * Real.sin ((k : ℝ) * x))
        ((k : ℝ) * b k * Real.cos ((k : ℝ) * θ) + (-(k : ℝ) * a k) * Real.sin ((k : ℝ) * θ)) θ := by
      intro k _
      have hc : HasDerivAt (fun x => Real.cos ((k : ℝ) * x))
          (-Real.sin ((k : ℝ) * θ) * (k : ℝ)) θ := by
        have h1 : HasDerivAt (fun x : ℝ => (k : ℝ) * x) (k : ℝ) θ := by
          simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
        exact (Real.hasDerivAt_cos ((k : ℝ) * θ)).comp θ h1
      have hs : HasDerivAt (fun x => Real.sin ((k : ℝ) * x))
          (Real.cos ((k : ℝ) * θ) * (k : ℝ)) θ := by
        have h1 : HasDerivAt (fun x : ℝ => (k : ℝ) * x) (k : ℝ) θ := by
          simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
        exact (Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ h1
      convert (hc.const_mul (a k)).add (hs.const_mul (b k)) using 1
      ring
    simpa using HasDerivAt.fun_sum hterm
  refine ⟨⟨fun k => (k : ℝ) * b k, fun k => -(k : ℝ) * a k, fun θ => (hhas θ).deriv⟩,
    fun θ => (hhas θ).differentiableAt⟩

private lemma isTrigPoly_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {f : ℝ → ℝ} (hf : IsTrigPoly d₁ f) :
    IsTrigPoly d₂ f := by
  rcases hf with ⟨a, b, hf⟩
  refine ⟨fun k => if k ≤ d₁ then a k else 0, fun k => if k ≤ d₁ then b k else 0, fun θ => ?_⟩
  rw [hf]
  have hsub : ∑ k ∈ Finset.range (d₁ + 1),
      ((if k ≤ d₁ then a k else 0) * Real.cos (k * θ) + (if k ≤ d₁ then b k else 0) * Real.sin (k * θ)) =
      ∑ k ∈ Finset.range (d₂ + 1),
      ((if k ≤ d₁ then a k else 0) * Real.cos (k * θ) + (if k ≤ d₁ then b k else 0) * Real.sin (k * θ)) := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd)) fun k _ hk => ?_
    have hgt : ¬ k ≤ d₁ := by rw [Finset.mem_range] at hk; omega
    simp [hgt]
  rw [← hsub]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp [hle]

private lemma isTrigPoly_zero (d : ℕ) : IsTrigPoly d (fun _ => 0) :=
  ⟨fun _ => 0, fun _ => 0, fun _ => by simp⟩

private lemma isTrigPoly_finset_sum {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IsTrigPoly d (f i)) :
    IsTrigPoly d (fun θ => ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isTrigPoly_zero d
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd := isTrigPoly_add h1 h2
    convert hadd using 1
    ext θ
    rw [Finset.sum_insert ha]

private lemma isTrigPoly_cos_nat (k : ℕ) : IsTrigPoly k (fun θ => Real.cos (k * θ)) := by
  refine ⟨fun j => if j = k then 1 else 0, fun _ => 0, fun θ => ?_⟩
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h

private lemma isTrigPoly_sin_nat (k : ℕ) : IsTrigPoly k (fun θ => Real.sin (k * θ)) := by
  refine ⟨fun _ => 0, fun j => if j = k then 1 else 0, fun θ => ?_⟩
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h

private lemma isTrigPoly_mul_cos {d : ℕ} {f : ℝ → ℝ} (hf : IsTrigPoly d f) :
    IsTrigPoly (d + 1) (fun θ => f θ * Real.cos θ) := by
  rcases hf with ⟨a, b, hf⟩
  have hfun : (fun θ => f θ * Real.cos θ) = fun θ =>
      ∑ k ∈ Finset.range (d + 1),
        (a k * (Real.cos (k * θ) * Real.cos θ) + b k * (Real.sin (k * θ) * Real.cos θ)) := by
    ext θ
    rw [hf, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hfun]
  refine isTrigPoly_finset_sum _ _ fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine isTrigPoly_add (isTrigPoly_smul (a k) ?_) (isTrigPoly_smul (b k) ?_)
  · -- cos (k θ) * cos θ = (cos ((k+1) θ) + cos ((k-1) θ)) / 2 (or cos θ if k = 0)
    cases k with
    | zero =>
      have h : (fun θ => Real.cos ((0 : ℕ) * θ) * Real.cos θ) = fun θ => Real.cos ((1 : ℕ) * θ) := by
        ext θ; simp
      rw [h]
      exact isTrigPoly_mono (by omega) (isTrigPoly_cos_nat 1)
    | succ m =>
      have h : (fun θ => Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos θ) =
          fun θ => (1 / 2 : ℝ) * (Real.cos (((m + 2 : ℕ) : ℝ) * θ) + Real.cos ((m : ℝ) * θ)) := by
        ext θ
        have h1 : ((m + 2 : ℕ) : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
        have h2 : (m : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
        rw [h1, h2, Real.cos_add, Real.cos_sub]
        ring
      rw [h]
      exact isTrigPoly_smul _ (isTrigPoly_add
        (isTrigPoly_mono (by omega) (isTrigPoly_cos_nat (m + 2)))
        (isTrigPoly_mono (by omega) (isTrigPoly_cos_nat m)))
  · cases k with
    | zero =>
      have h : (fun θ => Real.sin ((0 : ℕ) * θ) * Real.cos θ) = fun _ => 0 := by ext θ; simp
      rw [h]
      exact isTrigPoly_zero (d + 1)
    | succ m =>
      have h : (fun θ => Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.cos θ) =
          fun θ => (1 / 2 : ℝ) * (Real.sin (((m + 2 : ℕ) : ℝ) * θ) + Real.sin ((m : ℝ) * θ)) := by
        ext θ
        have h1 : ((m + 2 : ℕ) : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
        have h2 : (m : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]
        ring
      rw [h]
      exact isTrigPoly_smul _ (isTrigPoly_add
        (isTrigPoly_mono (by omega) (isTrigPoly_sin_nat (m + 2)))
        (isTrigPoly_mono (by omega) (isTrigPoly_sin_nat m)))

private lemma isTrigPoly_cos_pow : ∀ m : ℕ, IsTrigPoly m (fun θ => Real.cos θ ^ m)
  | 0 => ⟨fun _ => 1, fun _ => 0, fun _ => by simp⟩
  | m + 1 => by
    have h := isTrigPoly_mul_cos (isTrigPoly_cos_pow m)
    simpa [pow_succ] using h

private lemma isTrigPoly_poly_cos (P : Polynomial ℝ) :
    IsTrigPoly P.natDegree (fun θ => P.eval (Real.cos θ)) := by
  have hfun : (fun θ => P.eval (Real.cos θ)) = fun θ =>
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * Real.cos θ ^ k := by
    ext θ
    rw [Polynomial.eval_eq_sum_range]
  rw [hfun]
  refine isTrigPoly_finset_sum _ _ fun k hk => ?_
  have hkd : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact isTrigPoly_smul (P.coeff k) (isTrigPoly_mono hkd (isTrigPoly_cos_pow k))

/-- Zero-counting for real trigonometric polynomials: a nonzero trigonometric polynomial
of degree at most `d` has at most `2 * d` zeros in `[α, α + 2π)`. -/
private lemma trigPoly_card_zeros_le {d : ℕ} {f : ℝ → ℝ} (hf : IsTrigPoly d f)
    (hne : ∃ θ₀ : ℝ, f θ₀ ≠ 0) (α : ℝ) (S : Finset ℝ)
    (hS_mem : ∀ θ ∈ S, θ ∈ Set.Ico α (α + 2 * Real.pi))
    (hS_zero : ∀ θ ∈ S, f θ = 0) :
    S.card ≤ 2 * d := by
  rcases hf with ⟨a, b, hf⟩
  -- Build Q ∈ ℂ[X] of degree ≤ 2 * d such that Q.eval (e^{iθ}) = e^{idθ} * (f θ : ℂ).
  let Q : Polynomial ℂ :=
    ∑ k ∈ Finset.range (d + 1),
      (Polynomial.C ((a k : ℂ) / 2) * (Polynomial.X ^ (d + k) + Polynomial.X ^ (d - k)) +
       Polynomial.C ((b k : ℂ) / (2 * Complex.I)) * (Polynomial.X ^ (d + k) - Polynomial.X ^ (d - k)))
  have hQ_eval : ∀ θ : ℝ, Q.eval (Complex.exp (θ * Complex.I)) =
      Complex.exp ((d : ℂ) * (θ * Complex.I)) * (f θ : ℂ) := by
    intro θ
    set z : ℂ := Complex.exp (θ * Complex.I)
    have hpow : ∀ m : ℕ, z ^ m = Complex.exp ((m : ℂ) * (θ * Complex.I)) := by
      intro m
      rw [← Complex.exp_nat_mul]
    rw [hf θ]
    have hQsum : Q.eval z = ∑ k ∈ Finset.range (d + 1),
        (((a k : ℂ) / 2) * (z ^ (d + k) + z ^ (d - k)) +
         ((b k : ℂ) / (2 * Complex.I)) * (z ^ (d + k) - z ^ (d - k))) := by
      rw [← Polynomial.coe_evalRingHom]
      simp only [Q, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hQsum, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hpow (d + k), hpow (d - k)]
    have hadd : ((d + k : ℕ) : ℂ) * (θ * Complex.I) =
        (d : ℂ) * (θ * Complex.I) + (k : ℂ) * (θ * Complex.I) := by push_cast; ring
    have hsub : ((d - k : ℕ) : ℂ) * (θ * Complex.I) =
        (d : ℂ) * (θ * Complex.I) + (-(k : ℂ) * (θ * Complex.I)) := by
      rw [Nat.cast_sub hkd]; ring
    rw [hadd, hsub, Complex.exp_add, Complex.exp_add]
    have hcos : (Real.cos ((k : ℝ) * θ) : ℂ) =
        (Complex.exp ((k : ℂ) * (θ * Complex.I)) + Complex.exp (-(k : ℂ) * (θ * Complex.I))) / 2 := by
      rw [Complex.ofReal_cos]
      have h1 : (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I = (k : ℂ) * (θ * Complex.I) := by push_cast; ring
      have h2 : -(((k : ℝ) * θ : ℝ) : ℂ) * Complex.I = -(k : ℂ) * (θ * Complex.I) := by push_cast; ring
      rw [Complex.cos, h1, h2]
    have hsin : (Real.sin ((k : ℝ) * θ) : ℂ) =
        (Complex.exp ((k : ℂ) * (θ * Complex.I)) - Complex.exp (-(k : ℂ) * (θ * Complex.I))) / (2 * Complex.I) := by
      rw [Complex.ofReal_sin]
      have h1 : (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I = (k : ℂ) * (θ * Complex.I) := by push_cast; ring
      have h2 : -(((k : ℝ) * θ : ℝ) : ℂ) * Complex.I = -(k : ℂ) * (θ * Complex.I) := by push_cast; ring
      rw [Complex.sin, h1, h2]
      have hi : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hi]
      rw [Complex.I_sq]; ring
    simp only [Complex.ofReal_add, Complex.ofReal_mul]
    rw [hcos, hsin]
    ring
  have hQ_ne : Q ≠ 0 := by
    rcases hne with ⟨θ₀, hθ₀⟩
    intro hQ0
    have h := hQ_eval θ₀
    rw [hQ0, Polynomial.eval_zero] at h
    have hexp : Complex.exp ((d : ℂ) * (θ₀ * Complex.I)) ≠ 0 := Complex.exp_ne_zero _
    have hf0 : (f θ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ₀
    exact mul_ne_zero hexp hf0 h.symm
  have hQ_deg : Q.natDegree ≤ 2 * d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · rw [Polynomial.natDegree_X_pow]; omega
      · rw [Polynomial.natDegree_X_pow]; omega
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · rw [Polynomial.natDegree_X_pow]; omega
      · rw [Polynomial.natDegree_X_pow]; omega
  -- Map S into Q.roots.toFinset via θ ↦ exp(θ * I)
  have hinj : Set.InjOn (fun θ : ℝ => Complex.exp (θ * Complex.I)) (S : Set ℝ) := by
    intro θ₁ h₁ θ₂ h₂ heq
    have h1 := hS_mem θ₁ h₁
    have h2 := hS_mem θ₂ h₂
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    rcases heq with ⟨n, hn⟩
    have hn' : (θ₁ : ℂ) * Complex.I = (θ₂ + n * (2 * Real.pi) : ℝ) * Complex.I := by
      push_cast; linear_combination hn
    have hreal : θ₁ = θ₂ + n * (2 * Real.pi) := by
      have := mul_right_cancel₀ Complex.I_ne_zero hn'
      exact Complex.ofReal_injective this
    have hn0 : n = 0 := by
      by_contra hn0
      rcases lt_or_gt_of_ne hn0 with hlt | hgt
      · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        have hpi : 0 < Real.pi := Real.pi_pos
        nlinarith [h1.1, h2.2]
      · have hge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        have hpi : 0 < Real.pi := Real.pi_pos
        nlinarith [h1.2, h2.1]
    subst hn0; simp [hreal]
  have hsub : S.image (fun θ : ℝ => Complex.exp (θ * Complex.I)) ⊆ Q.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨θ, hθ, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def, hQ_eval,
      hS_zero θ hθ, Complex.ofReal_zero, mul_zero]
  calc
    S.card = (S.image (fun θ : ℝ => Complex.exp (θ * Complex.I))).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ 2 * d := hQ_deg

/-- Helper: if `h` is continuous on `[a, b]` with `h a * h b < 0`, there is `c ∈ (a, b)` with `h c = 0`. -/
private lemma exists_zero_of_mul_neg {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn h (Set.Icc a b)) (hneg : h a * h b < 0) :
    ∃ c ∈ Set.Ioo a b, h c = 0 := by
  by_cases ha : h a < 0
  · have hb : 0 < h b := by nlinarith
    have h0 : (0 : ℝ) ∈ Set.Ioo (h a) (h b) := ⟨ha, hb⟩
    exact intermediate_value_Ioo (le_of_lt hab) hcont h0
  · have ha' : 0 < h a := by
      rcases lt_or_eq_of_le (not_lt.mp ha) with hlt | heq
      · exact hlt
      · rw [← heq, zero_mul] at hneg; exact absurd hneg (lt_irrefl 0)
    have hb : h b < 0 := by nlinarith
    have h0 : (0 : ℝ) ∈ Set.Ioo (h b) (h a) := ⟨hb, ha'⟩
    exact intermediate_value_Ioo' (le_of_lt hab) hcont h0

/-- Core sign-change contradiction: if `h` is a trigonometric polynomial of degree `d ≥ 1`,
`θ_k = β + k * π / d` has strict alternating sign `(-1)^k * h(θ_k) > 0` for `0 ≤ k ≤ 2d`,
and some interval `(θ_j, θ_{j+1})` (with `j < 2d`) contains 3 distinct zeros of `h`,
we obtain a contradiction. -/
private lemma trigPoly_alternating_three_zeros_absurd {d : ℕ} (hd : 1 ≤ d) {h : ℝ → ℝ}
    (hh : IsTrigPoly d h) (β : ℝ)
    (halt : ∀ k : ℕ, k ≤ 2 * d → 0 < (-1 : ℝ) ^ k * h (β + (k : ℝ) * Real.pi / d))
    (j : ℕ) (hj : j < 2 * d) (z₁ z₂ z₃ : ℝ)
    (hz12 : z₁ < z₂) (hz23 : z₂ < z₃)
    (hz_lo : β + (j : ℝ) * Real.pi / d < z₁)
    (hz_hi : z₃ < β + ((j + 1 : ℕ) : ℝ) * Real.pi / d)
    (h01 : h z₁ = 0) (h02 : h z₂ = 0) (h03 : h z₃ = 0) : False := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hcont : Continuous h := isTrigPoly_continuous hh
  -- For each k ∈ (range (2*d)).erase j, pick a zero in (θ_k, θ_{k+1})
  have hex : ∀ k : ℕ, k < 2 * d → ∃ c ∈ Set.Ioo (β + (k : ℝ) * Real.pi / d)
      (β + ((k + 1 : ℕ) : ℝ) * Real.pi / d), h c = 0 := by
    intro k hk
    have hab : β + (k : ℝ) * Real.pi / d < β + ((k + 1 : ℕ) : ℝ) * Real.pi / d := by
      have hstep : β + ((k + 1 : ℕ) : ℝ) * Real.pi / d = β + (k : ℝ) * Real.pi / d + Real.pi / d := by
        push_cast; ring
      linarith [div_pos hpi hd_pos]
    have h1 := halt k (by omega)
    have h2 := halt (k + 1) (by omega)
    have hmul : h (β + (k : ℝ) * Real.pi / d) * h (β + ((k + 1 : ℕ) : ℝ) * Real.pi / d) < 0 := by
      have hprod : 0 < ((-1 : ℝ) ^ k * h (β + (k : ℝ) * Real.pi / d)) *
          ((-1 : ℝ) ^ (k + 1) * h (β + ((k + 1 : ℕ) : ℝ) * Real.pi / d)) := mul_pos h1 h2
      have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1) = -1 := by
        rw [← pow_add, show k + (k + 1) = 2 * k + 1 by omega, pow_add, pow_mul]
        norm_num
      nlinarith
    exact exists_zero_of_mul_neg hab hcont.continuousOn hmul
  choose c hc_mem hc_zero using hex
  let others : Finset ℝ :=
    ((Finset.range (2 * d)).erase j).attach.image fun k =>
      c k.1 (Finset.mem_range.mp (Finset.mem_of_mem_erase k.2))
  let S : Finset ℝ := insert z₁ (insert z₂ (insert z₃ others))
  -- All elements of `others` lie outside `(θ_j, θ_{j+1})`, and distinct k give distinct c k
  have hc_inj : Set.InjOn (fun k : {x // x ∈ (Finset.range (2 * d)).erase j} =>
      c k.1 (Finset.mem_range.mp (Finset.mem_of_mem_erase k.2))) Set.univ := by
    intro k₁ _ k₂ _ heq
    by_contra hne
    have hne' : k₁.1 ≠ k₂.1 := fun h => hne (Subtype.ext h)
    have h1 := hc_mem k₁.1 (Finset.mem_range.mp (Finset.mem_of_mem_erase k₁.2))
    have h2 := hc_mem k₂.1 (Finset.mem_range.mp (Finset.mem_of_mem_erase k₂.2))
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hle : ((k₁.1 + 1 : ℕ) : ℝ) ≤ (k₂.1 : ℝ) := by exact_mod_cast hlt
      have : β + ((k₁.1 + 1 : ℕ) : ℝ) * Real.pi / d ≤ β + (k₂.1 : ℝ) * Real.pi / d := by
        gcongr
      linarith [h1.2, h2.1]
    · have hle : ((k₂.1 + 1 : ℕ) : ℝ) ≤ (k₁.1 : ℝ) := by exact_mod_cast hgt
      have : β + ((k₂.1 + 1 : ℕ) : ℝ) * Real.pi / d ≤ β + (k₁.1 : ℝ) * Real.pi / d := by
        gcongr
      linarith [h1.1, h2.2]
  have hothers_card : others.card = 2 * d - 1 := by
    rw [Finset.card_image_of_injOn (fun x _ y _ h => hc_inj (Set.mem_univ x) (Set.mem_univ y) h),
      Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_range.mpr hj), Finset.card_range]
  have hnot_others : ∀ z, β + (j : ℝ) * Real.pi / d < z →
      z < β + ((j + 1 : ℕ) : ℝ) * Real.pi / d → z ∉ others := by
    intro z hz1 hz2 hmem
    rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
    have hkj : k.1 ≠ j := (Finset.mem_erase.mp k.2).1
    have hk := hc_mem k.1 (Finset.mem_range.mp (Finset.mem_of_mem_erase k.2))
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · have hle : ((k.1 + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt
      have : β + ((k.1 + 1 : ℕ) : ℝ) * Real.pi / d ≤ β + (j : ℝ) * Real.pi / d := by gcongr
      linarith [hk.2]
    · have hle : ((j + 1 : ℕ) : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hgt
      have : β + ((j + 1 : ℕ) : ℝ) * Real.pi / d ≤ β + (k.1 : ℝ) * Real.pi / d := by gcongr
      linarith [hk.1]
  have hS_card : S.card = 2 * d + 2 := by
    have h3 : z₃ ∉ others := hnot_others z₃ (by linarith) hz_hi
    have h2 : z₂ ∉ insert z₃ others := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨ne_of_lt hz23, hnot_others z₂ (by linarith) (by linarith)⟩
    have h1 : z₁ ∉ insert z₂ (insert z₃ others) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨ne_of_lt hz12, ne_of_lt (lt_trans hz12 hz23), hnot_others z₁ hz_lo (by linarith)⟩
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, hothers_card]
    omega
  have hS_mem : ∀ θ ∈ S, θ ∈ Set.Ico β (β + 2 * Real.pi) := by
    intro θ hθ
    have hbound : ∀ (k : ℕ) (hk : k < 2 * d) {z : ℝ},
        β + (k : ℝ) * Real.pi / d < z → z < β + ((k + 1 : ℕ) : ℝ) * Real.pi / d →
        z ∈ Set.Ico β (β + 2 * Real.pi) := by
      intro k hk z hlo hhi
      constructor
      · have : 0 ≤ (k : ℝ) * Real.pi / d := by positivity
        linarith
      · have hle : ((k + 1 : ℕ) : ℝ) ≤ (2 * d : ℝ) := by exact_mod_cast hk
        have hstep : ((k + 1 : ℕ) : ℝ) * Real.pi / d ≤ (2 * d : ℝ) * Real.pi / d := by gcongr
        have h2pi : (2 * d : ℝ) * Real.pi / d = 2 * Real.pi := by
          field_simp [ne_of_gt hd_pos]
        linarith
    simp only [S, Finset.mem_insert] at hθ
    rcases hθ with rfl | rfl | rfl | hmem
    · exact hbound j hj hz_lo (by linarith)
    · exact hbound j hj (by linarith) (by linarith)
    · exact hbound j hj (by linarith) hz_hi
    · rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
      have hk := Finset.mem_range.mp (Finset.mem_of_mem_erase k.2)
      have hcm := hc_mem k.1 hk
      exact hbound k.1 hk hcm.1 hcm.2
  have hS_zero : ∀ θ ∈ S, h θ = 0 := by
    intro θ hθ
    simp only [S, Finset.mem_insert] at hθ
    rcases hθ with rfl | rfl | rfl | hmem
    · exact h01
    · exact h02
    · exact h03
    · rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
      exact hc_zero k.1 (Finset.mem_range.mp (Finset.mem_of_mem_erase k.2))
  have hne : ∃ θ₀ : ℝ, h θ₀ ≠ 0 := by
    refine ⟨β, ?_⟩
    have h0 := halt 0 (by omega)
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, zero_div, add_zero] at h0
    exact ne_of_gt h0
  have hle := trigPoly_card_zeros_le hh hne β S hS_mem hS_zero
  omega

/-- M. Riesz's zero-spacing lemma (Erdős 1961 Lemma 5): if a trigonometric polynomial `f`
of degree `≤ d` (`d ≥ 1`) satisfies `|f θ| ≤ M` (`M > 0`), `|f α₀| = M`, and `f α₁ = 0`,
then `|α₁ - α₀| ≥ π / (2 * d)`. -/
private lemma riesz_zero_dist {d : ℕ} (hd : 1 ≤ d) {f : ℝ → ℝ} (hf : IsTrigPoly d f)
    {M : ℝ} (hM : 0 < M) (hbound : ∀ θ, |f θ| ≤ M)
    {α₀ α₁ : ℝ} (hmax : |f α₀| = M) (hzero : f α₁ = 0) :
    Real.pi / (2 * d) ≤ |α₁ - α₀| := by
  -- Reduce to M = 1 and f α₀ = 1 and α₀ < α₁ < α₀ + π / (2 * d)
  by_contra hlt
  push Not at hlt
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hne : α₁ ≠ α₀ := by
    intro heq; subst heq; rw [hzero, abs_zero] at hmax; linarith
  -- Normalize sign and scale so g α₀ = 1, |g θ| ≤ 1, g α₁ = 0
  let s : ℝ := if 0 ≤ f α₀ then 1 / M else -(1 / M)
  let g : ℝ → ℝ := fun θ => s * f θ
  have hg : IsTrigPoly d g := isTrigPoly_smul s hf
  have hg_bound : ∀ θ, |g θ| ≤ 1 := by
    intro θ
    simp only [g, abs_mul]
    have hs : |s| = 1 / M := by
      simp only [s]; split_ifs <;> simp [abs_of_pos hM]
    rw [hs, one_div, inv_mul_le_iff₀ hM, mul_one]
    exact hbound θ
  have hg_max : g α₀ = 1 := by
    simp only [g, s]
    split_ifs with h0
    · rw [abs_of_nonneg h0] at hmax; field_simp [ne_of_gt hM]; linarith
    · rw [abs_of_neg (not_le.mp h0)] at hmax; field_simp [ne_of_gt hM]; linarith
  have hg_zero : g α₁ = 0 := by simp [g, hzero]
  -- Reduce to α₀ < α₁ by reflecting θ ↦ -θ if α₁ < α₀
  have hmain : ∀ (g' : ℝ → ℝ), IsTrigPoly d g' → (∀ θ, |g' θ| ≤ 1) →
      ∀ (a₀ a₁ : ℝ), g' a₀ = 1 → g' a₁ = 0 → a₀ < a₁ → a₁ - a₀ < Real.pi / (2 * d) → False := by
    intro g' hg' hg'_bound a₀ a₁ ha₀ ha₁ hlt0 hdist
    let ε : ℝ := (Real.pi / (2 * d) - (a₁ - a₀)) / 2
    have hε_pos : 0 < ε := by simp only [ε]; linarith
    let β : ℝ := a₁ - Real.pi / (2 * d) + ε
    have hβ_lt_a₀ : β < a₀ := by simp only [β, ε]; linarith
    have ha₁_lt_θ₁ : a₁ < β + Real.pi / d := by
      simp only [β, ε]
      have : Real.pi / (2 * (d : ℝ)) < Real.pi / (d : ℝ) := by
        have := div_pos hpi hd_pos; linarith [show Real.pi / (2 * (d : ℝ)) = (Real.pi / (d : ℝ)) / 2 by ring]
      linarith
    have harg_pos : 0 < (d : ℝ) * (a₀ - β) := mul_pos hd_pos (by linarith)
    have harg_lt : (d : ℝ) * (a₀ - β) < Real.pi / 2 := by
      have : a₀ - β < Real.pi / (2 * d) := by simp only [β, ε]; linarith
      calc (d : ℝ) * (a₀ - β) < (d : ℝ) * (Real.pi / (2 * d)) := by gcongr
        _ = Real.pi / 2 := by field_simp [ne_of_gt hd_pos]
    have hcos_lt_one : Real.cos ((d : ℝ) * (a₀ - β)) < 1 := by
      have hle := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith) harg_pos
      simpa using hle
    let lam : ℝ := (Real.cos ((d : ℝ) * (a₀ - β)) + 1) / 2
    have hlam_gt : Real.cos ((d : ℝ) * (a₀ - β)) < lam := by simp only [lam]; linarith
    have hlam_lt : lam < 1 := by simp only [lam]; linarith
    have hlam_pos : 0 < lam := by
      have hcos_pos : 0 < Real.cos ((d : ℝ) * (a₀ - β)) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, harg_lt⟩
      simp only [lam]; linarith
    let h : ℝ → ℝ := fun θ => Real.cos ((d : ℝ) * (θ - β)) - lam * g' θ
    have hh : IsTrigPoly d h := isTrigPoly_sub (isTrigPoly_cos_shift d β) (isTrigPoly_smul lam hg')
    have halt : ∀ k : ℕ, k ≤ 2 * d → 0 < (-1 : ℝ) ^ k * h (β + (k : ℝ) * Real.pi / d) := by
      intro k _
      have harg : (d : ℝ) * (β + (k : ℝ) * Real.pi / d - β) = (k : ℝ) * Real.pi := by
        field_simp [ne_of_gt hd_pos]; ring
      have hcosk : Real.cos ((d : ℝ) * (β + (k : ℝ) * Real.pi / d - β)) = (-1 : ℝ) ^ k := by
        rw [harg, Real.cos_nat_mul_pi]
      have hgb : |lam * g' (β + (k : ℝ) * Real.pi / d)| ≤ lam := by
        rw [abs_mul, abs_of_pos hlam_pos]
        nlinarith [hg'_bound (β + (k : ℝ) * Real.pi / d)]
      have hpow2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← pow_add, show k + k = 2 * k by omega, pow_mul]; norm_num
      have habs : |(-1 : ℝ) ^ k * (lam * g' (β + (k : ℝ) * Real.pi / d))| ≤ lam := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hgb
      have hle := (abs_le.mp habs).2
      simp only [h, hcosk]
      nlinarith
    have hcont : Continuous h := isTrigPoly_continuous hh
    have h0_pos : 0 < h β := by
      have := halt 0 (by omega); simpa using this
    have ha₀_neg : h a₀ < 0 := by
      simp only [h, ha₀, mul_one]; linarith
    have ha₁_pos : 0 < h a₁ := by
      simp only [h, ha₁, mul_zero, sub_zero]
      have harg1 : (d : ℝ) * (a₁ - β) = Real.pi / 2 - (d : ℝ) * ε := by
        simp only [β]; field_simp [ne_of_gt hd_pos]; ring
      rw [harg1, Real.cos_pi_div_two_sub]
      apply Real.sin_pos_of_pos_of_lt_pi (mul_pos hd_pos hε_pos)
      have hε_lt : (d : ℝ) * ε < Real.pi / 2 := by
        have h1 : ε < Real.pi / (2 * d) := by simp only [ε]; linarith
        calc (d : ℝ) * ε < (d : ℝ) * (Real.pi / (2 * d)) := by gcongr
          _ = Real.pi / 2 := by field_simp [ne_of_gt hd_pos]
      linarith
    have h1_neg : h (β + Real.pi / d) < 0 := by
      have := halt 1 (by omega)
      simp only [pow_one, Nat.cast_one, one_mul] at this
      linarith
    obtain ⟨z₁, hz₁, hz₁0⟩ := exists_zero_of_mul_neg hβ_lt_a₀ hcont.continuousOn (by nlinarith)
    obtain ⟨z₂, hz₂, hz₂0⟩ := exists_zero_of_mul_neg hlt0 hcont.continuousOn (by nlinarith)
    obtain ⟨z₃, hz₃, hz₃0⟩ := exists_zero_of_mul_neg ha₁_lt_θ₁ hcont.continuousOn (by nlinarith)
    exact trigPoly_alternating_three_zeros_absurd hd hh β halt 0 (by omega) z₁ z₂ z₃
      (lt_trans hz₁.2 hz₂.1) (lt_trans hz₂.2 hz₃.1)
      (by simpa using hz₁.1) (by simpa using hz₃.2) hz₁0 hz₂0 hz₃0
  rcases lt_or_gt_of_ne hne with hlt' | hgt'
  · -- α₁ < α₀: reflect g(-θ)
    have hgr : IsTrigPoly d (fun θ => g (-θ)) := by
      rcases hg with ⟨a, b, hg⟩
      refine ⟨a, fun k => -b k, fun θ => ?_⟩
      dsimp only
      rw [hg (-θ)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_neg, Real.cos_neg, Real.sin_neg]; ring
    exact hmain (fun θ => g (-θ)) hgr (fun θ => hg_bound (-θ)) (-α₀) (-α₁)
      (by simpa using hg_max) (by simpa using hg_zero) (by linarith)
      (by rw [abs_of_neg (by linarith)] at hlt; linarith)
  · exact hmain g hg hg_bound α₀ α₁ hg_max hg_zero hgt'
      (by rw [abs_of_pos (by linarith)] at hlt; linarith)

/-- Bernstein's inequality for real trigonometric polynomials:
if `f` is a trigonometric polynomial of degree `≤ d` (`d ≥ 1`) with `∀ θ, |f θ| ≤ M`,
then `∀ θ, |deriv f θ| ≤ d * M`. -/
private lemma bernstein_ineq {d : ℕ} (hd : 1 ≤ d) {f : ℝ → ℝ} (hf : IsTrigPoly d f)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ θ, |f θ| ≤ M) (θ₀ : ℝ) :
    |deriv f θ₀| ≤ (d : ℝ) * M := by
  by_cases hM0 : M = 0
  · subst hM0
    have hf0 : f = fun _ => 0 := funext fun θ => abs_nonpos_iff.mp (hbound θ)
    rw [hf0, deriv_const]; simp
  have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  by_contra hgt
  push Not at hgt
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  -- Normalize to g with |g θ| ≤ 1 and deriv g θ₀ > d
  let s : ℝ := if 0 ≤ deriv f θ₀ then 1 / M else -(1 / M)
  let g : ℝ → ℝ := fun θ => s * f θ
  have hg : IsTrigPoly d g := isTrigPoly_smul s hf
  have hdiff_f : Differentiable ℝ f := (isTrigPoly_deriv hf).2
  have hdiff_g : Differentiable ℝ g := (isTrigPoly_deriv hg).2
  have hg_bound : ∀ θ, |g θ| ≤ 1 := by
    intro θ
    simp only [g, abs_mul]
    have hs : |s| = 1 / M := by simp only [s]; split_ifs <;> simp [abs_of_pos hMpos]
    rw [hs, one_div, inv_mul_le_iff₀ hMpos, mul_one]
    exact hbound θ
  have hg_deriv : (d : ℝ) < deriv g θ₀ := by
    have hdg : deriv g θ₀ = s * deriv f θ₀ := deriv_const_mul s (hdiff_f θ₀)
    rw [hdg]
    simp only [s]
    split_ifs with h0
    · rw [abs_of_nonneg h0] at hgt
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hMpos]; linarith
    · rw [abs_of_neg (not_le.mp h0)] at hgt
      have h1 : -(1 / M) * deriv f θ₀ = (-deriv f θ₀) / M := by ring
      rw [h1, lt_div_iff₀ hMpos]; linarith
  -- Choose λ ∈ (0, 1) with d < λ * deriv g θ₀
  let lam : ℝ := (1 + (d : ℝ) / deriv g θ₀) / 2
  have hdg_pos : 0 < deriv g θ₀ := lt_trans hd_pos hg_deriv
  have hlam_lt : lam < 1 := by
    simp only [lam]; rw [div_lt_one (by norm_num : (0 : ℝ) < 2)]
    have : (d : ℝ) / deriv g θ₀ < 1 := (div_lt_one hdg_pos).mpr hg_deriv
    linarith
  have hlam_pos : 0 < lam := by
    have : 0 < (d : ℝ) / deriv g θ₀ := div_pos hd_pos hdg_pos
    simp only [lam]; linarith
  have hlam_dg : (d : ℝ) < lam * deriv g θ₀ := by
    simp only [lam]
    have h1 : (1 + (d : ℝ) / deriv g θ₀) / 2 * deriv g θ₀ = (deriv g θ₀ + (d : ℝ)) / 2 := by
      field_simp [ne_of_gt hdg_pos]
    rw [h1]; linarith
  -- Choose φ ∈ (0, π) with cos φ = lam * g θ₀, so sin φ > 0.
  -- Set β := θ₀ + φ / d, so d * (θ₀ - β) = -φ, cos(d*(θ₀ - β)) = cos φ = lam * g θ₀,
  -- and d/dθ cos(d*(θ - β))|_{θ₀} = -d * sin(-φ) = d * sin φ ≤ d < lam * deriv g θ₀.
  -- Moreover θ₀ lies in (β - π/d, β), i.e., shifting β by -π/d:
  -- let β' := β - π/d = θ₀ + (φ - π)/d. Wait: θ₀ = β' + (π - φ)/d ∈ (β', β' + π/d)!
  -- At θ = β': d*(β' - β) = -π, cos = -1, so let h(θ) = -cos(d*(θ - β)) + lam * g θ?
  -- Even simpler: let β₀ := θ₀ - (Real.pi - φ) / d - Real.pi / d?
  -- Let's just use β := θ₀ + φ / d - 2 * Real.pi / d, wait:
  -- With β₁ := θ₀ + φ / d - Real.pi / d:
  -- d*(θ - β₁) = d*(θ - θ₀) - φ + π, so cos(d*(θ - β₁)) = -cos(d*(θ - θ₀) - φ)
  -- At θ = θ₀: -cos(-φ) = -lam * g θ₀. So put h(θ) = cos(d*(θ - β₁)) + lam * g θ!
  -- Check: at θ = θ₀, h(θ₀) = -lam*g(θ₀) + lam*g(θ₀) = 0!
  -- deriv h θ₀ = -d*sin(π - φ) + lam * deriv g θ₀ = -d*sin φ + lam * deriv g θ₀ > 0!!
  -- At β₁: h(β₁) = 1 + lam * g(β₁) > 0!
  -- At β₁ + π/d: h(β₁ + π/d) = -1 + lam * g(β₁ + π/d) < 0!
  -- So in (β₁, β₁ + π/d): h(β₁) > 0, h(θ₀ - δ) < 0, h(θ₀) = 0, h(θ₀ + δ) > 0, h(β₁ + π/d) < 0!
  -- THREE ZEROS: one in (β₁, θ₀ - δ), θ₀ itself, and one in (θ₀ + δ, β₁ + π/d)!!
  have hval_lt : |lam * g θ₀| < 1 := by
    rw [abs_mul, abs_of_pos hlam_pos]
    calc lam * |g θ₀| ≤ lam * 1 := by gcongr; exact hg_bound θ₀
      _ < 1 := by linarith
  have hval_mem : lam * g θ₀ ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hval_lt
  let φ : ℝ := Real.arccos (lam * g θ₀)
  have hφ_pos : 0 < φ := Real.arccos_pos.mpr hval_mem.2
  have hφ_lt_pi : φ < Real.pi := Real.arccos_lt_pi.mpr hval_mem.1
  have hcos_φ : Real.cos φ = lam * g θ₀ := Real.cos_arccos (le_of_lt hval_mem.1) (le_of_lt hval_mem.2)
  let β₁ : ℝ := θ₀ + (φ - Real.pi) / d
  have hβ₁_lt_θ₀ : β₁ < θ₀ := by
    simp only [β₁]; have : (φ - Real.pi) / d < 0 := div_neg_of_neg_of_pos (by linarith) hd_pos
    linarith
  have hθ₀_lt_β₁ : θ₀ < β₁ + Real.pi / d := by
    simp only [β₁]; have : 0 < φ / d := div_pos hφ_pos hd_pos
    have : (φ - Real.pi) / d + Real.pi / d = φ / d := by ring
    linarith
  let h : ℝ → ℝ := fun θ => Real.cos ((d : ℝ) * (θ - β₁)) + lam * g θ
  have hh : IsTrigPoly d h := isTrigPoly_add (isTrigPoly_cos_shift d β₁) (isTrigPoly_smul lam hg)
  have halt : ∀ k : ℕ, k ≤ 2 * d → 0 < (-1 : ℝ) ^ k * h (β₁ + (k : ℝ) * Real.pi / d) := by
    intro k _
    have harg : (d : ℝ) * (β₁ + (k : ℝ) * Real.pi / d - β₁) = (k : ℝ) * Real.pi := by
      field_simp [ne_of_gt hd_pos]; ring
    have hcosk : Real.cos ((d : ℝ) * (β₁ + (k : ℝ) * Real.pi / d - β₁)) = (-1 : ℝ) ^ k := by
      rw [harg, Real.cos_nat_mul_pi]
    have hgb : |lam * g (β₁ + (k : ℝ) * Real.pi / d)| ≤ lam := by
      rw [abs_mul, abs_of_pos hlam_pos]
      nlinarith [hg_bound (β₁ + (k : ℝ) * Real.pi / d)]
    have hpow2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← pow_add, show k + k = 2 * k by omega, pow_mul]; norm_num
    have habs : |(-1 : ℝ) ^ k * (lam * g (β₁ + (k : ℝ) * Real.pi / d))| ≤ lam := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hgb
    have hle := (abs_le.mp habs).1
    simp only [h, hcosk]
    nlinarith
  have hh_θ₀ : h θ₀ = 0 := by
    simp only [h]
    have harg : (d : ℝ) * (θ₀ - β₁) = Real.pi - φ := by
      simp only [β₁]; field_simp [ne_of_gt hd_pos]; ring
    rw [harg, Real.cos_pi_sub, hcos_φ]; ring
  have hhas_h : HasDerivAt h (-(d : ℝ) * Real.sin (Real.pi - φ) + lam * deriv g θ₀) θ₀ := by
    have harg : (d : ℝ) * (θ₀ - β₁) = Real.pi - φ := by
      simp only [β₁]; field_simp [ne_of_gt hd_pos]; ring
    have h1 : HasDerivAt (fun θ => Real.cos ((d : ℝ) * (θ - β₁)))
        (-Real.sin ((d : ℝ) * (θ₀ - β₁)) * (d : ℝ)) θ₀ := by
      have ha := (Real.hasDerivAt_cos ((d : ℝ) * (θ₀ - β₁))).comp θ₀
        (((hasDerivAt_id θ₀).sub_const β₁).const_mul (d : ℝ))
      convert ha using 1
      · funext θ; rfl
      · ring
    have h2 : HasDerivAt (fun θ => lam * g θ) (lam * deriv g θ₀) θ₀ :=
      (hdiff_g θ₀).hasDerivAt.const_mul lam
    convert h1.add h2 using 1
    rw [harg]; ring
  have hdh_pos : 0 < -(d : ℝ) * Real.sin (Real.pi - φ) + lam * deriv g θ₀ := by
    have hsin : Real.sin (Real.pi - φ) ≤ 1 := Real.sin_le_one _
    nlinarith
  -- From h θ₀ = 0 and deriv h θ₀ > 0, find δ > 0 so θ₀ - δ ∈ (β₁, θ₀), θ₀ + δ ∈ (θ₀, β₁ + π/d),
  -- h (θ₀ - δ) < 0, and h (θ₀ + δ) > 0.
  have hslope := hhas_h.tendsto_slope_zero
  rcases Metric.tendsto_nhdsWithin_nhds.mp hslope _ hdh_pos with ⟨r, hr_pos, hr⟩
  let δ : ℝ := min (min (θ₀ - β₁) (β₁ + Real.pi / d - θ₀)) r / 2
  have hδ_pos : 0 < δ := by
    simp only [δ]; positivity
  have hδ_lt_r : δ < r := by
    have : min (min (θ₀ - β₁) (β₁ + Real.pi / d - θ₀)) r ≤ r := min_le_right _ _
    simp only [δ]; linarith
  have hδ_lo : β₁ < θ₀ - δ := by
    have : min (min (θ₀ - β₁) (β₁ + Real.pi / d - θ₀)) r ≤ θ₀ - β₁ :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    simp only [δ]; linarith
  have hδ_hi : θ₀ + δ < β₁ + Real.pi / d := by
    have : min (min (θ₀ - β₁) (β₁ + Real.pi / d - θ₀)) r ≤ β₁ + Real.pi / d - θ₀ :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    simp only [δ]; linarith
  have hpos_right : 0 < h (θ₀ + δ) := by
    have hdist := hr (Set.mem_compl_singleton_iff.mpr (ne_of_gt hδ_pos))
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt_r)
    rw [Real.dist_eq, smul_eq_mul, hh_θ₀, sub_zero, inv_mul_eq_div] at hdist
    have hgt0 : 0 < h (θ₀ + δ) / δ := by linarith [(abs_lt.mp hdist).1]
    exact (div_pos_iff_of_pos_right hδ_pos).mp hgt0
  have hneg_left : h (θ₀ - δ) < 0 := by
    have hdist := hr (Set.mem_compl_singleton_iff.mpr (neg_ne_zero.mpr (ne_of_gt hδ_pos)))
      (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ_pos]; exact hδ_lt_r)
    rw [Real.dist_eq, smul_eq_mul, hh_θ₀, sub_zero, inv_mul_eq_div, ← sub_eq_add_neg] at hdist
    have hgt0 : 0 < h (θ₀ - δ) / (-δ) := by linarith [(abs_lt.mp hdist).1]
    by_contra hge
    push Not at hge
    have : h (θ₀ - δ) / (-δ) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hge (by linarith)
    linarith
  have hcont : Continuous h := isTrigPoly_continuous hh
  have hβ₁_pos : 0 < h β₁ := by have := halt 0 (by omega); simpa using this
  have hβ₂_neg : h (β₁ + Real.pi / d) < 0 := by
    have := halt 1 (by omega); simp only [pow_one, Nat.cast_one, one_mul] at this; linarith
  obtain ⟨z₁, hz₁, hz₁0⟩ := exists_zero_of_mul_neg hδ_lo hcont.continuousOn (by nlinarith)
  obtain ⟨z₃, hz₃, hz₃0⟩ := exists_zero_of_mul_neg hδ_hi hcont.continuousOn (by nlinarith)
  exact trigPoly_alternating_three_zeros_absurd hd hh β₁ halt 0 (by omega) z₁ θ₀ z₃
    (by linarith [hz₁.2]) (by linarith [hz₃.1])
    (by simpa using hz₁.1) (by simpa using hz₃.2) hz₁0 hh_θ₀ hz₃0

/-- Bernstein & Markov derivative bounds for algebraic polynomials on `[-1, 1]`:
if `P : ℝ[X]` has `P.natDegree ≤ d` (`d ≥ 1`) and `∀ x ∈ [-1, 1], |P.eval x| ≤ M`, then
for all `θ ∈ [0, π]`:
1. `Real.sin θ * |P.derivative.eval (Real.cos θ)| ≤ d * M`
2. `|P.derivative.eval (Real.cos θ)| ≤ 2 * d ^ 2 * M`. -/
private lemma poly_bernstein_markov {d : ℕ} (hd : 1 ≤ d) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ d)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ M)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    Real.sin θ * |P.derivative.eval (Real.cos θ)| ≤ (d : ℝ) * M ∧
      |P.derivative.eval (Real.cos θ)| ≤ 2 * (d : ℝ) ^ 2 * M := by
  let f : ℝ → ℝ := fun t => P.eval (Real.cos t)
  have hf : IsTrigPoly d f := isTrigPoly_mono hdeg (isTrigPoly_poly_cos P)
  have hf_bound : ∀ t : ℝ, |f t| ≤ M := fun t => hbound (Real.cos t) ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
  have hderiv_f : ∀ t : ℝ, deriv f t = -P.derivative.eval (Real.cos t) * Real.sin t := by
    intro t
    have h1 : HasDerivAt (fun x => P.eval x) (P.derivative.eval (Real.cos t)) (Real.cos t) :=
      P.hasDerivAt (Real.cos t)
    have h2 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
    have hcomp : HasDerivAt f (P.derivative.eval (Real.cos t) * -Real.sin t) t := h1.comp t h2
    rw [hcomp.deriv]; ring
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  have hbern1 : ∀ t : ℝ, |deriv f t| ≤ (d : ℝ) * M := fun t => bernstein_ineq hd hf hM hf_bound t
  have hpart1 : Real.sin θ * |P.derivative.eval (Real.cos θ)| ≤ (d : ℝ) * M := by
    have h := hbern1 θ
    rw [hderiv_f θ, abs_mul, abs_neg, abs_of_nonneg hsin_nn, mul_comm] at h
    exact h
  -- Second derivative bound via Bernstein applied to `deriv f`
  have hdf : IsTrigPoly d (deriv f) := (isTrigPoly_deriv hf).1
  have hdiff_df : Differentiable ℝ (deriv f) := (isTrigPoly_deriv hdf).2
  have hbern2 : ∀ t : ℝ, |deriv (deriv f) t| ≤ (d : ℝ) * ((d : ℝ) * M) :=
    fun t => bernstein_ineq hd hdf (by positivity) hbern1 t
  -- By MVT from 0 (if θ ≤ π/2) or from π (if θ ≥ π/2)
  have hpart2 : |P.derivative.eval (Real.cos θ)| ≤ 2 * (d : ℝ) ^ 2 * M := by
    by_cases hθ0 : θ = 0
    · -- At θ = 0, deriv (deriv f) 0 = -P'(1)
      subst hθ0
      have hdd0 : HasDerivAt (deriv f) (-P.derivative.eval 1) 0 := by
        have heq : deriv f = fun t => -P.derivative.eval (Real.cos t) * Real.sin t := funext hderiv_f
        rw [heq]
        have h1 : HasDerivAt (fun t => -P.derivative.eval (Real.cos t))
            (-P.derivative.derivative.eval (Real.cos 0) * (-Real.sin 0)) 0 := by
          have ha := (P.derivative.hasDerivAt (Real.cos 0)).comp 0 (Real.hasDerivAt_cos 0)
          convert ha.neg using 1
          · funext t; rfl
          · ring
        have h2 : HasDerivAt Real.sin (Real.cos 0) 0 := Real.hasDerivAt_sin 0
        convert h1.mul h2 using 1
        simp
      have h := hbern2 0
      rw [hdd0.deriv, abs_neg] at h
      simp only [Real.cos_zero]
      nlinarith [sq_nonneg (d : ℝ)]
    by_cases hθpi : θ = Real.pi
    · subst hθpi
      have hddpi : HasDerivAt (deriv f) (P.derivative.eval (-1)) Real.pi := by
        have heq : deriv f = fun t => -P.derivative.eval (Real.cos t) * Real.sin t := funext hderiv_f
        rw [heq]
        have h1 : HasDerivAt (fun t => -P.derivative.eval (Real.cos t))
            (-P.derivative.derivative.eval (Real.cos Real.pi) * (-Real.sin Real.pi)) Real.pi := by
          have ha := (P.derivative.hasDerivAt (Real.cos Real.pi)).comp Real.pi (Real.hasDerivAt_cos Real.pi)
          convert ha.neg using 1
          · funext t; rfl
          · ring
        have h2 : HasDerivAt Real.sin (Real.cos Real.pi) Real.pi := Real.hasDerivAt_sin Real.pi
        convert h1.mul h2 using 1
        simp
      have h := hbern2 Real.pi
      rw [hddpi.deriv] at h
      simp only [Real.cos_pi]
      nlinarith [sq_nonneg (d : ℝ)]
    have hθ_pos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ0)
    have hθ_lt : θ < Real.pi := lt_of_le_of_ne hθ.2 hθpi
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    by_cases hhalf : θ ≤ Real.pi / 2
    · -- MVT on [0, θ]: |deriv f θ - deriv f 0| ≤ d^2 * M * θ
      have hmvt : ∃ c ∈ Set.Ioo (0 : ℝ) θ, deriv (deriv f) c = (deriv f θ - deriv f 0) / (θ - 0) :=
        exists_deriv_eq_slope (deriv f) hθ_pos hdiff_df.continuous.continuousOn
          hdiff_df.differentiableOn
      rcases hmvt with ⟨c, _, hc⟩
      have hdf0 : deriv f 0 = 0 := by rw [hderiv_f 0, Real.sin_zero, mul_zero]
      rw [hdf0, sub_zero, sub_zero] at hc
      have hle : |deriv f θ| ≤ (d : ℝ) ^ 2 * M * θ := by
        have h := hbern2 c
        rw [hc, abs_div, abs_of_pos hθ_pos, div_le_iff₀ hθ_pos] at h
        nlinarith
      rw [hderiv_f θ, abs_mul, abs_neg, abs_of_pos hsin_pos] at hle
      -- sin θ ≥ (2/π) * θ ≥ θ / 2 on [0, π/2]
      have hsin_lb : θ / 2 ≤ Real.sin θ := by
        have h2 := Real.mul_le_sin hθ.1 hhalf
        have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
        have h2pi : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
          rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
        nlinarith
      have hmul : |P.derivative.eval (Real.cos θ)| * (θ / 2) ≤ (d : ℝ) ^ 2 * M * θ := by
        calc |P.derivative.eval (Real.cos θ)| * (θ / 2)
            ≤ |P.derivative.eval (Real.cos θ)| * Real.sin θ := by gcongr
          _ ≤ (d : ℝ) ^ 2 * M * θ := hle
      nlinarith
    · -- MVT on [θ, π]: |deriv f π - deriv f θ| ≤ d^2 * M * (π - θ)
      have hhalf' : Real.pi - θ ≤ Real.pi / 2 := by linarith
      have hmvt : ∃ c ∈ Set.Ioo θ Real.pi,
          deriv (deriv f) c = (deriv f Real.pi - deriv f θ) / (Real.pi - θ) :=
        exists_deriv_eq_slope (deriv f) hθ_lt hdiff_df.continuous.continuousOn
          hdiff_df.differentiableOn
      rcases hmvt with ⟨c, _, hc⟩
      have hdfpi : deriv f Real.pi = 0 := by rw [hderiv_f Real.pi, Real.sin_pi, mul_zero]
      rw [hdfpi, zero_sub] at hc
      have hle : |deriv f θ| ≤ (d : ℝ) ^ 2 * M * (Real.pi - θ) := by
        have h := hbern2 c
        have hpiθ : 0 < Real.pi - θ := by linarith
        rw [hc, abs_div, abs_neg, abs_of_pos hpiθ, div_le_iff₀ hpiθ] at h
        nlinarith
      rw [hderiv_f θ, abs_mul, abs_neg, abs_of_pos hsin_pos] at hle
      have hsin_lb : (Real.pi - θ) / 2 ≤ Real.sin θ := by
        rw [← Real.sin_pi_sub]
        have h2 := Real.mul_le_sin (by linarith) hhalf'
        have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
        have h2pi : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
          rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
        nlinarith
      have hmul : |P.derivative.eval (Real.cos θ)| * ((Real.pi - θ) / 2) ≤
          (d : ℝ) ^ 2 * M * (Real.pi - θ) := by
        calc |P.derivative.eval (Real.cos θ)| * ((Real.pi - θ) / 2)
            ≤ |P.derivative.eval (Real.cos θ)| * Real.sin θ := by gcongr
          _ ≤ (d : ℝ) ^ 2 * M * (Real.pi - θ) := hle
      nlinarith
  exact ⟨hpart1, hpart2⟩

/-! ## Section 3: Fejér Kernel Polynomial (Erdős 1961 Lemma 4) -/

/-- The Fejér kernel of order `r ≥ 1`:
`K_r(u) = 1 + 2 ∑_{k=1}^{r-1} (1 - k/r) cos(k u)`. -/
private noncomputable def fejerKernel (r : ℕ) (u : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Ico 1 r, (1 - (k : ℝ) / (r : ℝ)) * Real.cos ((k : ℝ) * u)

private lemma fejerKernel_zero {r : ℕ} (hr : 1 ≤ r) : fejerKernel r 0 = (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  simp only [fejerKernel, mul_zero, Real.cos_zero, mul_one]
  -- 1 + 2 * ∑_{k=1}^{r-1} (1 - k/r) = 1 + 2 * ((r - 1) - (r - 1)*r / (2*r)) = r
  have hsum : ∑ k ∈ Finset.Ico 1 r, ((1 : ℝ) - (k : ℝ) / (r : ℝ)) = ((r : ℝ) - 1) / 2 := by
    have hsub : ∑ k ∈ Finset.Ico 1 r, ((1 : ℝ) - (k : ℝ) / (r : ℝ)) =
        (∑ _k ∈ Finset.Ico 1 r, (1 : ℝ)) - (∑ k ∈ Finset.Ico 1 r, (k : ℝ)) / (r : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_div]
    rw [hsub]
    have h1 : ∑ _k ∈ Finset.Ico 1 r, (1 : ℝ) = (r : ℝ) - 1 := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hr, Nat.cast_one]
    have h2 : ∑ k ∈ Finset.Ico 1 r, (k : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
      have hnat : 2 * ∑ k ∈ Finset.range r, k = r * (r - 1) := by
        simpa [Nat.mul_comm] using Finset.sum_range_id_mul_two r
      have hico : ∑ k ∈ Finset.Ico 1 r, k = ∑ k ∈ Finset.range r, k := by
        have hrg : Finset.range r = insert 0 (Finset.Ico 1 r) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hrg, Finset.sum_insert (by simp), zero_add]
      have hreal : (2 : ℝ) * (∑ k ∈ Finset.Ico 1 r, (k : ℝ)) = (r : ℝ) * ((r : ℝ) - 1) := by
        have hcast : ((2 * ∑ k ∈ Finset.Ico 1 r, k : ℕ) : ℝ) = ((r * (r - 1) : ℕ) : ℝ) := by
          rw [hico, hnat]
        push_cast [Nat.cast_sub hr] at hcast
        exact hcast
      linarith
    rw [h1, h2]
    field_simp [ne_of_gt hr_pos]
    ring
  rw [hsum]; ring

private lemma fejerKernel_eq_norm_sq {r : ℕ} (hr : 1 ≤ r) (u : ℝ) :
    (r : ℝ) * fejerKernel r u =
      ‖∑ j ∈ Finset.range r, Complex.exp ((j : ℂ) * (u * Complex.I))‖ ^ 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  set S : ℂ := ∑ j ∈ Finset.range r, Complex.exp ((j : ℂ) * (u * Complex.I))
  have hnorm : ‖S‖ ^ 2 = (S * starRingEnd ℂ S).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hnorm]
  have hconj : starRingEnd ℂ S = ∑ j ∈ Finset.range r, Complex.exp (-(j : ℂ) * (u * Complex.I)) := by
    simp only [S, map_sum, ← Complex.exp_conj]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.conj_I]
  rw [hconj, Finset.sum_mul_sum]
  simp only [Complex.re_sum]
  have hterm : ∀ j₁ j₂ : ℕ,
      (Complex.exp ((j₁ : ℂ) * (u * Complex.I)) *
        Complex.exp (-(j₂ : ℂ) * (u * Complex.I))).re =
      Real.cos (((j₁ : ℝ) - (j₂ : ℝ)) * u) := by
    intro j₁ j₂
    rw [← Complex.exp_add]
    have harg : (j₁ : ℂ) * (u * Complex.I) + -(j₂ : ℂ) * (u * Complex.I) =
        ((((j₁ : ℝ) - (j₂ : ℝ)) * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  simp_rw [hterm]
  -- Split double sum into diagonal (j₁ = j₂), upper (j₁ > j₂), lower (j₁ < j₂)
  have hdouble : ∑ j₁ ∈ Finset.range r, ∑ j₂ ∈ Finset.range r,
        Real.cos (((j₁ : ℝ) - (j₂ : ℝ)) * u) =
      (r : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 r, ((r : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * u) := by
    -- Induction on r
    clear hnorm hconj hterm S hr_pos hr
    induction r with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      simp_rw [Finset.sum_range_succ]
      rw [Finset.sum_add_distrib, ih]
      -- The new terms are: j₁ = m, j₂ < m (giving cos((m - j₂) u)), j₁ < m, j₂ = m (same), and (m, m) (cos 0 = 1)
      have hsym : ∑ j₁ ∈ Finset.range m, Real.cos (((j₁ : ℝ) - (m : ℝ)) * u) =
          ∑ j₂ ∈ Finset.range m, Real.cos (((m : ℝ) - (j₂ : ℝ)) * u) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Real.cos_neg]; congr 1; ring
      rw [hsym, sub_self, zero_mul, Real.cos_zero]
      -- Reindex j₂ ∈ range m by k = m - j₂ ∈ Ico 1 (m + 1)
      have hreindex : ∑ j₂ ∈ Finset.range m, Real.cos (((m : ℝ) - (j₂ : ℝ)) * u) =
          ∑ k ∈ Finset.Ico 1 (m + 1), Real.cos ((k : ℝ) * u) := by
        refine Finset.sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
        · intro a ha b hb hab
          rw [Finset.mem_range] at ha hb; omega
        · intro k hk
          rw [Finset.mem_Ico] at hk
          exact ⟨m - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj
          rw [Finset.mem_range] at hj
          rw [Nat.cast_sub (le_of_lt hj)]
      rw [hreindex]
      -- Combine ∑_{k ∈ Ico 1 m} (m - k) cos(ku) + ∑_{k ∈ Ico 1 (m+1)} cos(ku)
      -- = ∑_{k ∈ Ico 1 (m+1)} ((m + 1) - k) cos(ku)
      have hcomb : ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * u) +
            ∑ k ∈ Finset.Ico 1 (m + 1), Real.cos ((k : ℝ) * u) =
          ∑ k ∈ Finset.Ico 1 (m + 1), (((m + 1 : ℕ) : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * u) := by
        cases m with
        | zero => simp
        | succ m' =>
          have hsplit : Finset.Ico 1 (m' + 2) = insert (m' + 1) (Finset.Ico 1 (m' + 1)) := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          have hlast : (((m' + 1 + 1 : ℕ) : ℝ) - ((m' + 1 : ℕ) : ℝ)) * Real.cos (((m' + 1 : ℕ) : ℝ) * u) =
              Real.cos (((m' + 1 : ℕ) : ℝ) * u) := by push_cast; ring
          rw [hlast]
          have hmid : ∑ k ∈ Finset.Ico 1 (m' + 1),
              (((m' + 1 : ℕ) : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * u) +
              ∑ k ∈ Finset.Ico 1 (m' + 1), Real.cos ((k : ℝ) * u) =
              ∑ k ∈ Finset.Ico 1 (m' + 1),
              ((((m' + 1 + 1 : ℕ) : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * u)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            push_cast; ring
          linarith
      push_cast at hcomb ⊢
      linarith
  rw [hdouble]
  simp only [fejerKernel]
  rw [mul_add, mul_one, ← mul_assoc, mul_comm (r : ℝ) 2, mul_assoc, Finset.mul_sum]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp [ne_of_gt hr_pos]

private lemma fejerKernel_nonneg {r : ℕ} (hr : 1 ≤ r) (u : ℝ) : 0 ≤ fejerKernel r u := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have h := fejerKernel_eq_norm_sq hr u
  have hnn : 0 ≤ (r : ℝ) * fejerKernel r u := by rw [h]; positivity
  exact nonneg_of_mul_nonneg_right hnn hr_pos

private lemma fejerKernel_le_inv_sin_sq {r : ℕ} (hr : 1 ≤ r) {u : ℝ} (hsin : Real.sin (u / 2) ≠ 0) :
    fejerKernel r u ≤ 1 / ((r : ℝ) * (Real.sin (u / 2)) ^ 2) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  set z : ℂ := Complex.exp (u * Complex.I)
  have hz_ne : z ≠ 1 := by
    intro h1
    have hre : z.re = 1 := by rw [h1]; simp
    have hcos : Real.cos u = 1 := by
      simpa [z, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using hre
    have hsin2 : (Real.sin (u / 2)) ^ 2 = (1 - Real.cos u) / 2 := by
      have := Real.cos_two_mul (u / 2)
      have h2 : 2 * (u / 2) = u := by ring
      rw [h2] at this
      have hsc := Real.sin_sq_add_cos_sq (u / 2)
      nlinarith
    rw [hcos] at hsin2
    have : Real.sin (u / 2) = 0 := by nlinarith
    exact hsin this
  have hgeom : ∑ j ∈ Finset.range r, Complex.exp ((j : ℂ) * (u * Complex.I)) =
      (z ^ r - 1) / (z - 1) := by
    have hpow : ∀ j : ℕ, Complex.exp ((j : ℂ) * (u * Complex.I)) = z ^ j := by
      intro j; simp only [z, ← Complex.exp_nat_mul]
    simp_rw [hpow]
    exact geom_sum_eq hz_ne r
  have hnorm_num : ‖z ^ r - 1‖ ≤ 2 := by
    calc ‖z ^ r - 1‖ ≤ ‖z ^ r‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ r + 1 := by rw [norm_pow, norm_one]
      _ = 1 ^ r + 1 := by rw [Complex.norm_exp_ofReal_mul_I]
      _ = 2 := by norm_num
  have hnorm_den : ‖z - 1‖ ^ 2 = 4 * (Real.sin (u / 2)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [z, Complex.exp_mul_I, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    have hsc := Real.sin_sq_add_cos_sq u
    have hhalf := Real.cos_two_mul (u / 2)
    have h2 : 2 * (u / 2) = u := by ring
    rw [h2] at hhalf
    have hsc2 := Real.sin_sq_add_cos_sq (u / 2)
    nlinarith
  have hsq : ‖∑ j ∈ Finset.range r, Complex.exp ((j : ℂ) * (u * Complex.I))‖ ^ 2 ≤
      1 / (Real.sin (u / 2)) ^ 2 := by
    rw [hgeom, norm_div, div_pow, hnorm_den]
    have hsin2_pos : 0 < (Real.sin (u / 2)) ^ 2 := sq_pos_of_ne_zero hsin
    rw [div_le_div_iff₀ (by positivity) hsin2_pos]
    have hsq4 : ‖z ^ r - 1‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (z ^ r - 1)]
    nlinarith
  have hmul := fejerKernel_eq_norm_sq hr u
  rw [le_div_iff₀ (by positivity)]
  have hsin2_pos : 0 < (Real.sin (u / 2)) ^ 2 := sq_pos_of_ne_zero hsin
  have h1 : (r : ℝ) * fejerKernel r u ≤ 1 / (Real.sin (u / 2)) ^ 2 := by rw [hmul]; exact hsq
  have h2 := (le_div_iff₀ hsin2_pos).mp h1
  nlinarith

/-- Symmetrized Fejér algebraic polynomial `F_r(X)` centered at `cos α₀` (Erdős 1961 Lemma 4):
`deg F_r < r`, `F_r(cos α₀) = 1`, `0 ≤ F_r(cos θ) ≤ 2 π² / (r² (θ - α₀)²)` for all `θ, α₀ ∈ [0, π]`. -/
private lemma exists_fejer_poly {r : ℕ} (hr : 1 ≤ r) {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Icc (0 : ℝ) Real.pi) :
    ∃ F : Polynomial ℝ, F.natDegree < r ∧
      F.eval (Real.cos α₀) = 1 ∧
      (∀ θ : ℝ, 0 ≤ F.eval (Real.cos θ)) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, θ ≠ α₀ →
        F.eval (Real.cos θ) ≤ 2 * Real.pi ^ 2 / ((r : ℝ) ^ 2 * (θ - α₀) ^ 2)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  set denom : ℝ := fejerKernel r 0 + fejerKernel r (2 * α₀)
  have hdenom_ge : (r : ℝ) ≤ denom := by
    simp only [denom]
    linarith [fejerKernel_zero hr, fejerKernel_nonneg hr (2 * α₀)]
  have hdenom_pos : 0 < denom := lt_of_lt_of_le hr_pos hdenom_ge
  let Praw : Polynomial ℝ :=
    Polynomial.C 2 +
      Polynomial.C 4 * ∑ k ∈ Finset.Ico 1 r,
        Polynomial.C ((1 - (k : ℝ) / (r : ℝ)) * Real.cos ((k : ℝ) * α₀)) *
          Polynomial.Chebyshev.T ℝ k
  let F : Polynomial ℝ := Polynomial.C (1 / denom) * Praw
  have heval : ∀ θ : ℝ, F.eval (Real.cos θ) =
      (fejerKernel r (θ - α₀) + fejerKernel r (θ + α₀)) / denom := by
    intro θ
    have hP : Praw.eval (Real.cos θ) = fejerKernel r (θ - α₀) + fejerKernel r (θ + α₀) := by
      simp only [Praw, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
      simp only [fejerKernel]
      have hsum_add : 2 * ∑ k ∈ Finset.Ico 1 r, (1 - (k : ℝ) / (r : ℝ)) * Real.cos ((k : ℝ) * (θ - α₀)) +
          2 * ∑ k ∈ Finset.Ico 1 r, (1 - (k : ℝ) / (r : ℝ)) * Real.cos ((k : ℝ) * (θ + α₀)) =
          4 * ∑ k ∈ Finset.Ico 1 r, (1 - (k : ℝ) / (r : ℝ)) * Real.cos ((k : ℝ) * α₀) * Real.cos ((k : ℝ) * θ) := by
        rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : (k : ℝ) * (θ - α₀) = (k : ℝ) * θ - (k : ℝ) * α₀ := by ring
        have h2 : (k : ℝ) * (θ + α₀) = (k : ℝ) * θ + (k : ℝ) * α₀ := by ring
        rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
      linarith
    simp only [F, Polynomial.eval_mul, Polynomial.eval_C, hP, one_div, inv_mul_eq_div]
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · -- natDegree F < r
    have hPraw_deg : Praw.natDegree < r := by
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
      · simp; omega
      · refine lt_of_le_of_lt (Polynomial.natDegree_mul_le) ?_
        rw [Polynomial.natDegree_C, zero_add]
        by_cases hsum0 : (∑ k ∈ Finset.Ico 1 r,
            Polynomial.C ((1 - (k : ℝ) / (r : ℝ)) * Real.cos ((k : ℝ) * α₀)) *
              Polynomial.Chebyshev.T ℝ k) = 0
        · rw [hsum0, Polynomial.natDegree_zero]; omega
        · have hle := Polynomial.natDegree_sum_le (Finset.Ico 1 r) (fun k =>
              Polynomial.C ((1 - (k : ℝ) / (r : ℝ)) * Real.cos ((k : ℝ) * α₀)) *
                Polynomial.Chebyshev.T ℝ k)
          refine lt_of_le_of_lt hle ?_
          rw [Finset.fold_max_lt]
          refine ⟨by omega, fun k hk => ?_⟩
          have hkr : k < r := (Finset.mem_Ico.mp hk).2
          refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, zero_add]
          have hdegT : (Polynomial.Chebyshev.T ℝ (k : ℤ)).natDegree ≤ k := by
            have hT := Polynomial.Chebyshev.natDegree_T ℝ (k : ℤ)
            rw [hT]; simp
          exact lt_of_le_of_lt hdegT hkr
    exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le (1 / denom) Praw) hPraw_deg
  · -- F.eval (cos α₀) = 1
    rw [heval α₀, sub_self, show α₀ + α₀ = 2 * α₀ by ring]
    exact div_self (ne_of_gt hdenom_pos)
  · -- 0 ≤ F.eval (cos θ)
    intro θ
    rw [heval θ]
    exact div_nonneg (add_nonneg (fejerKernel_nonneg hr _) (fejerKernel_nonneg hr _)) (le_of_lt hdenom_pos)
  · -- Upper bound for θ ∈ [0, π], θ ≠ α₀
    intro θ hθ hne
    rw [heval θ]
    have hdiff_pos : 0 < |θ - α₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hdiff_le_pi : |θ - α₀| ≤ Real.pi := by
      rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, hα₀.1, hα₀.2]
    -- Bound 1: |sin((θ - α₀)/2)| ≥ |θ - α₀| / π
    have hsin1 : |θ - α₀| / Real.pi ≤ |Real.sin ((θ - α₀) / 2)| := by
      have h1 : |Real.sin ((θ - α₀) / 2)| = Real.sin (|θ - α₀| / 2) := by
        rcases le_or_gt 0 (θ - α₀) with hge | hlt
        · rw [abs_of_nonneg hge, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonneg hge]))]
        · rw [abs_of_neg hlt, neg_div, Real.sin_neg]
          have hle0 : Real.sin ((θ - α₀) / 2) ≤ 0 := by
            have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (show (0 : ℝ) ≤ (α₀ - θ) / 2 by linarith)
              (by linarith [abs_of_neg hlt])
            have hneg : (θ - α₀) / 2 = -((α₀ - θ) / 2) := by ring
            rw [hneg, Real.sin_neg]; linarith
          exact abs_of_nonpos hle0
      rw [h1]
      have hmul := Real.mul_le_sin (by positivity : (0 : ℝ) ≤ |θ - α₀| / 2) (by linarith)
      linarith [show 2 / Real.pi * (|θ - α₀| / 2) = |θ - α₀| / Real.pi by ring]
    -- Bound 2: |sin((θ + α₀)/2)| ≥ |θ - α₀| / π
    have hsin2 : |θ - α₀| / Real.pi ≤ |Real.sin ((θ + α₀) / 2)| := by
      have hnn : 0 ≤ Real.sin ((θ + α₀) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1, hα₀.1]) (by linarith [hθ.2, hα₀.2])
      rw [abs_of_nonneg hnn]
      by_cases hsum : θ + α₀ ≤ Real.pi
      · have hmul := Real.mul_le_sin (by linarith [hθ.1, hα₀.1] : (0 : ℝ) ≤ (θ + α₀) / 2) (by linarith)
        have habs_le : |θ - α₀| ≤ θ + α₀ := by rw [abs_le]; constructor <;> linarith [hθ.1, hα₀.1]
        have hstep : |θ - α₀| / Real.pi ≤ (θ + α₀) / Real.pi := by gcongr
        linarith [show 2 / Real.pi * ((θ + α₀) / 2) = (θ + α₀) / Real.pi by ring]
      · rw [← Real.sin_pi_sub]
        have hmul := Real.mul_le_sin (by linarith [hθ.2, hα₀.2] : (0 : ℝ) ≤ Real.pi - (θ + α₀) / 2) (by linarith)
        have habs_le : |θ - α₀| ≤ 2 * Real.pi - (θ + α₀) := by
          rw [abs_le]; constructor <;> linarith [hθ.2, hα₀.2]
        have hstep : |θ - α₀| / Real.pi ≤ (2 * Real.pi - (θ + α₀)) / Real.pi := by gcongr
        linarith [show 2 / Real.pi * (Real.pi - (θ + α₀) / 2) = (2 * Real.pi - (θ + α₀)) / Real.pi by ring]
    have hlb_pos : 0 < |θ - α₀| / Real.pi := div_pos hdiff_pos Real.pi_pos
    have hsin1_ne : Real.sin ((θ - α₀) / 2) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hsin1; linarith
    have hsin2_ne : Real.sin ((θ + α₀) / 2) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hsin2; linarith
    have hk1 : fejerKernel r (θ - α₀) ≤ Real.pi ^ 2 / ((r : ℝ) * (θ - α₀) ^ 2) := by
      have h := fejerKernel_le_inv_sin_sq hr hsin1_ne
      have hsq : (|θ - α₀| / Real.pi) ^ 2 ≤ (Real.sin ((θ - α₀) / 2)) ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (Real.sin ((θ - α₀) / 2))]) hsin1
      have hsq' : (θ - α₀) ^ 2 / Real.pi ^ 2 ≤ (Real.sin ((θ - α₀) / 2)) ^ 2 := by
        simpa [div_pow, sq_abs] using hsq
      have hsin2_pos : 0 < (Real.sin ((θ - α₀) / 2)) ^ 2 := sq_pos_of_ne_zero hsin1_ne
      calc fejerKernel r (θ - α₀) ≤ 1 / ((r : ℝ) * (Real.sin ((θ - α₀) / 2)) ^ 2) := h
        _ ≤ 1 / ((r : ℝ) * ((θ - α₀) ^ 2 / Real.pi ^ 2)) := by
          gcongr
        _ = Real.pi ^ 2 / ((r : ℝ) * (θ - α₀) ^ 2) := by
          field_simp [ne_of_gt hr_pos, ne_of_gt Real.pi_pos, sub_ne_zero.mpr hne]
    have hk2 : fejerKernel r (θ + α₀) ≤ Real.pi ^ 2 / ((r : ℝ) * (θ - α₀) ^ 2) := by
      have h := fejerKernel_le_inv_sin_sq hr hsin2_ne
      have hsq : (|θ - α₀| / Real.pi) ^ 2 ≤ (Real.sin ((θ + α₀) / 2)) ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (Real.sin ((θ + α₀) / 2))]) hsin2
      have hsq' : (θ - α₀) ^ 2 / Real.pi ^ 2 ≤ (Real.sin ((θ + α₀) / 2)) ^ 2 := by
        simpa [div_pow, sq_abs] using hsq
      have hsin2_pos : 0 < (Real.sin ((θ + α₀) / 2)) ^ 2 := sq_pos_of_ne_zero hsin2_ne
      calc fejerKernel r (θ + α₀) ≤ 1 / ((r : ℝ) * (Real.sin ((θ + α₀) / 2)) ^ 2) := h
        _ ≤ 1 / ((r : ℝ) * ((θ - α₀) ^ 2 / Real.pi ^ 2)) := by
          gcongr
        _ = Real.pi ^ 2 / ((r : ℝ) * (θ - α₀) ^ 2) := by
          field_simp [ne_of_gt hr_pos, ne_of_gt Real.pi_pos, sub_ne_zero.mpr hne]
    calc (fejerKernel r (θ - α₀) + fejerKernel r (θ + α₀)) / denom
        ≤ (Real.pi ^ 2 / ((r : ℝ) * (θ - α₀) ^ 2) + Real.pi ^ 2 / ((r : ℝ) * (θ - α₀) ^ 2)) / (r : ℝ) := by
          gcongr
      _ = 2 * Real.pi ^ 2 / ((r : ℝ) ^ 2 * (θ - α₀) ^ 2) := by
          field_simp [ne_of_gt hr_pos, sub_ne_zero.mpr hne]
          norm_num

/-! ## Section 4: Cotangent Bounds, Abel Summation, and Erdős Lemmas 1–3 -/

/-- For `u ≥ 0`, `1 - u ≤ Real.cos u`. -/
private lemma one_sub_le_cos {u : ℝ} (hu : 0 ≤ u) : 1 - u ≤ Real.cos u := by
  by_cases h0 : u = 0
  · subst h0; simp
  have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm h0)
  let g : ℝ → ℝ := fun t => Real.cos t + t
  have hdiff : Differentiable ℝ g := Real.differentiable_cos.add differentiable_id
  obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope g hu_pos hdiff.continuous.continuousOn hdiff.differentiableOn
  have hdg : deriv g c = -Real.sin c + 1 := by
    have h1 : HasDerivAt g (-Real.sin c + 1) c := (Real.hasDerivAt_cos c).add (hasDerivAt_id c)
    exact h1.deriv
  have hnn : 0 ≤ deriv g c := by rw [hdg]; linarith [Real.sin_le_one c]
  rw [hc, div_nonneg_iff] at hnn
  have hnum : 0 ≤ g u - g 0 := by
    rcases hnn with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · linarith
  simp only [g, Real.cos_zero, add_zero] at hnum
  linarith

/-- For `u ∈ (0, π/2]`, `1 / u - 1 ≤ Real.cos u / Real.sin u`. -/
private lemma inv_sub_one_le_cot {u : ℝ} (hu_pos : 0 < u) (hu_le : u ≤ Real.pi / 2) :
    1 / u - 1 ≤ Real.cos u / Real.sin u := by
  have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos])
  rw [show 1 / u - 1 = (1 - u) / u by field_simp [ne_of_gt hu_pos]]
  rw [div_le_div_iff₀ hu_pos hsin_pos]
  by_cases h1 : u ≤ 1
  · calc (1 - u) * Real.sin u ≤ (1 - u) * u := by
          gcongr; exact Real.sin_le (le_of_lt hu_pos)
      _ = u * (1 - u) := by ring
      _ ≤ u * Real.cos u := by gcongr; exact one_sub_le_cos (le_of_lt hu_pos)
      _ = Real.cos u * u := by ring
  · have hcos_nn : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hu_le⟩
    have hlhs : (1 - u) * Real.sin u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hsin_pos)
    have hrhs : 0 ≤ Real.cos u * u := mul_nonneg hcos_nn (le_of_lt hu_pos)
    linarith

/-- For `u ∈ (0, π/2]`, `Real.cos u / Real.sin u ≤ 1 / u`. -/
private lemma cot_le_inv {u : ℝ} (hu_pos : 0 < u) (hu_le : u ≤ Real.pi / 2) :
    Real.cos u / Real.sin u ≤ 1 / u := by
  have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos])
  rw [div_le_div_iff₀ hsin_pos hu_pos, one_mul]
  let g : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
  have hdiff : Differentiable ℝ g :=
    Real.differentiable_sin.sub (differentiable_id.mul Real.differentiable_cos)
  obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_slope g hu_pos hdiff.continuous.continuousOn hdiff.differentiableOn
  have hdg : deriv g c = c * Real.sin c := by
    have h1 : HasDerivAt g (Real.cos c - (1 * Real.cos c + c * (-Real.sin c))) c :=
      (Real.hasDerivAt_sin c).sub ((hasDerivAt_id c).mul (Real.hasDerivAt_cos c))
    rw [h1.deriv]; ring
  have hsin_c : 0 ≤ Real.sin c :=
    Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hc_mem.1) (by linarith [hc_mem.2])
  have hnn : 0 ≤ deriv g c := by rw [hdg]; exact mul_nonneg (le_of_lt hc_mem.1) hsin_c
  rw [hc, div_nonneg_iff] at hnn
  have hnum : 0 ≤ g u - g 0 := by
    rcases hnn with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · linarith
  simp only [g, Real.sin_zero, zero_mul, sub_self] at hnum
  linarith

/-- Exact cotangent decomposition:
`sin φ / (cos θ₀ - cos φ) = (cot((φ - θ₀)/2) + cot((φ + θ₀)/2)) / 2`. -/
private lemma sin_div_cos_sub_eq_cot {θ₀ φ : ℝ}
    (h1 : Real.sin ((φ - θ₀) / 2) ≠ 0) (h2 : Real.sin ((φ + θ₀) / 2) ≠ 0) :
    Real.sin φ / (Real.cos θ₀ - Real.cos φ) =
      (Real.cos ((φ - θ₀) / 2) / Real.sin ((φ - θ₀) / 2) +
       Real.cos ((φ + θ₀) / 2) / Real.sin ((φ + θ₀) / 2)) / 2 := by
  have hnum : Real.sin φ =
      Real.sin ((φ - θ₀) / 2) * Real.cos ((φ + θ₀) / 2) +
      Real.cos ((φ - θ₀) / 2) * Real.sin ((φ + θ₀) / 2) := by
    rw [← Real.sin_add]; congr 1; ring
  have hden : Real.cos θ₀ - Real.cos φ =
      2 * Real.sin ((φ - θ₀) / 2) * Real.sin ((φ + θ₀) / 2) := by
    have hcos1 := Real.cos_sub ((φ + θ₀) / 2) ((φ - θ₀) / 2)
    have hcos2 := Real.cos_add ((φ + θ₀) / 2) ((φ - θ₀) / 2)
    have ha : (φ + θ₀) / 2 - (φ - θ₀) / 2 = θ₀ := by ring
    have hb : (φ + θ₀) / 2 + (φ - θ₀) / 2 = φ := by ring
    rw [ha] at hcos1; rw [hb] at hcos2
    linarith
  rw [hnum, hden]
  field_simp [h1, h2]
  ring

/-- Right-side kernel lower bound for `θ₀ ∈ [0, π/2]` and `φ ∈ (θ₀, π]`:
`1 / (φ - θ₀) + 1 / (φ + θ₀) - 2 ≤ sin φ / (cos θ₀ - cos φ)`. -/
private lemma sin_div_cos_sub_ge_right {θ₀ φ : ℝ} (hθ₀_lo : 0 ≤ θ₀) (hθ₀_hi : θ₀ ≤ Real.pi / 2)
    (hφ_gt : θ₀ < φ) (hφ_le : φ ≤ Real.pi) :
    1 / (φ - θ₀) + 1 / (φ + θ₀) - 2 ≤ Real.sin φ / (Real.cos θ₀ - Real.cos φ) := by
  have h1_pos : 0 < (φ - θ₀) / 2 := by linarith
  have h1_le : (φ - θ₀) / 2 ≤ Real.pi / 2 := by linarith
  have hsin1 : Real.sin ((φ - θ₀) / 2) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h1_pos (by linarith))
  have h2_pos : 0 < (φ + θ₀) / 2 := by linarith
  have h2_lt : (φ + θ₀) / 2 < Real.pi := by linarith [Real.pi_pos]
  have hsin2 : Real.sin ((φ + θ₀) / 2) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h2_pos h2_lt)
  rw [sin_div_cos_sub_eq_cot hsin1 hsin2]
  have hcot1 : 2 / (φ - θ₀) - 1 ≤ Real.cos ((φ - θ₀) / 2) / Real.sin ((φ - θ₀) / 2) := by
    have h := inv_sub_one_le_cot h1_pos h1_le
    have hdiv : 1 / ((φ - θ₀) / 2) = 2 / (φ - θ₀) := by field_simp [show φ - θ₀ ≠ 0 by linarith]
    linarith
  have hcot2 : 2 / (φ + θ₀) - 3 ≤ Real.cos ((φ + θ₀) / 2) / Real.sin ((φ + θ₀) / 2) := by
    by_cases hle : (φ + θ₀) / 2 ≤ Real.pi / 2
    · have h := inv_sub_one_le_cot h2_pos hle
      have hdiv : 1 / ((φ + θ₀) / 2) = 2 / (φ + θ₀) := by field_simp [show φ + θ₀ ≠ 0 by linarith]
      linarith
    · -- π/2 < (φ + θ₀)/2 ≤ 3π/4, so u' = π - (φ + θ₀)/2 ∈ [π/4, π/2)
      set u' : ℝ := Real.pi - (φ + θ₀) / 2
      have hu'_ge : Real.pi / 4 ≤ u' := by simp only [u']; linarith
      have hu'_pos : 0 < u' := by linarith [Real.pi_pos]
      have hu'_le : u' ≤ Real.pi / 2 := by simp only [u']; linarith
      have hcot_neg : Real.cos ((φ + θ₀) / 2) / Real.sin ((φ + θ₀) / 2) = -(Real.cos u' / Real.sin u') := by
        have heq : (φ + θ₀) / 2 = Real.pi - u' := by simp only [u']; ring
        rw [heq, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]
      rw [hcot_neg]
      have hub : Real.cos u' / Real.sin u' ≤ 1 / u' := cot_le_inv hu'_pos hu'_le
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h1u : 1 / u' ≤ 4 / Real.pi := by
        rw [div_le_div_iff₀ hu'_pos Real.pi_pos]; linarith
      have h4pi : 4 / Real.pi < 2 := by
        rw [div_lt_iff₀ Real.pi_pos]; linarith
      have h2phi : 2 / (φ + θ₀) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      linarith
  have hhalf : (2 / (φ - θ₀) - 1 + (2 / (φ + θ₀) - 3)) / 2 = 1 / (φ - θ₀) + 1 / (φ + θ₀) - 2 := by ring
  linarith

/-- Left-side kernel lower bound for `θ₀ ∈ [0, π/2]` and `φ ∈ [0, θ₀)`:
`1 / (θ₀ - φ) - 1 / (θ₀ + φ) - 1 ≤ sin φ / (cos φ - cos θ₀)`. -/
private lemma sin_div_cos_sub_ge_left {θ₀ φ : ℝ} (hθ₀_hi : θ₀ ≤ Real.pi / 2)
    (hφ_lo : 0 ≤ φ) (hφ_lt : φ < θ₀) :
    1 / (θ₀ - φ) - 1 / (θ₀ + φ) - 1 ≤ Real.sin φ / (Real.cos φ - Real.cos θ₀) := by
  have h1_pos : 0 < (θ₀ - φ) / 2 := by linarith
  have h1_le : (θ₀ - φ) / 2 ≤ Real.pi / 2 := by linarith
  have hsin1 : Real.sin ((θ₀ - φ) / 2) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h1_pos (by linarith))
  have h2_pos : 0 < (θ₀ + φ) / 2 := by linarith
  have h2_le : (θ₀ + φ) / 2 ≤ Real.pi / 2 := by linarith
  have hsin2 : Real.sin ((θ₀ + φ) / 2) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h2_pos (by linarith [Real.pi_pos]))
  have hdecomp : Real.sin φ / (Real.cos φ - Real.cos θ₀) =
      (Real.cos ((θ₀ - φ) / 2) / Real.sin ((θ₀ - φ) / 2) -
       Real.cos ((θ₀ + φ) / 2) / Real.sin ((θ₀ + φ) / 2)) / 2 := by
    have h1' : Real.sin ((φ - θ₀) / 2) ≠ 0 := by
      have : (φ - θ₀) / 2 = -((θ₀ - φ) / 2) := by ring
      rw [this, Real.sin_neg]; exact neg_ne_zero.mpr hsin1
    have h2' : Real.sin ((φ + θ₀) / 2) ≠ 0 := by
      rw [show (φ + θ₀) / 2 = (θ₀ + φ) / 2 by ring]; exact hsin2
    have h := sin_div_cos_sub_eq_cot h1' h2'
    have hneg : Real.sin φ / (Real.cos φ - Real.cos θ₀) = -(Real.sin φ / (Real.cos θ₀ - Real.cos φ)) := by
      rw [← div_neg]; congr 1; ring
    rw [hneg, h, show (φ - θ₀) / 2 = -((θ₀ - φ) / 2) by ring, Real.cos_neg, Real.sin_neg,
      show (φ + θ₀) / 2 = (θ₀ + φ) / 2 by ring]
    ring
  rw [hdecomp]
  have hcot1 : 2 / (θ₀ - φ) - 1 ≤ Real.cos ((θ₀ - φ) / 2) / Real.sin ((θ₀ - φ) / 2) := by
    have h := inv_sub_one_le_cot h1_pos h1_le
    have hdiv : 1 / ((θ₀ - φ) / 2) = 2 / (θ₀ - φ) := by field_simp [show θ₀ - φ ≠ 0 by linarith]
    linarith
  have hcot2 : Real.cos ((θ₀ + φ) / 2) / Real.sin ((θ₀ + φ) / 2) ≤ 2 / (θ₀ + φ) := by
    have h := cot_le_inv h2_pos h2_le
    have hdiv : 1 / ((θ₀ + φ) / 2) = 2 / (θ₀ + φ) := by field_simp [show θ₀ + φ ≠ 0 by linarith]
    linarith
  have hhalf : (2 / (θ₀ - φ) - 1 - 2 / (θ₀ + φ)) / 2 = 1 / (θ₀ - φ) - 1 / (θ₀ + φ) - 1 / 2 := by ring
  linarith

/-- Erdős Lemma 1: for `x₀` maximizing `|nodalPoly x|` on `[-1, 1]` and any node `x k = cos θ_k`,
`max (sin θ_k) (1 / (2 * n)) / (n * |x₀ - x k|) ≤ |(Lagrange.basis univ x k).eval x₀|`. -/
private lemma lagrange_basis_lower_bound {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : IsNodeSet x)
    {x₀ : ℝ} (_hx₀_mem : x₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hmax : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |(nodalPoly x).eval t| ≤ |(nodalPoly x).eval x₀|)
    (k : Fin n) :
    max (Real.sin (Real.arccos (x k))) (1 / (2 * (n : ℝ))) / ((n : ℝ) * |x₀ - x k|) ≤
      |(Lagrange.basis Finset.univ x k).eval x₀| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- M = |(nodalPoly x).eval x₀| > 0 since nodalPoly x is monic of degree n ≥ 1
  have hM_pos : 0 < |(nodalPoly x).eval x₀| := by
    by_contra hle
    push Not at hle
    have hM0 : |(nodalPoly x).eval x₀| = 0 := le_antisymm hle (abs_nonneg _)
    have hzero : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (nodalPoly x).eval t = 0 := by
      intro t ht
      have := hmax t ht
      rw [hM0] at this
      exact abs_nonpos_iff.mp this
    -- An infinite set [-1, 1] of roots contradicts nodalPoly x ≠ 0
    have hne : nodalPoly x ≠ 0 := (nodalPoly_monic x).ne_zero
    have hinf : Set.Infinite {t : ℝ | t ∈ Set.Icc (-1 : ℝ) 1} :=
      Set.Icc_infinite (by norm_num)
    have hsub : {t : ℝ | t ∈ Set.Icc (-1 : ℝ) 1} ⊆ (nodalPoly x).roots.toFinset := by
      intro t ht
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact hzero t ht
    exact hinf (Set.Finite.subset (Finset.finite_toSet _) hsub)
  have hx₀_ne : x₀ ≠ x k := by
    intro heq
    have hroot : (nodalPoly x).eval (x k) = 0 := by
      rw [nodalPoly_eval]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
    rw [heq, hroot, abs_zero] at hM_pos
    exact lt_irrefl 0 hM_pos
  have hbm := poly_bernstein_markov hn (nodalPoly x) (le_of_eq (nodalPoly_natDegree x))
    (le_of_lt hM_pos) hmax (θ := Real.arccos (x k))
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  rw [Real.cos_arccos (hx.2 k).1 (hx.2 k).2] at hbm
  have hderiv_ne : (nodalPoly x).derivative.eval (x k) ≠ 0 := by
    intro h0
    rw [nodalPoly_deriv_eval] at h0
    rcases Finset.prod_eq_zero_iff.mp h0 with ⟨j, hj, hkj⟩
    have hne_jk : j ≠ k := (Finset.mem_erase.mp hj).1
    exact hne_jk (hx.1.injective (sub_eq_zero.mp hkj).symm)
  have heq := lagrange_basis_eval_eq_nodal x k hx₀_ne
  rw [heq, abs_div, abs_mul]
  have hderiv_pos : 0 < |(nodalPoly x).derivative.eval (x k)| := abs_pos.mpr hderiv_ne
  have hdiff_pos : 0 < |x₀ - x k| := abs_pos.mpr (sub_ne_zero.mpr hx₀_ne)
  rw [div_le_div_iff₀ (mul_pos hn_pos hdiff_pos) (mul_pos hderiv_pos hdiff_pos)]
  rw [max_mul_of_nonneg _ _ (le_of_lt (mul_pos hderiv_pos hdiff_pos))]
  refine max_le ?_ ?_
  · have h1 := hbm.1
    nlinarith [hdiff_pos]
  · have h2 := hbm.2
    have hmul : 1 / (2 * (n : ℝ)) * |(nodalPoly x).derivative.eval (x k)| ≤
        (n : ℝ) * |(nodalPoly x).eval x₀| := by
      have : (2 * (n : ℝ)) * (1 / (2 * (n : ℝ)) * |(nodalPoly x).derivative.eval (x k)|) =
          |(nodalPoly x).derivative.eval (x k)| := by field_simp [ne_of_gt hn_pos]
      nlinarith
    nlinarith [hdiff_pos]

/-- Discrete Abel summation lower bound on shells `((j - 1) * δ, j * δ]`:
for any antitone nonnegative kernel `g` on `(0, ∞)`, finite index set `S`, `u : ι → ℝ`,
and `K ≥ 1`, `δ > 0`:
`∑_{k ∈ S, 0 < u k ≤ K * δ} g (u k) ≥ N(K) * g(K * δ) + ∑_{j=1}^{K-1} N(j) * (g(j * δ) - g((j+1) * δ))`,
where `N(j) = #{k ∈ S | 0 < u k ≤ j * δ}`. -/
private lemma abel_shell_lower_bound {ι : Type*} [DecidableEq ι] (S : Finset ι) (u : ι → ℝ)
    {g : ℝ → ℝ} (hg_anti : ∀ a b, 0 < a → a ≤ b → g b ≤ g a)
    {δ : ℝ} (hδ : 0 < δ) (K : ℕ) (hK : 1 ≤ K) :
    ((S.filter fun k => 0 < u k ∧ u k ≤ (K : ℝ) * δ).card : ℝ) * g ((K : ℝ) * δ) +
      ∑ j ∈ Finset.Ico 1 K,
        ((S.filter fun k => 0 < u k ∧ u k ≤ (j : ℝ) * δ).card : ℝ) *
          (g ((j : ℝ) * δ) - g (((j + 1 : ℕ) : ℝ) * δ)) ≤
    ∑ k ∈ S.filter (fun k => 0 < u k ∧ u k ≤ (K : ℝ) * δ), g (u k) := by
  let N : ℕ → ℝ := fun j => ((S.filter fun k => 0 < u k ∧ u k ≤ (j : ℝ) * δ).card : ℝ)
  -- Express RHS as sum over shells j = 1..K of ∑_{((j-1)δ, jδ]} g(u k)
  have hshell : ∀ j : ℕ, 1 ≤ j →
      (N j - N (j - 1)) * g ((j : ℝ) * δ) ≤
      ∑ k ∈ S.filter (fun k => ((j - 1 : ℕ) : ℝ) * δ < u k ∧ u k ≤ (j : ℝ) * δ), g (u k) := by
    intro j hj
    have hcard : N j - N (j - 1) =
        ((S.filter fun k => ((j - 1 : ℕ) : ℝ) * δ < u k ∧ u k ≤ (j : ℝ) * δ).card : ℝ) := by
      have hsub : S.filter (fun k => 0 < u k ∧ u k ≤ ((j - 1 : ℕ) : ℝ) * δ) ⊆
          S.filter (fun k => 0 < u k ∧ u k ≤ (j : ℝ) * δ) := by
        intro k hk
        simp only [Finset.mem_filter] at hk ⊢
        refine ⟨hk.1, hk.2.1, le_trans hk.2.2 ?_⟩
        have : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
        gcongr
      have hsdiff : (S.filter fun k => 0 < u k ∧ u k ≤ (j : ℝ) * δ) \
          (S.filter fun k => 0 < u k ∧ u k ≤ ((j - 1 : ℕ) : ℝ) * δ) =
          S.filter (fun k => ((j - 1 : ℕ) : ℝ) * δ < u k ∧ u k ≤ (j : ℝ) * δ) := by
        ext k
        simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, not_le]
        constructor
        · rintro ⟨⟨hkS, hpos, hle⟩, hnot⟩
          exact ⟨hkS, hnot hkS hpos, hle⟩
        · rintro ⟨hkS, hgt, hle⟩
          have hnn : (0 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) * δ := by positivity
          exact ⟨⟨hkS, lt_of_le_of_lt hnn hgt, hle⟩, fun _ _ => hgt⟩
      have hcard_nat := Finset.card_sdiff_of_subset hsub
      rw [hsdiff] at hcard_nat
      have hle_card := Finset.card_le_card hsub
      simp only [N]
      rw [← Nat.cast_sub hle_card, hcard_nat]
    rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k hk => ?_
    simp only [Finset.mem_filter] at hk
    have hnn : (0 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) * δ := by positivity
    exact hg_anti (u k) ((j : ℝ) * δ) (lt_of_le_of_lt hnn hk.2.1) hk.2.2
  -- Partition (0, K * δ] into disjoint shells j ∈ Ico 1 (K + 1)
  have hpart : ∑ k ∈ S.filter (fun k => 0 < u k ∧ u k ≤ (K : ℝ) * δ), g (u k) =
      ∑ j ∈ Finset.Ico 1 (K + 1),
        ∑ k ∈ S.filter (fun k => ((j - 1 : ℕ) : ℝ) * δ < u k ∧ u k ≤ (j : ℝ) * δ), g (u k) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico]
      constructor
      · rintro ⟨hkS, hpos, hle⟩
        let j : ℕ := Nat.ceil (u k / δ)
        have hj_pos : 1 ≤ j := by
          have : 0 < u k / δ := div_pos hpos hδ
          exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr this))
        have hj_le : j ≤ K := Nat.ceil_le.mpr ((div_le_iff₀ hδ).mpr hle)
        refine ⟨j, ⟨hj_pos, by omega⟩, hkS, ?_, ?_⟩
        · have hlt : ((j - 1 : ℕ) : ℝ) < u k / δ := by
            have := Nat.lt_ceil.mp (show j - 1 < j by omega)
            exact this
          exact (lt_div_iff₀ hδ).mp hlt
        · exact (div_le_iff₀ hδ).mp (Nat.le_ceil _)
      · rintro ⟨j, ⟨hj1, hj2⟩, hkS, hgt, hle⟩
        have hnn : (0 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) * δ := by positivity
        have hjK : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show j ≤ K by omega)
        exact ⟨hkS, lt_of_le_of_lt hnn hgt, le_trans hle (by gcongr)⟩
    · intro j₁ hj₁ j₂ hj₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      simp only [Finset.mem_filter] at hk₁ hk₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (j₁ : ℝ) ≤ ((j₂ - 1 : ℕ) : ℝ) := by exact_mod_cast (show j₁ ≤ j₂ - 1 by omega)
        have : (j₁ : ℝ) * δ ≤ ((j₂ - 1 : ℕ) : ℝ) * δ := by gcongr
        linarith [hk₁.2.2, hk₂.2.1]
      · have hle : (j₂ : ℝ) ≤ ((j₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (show j₂ ≤ j₁ - 1 by omega)
        have : (j₂ : ℝ) * δ ≤ ((j₁ - 1 : ℕ) : ℝ) * δ := by gcongr
        linarith [hk₂.2.2, hk₁.2.1]
  -- Summation by parts identity
  have hparts : ∑ j ∈ Finset.Ico 1 (K + 1), (N j - N (j - 1)) * g ((j : ℝ) * δ) =
      N K * g ((K : ℝ) * δ) +
        ∑ j ∈ Finset.Ico 1 K, N j * (g ((j : ℝ) * δ) - g (((j + 1 : ℕ) : ℝ) * δ)) := by
    have hN0 : N 0 = 0 := by
      simp only [N, Nat.cast_zero, zero_mul]
      have : S.filter (fun k => 0 < u k ∧ u k ≤ 0) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]; intro _ h; linarith
      rw [this, Finset.card_empty, Nat.cast_zero]
    clear hshell hpart hg_anti
    induction K with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        simp [hN0]
      | succ m' =>
        have hI1 : Finset.Ico 1 (m' + 1 + 1 + 1) = insert (m' + 2) (Finset.Ico 1 (m' + 1 + 1)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hI2 : Finset.Ico 1 (m' + 1 + 1) = insert (m' + 1) (Finset.Ico 1 (m' + 1)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hI1, Finset.sum_insert (by simp), ih (by omega), hI2, Finset.sum_insert (by simp)]
        have hsub : m' + 2 - 1 = m' + 1 := by omega
        rw [hsub]
        ring
  rw [hpart, ← hparts]
  exact Finset.sum_le_sum fun j hj => hshell j (Finset.mem_Ico.mp hj).1

/-- Harmonic sum lower bound: for `1 ≤ a ≤ b`, `Real.log (b / a) - 1 ≤ ∑ j ∈ Ico a b, 1 / j`
(and in fact `Real.log (b / a) ≤ ∑ j ∈ Ico a b, 1 / j`!). -/
private lemma log_div_le_harmonic {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log ((b : ℝ) / (a : ℝ)) ≤ ∑ j ∈ Finset.Ico a b, (1 : ℝ) / (j : ℝ) := by
  have hstep : ∀ j : ℕ, 1 ≤ j → Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) ≤ 1 / (j : ℝ) := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ)) hj_pos)
    have heq : ((j + 1 : ℕ) : ℝ) / (j : ℝ) - 1 = 1 / (j : ℝ) := by
      push_cast; field_simp [ne_of_gt hj_pos]; ring
    linarith
  have htele : Real.log ((b : ℝ) / (a : ℝ)) =
      ∑ j ∈ Finset.Ico a b, Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) := by
    clear hstep
    induction b, hab using Nat.le_induction with
    | base =>
      have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
      simp [div_self (ne_of_gt ha_pos)]
    | succ m hm ih =>
      have hI : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), ← ih]
      have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.log_mul (ne_of_gt (div_pos hm1_pos hm_pos)) (ne_of_gt (div_pos hm_pos ha_pos))]
      congr 1
      field_simp [ne_of_gt hm_pos, ne_of_gt ha_pos]
  rw [htele]
  exact Finset.sum_le_sum fun j hj => hstep j (le_trans ha (Finset.mem_Ico.mp hj).1)

/-- Shifted harmonic sum lower bound: for `c ≥ 0` and `1 ≤ a ≤ b`,
`Real.log ((c + b) / (c + a)) ≤ ∑ j ∈ Ico a b, 1 / (c + j)`. -/
private lemma log_div_le_shifted_harmonic {c : ℝ} (hc : 0 ≤ c) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log ((c + (b : ℝ)) / (c + (a : ℝ))) ≤ ∑ j ∈ Finset.Ico a b, (1 : ℝ) / (c + (j : ℝ)) := by
  have hstep : ∀ j : ℕ, 1 ≤ j →
      Real.log ((c + ((j + 1 : ℕ) : ℝ)) / (c + (j : ℝ))) ≤ 1 / (c + (j : ℝ)) := by
    intro j hj
    have hcj_pos : 0 < c + (j : ℝ) := by positivity
    have h := Real.log_le_sub_one_of_pos
      (div_pos (by positivity : 0 < c + ((j + 1 : ℕ) : ℝ)) hcj_pos)
    have heq : (c + ((j + 1 : ℕ) : ℝ)) / (c + (j : ℝ)) - 1 = 1 / (c + (j : ℝ)) := by
      push_cast; field_simp [ne_of_gt hcj_pos]; ring
    linarith
  have htele : Real.log ((c + (b : ℝ)) / (c + (a : ℝ))) =
      ∑ j ∈ Finset.Ico a b, Real.log ((c + ((j + 1 : ℕ) : ℝ)) / (c + (j : ℝ))) := by
    clear hstep
    induction b, hab using Nat.le_induction with
    | base =>
      have hca : 0 < c + (a : ℝ) := by positivity
      simp [div_self (ne_of_gt hca)]
    | succ m hm ih =>
      have hI : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), ← ih]
      have hca : 0 < c + (a : ℝ) := by positivity
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hcm : 0 < c + (m : ℝ) := by linarith
      have hcm1 : 0 < c + ((m + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.log_mul (ne_of_gt (div_pos hcm1 hcm)) (ne_of_gt (div_pos hcm hca))]
      congr 1
      field_simp [ne_of_gt hcm, ne_of_gt hca]
  rw [htele]
  exact Finset.sum_le_sum fun j hj => hstep j (le_trans ha (Finset.mem_Ico.mp hj).1)

/-- Convergent tail bound: for `3 ≤ T ≤ K`,
`∑ j ∈ Ico T K, 1 / (((j + 1 : ℕ) : ℝ) * (Real.log j) ^ 2) ≤ 2 / Real.log T`. -/
private lemma sum_inv_mul_log_sq_le {T K : ℕ} (hT : 3 ≤ T) (hTK : T ≤ K) :
    ∑ j ∈ Finset.Ico T K, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (Real.log (j : ℝ)) ^ 2) ≤
      2 / Real.log (T : ℝ) := by
  have hstep : ∀ j : ℕ, 3 ≤ j →
      (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (Real.log (j : ℝ)) ^ 2) ≤
      2 * (1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ)) := by
    intro j hj
    have hj_gt1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast (show 1 < j by omega)
    have hj1_gt1 : (1 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < j + 1 by omega)
    have hlj_pos : 0 < Real.log (j : ℝ) := Real.log_pos hj_gt1
    have hlj1_pos : 0 < Real.log ((j + 1 : ℕ) : ℝ) := Real.log_pos hj1_gt1
    have hlj1_le : Real.log ((j + 1 : ℕ) : ℝ) ≤ 2 * Real.log (j : ℝ) := by
      have hsq : ((j + 1 : ℕ) : ℝ) ≤ (j : ℝ) ^ 2 := by
        have : j + 1 ≤ j * j := by nlinarith
        exact_mod_cast (by simpa [sq] using this)
      calc Real.log ((j + 1 : ℕ) : ℝ) ≤ Real.log ((j : ℝ) ^ 2) :=
            Real.log_le_log (by positivity) hsq
        _ = 2 * Real.log (j : ℝ) := by rw [Real.log_pow]; norm_num
    have hlog_diff : 1 / ((j + 1 : ℕ) : ℝ) ≤ Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) := by
      have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.log_div (ne_of_gt hj1_pos) (ne_of_gt hj_pos)]
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hj1_pos hj_pos)
      have heq : 1 - (((j + 1 : ℕ) : ℝ) / (j : ℝ))⁻¹ = 1 / ((j + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [ne_of_gt hj_pos, show (j : ℝ) + 1 ≠ 0 by positivity]; ring
      linarith
    have hdiff_eq : 1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ) =
        (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) /
          (Real.log (j : ℝ) * Real.log ((j + 1 : ℕ) : ℝ)) := by
      field_simp [ne_of_gt hlj_pos, ne_of_gt hlj1_pos]
    rw [hdiff_eq]
    have hprod_le : Real.log (j : ℝ) * Real.log ((j + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (j : ℝ)) ^ 2 := by
      nlinarith
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ (mul_pos hj1_pos (sq_pos_of_pos hlj_pos))]
    have hmul_eq : 2 * ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) /
        (Real.log (j : ℝ) * Real.log ((j + 1 : ℕ) : ℝ))) *
        (((j + 1 : ℕ) : ℝ) * (Real.log (j : ℝ)) ^ 2) =
        (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) * ((j + 1 : ℕ) : ℝ) *
        (2 * (Real.log (j : ℝ)) ^ 2 / (Real.log (j : ℝ) * Real.log ((j + 1 : ℕ) : ℝ))) := by
      ring
    rw [hmul_eq]
    have h1 : 1 ≤ (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) * ((j + 1 : ℕ) : ℝ) := by
      have := (div_le_iff₀ hj1_pos).mp hlog_diff; linarith
    have h2 : 1 ≤ 2 * (Real.log (j : ℝ)) ^ 2 / (Real.log (j : ℝ) * Real.log ((j + 1 : ℕ) : ℝ)) := by
      rw [one_le_div (mul_pos hlj_pos hlj1_pos)]; exact hprod_le
    nlinarith
  have htele : ∑ j ∈ Finset.Ico T K, (1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ)) =
      1 / Real.log (T : ℝ) - 1 / Real.log (K : ℝ) := by
    clear hstep
    induction K, hTK using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hI : Finset.Ico T (m + 1) = insert m (Finset.Ico T m) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), ih]; ring
  calc ∑ j ∈ Finset.Ico T K, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (Real.log (j : ℝ)) ^ 2)
      ≤ ∑ j ∈ Finset.Ico T K, 2 * (1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun j hj => hstep j (le_trans hT (Finset.mem_Ico.mp hj).1)
    _ = 2 * (1 / Real.log (T : ℝ) - 1 / Real.log (K : ℝ)) := by rw [← Finset.mul_sum, htele]
    _ ≤ 2 / Real.log (T : ℝ) := by
        have hK_gt1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (show 1 < K by omega)
        have hpos : 0 < 1 / Real.log (K : ℝ) := div_pos one_pos (Real.log_pos hK_gt1)
        have hrew : 2 * (1 / Real.log (T : ℝ) - 1 / Real.log (K : ℝ)) =
            2 / Real.log (T : ℝ) - 2 * (1 / Real.log (K : ℝ)) := by ring
        linarith

/-- Telescoping summation-by-parts identity for the main term `∑ j * (g j - g (j+1))`. -/
private lemma abel_main_identity (g : ℕ → ℝ) {T K : ℕ} (hTK : T ≤ K) :
    (K : ℝ) * g K + ∑ j ∈ Finset.Ico T K, (j : ℝ) * (g j - g (j + 1)) =
      (T : ℝ) * g T + ∑ j ∈ Finset.Ico (T + 1) (K + 1), g j := by
  induction K, hTK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hI1 : Finset.Ico T (m + 1) = insert m (Finset.Ico T m) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hI2 : Finset.Ico (T + 1) (m + 1 + 1) = insert (m + 1) (Finset.Ico (T + 1) (m + 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hI1, Finset.sum_insert (by simp), hI2, Finset.sum_insert (by simp)]
    push_cast
    linarith

/-- Telescoping identity for constant coefficient `∑ (g j - g (j+1))`. -/
private lemma abel_const_identity (g : ℕ → ℝ) {T K : ℕ} (hTK : T ≤ K) :
    g K + ∑ j ∈ Finset.Ico T K, (g j - g (j + 1)) = g T := by
  induction K, hTK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hI1 : Finset.Ico T (m + 1) = insert m (Finset.Ico T m) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hI1, Finset.sum_insert (by simp)]
    linarith

/-- Unified Erdős Lemma 2: given `n ≥ 100`, `θ₀ ∈ [0, π/2]`, `T ≥ 3`, `B ≥ 0`, and a node subset `S`
such that every full-length adjacent interval `[θ₀, θ₀ + j*π/n]` and `[θ₀ - j*π/n, θ₀]` for `j ≥ T`
contains at least `j * (1 - 1 / (log j)^2) - B` nodes of `S`, then
`2/π * log n - 2/π * log T - 3*B/(π*T) - 20 ≤ ∑_{k ∈ S, x k ≠ cos θ₀} sin(θ_k) / (n * |cos θ₀ - x k|)`. -/
private lemma erdos_lemma2_left {n : ℕ} (hn : 100 ≤ n) {x : Fin n → ℝ} (hx : IsNodeSet x)
    {θ₀ : ℝ} (hθ₀_lo : 0 ≤ θ₀) (hθ₀_hi : θ₀ ≤ Real.pi / 2)
    (S : Finset (Fin n)) {T : ℕ} (hT : 3 ≤ T) {B : ℝ} (hB : 0 ≤ B)
    (hKL_ge : T + 1 ≤ Nat.floor (θ₀ / (Real.pi / (n : ℝ))))
    (hL : ∀ j : ℕ, T ≤ j → (j : ℝ) * (Real.pi / (n : ℝ)) ≤ θ₀ →
      (j : ℝ) * (1 - 1 / (Real.log (j : ℝ)) ^ 2) - B ≤
        ((S.filter fun k => θ₀ - (j : ℝ) * (Real.pi / (n : ℝ)) ≤ Real.arccos (x k) ∧
          Real.arccos (x k) < θ₀).card : ℝ)) :
    (1 / Real.pi) * (Real.log (((Nat.floor (θ₀ / (Real.pi / (n : ℝ))) + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) - 5 - B / (T : ℝ)) - 1 ≤
      ∑ k ∈ S.filter (fun k => 0 < θ₀ - Real.arccos (x k) ∧ θ₀ - Real.arccos (x k) ≤ (Nat.floor (θ₀ / (Real.pi / (n : ℝ))) : ℝ) * (Real.pi / (n : ℝ))),
        Real.sin (Real.arccos (x k)) / ((n : ℝ) * |Real.cos θ₀ - x k|) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  set δ : ℝ := Real.pi / (n : ℝ)
  have hδ_pos : 0 < δ := div_pos hpi_pos hn_pos
  have hnδ : (n : ℝ) * δ = Real.pi := by simp only [δ]; field_simp [ne_of_gt hn_pos]
  set K_L : ℕ := Nat.floor (θ₀ / δ)
  set a : ℝ := 2 * θ₀ / δ
  have hKL_bound : (K_L : ℝ) * δ ≤ θ₀ := by
    have h := Nat.floor_le (a := θ₀ / δ) (div_nonneg hθ₀_lo (le_of_lt hδ_pos))
    exact (le_div_iff₀ hδ_pos).mp h
  have ha_ge : 2 * (K_L : ℝ) ≤ a := by
    simp only [a]; rw [le_div_iff₀ hδ_pos]; linarith
  have hlog_ge_one : ∀ j : ℕ, 3 ≤ j → 1 ≤ Real.log (j : ℝ) := by
    intro j hj
    have hexp : Real.exp 1 ≤ (j : ℝ) := le_trans (le_of_lt Real.exp_one_lt_d9) (by
      have : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (j : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
  let S_L : Finset (Fin n) := S.filter fun k =>
    0 < θ₀ - Real.arccos (x k) ∧ θ₀ - Real.arccos (x k) ≤ (K_L : ℝ) * δ
  -- Clamped antitone kernel gL(u) = 1/u - 1/max(2*θ₀ - u, θ₀)
  let gL : ℝ → ℝ := fun u => 1 / u - 1 / max (2 * θ₀ - u) θ₀
  have hθ₀_pos : 0 < θ₀ := by
    have : (1 : ℝ) * δ ≤ (K_L : ℝ) * δ := by
      have : (1 : ℝ) ≤ (K_L : ℝ) := by exact_mod_cast (show 1 ≤ K_L by omega)
      gcongr
    linarith
  have hgL_anti : ∀ u₁ u₂, 0 < u₁ → u₁ ≤ u₂ → gL u₂ ≤ gL u₁ := by
    intro u₁ u₂ hu₁ hle
    simp only [gL]
    have h1 : 1 / u₂ ≤ 1 / u₁ := one_div_le_one_div_of_le hu₁ hle
    have h2 : 1 / max (2 * θ₀ - u₁) θ₀ ≤ 1 / max (2 * θ₀ - u₂) θ₀ := by
      apply one_div_le_one_div_of_le (lt_of_lt_of_le hθ₀_pos (le_max_right _ _))
      exact max_le_max (by linarith) (le_refl _)
    linarith
  have hgL_eq : ∀ u, u ≤ θ₀ → gL u = 1 / u - 1 / (2 * θ₀ - u) := by
    intro u hu; simp only [gL, max_eq_left (by linarith : θ₀ ≤ 2 * θ₀ - u)]
  have hgL_nn : ∀ u, 0 < u → u ≤ θ₀ → 0 ≤ gL u := by
    intro u hu hu2
    rw [hgL_eq u hu2]
    have : 1 / (2 * θ₀ - u) ≤ 1 / u := one_div_le_one_div_of_le hu (by linarith)
    linarith
  have hstep_L : ∑ k ∈ S_L, (gL (θ₀ - Real.arccos (x k)) - 1) / (n : ℝ) ≤
      ∑ k ∈ S_L, Real.sin (Real.arccos (x k)) / ((n : ℝ) * |Real.cos θ₀ - x k|) := by
    refine Finset.sum_le_sum fun k hk => ?_
    simp only [S_L, Finset.mem_filter] at hk
    set φ : ℝ := Real.arccos (x k)
    have hφ_lt : φ < θ₀ := by linarith [hk.2.1]
    have hφ_lo : 0 ≤ φ := Real.arccos_nonneg _
    have hxk : x k = Real.cos φ := (Real.cos_arccos (hx.2 k).1 (hx.2 k).2).symm
    have hcos_gt : Real.cos θ₀ < Real.cos φ :=
      Real.cos_lt_cos_of_nonneg_of_le_pi hφ_lo (by linarith) hφ_lt
    rw [hxk, abs_of_neg (sub_neg.mpr hcos_gt), neg_sub, mul_comm (n : ℝ), ← div_div]
    have hcot := sin_div_cos_sub_ge_left hθ₀_hi hφ_lo hφ_lt
    rw [hgL_eq (θ₀ - φ) (by linarith)]
    have h2θ : 2 * θ₀ - (θ₀ - φ) = θ₀ + φ := by ring
    rw [h2θ]
    exact div_le_div_of_nonneg_right hcot (le_of_lt hn_pos)
  have hcard_L : (S_L.card : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    have hle : S_L.card ≤ Fintype.card (Fin n) := Finset.card_le_univ S_L
    rw [Fintype.card_fin] at hle
    exact_mod_cast hle
  have hminus1 : (∑ k ∈ S_L, gL (θ₀ - Real.arccos (x k))) / (n : ℝ) - 1 ≤
      ∑ k ∈ S_L, (gL (θ₀ - Real.arccos (x k)) - 1) / (n : ℝ) := by
    have hrhs : ∑ k ∈ S_L, (gL (θ₀ - Real.arccos (x k)) - 1) / (n : ℝ) =
        (∑ k ∈ S_L, gL (θ₀ - Real.arccos (x k))) / (n : ℝ) - (S_L.card : ℝ) / (n : ℝ) := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_div]
    linarith only [hrhs, hcard_L]
  have habel := abel_shell_lower_bound S (fun k => θ₀ - Real.arccos (x k)) hgL_anti
    hδ_pos K_L (by omega)
  have hdrop :
      ((S.filter fun k => 0 < θ₀ - Real.arccos (x k) ∧ θ₀ - Real.arccos (x k) ≤ (K_L : ℝ) * δ).card : ℝ) *
        gL ((K_L : ℝ) * δ) +
      ∑ j ∈ Finset.Ico T K_L,
        ((S.filter fun k => 0 < θ₀ - Real.arccos (x k) ∧ θ₀ - Real.arccos (x k) ≤ (j : ℝ) * δ).card : ℝ) *
          (gL ((j : ℝ) * δ) - gL (((j + 1 : ℕ) : ℝ) * δ)) ≤
      ∑ k ∈ S_L, gL (θ₀ - Real.arccos (x k)) := by
    refine le_trans (add_le_add (le_refl _) ?_) habel
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
    · intro j hj _
      have hj_pos : (0 : ℝ) < (j : ℝ) * δ := by
        have : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        positivity
      have hdiff : 0 ≤ gL ((j : ℝ) * δ) - gL (((j + 1 : ℕ) : ℝ) * δ) := by
        have hle : (j : ℝ) * δ ≤ ((j + 1 : ℕ) : ℝ) * δ := by
          have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
          gcongr
        linarith [hgL_anti _ _ hj_pos hle]
      exact mul_nonneg (Nat.cast_nonneg _) hdiff
  have hNL_ge : ∀ j : ℕ, T ≤ j → j ≤ K_L →
      (j : ℝ) * (1 - 1 / (Real.log (j : ℝ)) ^ 2) - B ≤
      ((S.filter fun k => 0 < θ₀ - Real.arccos (x k) ∧ θ₀ - Real.arccos (x k) ≤ (j : ℝ) * δ).card : ℝ) := by
    intro j hjT hjK
    have hj_le : (j : ℝ) * δ ≤ θ₀ := le_trans (by gcongr) hKL_bound
    have h := hL j hjT hj_le
    have heq_f : (S.filter fun k => θ₀ - (j : ℝ) * δ ≤ Real.arccos (x k) ∧ Real.arccos (x k) < θ₀) =
        (S.filter fun k => 0 < θ₀ - Real.arccos (x k) ∧ θ₀ - Real.arccos (x k) ≤ (j : ℝ) * δ) := by
      ext k; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    rw [heq_f] at h; exact h
  have hKL_pos : (0 : ℝ) < (K_L : ℝ) := by exact_mod_cast (show 0 < K_L by omega)
  let gLn : ℕ → ℝ := fun j => gL ((j : ℝ) * δ)
  have hplug :
      ((K_L : ℝ) * gLn K_L + ∑ j ∈ Finset.Ico T K_L, (j : ℝ) * (gLn j - gLn (j + 1))) -
      ((K_L : ℝ) / (Real.log (K_L : ℝ)) ^ 2 * gLn K_L +
        ∑ j ∈ Finset.Ico T K_L, ((j : ℝ) / (Real.log (j : ℝ)) ^ 2) * (gLn j - gLn (j + 1))) -
      B * (gLn K_L + ∑ j ∈ Finset.Ico T K_L, (gLn j - gLn (j + 1))) ≤
      ∑ k ∈ S_L, gL (θ₀ - Real.arccos (x k)) := by
    refine le_trans ?_ hdrop
    have h1 : ((K_L : ℝ) * (1 - 1 / (Real.log (K_L : ℝ)) ^ 2) - B) * gLn K_L ≤
        ((S.filter fun k => 0 < θ₀ - Real.arccos (x k) ∧ θ₀ - Real.arccos (x k) ≤ (K_L : ℝ) * δ).card : ℝ) *
          gLn K_L :=
      mul_le_mul_of_nonneg_right (hNL_ge K_L (by omega) (le_refl _))
        (hgL_nn _ (mul_pos hKL_pos hδ_pos) hKL_bound)
    have h2 : ∑ j ∈ Finset.Ico T K_L,
          ((j : ℝ) * (1 - 1 / (Real.log (j : ℝ)) ^ 2) - B) * (gLn j - gLn (j + 1)) ≤
        ∑ j ∈ Finset.Ico T K_L,
          ((S.filter fun k => 0 < θ₀ - Real.arccos (x k) ∧ θ₀ - Real.arccos (x k) ≤ (j : ℝ) * δ).card : ℝ) *
            (gLn j - gLn (j + 1)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjT : T ≤ j := (Finset.mem_Ico.mp hj).1
      have hjK : j ≤ K_L := le_of_lt (Finset.mem_Ico.mp hj).2
      have hj_pos : (0 : ℝ) < (j : ℝ) * δ := by
        have : 1 ≤ j := by omega
        positivity
      have hdiff : 0 ≤ gLn j - gLn (j + 1) := by
        have hle : (j : ℝ) * δ ≤ ((j + 1 : ℕ) : ℝ) * δ := by
          have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
          gcongr
        linarith [hgL_anti _ _ hj_pos hle]
      exact mul_le_mul_of_nonneg_right (hNL_ge j hjT hjK) hdiff
    have hexp :
        ∑ j ∈ Finset.Ico T K_L, ((j : ℝ) * (1 - 1 / (Real.log (j : ℝ)) ^ 2) - B) * (gLn j - gLn (j + 1)) =
        (∑ j ∈ Finset.Ico T K_L, (j : ℝ) * (gLn j - gLn (j + 1))) -
        (∑ j ∈ Finset.Ico T K_L, ((j : ℝ) / (Real.log (j : ℝ)) ^ 2) * (gLn j - gLn (j + 1))) -
        B * (∑ j ∈ Finset.Ico T K_L, (gLn j - gLn (j + 1))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    change _ * gLn K_L + ∑ j ∈ Finset.Ico T K_L, _ * (gLn j - gLn (j + 1)) ≤ _ at hdrop
    have hfirst : ((K_L : ℝ) * (1 - 1 / (Real.log (K_L : ℝ)) ^ 2) - B) * gLn K_L =
        (K_L : ℝ) * gLn K_L - (K_L : ℝ) / (Real.log (K_L : ℝ)) ^ 2 * gLn K_L - B * gLn K_L := by ring
    linarith only [h1, h2, hexp, hfirst, hdrop]
  -- Bound the 3 pieces in hplug
  have hmain_L :
      (1 / δ) * (Real.log (((K_L + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) - 1) ≤
      (K_L : ℝ) * gLn K_L + ∑ j ∈ Finset.Ico T K_L, (j : ℝ) * (gLn j - gLn (j + 1)) := by
    rw [abel_main_identity gLn (by omega)]
    have hTδ : (T : ℝ) * δ ≤ θ₀ := le_trans (by
      have : (T : ℝ) ≤ (K_L : ℝ) := by exact_mod_cast (show T ≤ K_L by omega)
      gcongr) hKL_bound
    have hgT_nn : 0 ≤ (T : ℝ) * gLn T := mul_nonneg (Nat.cast_nonneg _) (hgL_nn _ (by positivity) hTδ)
    have hsum_eq : ∑ j ∈ Finset.Ico (T + 1) (K_L + 1), gLn j =
        (1 / δ) * ((∑ j ∈ Finset.Ico (T + 1) (K_L + 1), (1 : ℝ) / (j : ℝ)) -
          (∑ j ∈ Finset.Ico (T + 1) (K_L + 1), (1 : ℝ) / (a - (j : ℝ)))) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjK : j ≤ K_L := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      have hjδ : (j : ℝ) * δ ≤ θ₀ := le_trans (by
        have : (j : ℝ) ≤ (K_L : ℝ) := by exact_mod_cast hjK
        gcongr) hKL_bound
      simp only [gLn]
      rw [hgL_eq ((j : ℝ) * δ) hjδ]
      have h2θ : 2 * θ₀ - (j : ℝ) * δ = (a - (j : ℝ)) * δ := by
        simp only [a]; field_simp [ne_of_gt hδ_pos]
      rw [h2θ]; field_simp [ne_of_gt hδ_pos]
    rw [hsum_eq]
    have h1 := log_div_le_harmonic (by omega : 1 ≤ T + 1) (by omega : T + 1 ≤ K_L + 1)
    have h2 : ∑ j ∈ Finset.Ico (T + 1) (K_L + 1), (1 : ℝ) / (a - (j : ℝ)) ≤ 1 := by
      calc ∑ j ∈ Finset.Ico (T + 1) (K_L + 1), (1 : ℝ) / (a - (j : ℝ))
          ≤ ∑ _j ∈ Finset.Ico (T + 1) (K_L + 1), (1 : ℝ) / (K_L : ℝ) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjK : (j : ℝ) ≤ (K_L : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
            exact one_div_le_one_div_of_le hKL_pos (by linarith)
        _ = (((K_L + 1 - (T + 1) : ℕ) : ℝ)) / (K_L : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
        _ ≤ 1 := by
            rw [div_le_one hKL_pos]; exact_mod_cast (show K_L + 1 - (T + 1) ≤ K_L by omega)
    have hinv_pos : 0 < 1 / δ := one_div_pos.mpr hδ_pos
    nlinarith only [h1, h2, hgT_nn, hinv_pos]
  have herr_log_L :
      (K_L : ℝ) / (Real.log (K_L : ℝ)) ^ 2 * gLn K_L +
        ∑ j ∈ Finset.Ico T K_L, ((j : ℝ) / (Real.log (j : ℝ)) ^ 2) * (gLn j - gLn (j + 1)) ≤
      4 / δ := by
    have hlogKL : 1 ≤ Real.log (K_L : ℝ) := hlog_ge_one K_L (by omega)
    have hfirst : (K_L : ℝ) / (Real.log (K_L : ℝ)) ^ 2 * gLn K_L ≤ 1 / δ := by
      have hgKL : gLn K_L ≤ 1 / ((K_L : ℝ) * δ) := by
        simp only [gLn]; rw [hgL_eq _ hKL_bound]
        have : 0 < 1 / (2 * θ₀ - (K_L : ℝ) * δ) := one_div_pos.mpr (by linarith)
        linarith
      have hlog_sq : 1 ≤ (Real.log (K_L : ℝ)) ^ 2 := by nlinarith only [hlogKL]
      have hdiv : (K_L : ℝ) / (Real.log (K_L : ℝ)) ^ 2 ≤ (K_L : ℝ) :=
        div_le_self (le_of_lt hKL_pos) hlog_sq
      calc (K_L : ℝ) / (Real.log (K_L : ℝ)) ^ 2 * gLn K_L
          ≤ (K_L : ℝ) * (1 / ((K_L : ℝ) * δ)) := by gcongr; exact hgL_nn _ (mul_pos hKL_pos hδ_pos) hKL_bound
        _ = 1 / δ := by field_simp [ne_of_gt hKL_pos, ne_of_gt hδ_pos]
    have hsecond : ∑ j ∈ Finset.Ico T K_L, ((j : ℝ) / (Real.log (j : ℝ)) ^ 2) * (gLn j - gLn (j + 1)) ≤
        3 / δ := by
      have hterm_le : ∀ j ∈ Finset.Ico T K_L,
          ((j : ℝ) / (Real.log (j : ℝ)) ^ 2) * (gLn j - gLn (j + 1)) ≤
          (1 / δ) * (1 / (((j + 1 : ℕ) : ℝ) * (Real.log (j : ℝ)) ^ 2)) + (1 / δ) / (K_L : ℝ) := by
        intro j hj
        have hjT : T ≤ j := (Finset.mem_Ico.mp hj).1
        have hjK : j + 1 ≤ K_L := (Finset.mem_Ico.mp hj).2
        have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
        have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hjδ : (j : ℝ) * δ ≤ θ₀ := le_trans (by
          have : (j : ℝ) ≤ (K_L : ℝ) := by exact_mod_cast (show j ≤ K_L by omega)
          gcongr) hKL_bound
        have hj1δ : ((j + 1 : ℕ) : ℝ) * δ ≤ θ₀ := le_trans (by
          have : ((j + 1 : ℕ) : ℝ) ≤ (K_L : ℝ) := by exact_mod_cast hjK
          gcongr) hKL_bound
        have hdiff_eq : gLn j - gLn (j + 1) =
            (1 / δ) / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) +
            (1 / δ) / ((a - (j : ℝ)) * (a - ((j + 1 : ℕ) : ℝ))) := by
          simp only [gLn]
          rw [hgL_eq _ hjδ, hgL_eq _ hj1δ]
          have h2a : 2 * θ₀ - (j : ℝ) * δ = (a - (j : ℝ)) * δ := by
            simp only [a]; field_simp [ne_of_gt hδ_pos]
          have h2b : 2 * θ₀ - ((j + 1 : ℕ) : ℝ) * δ = (a - ((j + 1 : ℕ) : ℝ)) * δ := by
            simp only [a]; field_simp [ne_of_gt hδ_pos]
          rw [h2a, h2b]
          have ha1 : 0 < a - (j : ℝ) := by
            have : (j : ℝ) ≤ (K_L : ℝ) := by exact_mod_cast (show j ≤ K_L by omega)
            linarith
          have ha2 : 0 < a - ((j + 1 : ℕ) : ℝ) := by
            have : ((j + 1 : ℕ) : ℝ) ≤ (K_L : ℝ) := by exact_mod_cast hjK
            linarith
          push_cast at ha2 ⊢
          field_simp [ne_of_gt hδ_pos, ne_of_gt hj_pos, show (j : ℝ) + 1 ≠ 0 by positivity,
            ne_of_gt ha1, ne_of_gt ha2]
          ring
        rw [hdiff_eq, mul_add]
        have hp1 : ((j : ℝ) / (Real.log (j : ℝ)) ^ 2) * ((1 / δ) / ((j : ℝ) * ((j + 1 : ℕ) : ℝ))) =
            (1 / δ) * (1 / (((j + 1 : ℕ) : ℝ) * (Real.log (j : ℝ)) ^ 2)) := by
          field_simp [ne_of_gt hj_pos, ne_of_gt hj1_pos, ne_of_gt hδ_pos]
        have hp2 : ((j : ℝ) / (Real.log (j : ℝ)) ^ 2) *
            ((1 / δ) / ((a - (j : ℝ)) * (a - ((j + 1 : ℕ) : ℝ)))) ≤ (1 / δ) / (K_L : ℝ) := by
          have hlogj : 1 ≤ (Real.log (j : ℝ)) ^ 2 := by
            have hlj := hlog_ge_one j (by omega)
            nlinarith only [hlj]
          have hj_le_KL : (j : ℝ) ≤ (K_L : ℝ) := by exact_mod_cast (show j ≤ K_L by omega)
          have ha1_ge : (K_L : ℝ) ≤ a - (j : ℝ) := by linarith
          have ha2_ge : (K_L : ℝ) ≤ a - ((j + 1 : ℕ) : ℝ) := by
            have : ((j + 1 : ℕ) : ℝ) ≤ (K_L : ℝ) := by exact_mod_cast hjK
            linarith
          have ha1_nn : 0 ≤ a - (j : ℝ) := by linarith
          have ha2_nn : 0 ≤ a - ((j + 1 : ℕ) : ℝ) := by linarith
          have hmul_ge : (K_L : ℝ) * (K_L : ℝ) ≤ (a - (j : ℝ)) * (a - ((j + 1 : ℕ) : ℝ)) := by gcongr
          have hdiv1 : (j : ℝ) / (Real.log (j : ℝ)) ^ 2 ≤ (K_L : ℝ) :=
            le_trans (div_le_self (le_of_lt hj_pos) hlogj) hj_le_KL
          have hdiv2 : (1 / δ) / ((a - (j : ℝ)) * (a - ((j + 1 : ℕ) : ℝ))) ≤
              (1 / δ) / ((K_L : ℝ) * (K_L : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hmul_ge
          have hdiv2_nn : 0 ≤ (1 / δ) / ((a - (j : ℝ)) * (a - ((j + 1 : ℕ) : ℝ))) := by positivity
          calc ((j : ℝ) / (Real.log (j : ℝ)) ^ 2) *
                ((1 / δ) / ((a - (j : ℝ)) * (a - ((j + 1 : ℕ) : ℝ))))
              ≤ (K_L : ℝ) * ((1 / δ) / ((K_L : ℝ) * (K_L : ℝ))) := by gcongr
            _ = (1 / δ) / (K_L : ℝ) := by field_simp [ne_of_gt hKL_pos, ne_of_gt hδ_pos]
        linarith
      calc ∑ j ∈ Finset.Ico T K_L, ((j : ℝ) / (Real.log (j : ℝ)) ^ 2) * (gLn j - gLn (j + 1))
          ≤ ∑ j ∈ Finset.Ico T K_L,
              ((1 / δ) * (1 / (((j + 1 : ℕ) : ℝ) * (Real.log (j : ℝ)) ^ 2)) + (1 / δ) / (K_L : ℝ)) :=
            Finset.sum_le_sum hterm_le
        _ = (1 / δ) * (∑ j ∈ Finset.Ico T K_L, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (Real.log (j : ℝ)) ^ 2)) +
              ((K_L - T : ℕ) : ℝ) * ((1 / δ) / (K_L : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ (1 / δ) * (2 / Real.log (T : ℝ)) + 1 / δ := by
            have htail := sum_inv_mul_log_sq_le hT (by omega : T ≤ K_L)
            have hpart1 : (1 / δ) * (∑ j ∈ Finset.Ico T K_L,
                (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (Real.log (j : ℝ)) ^ 2)) ≤ (1 / δ) * (2 / Real.log (T : ℝ)) := by
              gcongr
            have hpart2 : ((K_L - T : ℕ) : ℝ) * ((1 / δ) / (K_L : ℝ)) ≤ 1 / δ := by
              have hle : ((K_L - T : ℕ) : ℝ) ≤ (K_L : ℝ) := by exact_mod_cast Nat.sub_le K_L T
              calc ((K_L - T : ℕ) : ℝ) * ((1 / δ) / (K_L : ℝ))
                  ≤ (K_L : ℝ) * ((1 / δ) / (K_L : ℝ)) := by gcongr
                _ = 1 / δ := by field_simp [ne_of_gt hKL_pos, ne_of_gt hδ_pos]
            linarith
        _ ≤ (1 / δ) * 2 + 1 / δ := by
            gcongr; exact div_le_self (by norm_num) (hlog_ge_one T hT)
        _ = 3 / δ := by ring
    linarith only [hfirst, hsecond, show 1 / δ + 3 / δ = 4 / δ by ring]
  have herr_B_L : B * (gLn K_L + ∑ j ∈ Finset.Ico T K_L, (gLn j - gLn (j + 1))) ≤
      B / ((T : ℝ) * δ) := by
    rw [abel_const_identity gLn (by omega)]
    have hTδ : (T : ℝ) * δ ≤ θ₀ := le_trans (by
      have : (T : ℝ) ≤ (K_L : ℝ) := by exact_mod_cast (show T ≤ K_L by omega)
      gcongr) hKL_bound
    have hgT : gLn T ≤ 1 / ((T : ℝ) * δ) := by
      simp only [gLn]; rw [hgL_eq _ hTδ]
      have : 0 < 1 / (2 * θ₀ - (T : ℝ) * δ) := one_div_pos.mpr (by linarith)
      linarith only [this]
    calc B * gLn T ≤ B * (1 / ((T : ℝ) * δ)) := by gcongr
      _ = B / ((T : ℝ) * δ) := by ring
  have hcomb_L :
      (1 / δ) * (Real.log (((K_L + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) - 5 - B / (T : ℝ)) ≤
      ∑ k ∈ S_L, gL (θ₀ - Real.arccos (x k)) := by
    have heq : (1 / δ) * (Real.log (((K_L + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) - 5 - B / (T : ℝ)) =
        (1 / δ) * (Real.log (((K_L + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) - 1) - 4 / δ - B / ((T : ℝ) * δ) := by
      field_simp [ne_of_gt hδ_pos, ne_of_gt hT_pos]; ring
    linarith only [hplug, hmain_L, herr_log_L, herr_B_L, heq]
  have hdiv_n :
      (1 / Real.pi) * (Real.log (((K_L + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) - 5 - B / (T : ℝ)) ≤
      (∑ k ∈ S_L, gL (θ₀ - Real.arccos (x k))) / (n : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hcomb_L (le_of_lt hn_pos)
    have heq : (1 / δ) * (Real.log (((K_L + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) - 5 - B / (T : ℝ)) / (n : ℝ) =
        (1 / Real.pi) * (Real.log (((K_L + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) - 5 - B / (T : ℝ)) := by
      rw [← hnδ]; field_simp [ne_of_gt hn_pos, ne_of_gt hδ_pos]
    linarith only [h1, heq]
  linarith only [hstep_L, hminus1, hdiv_n]

private lemma erdos_lemma2_right {n : ℕ} (hn : 100 ≤ n) {x : Fin n → ℝ} (hx : IsNodeSet x)
    {θ₀ : ℝ} (hθ₀_lo : 0 ≤ θ₀) (hθ₀_hi : θ₀ ≤ Real.pi / 2)
    (S : Finset (Fin n)) {T : ℕ} (hT : 3 ≤ T) {B : ℝ} (hB : 0 ≤ B)
    (hKR_ge : T + 1 ≤ Nat.floor ((Real.pi - θ₀) / (Real.pi / (n : ℝ))))
    (hR : ∀ j : ℕ, T ≤ j → (j : ℝ) * (Real.pi / (n : ℝ)) ≤ Real.pi - θ₀ →
      (j : ℝ) * (1 - 1 / (Real.log (j : ℝ)) ^ 2) - B ≤
        ((S.filter fun k => θ₀ < Real.arccos (x k) ∧
          Real.arccos (x k) ≤ θ₀ + (j : ℝ) * (Real.pi / (n : ℝ))).card : ℝ)) :
    (1 / Real.pi) * (Real.log (((Nat.floor ((Real.pi - θ₀) / (Real.pi / (n : ℝ))) + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) +
      Real.log ((2 * θ₀ / (Real.pi / (n : ℝ)) + ((Nat.floor ((Real.pi - θ₀) / (Real.pi / (n : ℝ))) + 1 : ℕ) : ℝ)) /
        (2 * θ₀ / (Real.pi / (n : ℝ)) + ((T + 1 : ℕ) : ℝ))) -
      6 - 2 * B / (T : ℝ)) - 2 ≤
      ∑ k ∈ S.filter (fun k => 0 < Real.arccos (x k) - θ₀ ∧
        Real.arccos (x k) - θ₀ ≤ (Nat.floor ((Real.pi - θ₀) / (Real.pi / (n : ℝ))) : ℝ) * (Real.pi / (n : ℝ))),
        Real.sin (Real.arccos (x k)) / ((n : ℝ) * |Real.cos θ₀ - x k|) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  set δ : ℝ := Real.pi / (n : ℝ)
  have hδ_pos : 0 < δ := div_pos hpi_pos hn_pos
  have hnδ : (n : ℝ) * δ = Real.pi := by simp only [δ]; field_simp [ne_of_gt hn_pos]
  set K_R : ℕ := Nat.floor ((Real.pi - θ₀) / δ)
  set a : ℝ := 2 * θ₀ / δ
  have ha_nn : 0 ≤ a := by positivity
  have hKR_bound : (K_R : ℝ) * δ ≤ Real.pi - θ₀ := by
    have h := Nat.floor_le (a := (Real.pi - θ₀) / δ) (div_nonneg (by linarith) (le_of_lt hδ_pos))
    exact (le_div_iff₀ hδ_pos).mp h
  have hKR_pos : (0 : ℝ) < (K_R : ℝ) := by exact_mod_cast (show 0 < K_R by omega)
  have hlog_ge_one : ∀ j : ℕ, 3 ≤ j → 1 ≤ Real.log (j : ℝ) := by
    intro j hj
    have hexp : Real.exp 1 ≤ (j : ℝ) := le_trans (le_of_lt Real.exp_one_lt_d9) (by
      have : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (j : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
  let S_R : Finset (Fin n) := S.filter fun k =>
    0 < Real.arccos (x k) - θ₀ ∧ Real.arccos (x k) - θ₀ ≤ (K_R : ℝ) * δ
  let gR : ℝ → ℝ := fun u => 1 / u + 1 / (2 * θ₀ + u)
  have hgR_anti : ∀ u₁ u₂, 0 < u₁ → u₁ ≤ u₂ → gR u₂ ≤ gR u₁ := by
    intro u₁ u₂ hu₁ hle
    simp only [gR]
    have h1 : 1 / u₂ ≤ 1 / u₁ := one_div_le_one_div_of_le hu₁ hle
    have h2 : 1 / (2 * θ₀ + u₂) ≤ 1 / (2 * θ₀ + u₁) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  have hgR_nn : ∀ u, 0 < u → 0 ≤ gR u := by intro u hu; simp only [gR]; positivity
  have hstep_R : ∑ k ∈ S_R, (gR (Real.arccos (x k) - θ₀) - 2) / (n : ℝ) ≤
      ∑ k ∈ S_R, Real.sin (Real.arccos (x k)) / ((n : ℝ) * |Real.cos θ₀ - x k|) := by
    refine Finset.sum_le_sum fun k hk => ?_
    simp only [S_R, Finset.mem_filter] at hk
    set φ : ℝ := Real.arccos (x k)
    have hφ_gt : θ₀ < φ := by linarith [hk.2.1]
    have hφ_le : φ ≤ Real.pi := Real.arccos_le_pi _
    have hxk : x k = Real.cos φ := (Real.cos_arccos (hx.2 k).1 (hx.2 k).2).symm
    have hcos_lt : Real.cos φ < Real.cos θ₀ :=
      Real.cos_lt_cos_of_nonneg_of_le_pi hθ₀_lo hφ_le hφ_gt
    rw [hxk, abs_of_pos (sub_pos.mpr hcos_lt), mul_comm (n : ℝ), ← div_div]
    have hcot := sin_div_cos_sub_ge_right hθ₀_lo hθ₀_hi hφ_gt hφ_le
    have h2θ : 2 * θ₀ + (φ - θ₀) = φ + θ₀ := by ring
    simp only [gR, h2θ]
    exact div_le_div_of_nonneg_right hcot (le_of_lt hn_pos)
  have hcard_R : (S_R.card : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    have hle : S_R.card ≤ Fintype.card (Fin n) := Finset.card_le_univ S_R
    rw [Fintype.card_fin] at hle
    exact_mod_cast hle
  have hminus2 : (∑ k ∈ S_R, gR (Real.arccos (x k) - θ₀)) / (n : ℝ) - 2 ≤
      ∑ k ∈ S_R, (gR (Real.arccos (x k) - θ₀) - 2) / (n : ℝ) := by
    have hrhs : ∑ k ∈ S_R, (gR (Real.arccos (x k) - θ₀) - 2) / (n : ℝ) =
        (∑ k ∈ S_R, gR (Real.arccos (x k) - θ₀)) / (n : ℝ) - 2 * ((S_R.card : ℝ) / (n : ℝ)) := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div]; ring
    linarith only [hrhs, hcard_R]
  have habel := abel_shell_lower_bound S (fun k => Real.arccos (x k) - θ₀) hgR_anti
    hδ_pos K_R (by omega)
  have hdrop :
      ((S.filter fun k => 0 < Real.arccos (x k) - θ₀ ∧ Real.arccos (x k) - θ₀ ≤ (K_R : ℝ) * δ).card : ℝ) *
        gR ((K_R : ℝ) * δ) +
      ∑ j ∈ Finset.Ico T K_R,
        ((S.filter fun k => 0 < Real.arccos (x k) - θ₀ ∧ Real.arccos (x k) - θ₀ ≤ (j : ℝ) * δ).card : ℝ) *
          (gR ((j : ℝ) * δ) - gR (((j + 1 : ℕ) : ℝ) * δ)) ≤
      ∑ k ∈ S_R, gR (Real.arccos (x k) - θ₀) := by
    refine le_trans (add_le_add (le_refl _) ?_) habel
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
    · intro j hj _
      have hj_pos : (0 : ℝ) < (j : ℝ) * δ := by
        have : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        positivity
      have hdiff : 0 ≤ gR ((j : ℝ) * δ) - gR (((j + 1 : ℕ) : ℝ) * δ) := by
        have hle : (j : ℝ) * δ ≤ ((j + 1 : ℕ) : ℝ) * δ := by
          have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
          gcongr
        linarith [hgR_anti _ _ hj_pos hle]
      exact mul_nonneg (Nat.cast_nonneg _) hdiff
  have hNR_ge : ∀ j : ℕ, T ≤ j → j ≤ K_R →
      (j : ℝ) * (1 - 1 / (Real.log (j : ℝ)) ^ 2) - B ≤
      ((S.filter fun k => 0 < Real.arccos (x k) - θ₀ ∧ Real.arccos (x k) - θ₀ ≤ (j : ℝ) * δ).card : ℝ) := by
    intro j hjT hjK
    have hj_le : (j : ℝ) * δ ≤ Real.pi - θ₀ := le_trans (by gcongr) hKR_bound
    have h := hR j hjT hj_le
    have heq_f : (S.filter fun k => θ₀ < Real.arccos (x k) ∧ Real.arccos (x k) ≤ θ₀ + (j : ℝ) * δ) =
        (S.filter fun k => 0 < Real.arccos (x k) - θ₀ ∧ Real.arccos (x k) - θ₀ ≤ (j : ℝ) * δ) := by
      ext k; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    rw [heq_f] at h; exact h
  let gRn : ℕ → ℝ := fun j => gR ((j : ℝ) * δ)
  have hplug :
      ((K_R : ℝ) * gRn K_R + ∑ j ∈ Finset.Ico T K_R, (j : ℝ) * (gRn j - gRn (j + 1))) -
      ((K_R : ℝ) / (Real.log (K_R : ℝ)) ^ 2 * gRn K_R +
        ∑ j ∈ Finset.Ico T K_R, ((j : ℝ) / (Real.log (j : ℝ)) ^ 2) * (gRn j - gRn (j + 1))) -
      B * (gRn K_R + ∑ j ∈ Finset.Ico T K_R, (gRn j - gRn (j + 1))) ≤
      ∑ k ∈ S_R, gR (Real.arccos (x k) - θ₀) := by
    refine le_trans ?_ hdrop
    have h1 : ((K_R : ℝ) * (1 - 1 / (Real.log (K_R : ℝ)) ^ 2) - B) * gRn K_R ≤
        ((S.filter fun k => 0 < Real.arccos (x k) - θ₀ ∧ Real.arccos (x k) - θ₀ ≤ (K_R : ℝ) * δ).card : ℝ) *
          gRn K_R :=
      mul_le_mul_of_nonneg_right (hNR_ge K_R (by omega) (le_refl _)) (hgR_nn _ (mul_pos hKR_pos hδ_pos))
    have h2 : ∑ j ∈ Finset.Ico T K_R,
          ((j : ℝ) * (1 - 1 / (Real.log (j : ℝ)) ^ 2) - B) * (gRn j - gRn (j + 1)) ≤
        ∑ j ∈ Finset.Ico T K_R,
          ((S.filter fun k => 0 < Real.arccos (x k) - θ₀ ∧ Real.arccos (x k) - θ₀ ≤ (j : ℝ) * δ).card : ℝ) *
            (gRn j - gRn (j + 1)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjT : T ≤ j := (Finset.mem_Ico.mp hj).1
      have hjK : j ≤ K_R := le_of_lt (Finset.mem_Ico.mp hj).2
      have hj_pos : (0 : ℝ) < (j : ℝ) * δ := by
        have : 1 ≤ j := by omega
        positivity
      have hdiff : 0 ≤ gRn j - gRn (j + 1) := by
        have hle : (j : ℝ) * δ ≤ ((j + 1 : ℕ) : ℝ) * δ := by
          have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
          gcongr
        linarith [hgR_anti _ _ hj_pos hle]
      exact mul_le_mul_of_nonneg_right (hNR_ge j hjT hjK) hdiff
    have hexp :
        ∑ j ∈ Finset.Ico T K_R, ((j : ℝ) * (1 - 1 / (Real.log (j : ℝ)) ^ 2) - B) * (gRn j - gRn (j + 1)) =
        (∑ j ∈ Finset.Ico T K_R, (j : ℝ) * (gRn j - gRn (j + 1))) -
        (∑ j ∈ Finset.Ico T K_R, ((j : ℝ) / (Real.log (j : ℝ)) ^ 2) * (gRn j - gRn (j + 1))) -
        B * (∑ j ∈ Finset.Ico T K_R, (gRn j - gRn (j + 1))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    change _ * gRn K_R + ∑ j ∈ Finset.Ico T K_R, _ * (gRn j - gRn (j + 1)) ≤ _ at hdrop
    have hfirst : ((K_R : ℝ) * (1 - 1 / (Real.log (K_R : ℝ)) ^ 2) - B) * gRn K_R =
        (K_R : ℝ) * gRn K_R - (K_R : ℝ) / (Real.log (K_R : ℝ)) ^ 2 * gRn K_R - B * gRn K_R := by ring
    linarith only [h1, h2, hexp, hfirst, hdrop]
  have hmain_R :
      (1 / δ) * (Real.log (((K_R + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) +
        Real.log ((a + ((K_R + 1 : ℕ) : ℝ)) / (a + ((T + 1 : ℕ) : ℝ)))) ≤
      (K_R : ℝ) * gRn K_R + ∑ j ∈ Finset.Ico T K_R, (j : ℝ) * (gRn j - gRn (j + 1)) := by
    rw [abel_main_identity gRn (by omega)]
    have hgT_nn : 0 ≤ (T : ℝ) * gRn T := mul_nonneg (Nat.cast_nonneg _) (hgR_nn _ (by positivity))
    have hsum_eq : ∑ j ∈ Finset.Ico (T + 1) (K_R + 1), gRn j =
        (1 / δ) * ((∑ j ∈ Finset.Ico (T + 1) (K_R + 1), (1 : ℝ) / (j : ℝ)) +
          (∑ j ∈ Finset.Ico (T + 1) (K_R + 1), (1 : ℝ) / (a + (j : ℝ)))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [gRn, gR, a]
      have h2θ : 2 * θ₀ + (j : ℝ) * δ = (2 * θ₀ / δ + (j : ℝ)) * δ := by
        field_simp [ne_of_gt hδ_pos]
      rw [h2θ]; field_simp [ne_of_gt hδ_pos]
    rw [hsum_eq]
    have h1 := log_div_le_harmonic (by omega : 1 ≤ T + 1) (by omega : T + 1 ≤ K_R + 1)
    have h2 := log_div_le_shifted_harmonic ha_nn (by omega : 1 ≤ T + 1) (by omega : T + 1 ≤ K_R + 1)
    have hinv_pos : 0 < 1 / δ := one_div_pos.mpr hδ_pos
    nlinarith only [h1, h2, hgT_nn, hinv_pos]
  have herr_log_R :
      (K_R : ℝ) / (Real.log (K_R : ℝ)) ^ 2 * gRn K_R +
        ∑ j ∈ Finset.Ico T K_R, ((j : ℝ) / (Real.log (j : ℝ)) ^ 2) * (gRn j - gRn (j + 1)) ≤
      6 / δ := by
    have hlogKR : 1 ≤ Real.log (K_R : ℝ) := hlog_ge_one K_R (by omega)
    have hfirst : (K_R : ℝ) / (Real.log (K_R : ℝ)) ^ 2 * gRn K_R ≤ 2 / δ := by
      have hgKR : gRn K_R ≤ 2 / ((K_R : ℝ) * δ) := by
        simp only [gRn, gR]
        have : 1 / (2 * θ₀ + (K_R : ℝ) * δ) ≤ 1 / ((K_R : ℝ) * δ) :=
          one_div_le_one_div_of_le (mul_pos hKR_pos hδ_pos) (by linarith)
        linarith [show 1 / ((K_R : ℝ) * δ) + 1 / ((K_R : ℝ) * δ) = 2 / ((K_R : ℝ) * δ) by ring]
      have hlog_sq : 1 ≤ (Real.log (K_R : ℝ)) ^ 2 := by nlinarith only [hlogKR]
      have hdiv : (K_R : ℝ) / (Real.log (K_R : ℝ)) ^ 2 ≤ (K_R : ℝ) :=
        div_le_self (le_of_lt hKR_pos) hlog_sq
      calc (K_R : ℝ) / (Real.log (K_R : ℝ)) ^ 2 * gRn K_R
          ≤ (K_R : ℝ) * (2 / ((K_R : ℝ) * δ)) := by gcongr
        _ = 2 / δ := by field_simp [ne_of_gt hKR_pos, ne_of_gt hδ_pos]
    have hsecond : ∑ j ∈ Finset.Ico T K_R, ((j : ℝ) / (Real.log (j : ℝ)) ^ 2) * (gRn j - gRn (j + 1)) ≤
        4 / δ := by
      have hterm_le : ∀ j ∈ Finset.Ico T K_R,
          ((j : ℝ) / (Real.log (j : ℝ)) ^ 2) * (gRn j - gRn (j + 1)) ≤
          (2 / δ) * (1 / (((j + 1 : ℕ) : ℝ) * (Real.log (j : ℝ)) ^ 2)) := by
        intro j hj
        have hjT : T ≤ j := (Finset.mem_Ico.mp hj).1
        have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
        have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hdiff_le : gRn j - gRn (j + 1) ≤ (2 / δ) / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
          simp only [gRn, gR]
          have h1 : 1 / ((j : ℝ) * δ) - 1 / (((j + 1 : ℕ) : ℝ) * δ) =
              (1 / δ) / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [ne_of_gt hj_pos, ne_of_gt hδ_pos, show (j : ℝ) + 1 ≠ 0 by positivity]; ring
          have h2 : 1 / (2 * θ₀ + (j : ℝ) * δ) - 1 / (2 * θ₀ + ((j + 1 : ℕ) : ℝ) * δ) ≤
              (1 / δ) / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
            have hden1 : 0 < 2 * θ₀ + (j : ℝ) * δ := by positivity
            have hden2 : 0 < 2 * θ₀ + ((j + 1 : ℕ) : ℝ) * δ := by positivity
            have heq : 1 / (2 * θ₀ + (j : ℝ) * δ) - 1 / (2 * θ₀ + ((j + 1 : ℕ) : ℝ) * δ) =
                δ / ((2 * θ₀ + (j : ℝ) * δ) * (2 * θ₀ + ((j + 1 : ℕ) : ℝ) * δ)) := by
              push_cast; field_simp [ne_of_gt hden1, ne_of_gt hden2]; ring
            rw [heq]
            have hmul_le : ((j : ℝ) * δ) * (((j + 1 : ℕ) : ℝ) * δ) ≤
                (2 * θ₀ + (j : ℝ) * δ) * (2 * θ₀ + ((j + 1 : ℕ) : ℝ) * δ) := by gcongr <;> linarith
            calc δ / ((2 * θ₀ + (j : ℝ) * δ) * (2 * θ₀ + ((j + 1 : ℕ) : ℝ) * δ))
                ≤ δ / (((j : ℝ) * δ) * (((j + 1 : ℕ) : ℝ) * δ)) :=
                  div_le_div_of_nonneg_left (le_of_lt hδ_pos) (by positivity) hmul_le
              _ = (1 / δ) / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
                  field_simp [ne_of_gt hδ_pos, ne_of_gt hj_pos, ne_of_gt hj1_pos]
          linarith [show (1 / δ) / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) + (1 / δ) / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) =
            (2 / δ) / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) by ring]
        calc ((j : ℝ) / (Real.log (j : ℝ)) ^ 2) * (gRn j - gRn (j + 1))
            ≤ ((j : ℝ) / (Real.log (j : ℝ)) ^ 2) * ((2 / δ) / ((j : ℝ) * ((j + 1 : ℕ) : ℝ))) := by
              gcongr
          _ = (2 / δ) * (1 / (((j + 1 : ℕ) : ℝ) * (Real.log (j : ℝ)) ^ 2)) := by
              field_simp [ne_of_gt hj_pos, ne_of_gt hj1_pos, ne_of_gt hδ_pos]
      calc ∑ j ∈ Finset.Ico T K_R, ((j : ℝ) / (Real.log (j : ℝ)) ^ 2) * (gRn j - gRn (j + 1))
          ≤ ∑ j ∈ Finset.Ico T K_R, (2 / δ) * (1 / (((j + 1 : ℕ) : ℝ) * (Real.log (j : ℝ)) ^ 2)) :=
            Finset.sum_le_sum hterm_le
        _ = (2 / δ) * ∑ j ∈ Finset.Ico T K_R, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (Real.log (j : ℝ)) ^ 2) := by
            rw [← Finset.mul_sum]
        _ ≤ (2 / δ) * (2 / Real.log (T : ℝ)) := by
            gcongr; exact sum_inv_mul_log_sq_le hT (by omega)
        _ ≤ (2 / δ) * 2 := by
            gcongr; exact div_le_self (by norm_num) (hlog_ge_one T hT)
        _ = 4 / δ := by ring
    linarith only [hfirst, hsecond, show 2 / δ + 4 / δ = 6 / δ by ring]
  have herr_B_R : B * (gRn K_R + ∑ j ∈ Finset.Ico T K_R, (gRn j - gRn (j + 1))) ≤
      2 * B / ((T : ℝ) * δ) := by
    rw [abel_const_identity gRn (by omega)]
    have hgT : gRn T ≤ 2 / ((T : ℝ) * δ) := by
      simp only [gRn, gR]
      have : 1 / (2 * θ₀ + (T : ℝ) * δ) ≤ 1 / ((T : ℝ) * δ) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith only [this, show 1 / ((T : ℝ) * δ) + 1 / ((T : ℝ) * δ) = 2 / ((T : ℝ) * δ) by ring]
    calc B * gRn T ≤ B * (2 / ((T : ℝ) * δ)) := by gcongr
      _ = 2 * B / ((T : ℝ) * δ) := by ring
  have hcomb_R :
      (1 / δ) * (Real.log (((K_R + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) +
        Real.log ((a + ((K_R + 1 : ℕ) : ℝ)) / (a + ((T + 1 : ℕ) : ℝ))) - 6 - 2 * B / (T : ℝ)) ≤
      ∑ k ∈ S_R, gR (Real.arccos (x k) - θ₀) := by
    have heq : (1 / δ) * (Real.log (((K_R + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) +
        Real.log ((a + ((K_R + 1 : ℕ) : ℝ)) / (a + ((T + 1 : ℕ) : ℝ))) - 6 - 2 * B / (T : ℝ)) =
        (1 / δ) * (Real.log (((K_R + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) +
        Real.log ((a + ((K_R + 1 : ℕ) : ℝ)) / (a + ((T + 1 : ℕ) : ℝ)))) - 6 / δ - 2 * B / ((T : ℝ) * δ) := by
      field_simp [ne_of_gt hδ_pos, ne_of_gt hT_pos]
    linarith only [hplug, hmain_R, herr_log_R, herr_B_R, heq]
  have hdiv_n :
      (1 / Real.pi) * (Real.log (((K_R + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) +
        Real.log ((a + ((K_R + 1 : ℕ) : ℝ)) / (a + ((T + 1 : ℕ) : ℝ))) - 6 - 2 * B / (T : ℝ)) ≤
      (∑ k ∈ S_R, gR (Real.arccos (x k) - θ₀)) / (n : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hcomb_R (le_of_lt hn_pos)
    have heq : (1 / δ) * (Real.log (((K_R + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) +
        Real.log ((a + ((K_R + 1 : ℕ) : ℝ)) / (a + ((T + 1 : ℕ) : ℝ))) - 6 - 2 * B / (T : ℝ)) / (n : ℝ) =
        (1 / Real.pi) * (Real.log (((K_R + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) +
        Real.log ((a + ((K_R + 1 : ℕ) : ℝ)) / (a + ((T + 1 : ℕ) : ℝ))) - 6 - 2 * B / (T : ℝ)) := by
      rw [← hnδ]; field_simp [ne_of_gt hn_pos, ne_of_gt hδ_pos]
    linarith only [h1, heq]
  linarith only [hstep_R, hminus2, hdiv_n]

private lemma erdos_lemma2_sum_lower_bound {n : ℕ} (hn : 100 ≤ n) {x : Fin n → ℝ} (hx : IsNodeSet x)
    {θ₀ : ℝ} (hθ₀_lo : 0 ≤ θ₀) (hθ₀_hi : θ₀ ≤ Real.pi / 2)
    (S : Finset (Fin n)) {T : ℕ} (hT : 3 ≤ T) {B : ℝ} (hB : 0 ≤ B)
    (hR : ∀ j : ℕ, T ≤ j → (j : ℝ) * (Real.pi / (n : ℝ)) ≤ Real.pi - θ₀ →
      (j : ℝ) * (1 - 1 / (Real.log (j : ℝ)) ^ 2) - B ≤
        ((S.filter fun k => θ₀ < Real.arccos (x k) ∧
          Real.arccos (x k) ≤ θ₀ + (j : ℝ) * (Real.pi / (n : ℝ))).card : ℝ))
    (hL : ∀ j : ℕ, T ≤ j → (j : ℝ) * (Real.pi / (n : ℝ)) ≤ θ₀ →
      (j : ℝ) * (1 - 1 / (Real.log (j : ℝ)) ^ 2) - B ≤
        ((S.filter fun k => θ₀ - (j : ℝ) * (Real.pi / (n : ℝ)) ≤ Real.arccos (x k) ∧
          Real.arccos (x k) < θ₀).card : ℝ)) :
    2 / Real.pi * Real.log (n : ℝ) - 2 / Real.pi * Real.log (T : ℝ) -
      3 * B / (Real.pi * (T : ℝ)) - 20 ≤
      ∑ k ∈ S, if x k = Real.cos θ₀ then (0 : ℝ) else
        Real.sin (Real.arccos (x k)) / ((n : ℝ) * |Real.cos θ₀ - x k|) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hterm_nn : ∀ k : Fin n, 0 ≤ (if x k = Real.cos θ₀ then (0 : ℝ) else
      Real.sin (Real.arccos (x k)) / ((n : ℝ) * |Real.cos θ₀ - x k|)) := by
    intro k
    split_ifs
    · exact le_refl 0
    · exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _))
        (by positivity)
  -- Trivial case: T > n / 4
  by_cases hT_big : n / 4 < T
  · have hsum_nn : 0 ≤ ∑ k ∈ S, if x k = Real.cos θ₀ then (0 : ℝ) else
        Real.sin (Real.arccos (x k)) / ((n : ℝ) * |Real.cos θ₀ - x k|) :=
      Finset.sum_nonneg fun k _ => hterm_nn k
    have hn_le : (n : ℝ) ≤ 5 * (T : ℝ) := by exact_mod_cast (show n ≤ 5 * T by omega)
    have hlog_le : Real.log (n : ℝ) - Real.log (T : ℝ) ≤ Real.log 5 := by
      rw [← Real.log_div (ne_of_gt hn_pos) (ne_of_gt hT_pos)]
      exact Real.log_le_log (div_pos hn_pos hT_pos) ((div_le_iff₀ hT_pos).mpr hn_le)
    have hlog5 : Real.log 5 ≤ 4 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5); linarith
    have h2pi_lt : 2 / Real.pi < 1 := by rw [div_lt_one hpi_pos]; linarith
    have hB_nn : 0 ≤ 3 * B / (Real.pi * (T : ℝ)) := by positivity
    have hmul : 2 / Real.pi * (Real.log (n : ℝ) - Real.log (T : ℝ)) ≤ 4 := by
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hpi_pos]
    linarith
  push Not at hT_big
  -- Main case: T ≤ n / 4
  set δ : ℝ := Real.pi / (n : ℝ)
  have hδ_pos : 0 < δ := div_pos hpi_pos hn_pos
  have hnδ : (n : ℝ) * δ = Real.pi := by simp only [δ]; field_simp [ne_of_gt hn_pos]
  set K_R : ℕ := Nat.floor ((Real.pi - θ₀) / δ)
  set K_L : ℕ := Nat.floor (θ₀ / δ)
  set a : ℝ := 2 * θ₀ / δ
  have ha_nn : 0 ≤ a := by positivity
  have hKR_ge : (n : ℝ) / 2 - 1 ≤ (K_R : ℝ) := by
    have h1 : (n : ℝ) / 2 ≤ (Real.pi - θ₀) / δ := by
      rw [le_div_iff₀ hδ_pos]; simp only [δ]; field_simp [ne_of_gt hn_pos]; linarith
    have h2 : (Real.pi - θ₀) / δ - 1 < (K_R : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hKR_ge_48 : 48 ≤ K_R := by
    have : (48 : ℝ) < (K_R : ℝ) := by
      have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact_mod_cast le_of_lt this
  have hT_lt_KR : T + 1 ≤ K_R := by
    have h1 : (T : ℝ) ≤ (n : ℝ) / 4 := by
      have : 4 * T ≤ n := by omega
      have hcast : (4 : ℝ) * (T : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have h2 : (T : ℝ) + 1 < (K_R : ℝ) := by
      have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact_mod_cast le_of_lt h2
  have hKR_bound : (K_R : ℝ) * δ ≤ Real.pi - θ₀ := by
    have h := Nat.floor_le (a := (Real.pi - θ₀) / δ) (div_nonneg (by linarith) (le_of_lt hδ_pos))
    exact (le_div_iff₀ hδ_pos).mp h
  have hKL_bound : (K_L : ℝ) * δ ≤ θ₀ := by
    have h := Nat.floor_le (a := θ₀ / δ) (div_nonneg hθ₀_lo (le_of_lt hδ_pos))
    exact (le_div_iff₀ hδ_pos).mp h
  have ha_ge : 2 * (K_L : ℝ) ≤ a := by
    simp only [a]; rw [le_div_iff₀ hδ_pos]; linarith
  have ha_le : a ≤ 2 * (K_L : ℝ) + 2 := by
    have h := Nat.lt_floor_add_one (θ₀ / δ)
    have h1 : θ₀ / δ < (K_L : ℝ) + 1 := h
    simp only [a]
    have heq : 2 * θ₀ / δ = 2 * (θ₀ / δ) := by ring
    linarith
  have hlog_ge_one : ∀ j : ℕ, 3 ≤ j → 1 ≤ Real.log (j : ℝ) := by
    intro j hj
    have hexp : Real.exp 1 ≤ (j : ℝ) := le_trans (le_of_lt Real.exp_one_lt_d9) (by
      have : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (j : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
  -- Split S into right set S_R and left set S_L (disjoint!)
  let S_R : Finset (Fin n) := S.filter fun k =>
    0 < Real.arccos (x k) - θ₀ ∧ Real.arccos (x k) - θ₀ ≤ (K_R : ℝ) * δ
  let S_L : Finset (Fin n) := S.filter fun k =>
    0 < θ₀ - Real.arccos (x k) ∧ θ₀ - Real.arccos (x k) ≤ (K_L : ℝ) * δ
  have hdisj : Disjoint S_R S_L := by
    rw [Finset.disjoint_left]
    intro k hkR hkL
    simp only [S_R, S_L, Finset.mem_filter] at hkR hkL
    linarith [hkR.2.1, hkL.2.1]
  have hsub_union : S_R ∪ S_L ⊆ S := by
    intro k hk
    rcases Finset.mem_union.mp hk with h | h <;> exact (Finset.mem_filter.mp h).1
  have hsplit_sum :
      (∑ k ∈ S_R, Real.sin (Real.arccos (x k)) / ((n : ℝ) * |Real.cos θ₀ - x k|)) +
      (∑ k ∈ S_L, Real.sin (Real.arccos (x k)) / ((n : ℝ) * |Real.cos θ₀ - x k|)) ≤
      ∑ k ∈ S, if x k = Real.cos θ₀ then (0 : ℝ) else
        Real.sin (Real.arccos (x k)) / ((n : ℝ) * |Real.cos θ₀ - x k|) := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun k _ _ => hterm_nn k)
    rw [Finset.sum_union hdisj] at hsub
    refine le_trans (add_le_add ?_ ?_) hsub
    · refine Finset.sum_le_sum fun k hk => ?_
      simp only [S_R, Finset.mem_filter] at hk
      have hne : x k ≠ Real.cos θ₀ := by
        intro heq
        have harc : Real.arccos (x k) = θ₀ := by
          rw [heq, Real.arccos_cos hθ₀_lo (by linarith)]
        linarith [hk.2.1]
      simp [hne]
    · refine Finset.sum_le_sum fun k hk => ?_
      simp only [S_L, Finset.mem_filter] at hk
      have hne : x k ≠ Real.cos θ₀ := by
        intro heq
        have harc : Real.arccos (x k) = θ₀ := by
          rw [heq, Real.arccos_cos hθ₀_lo (by linarith)]
        linarith [hk.2.1]
      simp [hne]
  -- RIGHT SUM LOWER BOUND
  have hright_bound :
      (1 / Real.pi) * (Real.log (((K_R + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) +
        Real.log ((a + ((K_R + 1 : ℕ) : ℝ)) / (a + ((T + 1 : ℕ) : ℝ))) -
        6 - 2 * B / (T : ℝ)) - 2 ≤
      ∑ k ∈ S_R, Real.sin (Real.arccos (x k)) / ((n : ℝ) * |Real.cos θ₀ - x k|) :=
    erdos_lemma2_right hn hx hθ₀_lo hθ₀_hi S hT hB hT_lt_KR hR
  -- Now split on K_L ≤ T vs T + 1 ≤ K_L
  by_cases hKL_small : K_L ≤ T
  · -- Right sum alone gives 2/π * log n - 2/π * log T - 2*B/(π*T) - O(1)
    have hleft_nn : 0 ≤ ∑ k ∈ S_L, Real.sin (Real.arccos (x k)) / ((n : ℝ) * |Real.cos θ₀ - x k|) :=
      Finset.sum_nonneg fun k _ => div_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)) (by positivity)
    have hlog_comb :
        2 * Real.log (n : ℝ) - 2 * Real.log (T : ℝ) - 4 ≤
        Real.log (((K_R + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) +
        Real.log ((a + ((K_R + 1 : ℕ) : ℝ)) / (a + ((T + 1 : ℕ) : ℝ))) := by
      have hT3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have hKR1 : (n : ℝ) / 2 ≤ ((K_R + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hT1 : ((T + 1 : ℕ) : ℝ) ≤ 2 * (T : ℝ) := by push_cast; linarith
      have haT1 : a + ((T + 1 : ℕ) : ℝ) ≤ 4 * (T : ℝ) := by
        have hKL_cast : (K_L : ℝ) ≤ (T : ℝ) := by exact_mod_cast hKL_small
        push_cast; linarith
      have h1 : (n : ℝ) / (4 * (T : ℝ)) ≤ ((K_R + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hKR1, hT1, hn_pos, hT_pos]
      have h2 : (n : ℝ) / (8 * (T : ℝ)) ≤ (a + ((K_R + 1 : ℕ) : ℝ)) / (a + ((T + 1 : ℕ) : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hKR1, haT1, ha_nn, hn_pos, hT_pos]
      have hlog1 : Real.log ((n : ℝ) / (4 * (T : ℝ))) ≤ Real.log (((K_R + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) :=
        Real.log_le_log (by positivity) h1
      have hlog2 : Real.log ((n : ℝ) / (8 * (T : ℝ))) ≤ Real.log ((a + ((K_R + 1 : ℕ) : ℝ)) / (a + ((T + 1 : ℕ) : ℝ))) :=
        Real.log_le_log (by positivity) h2
      have hprod : Real.log ((n : ℝ) / (4 * (T : ℝ))) + Real.log ((n : ℝ) / (8 * (T : ℝ))) =
          2 * Real.log (n : ℝ) - 2 * Real.log (T : ℝ) - Real.log 32 := by
        rw [Real.log_div (ne_of_gt hn_pos) (by positivity),
          Real.log_div (ne_of_gt hn_pos) (by positivity),
          Real.log_mul (by norm_num) (ne_of_gt hT_pos),
          Real.log_mul (by norm_num) (ne_of_gt hT_pos)]
        have h32 : Real.log 4 + Real.log 8 = Real.log 32 := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
        linarith
      have hlog32 : Real.log 32 ≤ 4 := by
        have h32_lt : (32 : ℝ) ≤ Real.exp 4 := by
          have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hpow : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := by gcongr
          rw [← Real.exp_nat_mul] at hpow; norm_num at hpow ⊢; linarith
        calc Real.log 32 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h32_lt
          _ = 4 := Real.log_exp 4
      linarith
    have hB_le : 2 * B / (Real.pi * (T : ℝ)) ≤ 3 * B / (Real.pi * (T : ℝ)) := by
      gcongr; norm_num
    have h1pi : (1 / Real.pi) * (2 * Real.log (n : ℝ) - 2 * Real.log (T : ℝ) - 10 - 2 * B / (T : ℝ)) =
        2 / Real.pi * Real.log (n : ℝ) - 2 / Real.pi * Real.log (T : ℝ) - 10 / Real.pi -
        2 * B / (Real.pi * (T : ℝ)) := by
      field_simp [ne_of_gt hpi_pos, ne_of_gt hT_pos]
    have h10pi : 10 / Real.pi ≤ 4 := by rw [div_le_iff₀ hpi_pos]; linarith
    have hinv_pi_pos : 0 < 1 / Real.pi := one_div_pos.mpr hpi_pos
    nlinarith only [hsplit_sum, hright_bound, hleft_nn, hlog_comb, hB_le, h1pi, h10pi, hinv_pi_pos]
  · -- Case T + 1 ≤ K_L: add left sum lower bound
    push Not at hKL_small
    have hKL_ge : T + 1 ≤ K_L := hKL_small
    have hleft_bound :
        (1 / Real.pi) * (Real.log (((K_L + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) - 5 - B / (T : ℝ)) - 1 ≤
        ∑ k ∈ S_L, Real.sin (Real.arccos (x k)) / ((n : ℝ) * |Real.cos θ₀ - x k|) :=
      erdos_lemma2_left hn hx hθ₀_lo hθ₀_hi S hT hB hKL_ge hL
    -- Combine right + left log terms
    have hlog_comb :
        2 * Real.log (n : ℝ) - 2 * Real.log (T : ℝ) - 5 ≤
        Real.log (((K_R + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) +
        Real.log ((a + ((K_R + 1 : ℕ) : ℝ)) / (a + ((T + 1 : ℕ) : ℝ))) +
        Real.log (((K_L + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) := by
      have hT3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have hKR1 : (n : ℝ) / 2 ≤ ((K_R + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hT1 : ((T + 1 : ℕ) : ℝ) ≤ 2 * (T : ℝ) := by push_cast; linarith
      have haT_le : a + ((T + 1 : ℕ) : ℝ) ≤ 4 * ((K_L + 1 : ℕ) : ℝ) := by
        have h1 : ((T + 1 : ℕ) : ℝ) ≤ (K_L : ℝ) := by exact_mod_cast hKL_ge
        push_cast at h1 ⊢; linarith only [h1, ha_le]
      have hprod_ge :
          (n : ℝ) ^ 2 / (64 * (T : ℝ) ^ 2) ≤
          (((K_R + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) *
          ((a + ((K_R + 1 : ℕ) : ℝ)) / (a + ((T + 1 : ℕ) : ℝ))) *
          (((K_L + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) := by
        have h1 : (n : ℝ) / (4 * (T : ℝ)) ≤ ((K_R + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hKR1, hT1, hn_pos, hT_pos]
        have h2 : (n : ℝ) / (16 * (T : ℝ)) ≤
            ((a + ((K_R + 1 : ℕ) : ℝ)) / (a + ((T + 1 : ℕ) : ℝ))) *
            (((K_L + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          have hnum : (n : ℝ) / 2 * ((K_L + 1 : ℕ) : ℝ) ≤ (a + ((K_R + 1 : ℕ) : ℝ)) * ((K_L + 1 : ℕ) : ℝ) := by
            gcongr; linarith
          have hden : (a + ((T + 1 : ℕ) : ℝ)) * ((T + 1 : ℕ) : ℝ) ≤ 4 * ((K_L + 1 : ℕ) : ℝ) * (2 * (T : ℝ)) := by
            gcongr
          nlinarith only [hnum, hden, hn_pos, hT_pos]
        calc (n : ℝ) ^ 2 / (64 * (T : ℝ) ^ 2)
            = ((n : ℝ) / (4 * (T : ℝ))) * ((n : ℝ) / (16 * (T : ℝ))) := by ring
          _ ≤ (((K_R + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) *
              (((a + ((K_R + 1 : ℕ) : ℝ)) / (a + ((T + 1 : ℕ) : ℝ))) *
               (((K_L + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ))) := by gcongr
          _ = _ := by ring
      have hlog_ge := Real.log_le_log (by positivity) hprod_ge
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)] at hlog_ge
      have hlhs : Real.log ((n : ℝ) ^ 2 / (64 * (T : ℝ) ^ 2)) =
          2 * Real.log (n : ℝ) - 2 * Real.log (T : ℝ) - Real.log 64 := by
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_pow]; push_cast; ring
      have hlog64 : Real.log 64 ≤ 5 := by
        have h64_lt : (64 : ℝ) ≤ Real.exp 5 := by
          have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hpow : (2.7 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := by gcongr
          rw [← Real.exp_nat_mul] at hpow; norm_num at hpow ⊢; linarith
        calc Real.log 64 ≤ Real.log (Real.exp 5) := Real.log_le_log (by norm_num) h64_lt
          _ = 5 := Real.log_exp 5
      linarith
    have h1pi : (1 / Real.pi) * (2 * Real.log (n : ℝ) - 2 * Real.log (T : ℝ) - 16 - 3 * B / (T : ℝ)) =
        2 / Real.pi * Real.log (n : ℝ) - 2 / Real.pi * Real.log (T : ℝ) - 16 / Real.pi -
        3 * B / (Real.pi * (T : ℝ)) := by
      field_simp [ne_of_gt hpi_pos, ne_of_gt hT_pos]
    have h16pi : 16 / Real.pi ≤ 6 := by rw [div_le_iff₀ hpi_pos]; linarith
    have hinv_pi_pos : 0 < 1 / Real.pi := one_div_pos.mpr hpi_pos
    have hstep : 1 / Real.pi * (2 * Real.log (n : ℝ) - 2 * Real.log (T : ℝ) - 16 - 3 * B / (T : ℝ)) - 3 ≤
        (1 / Real.pi * (Real.log (((K_R + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) +
          Real.log ((a + ((K_R + 1 : ℕ) : ℝ)) / (a + ((T + 1 : ℕ) : ℝ))) - 6 - 2 * B / (T : ℝ)) - 2) +
        (1 / Real.pi * (Real.log (((K_L + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) - 5 - B / (T : ℝ)) - 1) := by
      have hdiff : (Real.log (((K_R + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) +
          Real.log ((a + ((K_R + 1 : ℕ) : ℝ)) / (a + ((T + 1 : ℕ) : ℝ))) - 6 - 2 * B / (T : ℝ)) +
          (Real.log (((K_L + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) - 5 - B / (T : ℝ)) -
          (2 * Real.log (n : ℝ) - 2 * Real.log (T : ℝ) - 16 - 3 * B / (T : ℝ)) =
          (Real.log (((K_R + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ)) +
          Real.log ((a + ((K_R + 1 : ℕ) : ℝ)) / (a + ((T + 1 : ℕ) : ℝ))) +
          Real.log (((K_L + 1 : ℕ) : ℝ) / ((T + 1 : ℕ) : ℝ))) -
          (2 * Real.log (n : ℝ) - 2 * Real.log (T : ℝ) - 5) := by ring
      nlinarith only [hlog_comb, hdiff, hinv_pi_pos]
    linarith only [hsplit_sum, hright_bound, hleft_bound, hstep, h1pi, h16pi]

/-- Erdős Lemma 3 (per-node lower bound inside a `t * π / n` neighborhood):
if `|θ_k - θ₀| ≤ t * π / n` (`t ≥ 1`), then
`1 / (4 * π^2 * t^2) ≤ max (sin θ_k) (1 / (2 * n)) / (n * |cos θ₀ - cos θ_k|)`. -/
private lemma erdos_lemma3_node_bound {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {θ₀ θ : ℝ} (hθ₀ : θ₀ ∈ Set.Icc (0 : ℝ) Real.pi) (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi)
    (hne : θ ≠ θ₀) (hdist : |θ - θ₀| ≤ (t : ℝ) * Real.pi / (n : ℝ)) :
    1 / (4 * Real.pi ^ 2 * (t : ℝ) ^ 2) ≤
      max (Real.sin θ) (1 / (2 * (n : ℝ))) / ((n : ℝ) * |Real.cos θ₀ - Real.cos θ|) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hcos_ne : Real.cos θ₀ ≠ Real.cos θ := by
    intro heq
    exact hne (Real.injOn_cos hθ hθ₀ heq.symm)
  have hdiff_pos : 0 < |Real.cos θ₀ - Real.cos θ| := abs_pos.mpr (sub_ne_zero.mpr hcos_ne)
  -- By MVT, |cos θ₀ - cos θ| ≤ |θ - θ₀| * (sin θ + |θ - θ₀|)
  have hcos_ub : |Real.cos θ₀ - Real.cos θ| ≤ |θ - θ₀| * (Real.sin θ + |θ - θ₀|) := by
    have hmvt : ∃ ξ ∈ Set.uIcc θ θ₀, |Real.cos θ₀ - Real.cos θ| = |Real.sin ξ| * |θ₀ - θ| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope Real.cos hlt
          Real.continuous_cos.continuousOn Real.differentiable_cos.differentiableOn
        refine ⟨ξ, Set.Ioo_subset_Icc_self hξ |> fun h => by rwa [Set.uIcc_of_le (le_of_lt hlt)], ?_⟩
        rw [Real.deriv_cos] at hslope
        have h1 : Real.cos θ₀ - Real.cos θ = -Real.sin ξ * (θ₀ - θ) := by
          field_simp [show θ₀ - θ ≠ 0 by linarith] at hslope; linarith
        rw [h1, abs_mul, abs_neg]
      · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope Real.cos hgt
          Real.continuous_cos.continuousOn Real.differentiable_cos.differentiableOn
        refine ⟨ξ, Set.Ioo_subset_Icc_self hξ |> fun h => by rwa [Set.uIcc_of_ge (le_of_lt hgt)], ?_⟩
        rw [Real.deriv_cos] at hslope
        have h1 : Real.cos θ - Real.cos θ₀ = -Real.sin ξ * (θ - θ₀) := by
          field_simp [show θ - θ₀ ≠ 0 by linarith] at hslope; linarith
        have h2 : Real.cos θ₀ - Real.cos θ = Real.sin ξ * (θ - θ₀) := by linarith
        rw [h2, abs_mul, abs_sub_comm θ θ₀]
    rcases hmvt with ⟨ξ, hξ, heq⟩
    rw [heq, abs_sub_comm θ₀ θ, mul_comm]
    have hξ_dist : |ξ - θ| ≤ |θ - θ₀| := by
      rw [Set.mem_uIcc] at hξ
      rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
    have hsin_lip : |Real.sin ξ - Real.sin θ| ≤ |ξ - θ| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul ξ θ
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hsin_ub : |Real.sin ξ| ≤ Real.sin θ + |θ - θ₀| := by
      have h1 : |Real.sin ξ| - |Real.sin θ| ≤ |Real.sin ξ - Real.sin θ| := abs_sub_abs_le_abs_sub _ _
      rw [abs_of_nonneg hsin_nn] at h1
      linarith
    gcongr
  by_cases hcase : |θ - θ₀| ≤ Real.sin θ
  · -- sin θ ≥ |θ - θ₀|, so |cos θ₀ - cos θ| ≤ 2 * |θ - θ₀| * sin θ ≤ 2 * (t*π/n) * sin θ
    have hsin_pos : 0 < Real.sin θ := lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hne)) hcase
    have hub : |Real.cos θ₀ - Real.cos θ| ≤ 2 * ((t : ℝ) * Real.pi / (n : ℝ)) * Real.sin θ := by
      calc |Real.cos θ₀ - Real.cos θ| ≤ |θ - θ₀| * (Real.sin θ + |θ - θ₀|) := hcos_ub
        _ ≤ |θ - θ₀| * (2 * Real.sin θ) := by gcongr; linarith
        _ ≤ ((t : ℝ) * Real.pi / (n : ℝ)) * (2 * Real.sin θ) := by gcongr
        _ = 2 * ((t : ℝ) * Real.pi / (n : ℝ)) * Real.sin θ := by ring
    have hbound1 : 1 / (2 * Real.pi * (t : ℝ)) ≤ Real.sin θ / ((n : ℝ) * |Real.cos θ₀ - Real.cos θ|) := by
      rw [div_le_div_iff₀ (by positivity) (mul_pos hn_pos hdiff_pos), one_mul]
      have hmul : (n : ℝ) * |Real.cos θ₀ - Real.cos θ| ≤ 2 * (t : ℝ) * Real.pi * Real.sin θ := by
        calc (n : ℝ) * |Real.cos θ₀ - Real.cos θ|
            ≤ (n : ℝ) * (2 * ((t : ℝ) * Real.pi / (n : ℝ)) * Real.sin θ) := by gcongr
          _ = 2 * (t : ℝ) * Real.pi * Real.sin θ := by field_simp [ne_of_gt hn_pos]
      linarith
    have hle_max : Real.sin θ / ((n : ℝ) * |Real.cos θ₀ - Real.cos θ|) ≤
        max (Real.sin θ) (1 / (2 * (n : ℝ))) / ((n : ℝ) * |Real.cos θ₀ - Real.cos θ|) := by
      gcongr; exact le_max_left _ _
    have hcomp : 1 / (4 * Real.pi ^ 2 * (t : ℝ) ^ 2) ≤ 1 / (2 * Real.pi * (t : ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have hpt : 1 ≤ Real.pi * (t : ℝ) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hpt (by positivity : (0 : ℝ) ≤ Real.pi * (t : ℝ))]
    linarith
  · -- sin θ < |θ - θ₀|, so |cos θ₀ - cos θ| ≤ 2 * (t*π/n)^2
    push Not at hcase
    have hub : |Real.cos θ₀ - Real.cos θ| ≤ 2 * ((t : ℝ) * Real.pi / (n : ℝ)) ^ 2 := by
      calc |Real.cos θ₀ - Real.cos θ| ≤ |θ - θ₀| * (Real.sin θ + |θ - θ₀|) := hcos_ub
        _ ≤ |θ - θ₀| * (2 * |θ - θ₀|) := by gcongr; linarith
        _ = 2 * |θ - θ₀| ^ 2 := by ring
        _ ≤ 2 * ((t : ℝ) * Real.pi / (n : ℝ)) ^ 2 := by gcongr
    have hbound2 : 1 / (4 * Real.pi ^ 2 * (t : ℝ) ^ 2) ≤
        (1 / (2 * (n : ℝ))) / ((n : ℝ) * |Real.cos θ₀ - Real.cos θ|) := by
      rw [div_le_div_iff₀ (by positivity) (mul_pos hn_pos hdiff_pos), one_mul]
      have hmul : (n : ℝ) * |Real.cos θ₀ - Real.cos θ| ≤ 2 * Real.pi ^ 2 * (t : ℝ) ^ 2 / (n : ℝ) := by
        calc (n : ℝ) * |Real.cos θ₀ - Real.cos θ|
            ≤ (n : ℝ) * (2 * ((t : ℝ) * Real.pi / (n : ℝ)) ^ 2) := by gcongr
          _ = 2 * Real.pi ^ 2 * (t : ℝ) ^ 2 / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
      have heq : 1 / (2 * (n : ℝ)) * (4 * Real.pi ^ 2 * (t : ℝ) ^ 2) =
          2 * Real.pi ^ 2 * (t : ℝ) ^ 2 / (n : ℝ) := by field_simp [ne_of_gt hn_pos]; ring
      linarith
    have hle_max : (1 / (2 * (n : ℝ))) / ((n : ℝ) * |Real.cos θ₀ - Real.cos θ|) ≤
        max (Real.sin θ) (1 / (2 * (n : ℝ))) / ((n : ℝ) * |Real.cos θ₀ - Real.cos θ|) := by
      gcongr; exact le_max_right _ _
    linarith

/-! ## Section 5: Erdős Lemma 6 (Sparse-Interval Blow-Up via Blended Polynomial) -/

private lemma log_ge_sixty_of_ge {t : ℕ} (ht : 3 ^ 60 ≤ t) :
    (60 : ℝ) ≤ Real.log (t : ℝ) := by
  have hexp : Real.exp 60 ≤ (t : ℝ) := by
    have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have hpow : (Real.exp 1) ^ 60 ≤ (3 : ℝ) ^ 60 := by gcongr
    rw [← Real.exp_nat_mul] at hpow
    have h60 : ((60 : ℕ) : ℝ) * 1 = 60 := by norm_num
    rw [h60] at hpow
    have hcast : (3 : ℝ) ^ 60 ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  calc (60 : ℝ) = Real.log (Real.exp 60) := (Real.log_exp 60).symm
    _ ≤ Real.log (t : ℝ) := Real.log_le_log (Real.exp_pos 60) hexp

private lemma thousand_mul_log_pow7_le {t : ℕ} (ht : 3 ^ 60 ≤ t) :
    1000 * (Real.log (t : ℝ)) ^ 7 ≤ (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : 0 < t := lt_of_lt_of_le (by positivity) ht
    exact_mod_cast this
  have hL : (60 : ℝ) ≤ Real.log (t : ℝ) := log_ge_sixty_of_ge ht
  set u : ℝ := Real.log (t : ℝ) / 2
  have hu30 : (30 : ℝ) ≤ u := by simp only [u]; linarith
  have hu_nn : 0 ≤ u := by linarith
  have hpow7 : u ^ 7 / (Nat.factorial 7 : ℝ) ≤ Real.exp u :=
    Real.pow_div_factorial_le_exp u hu_nn 7
  have hfac7 : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
  rw [hfac7] at hpow7
  have hL7 : (Real.log (t : ℝ)) ^ 7 ≤ 645120 * Real.exp u := by
    have h1 : (Real.log (t : ℝ)) ^ 7 = 128 * u ^ 7 := by simp only [u]; ring
    linarith
  have heu_ge : (1000 : ℝ) * 645120 ≤ Real.exp u := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h230 : (2 : ℝ) ^ 30 ≤ (Real.exp 1) ^ 30 := by gcongr
    rw [← Real.exp_nat_mul] at h230
    have h30 : Real.exp 30 ≤ Real.exp u := Real.exp_le_exp.mpr hu30
    norm_num at h230
    linarith
  have heu_sq : Real.exp u * Real.exp u = (t : ℝ) := by
    rw [← Real.exp_add]
    have : u + u = Real.log (t : ℝ) := by simp only [u]; ring
    rw [this, Real.exp_log ht_pos]
  have heu_pos : 0 < Real.exp u := Real.exp_pos u
  nlinarith

/-- Chebyshev root angles `φ j = (2*j + 1) * π / (2*m)` for `j : Fin m`:
count in `[u, v]` is at least `m * (v - u) / π - 1`, and every `θ ∈ [0, π]` is within
`π / (2 * m)` of some `φ j`. -/
private lemma chebyshev_roots_count {m : ℕ} (hm : 1 ≤ m) {u v : ℝ}
    (hu : 0 ≤ u) (_huv : u ≤ v) (hv : v ≤ Real.pi) :
    (m : ℝ) * (v - u) / Real.pi - 1 ≤
      ((Finset.univ.filter fun j : Fin m =>
        u ≤ ((2 * (j : ℝ) + 1) * Real.pi) / (2 * (m : ℝ)) ∧
        ((2 * (j : ℝ) + 1) * Real.pi) / (2 * (m : ℝ)) ≤ v).card : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  set α : ℝ := (m : ℝ) * u / Real.pi - 1 / 2
  set β : ℝ := (m : ℝ) * v / Real.pi - 1 / 2
  by_cases hβ : β < 0
  · have hα_ge : -1 / 2 ≤ α := by
      simp only [α]
      have : 0 ≤ (m : ℝ) * u / Real.pi := by positivity
      linarith
    have hsub : (m : ℝ) * (v - u) / Real.pi = β - α := by simp only [α, β]; ring
    have : (m : ℝ) * (v - u) / Real.pi - 1 ≤ 0 := by linarith
    exact le_trans this (Nat.cast_nonneg _)
  push Not at hβ
  set j_lo : ℕ := Nat.ceil α
  set j_hi : ℕ := Nat.floor β
  have hjhi_lt : j_hi < m := by
    have hβ_lt : β < (m : ℝ) := by
      have h1 : (m : ℝ) * v / Real.pi ≤ (m : ℝ) := by
        rw [div_le_iff₀ hpi_pos]; nlinarith
      simp only [β]; linarith
    have hcast : (j_hi : ℝ) ≤ β := Nat.floor_le hβ
    have : (j_hi : ℝ) < (m : ℝ) := lt_of_le_of_lt hcast hβ_lt
    exact_mod_cast this
  by_cases hord : j_hi < j_lo
  · have h1 : (j_lo : ℝ) < α + 1 := by
      by_cases hα : 0 ≤ α
      · exact Nat.ceil_lt_add_one hα
      · push Not at hα
        have hzero : j_lo = 0 := Nat.ceil_eq_zero.mpr (le_of_lt hα)
        have hα_ge : -1 / 2 ≤ α := by
          simp only [α]
          have : 0 ≤ (m : ℝ) * u / Real.pi := by positivity
          linarith
        rw [hzero]; push_cast; linarith
    have h2 : β - 1 < (j_hi : ℝ) := Nat.sub_one_lt_floor β
    have h3 : (j_hi : ℝ) + 1 ≤ (j_lo : ℝ) := by exact_mod_cast hord
    have hsub : (m : ℝ) * (v - u) / Real.pi = β - α := by simp only [α, β]; ring
    have : (m : ℝ) * (v - u) / Real.pi - 1 ≤ 0 := by linarith
    exact le_trans this (Nat.cast_nonneg _)
  push Not at hord
  -- Every j ∈ Icc j_lo j_hi maps into the filtered Finset
  let f : ℕ → Fin m := fun j => ⟨min j (m - 1), by omega⟩
  have hmem : ∀ j ∈ Finset.Icc j_lo j_hi,
      f j ∈ Finset.univ.filter fun k : Fin m =>
        u ≤ ((2 * (k : ℝ) + 1) * Real.pi) / (2 * (m : ℝ)) ∧
        ((2 * (k : ℝ) + 1) * Real.pi) / (2 * (m : ℝ)) ≤ v := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_lt : j < m := lt_of_le_of_lt hj.2 hjhi_lt
    have hfj : ((f j : Fin m) : ℕ) = j := by simp only [f]; omega
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [hfj]
      have hα_le : α ≤ (j : ℝ) := le_trans (Nat.le_ceil α) (by exact_mod_cast hj.1)
      rw [le_div_iff₀ (by positivity)]
      simp only [α] at hα_le
      have hmul := mul_le_mul_of_nonneg_right hα_le (le_of_lt hpi_pos)
      have heq : ((m : ℝ) * u / Real.pi - 1 / 2) * Real.pi = (m : ℝ) * u - Real.pi / 2 := by
        field_simp [ne_of_gt hpi_pos]
      linarith
    · rw [hfj]
      have hj_le : (j : ℝ) ≤ β := le_trans (by exact_mod_cast hj.2) (Nat.floor_le hβ)
      rw [div_le_iff₀ (by positivity)]
      simp only [β] at hj_le
      have hmul := mul_le_mul_of_nonneg_right hj_le (le_of_lt hpi_pos)
      have heq : ((m : ℝ) * v / Real.pi - 1 / 2) * Real.pi = (m : ℝ) * v - Real.pi / 2 := by
        field_simp [ne_of_gt hpi_pos]
      linarith
  have hinj : Set.InjOn f (Finset.Icc j_lo j_hi : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have hval := congrArg Fin.val hab
    simp only [f] at hval
    omega
  have hcard_le : (Finset.Icc j_lo j_hi).card ≤
      (Finset.univ.filter fun k : Fin m =>
        u ≤ ((2 * (k : ℝ) + 1) * Real.pi) / (2 * (m : ℝ)) ∧
        ((2 * (k : ℝ) + 1) * Real.pi) / (2 * (m : ℝ)) ≤ v).card := by
    calc (Finset.Icc j_lo j_hi).card
        = ((Finset.Icc j_lo j_hi).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ _ := Finset.card_le_card (Finset.image_subset_iff.mpr hmem)
  have hcard_Icc : (Finset.Icc j_lo j_hi).card = j_hi + 1 - j_lo := Nat.card_Icc j_lo j_hi
  have h1 : (j_lo : ℝ) < α + 1 := by
    by_cases hα : 0 ≤ α
    · exact Nat.ceil_lt_add_one hα
    · push Not at hα
      have hzero : j_lo = 0 := Nat.ceil_eq_zero.mpr (le_of_lt hα)
      have hα_ge : -1 / 2 ≤ α := by
        simp only [α]
        have : 0 ≤ (m : ℝ) * u / Real.pi := by positivity
        linarith
      rw [hzero]; push_cast; linarith
  have h2 : β - 1 < (j_hi : ℝ) := Nat.sub_one_lt_floor β
  have hsub : (m : ℝ) * (v - u) / Real.pi = β - α := by simp only [α, β]; ring
  have hcast : ((j_hi + 1 - j_lo : ℕ) : ℝ) = (j_hi : ℝ) + 1 - (j_lo : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hle_r : ((j_hi + 1 - j_lo : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun k : Fin m =>
        u ≤ ((2 * (k : ℝ) + 1) * Real.pi) / (2 * (m : ℝ)) ∧
        ((2 * (k : ℝ) + 1) * Real.pi) / (2 * (m : ℝ)) ≤ v).card : ℝ) := by
    rw [← hcard_Icc]; exact_mod_cast hcard_le
  linarith

private lemma chebyshev_roots_cover {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ_lo : 0 ≤ θ) (hθ_hi : θ ≤ Real.pi) :
    ∃ j : Fin m, |θ - ((2 * (j : ℝ) + 1) * Real.pi) / (2 * (m : ℝ))| ≤ Real.pi / (2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  by_cases htop : θ = Real.pi
  · refine ⟨⟨m - 1, by omega⟩, ?_⟩
    rw [htop]
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; push_cast; ring
    simp only [hcast]
    have heq : Real.pi - (2 * ((m : ℝ) - 1) + 1) * Real.pi / (2 * (m : ℝ)) = Real.pi / (2 * (m : ℝ)) := by
      field_simp [ne_of_gt hm_pos]; ring
    rw [heq, abs_of_pos (by positivity)]
  · have hθ_lt : θ < Real.pi := lt_of_le_of_ne hθ_hi htop
    set q : ℝ := (m : ℝ) * θ / Real.pi
    have hq_nn : 0 ≤ q := by positivity
    have hq_lt : q < (m : ℝ) := by
      simp only [q]; rw [div_lt_iff₀ hpi_pos]; nlinarith
    set j : ℕ := Nat.floor q
    have hj_lt : j < m := by
      have : (j : ℝ) < (m : ℝ) := lt_of_le_of_lt (Nat.floor_le hq_nn) hq_lt
      exact_mod_cast this
    refine ⟨⟨j, hj_lt⟩, ?_⟩
    have hj_le : (j : ℝ) ≤ q := Nat.floor_le hq_nn
    have hq_lt1 : q < (j : ℝ) + 1 := Nat.lt_floor_add_one q
    rw [abs_le]
    have h1 : (j : ℝ) * Real.pi / (m : ℝ) ≤ θ := by
      rw [div_le_iff₀ hm_pos]
      have := mul_le_mul_of_nonneg_right hj_le (le_of_lt hpi_pos)
      simp only [q] at this
      have heq : (m : ℝ) * θ / Real.pi * Real.pi = (m : ℝ) * θ := by field_simp [ne_of_gt hpi_pos]
      linarith
    have h2 : θ ≤ ((j : ℝ) + 1) * Real.pi / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      have := mul_le_mul_of_nonneg_right (le_of_lt hq_lt1) (le_of_lt hpi_pos)
      simp only [q] at this
      have heq : (m : ℝ) * θ / Real.pi * Real.pi = (m : ℝ) * θ := by field_simp [ne_of_gt hpi_pos]
      linarith
    have hmid1 : ((2 * (j : ℝ) + 1) * Real.pi) / (2 * (m : ℝ)) - Real.pi / (2 * (m : ℝ)) =
        (j : ℝ) * Real.pi / (m : ℝ) := by field_simp [ne_of_gt hm_pos]; ring
    have hmid2 : ((2 * (j : ℝ) + 1) * Real.pi) / (2 * (m : ℝ)) + Real.pi / (2 * (m : ℝ)) =
        ((j : ℝ) + 1) * Real.pi / (m : ℝ) := by field_simp [ne_of_gt hm_pos]; ring
    constructor <;> linarith

set_option maxHeartbeats 800000 in
private lemma erdos_lemma6_blended_poly {n t : ℕ} (hn : 1 ≤ n) (ht_ge : 1000 ≤ t)
    (hL60 : (60 : ℝ) ≤ Real.log (t : ℝ))
    (ht_big : 1000 * (Real.log (t : ℝ)) ^ 7 ≤ (t : ℝ))
    {x : Fin n → ℝ} (_hx : IsNodeSet x)
    {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀) (hb₀ : b₀ ≤ Real.pi)
    (hlen : b₀ - a₀ = (t : ℝ) * Real.pi / (n : ℝ))
    (hsparse : ((Finset.univ.filter fun k : Fin n =>
        a₀ ≤ Real.arccos (x k) ∧ Real.arccos (x k) ≤ b₀).card : ℝ) ≤
      (t : ℝ) * (1 - 1 / (Real.log (t : ℝ)) ^ 2)) :
    ∃ (g : Polynomial ℝ) (α₀ : ℝ),
      g.natDegree < Nat.floor ((n : ℝ) * (1 - 1 / (Real.log (t : ℝ)) ^ 3)) ∧
      a₀ + (t : ℝ) * Real.pi / (2 * (n : ℝ) * (Real.log (t : ℝ)) ^ 3) ≤ α₀ ∧
      α₀ ≤ b₀ - (t : ℝ) * Real.pi / (2 * (n : ℝ) * (Real.log (t : ℝ)) ^ 3) ∧
      0 < |g.eval (Real.cos α₀)| ∧
      (∀ θ : ℝ, |g.eval (Real.cos θ)| ≤ |g.eval (Real.cos α₀)|) ∧
      (∀ k : Fin n, a₀ ≤ Real.arccos (x k) → Real.arccos (x k) ≤ b₀ → g.eval (x k) = 0) := by
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ht_pos_nat : 0 < t := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hL_pos : 0 < Real.log (t : ℝ) := by linarith
  set L : ℝ := Real.log (t : ℝ)
  have ht_le_n : t ≤ n := by
    by_contra hlt
    push Not at hlt
    have hgt : Real.pi < (t : ℝ) * Real.pi / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos]
      have : (n : ℝ) < (t : ℝ) := by exact_mod_cast hlt
      nlinarith
    linarith
  have ht_le_nr : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht_le_n
  have hn_ge_1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans ht_ge ht_le_n
  have hL3_ge : (216000 : ℝ) ≤ L ^ 3 := by nlinarith [sq_nonneg L]
  have hL2_pos : 0 < L ^ 2 := by positivity
  have hL3_pos : 0 < L ^ 3 := by positivity
  set m : ℕ := Nat.floor ((n : ℝ) * (1 - 1 / L ^ 3))
  have hinvL3_lt : 1 / L ^ 3 < 1 / 1000 := by
    rw [div_lt_div_iff₀ hL3_pos (by norm_num)]; linarith
  have h2L3_lt : 2 / L ^ 3 < 1 / 500 := by
    have : 2 / L ^ 3 = 2 * (1 / L ^ 3) := by ring
    linarith
  have hm_ge_half : (n : ℝ) / 2 ≤ (m : ℝ) := by
    have h1 : (n : ℝ) * (1 - 1 / L ^ 3) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    nlinarith
  have hm_pos_nat : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set Δ : ℝ := (t : ℝ) * Real.pi / ((n : ℝ) * L ^ 3)
  have hΔ_pos : 0 < Δ := by positivity
  set u : ℝ := a₀ + Δ
  set v : ℝ := b₀ - Δ
  have huv_eq : v - u = ((t : ℝ) * Real.pi / (n : ℝ)) * (1 - 2 / L ^ 3) := by
    calc v - u = (b₀ - a₀) - 2 * Δ := by simp only [u, v]; ring
      _ = ((t : ℝ) * Real.pi / (n : ℝ)) * (1 - 2 / L ^ 3) := by rw [hlen]; simp only [Δ]; ring
  have huv_le : u ≤ v := by
    have h1 : 0 < 1 - 2 / L ^ 3 := by linarith
    have h2 : 0 < (t : ℝ) * Real.pi / (n : ℝ) := by positivity
    nlinarith
  have hu_nn : 0 ≤ u := by simp only [u]; linarith
  have hv_le : v ≤ Real.pi := by simp only [v]; linarith
  let φ : Fin m → ℝ := fun j => ((2 * (j : ℝ) + 1) * Real.pi) / (2 * (m : ℝ))
  let A : Finset (Fin n) := Finset.univ.filter fun k => a₀ ≤ Real.arccos (x k) ∧ Real.arccos (x k) ≤ b₀
  let B_in : Finset (Fin m) := Finset.univ.filter fun j => u ≤ φ j ∧ φ j ≤ v
  let B : Finset (Fin m) := Finset.univ.filter fun j => ¬ (u ≤ φ j ∧ φ j ≤ v)
  have hB_card : B.card + B_in.card = m := by
    have hdisj : Disjoint B B_in := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [B, B_in, Finset.mem_filter] at hj1 hj2; exact hj1.2 hj2.2
    have hunion : B ∪ B_in = Finset.univ := by
      ext j; simp only [B, B_in, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (em _).symm
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hA_lt_Bin : A.card < B_in.card := by
    have hBin_ge : (m : ℝ) * (v - u) / Real.pi - 1 ≤ (B_in.card : ℝ) :=
      chebyshev_roots_count hm_pos_nat hu_nn huv_le hv_le
    have hm_gt : (n : ℝ) * (1 - 1 / L ^ 3) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have hv_sub_u_div : (v - u) / Real.pi = ((t : ℝ) / (n : ℝ)) * (1 - 2 / L ^ 3) := by
      rw [huv_eq]; field_simp [ne_of_gt hn_pos, ne_of_gt hpi_pos]
    have hprod_gt : (t : ℝ) * (1 - 3 / L ^ 3) - 1 < (m : ℝ) * ((v - u) / Real.pi) := by
      rw [hv_sub_u_div]
      have hpos : 0 < ((t : ℝ) / (n : ℝ)) * (1 - 2 / L ^ 3) := by
        have : 0 < 1 - 2 / L ^ 3 := by linarith
        positivity
      have hstep1 : ((n : ℝ) * (1 - 1 / L ^ 3) - 1) * (((t : ℝ) / (n : ℝ)) * (1 - 2 / L ^ 3)) <
          (m : ℝ) * (((t : ℝ) / (n : ℝ)) * (1 - 2 / L ^ 3)) := by nlinarith
      have hstep2 : ((n : ℝ) * (1 - 1 / L ^ 3) - 1) * (((t : ℝ) / (n : ℝ)) * (1 - 2 / L ^ 3)) =
          (t : ℝ) * ((1 - 1 / L ^ 3) * (1 - 2 / L ^ 3)) - ((t : ℝ) / (n : ℝ)) * (1 - 2 / L ^ 3) := by
        field_simp [ne_of_gt hn_pos]
      have hstep3 : 1 - 3 / L ^ 3 ≤ (1 - 1 / L ^ 3) * (1 - 2 / L ^ 3) := by
        have : 0 ≤ 2 / (L ^ 3 * L ^ 3) := by positivity
        have heq : (1 - 1 / L ^ 3) * (1 - 2 / L ^ 3) = 1 - 3 / L ^ 3 + 2 / (L ^ 3 * L ^ 3) := by
          field_simp [ne_of_gt hL3_pos]; ring
        linarith
      have hstep4 : ((t : ℝ) / (n : ℝ)) * (1 - 2 / L ^ 3) ≤ 1 := by
        have htn : (t : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr ht_le_nr
        have h12 : 1 - 2 / L ^ 3 ≤ 1 := by
          have : 0 ≤ 2 / L ^ 3 := by positivity
          linarith
        nlinarith [div_nonneg (le_of_lt ht_pos) (le_of_lt hn_pos)]
      nlinarith
    have hgap : (t : ℝ) * (1 - 1 / L ^ 2) < (t : ℝ) * (1 - 3 / L ^ 3) - 2 := by
      have h1 : 3 / L ^ 3 ≤ 1 / (2 * L ^ 2) := by
        rw [div_le_div_iff₀ hL3_pos (by positivity)]
        have : L ^ 3 = L * L ^ 2 := by ring
        nlinarith only [hL60, hL2_pos, this]
      have h2 : 2 < (t : ℝ) / (2 * L ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]
        have hL2_le_L7 : L ^ 2 ≤ L ^ 7 := by
          have h5 : (1 : ℝ) ≤ L ^ 5 := one_le_pow₀ (by linarith only [hL60])
          calc L ^ 2 = L ^ 2 * 1 := (mul_one _).symm
            _ ≤ L ^ 2 * L ^ 5 := by gcongr
            _ = L ^ 7 := by ring
        nlinarith only [ht_big, hL2_le_L7, hL2_pos]
      have heq : (t : ℝ) * (1 - 3 / L ^ 3) - (t : ℝ) * (1 - 1 / L ^ 2) =
          (t : ℝ) * (1 / L ^ 2 - 3 / L ^ 3) := by ring
      have hsub_ge : 1 / (2 * L ^ 2) ≤ 1 / L ^ 2 - 3 / L ^ 3 := by
        have : 1 / L ^ 2 - 1 / (2 * L ^ 2) = 1 / (2 * L ^ 2) := by field_simp [ne_of_gt hL2_pos]; ring
        linarith only [h1, this]
      have hmul_ge : (t : ℝ) / (2 * L ^ 2) ≤ (t : ℝ) * (1 / L ^ 2 - 3 / L ^ 3) := by
        calc (t : ℝ) / (2 * L ^ 2) = (t : ℝ) * (1 / (2 * L ^ 2)) := by ring
          _ ≤ (t : ℝ) * (1 / L ^ 2 - 3 / L ^ 3) := by gcongr
      linarith only [h2, heq, hmul_ge]
    have hA_lt_r : (A.card : ℝ) < (B_in.card : ℝ) := by
      have hm_eq : (m : ℝ) * (v - u) / Real.pi = (m : ℝ) * ((v - u) / Real.pi) := by ring
      linarith only [hsparse, hBin_ge, hprod_gt, hgap, hm_eq]
    exact_mod_cast hA_lt_r
  have hB_nonempty : B.Nonempty := by
    have hL3_lt_2m : L ^ 3 < 2 * (m : ℝ) := by
      have hL3_le_L7 : L ^ 3 ≤ L ^ 7 := by
        have h4 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ (by linarith only [hL60])
        calc L ^ 3 = L ^ 3 * 1 := (mul_one _).symm
          _ ≤ L ^ 3 * L ^ 4 := by gcongr
          _ = L ^ 7 := by ring
      linarith only [ht_big, ht_le_nr, hm_ge_half, hL3_le_L7, hL3_pos]
    have hpi_over_2m : Real.pi / (2 * (m : ℝ)) < Real.pi / L ^ 3 :=
      div_lt_div_of_pos_left hpi_pos hL3_pos hL3_lt_2m
    have huv_bound : v - u ≤ Real.pi * (1 - 2 / L ^ 3) := by
      rw [huv_eq]
      have htn : (t : ℝ) * Real.pi / (n : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ hn_pos]; nlinarith only [ht_le_nr, hpi_pos]
      have h12 : 0 ≤ 1 - 2 / L ^ 3 := by linarith only [h2L3_lt]
      nlinarith only [htn, h12]
    by_cases hu_big : Real.pi / L ^ 3 ≤ u
    · refine ⟨⟨0, hm_pos_nat⟩, ?_⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, φ, Nat.cast_zero,
        mul_zero, zero_add, one_mul]
      intro h; linarith only [h.1, hu_big, hpi_over_2m]
    · push Not at hu_big
      have hv_small : v < Real.pi - Real.pi / L ^ 3 := by
        have heq : Real.pi * (1 - 2 / L ^ 3) = Real.pi - 2 * (Real.pi / L ^ 3) := by ring
        linarith only [huv_bound, hu_big, heq]
      refine ⟨⟨m - 1, Nat.sub_lt hm_pos_nat one_pos⟩, ?_⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, φ]
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm_pos_nat, Nat.cast_one]
      have hφ_top : (2 * ((m - 1 : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ)) =
          Real.pi - Real.pi / (2 * (m : ℝ)) := by
        rw [hcast]
        have hm_ne : (2 : ℝ) * (m : ℝ) ≠ 0 := by positivity
        rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hm_ne]; ring
      rw [hφ_top]
      intro h; linarith only [h.2, hv_small, hpi_over_2m]
  let gA : Polynomial ℝ := ∏ k ∈ A, (Polynomial.X - Polynomial.C (x k))
  let gB : Polynomial ℝ := ∏ j ∈ B, (Polynomial.X - Polynomial.C (Real.cos (φ j)))
  let g : Polynomial ℝ := gA * gB
  have hgA_monic : gA.Monic :=
    Polynomial.monic_prod_of_monic A _ (fun k _ => Polynomial.monic_X_sub_C (x k))
  have hgB_monic : gB.Monic :=
    Polynomial.monic_prod_of_monic B _ (fun j _ => Polynomial.monic_X_sub_C (Real.cos (φ j)))
  have hg_monic : g.Monic := hgA_monic.mul hgB_monic
  have hg_ne : g ≠ 0 := hg_monic.ne_zero
  have hg_deg : g.natDegree = A.card + B.card := by
    have hdegA : gA.natDegree = A.card := by
      rw [Polynomial.natDegree_prod_of_monic A _ (fun k _ => Polynomial.monic_X_sub_C _)]
      simp
    have hdegB : gB.natDegree = B.card := by
      rw [Polynomial.natDegree_prod_of_monic B _ (fun j _ => Polynomial.monic_X_sub_C _)]
      simp
    rw [Polynomial.natDegree_mul hgA_monic.ne_zero hgB_monic.ne_zero, hdegA, hdegB]
  have hg_deg_lt : g.natDegree < m := by omega
  have hg_deg_pos : 1 ≤ g.natDegree := by
    have : 1 ≤ B.card := Finset.card_pos.mpr hB_nonempty
    omega
  have hcont_g : Continuous fun θ : ℝ => |g.eval (Real.cos θ)| :=
    (g.continuous.comp Real.continuous_cos).abs
  obtain ⟨α₀, hα₀_mem, hα₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (le_of_lt hpi_pos)) hcont_g.continuousOn
  set M : ℝ := |g.eval (Real.cos α₀)|
  have hM_bound : ∀ θ : ℝ, |g.eval (Real.cos θ)| ≤ M := by
    intro θ
    have hcos_mem : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    have harc_mem : Real.arccos (Real.cos θ) ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have h : |g.eval (Real.cos (Real.arccos (Real.cos θ)))| ≤ M := hα₀_max harc_mem
    rwa [Real.cos_arccos hcos_mem.1 hcos_mem.2] at h
  have hM_pos : 0 < M := by
    by_contra hle
    push Not at hle
    have hM0 : M = 0 := le_antisymm hle (abs_nonneg _)
    have hroots : ∀ j : Fin (g.natDegree + 1),
        g.eval (-1 + (j : ℝ) / (g.natDegree + 1 : ℝ)) = 0 := by
      intro j
      have hmem : -1 + (j : ℝ) / (g.natDegree + 1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
        constructor
        · have : 0 ≤ (j : ℝ) / (g.natDegree + 1 : ℝ) := by positivity
          linarith
        · have hj_le : (j : ℝ) ≤ (g.natDegree + 1 : ℝ) := by exact_mod_cast le_of_lt j.2
          have : (j : ℝ) / (g.natDegree + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hj_le
          linarith
      have h := hM_bound (Real.arccos (-1 + (j : ℝ) / (g.natDegree + 1 : ℝ)))
      rw [Real.cos_arccos hmem.1 hmem.2, hM0] at h
      exact abs_nonpos_iff.mp h
    have hinj : Function.Injective (fun j : Fin (g.natDegree + 1) => -1 + (j : ℝ) / (g.natDegree + 1 : ℝ)) := by
      intro j₁ j₂ heq
      have hpos : (0 : ℝ) < (g.natDegree + 1 : ℝ) := by positivity
      have h1 : (j₁ : ℝ) = (j₂ : ℝ) := by
        have : (j₁ : ℝ) / (g.natDegree + 1 : ℝ) = (j₂ : ℝ) / (g.natDegree + 1 : ℝ) := by linarith
        exact (div_left_inj₀ (ne_of_gt hpos)).mp this
      exact Fin.ext (by exact_mod_cast h1)
    have hcard_le : (Finset.univ.image (fun j : Fin (g.natDegree + 1) =>
        -1 + (j : ℝ) / (g.natDegree + 1 : ℝ))).card ≤ g.roots.card := by
      have hsub : ∀ z ∈ Finset.univ.image (fun j : Fin (g.natDegree + 1) =>
          -1 + (j : ℝ) / (g.natDegree + 1 : ℝ)), z ∈ g.roots.toFinset := by
        intro z hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne]
        rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
        exact hroots j
      calc _ ≤ g.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ g.roots.card := Multiset.toFinset_card_le g.roots
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard_le
    have hle_deg := Polynomial.card_roots' g
    omega
  have hα₀_dist_B : ∀ j ∈ B, Real.pi / (2 * (m : ℝ)) < |φ j - α₀| := by
    intro j hj
    have hzero : g.eval (Real.cos (φ j)) = 0 := by
      simp only [g, gB, Polynomial.eval_mul, Polynomial.eval_prod]
      have h0 : (∏ i ∈ B, (Polynomial.X - Polynomial.C (Real.cos (φ i))).eval (Real.cos (φ j))) = 0 :=
        Finset.prod_eq_zero hj (by simp)
      rw [h0, mul_zero]
    have hriesz := riesz_zero_dist hg_deg_pos (isTrigPoly_poly_cos g) hM_pos hM_bound rfl hzero
    have hlt_deg : (g.natDegree : ℝ) < (m : ℝ) := by exact_mod_cast hg_deg_lt
    have hstrict : Real.pi / (2 * (m : ℝ)) < Real.pi / (2 * (g.natDegree : ℝ)) :=
      div_lt_div_of_pos_left hpi_pos (by positivity) (by linarith)
    linarith
  have hα₀_near_uv : u - Real.pi / (2 * (m : ℝ)) ≤ α₀ ∧ α₀ ≤ v + Real.pi / (2 * (m : ℝ)) := by
    obtain ⟨j₀, hj₀_dist⟩ := chebyshev_roots_cover hm_pos_nat hα₀_mem.1 hα₀_mem.2
    have hj₀_in : u ≤ φ j₀ ∧ φ j₀ ≤ v := by
      by_contra hnot
      have hj₀_B : j₀ ∈ B := by simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; exact hnot
      have hlt := hα₀_dist_B j₀ hj₀_B
      rw [abs_sub_comm] at hlt
      linarith
    rw [abs_le] at hj₀_dist
    constructor <;> linarith
  have hpi2m_le_halfΔ : Real.pi / (2 * (m : ℝ)) ≤ Δ / 2 := by
    have h1 : Real.pi / (2 * (m : ℝ)) ≤ Real.pi / (n : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hpi_pos) hn_pos (by linarith)
    have h2 : Real.pi / (n : ℝ) ≤ Δ / 2 := by
      simp only [Δ]
      rw [div_div, div_le_div_iff₀ hn_pos (by positivity)]
      have hL3_le_L7 : L ^ 3 ≤ L ^ 7 := by
        have : 1 ≤ L ^ 4 := by nlinarith [sq_nonneg L]
        calc L ^ 3 = L ^ 3 * 1 := (mul_one _).symm
          _ ≤ L ^ 3 * L ^ 4 := by gcongr
          _ = L ^ 7 := by ring
      have h2L3 : 2 * L ^ 3 ≤ (t : ℝ) := by linarith only [ht_big, hL3_le_L7, hL3_pos]
      have hmul : Real.pi * ((n : ℝ) * (2 * L ^ 3)) ≤ Real.pi * ((n : ℝ) * (t : ℝ)) := by gcongr
      linarith only [hmul, show Real.pi * ((n : ℝ) * L ^ 3 * 2) = Real.pi * ((n : ℝ) * (2 * L ^ 3)) by ring,
        show (t : ℝ) * Real.pi * (n : ℝ) = Real.pi * ((n : ℝ) * (t : ℝ)) by ring]
    linarith
  have hα₀_lo : a₀ + (t : ℝ) * Real.pi / (2 * (n : ℝ) * L ^ 3) ≤ α₀ := by
    have heq : Δ / 2 = (t : ℝ) * Real.pi / (2 * (n : ℝ) * L ^ 3) := by simp only [Δ]; ring
    simp only [u] at hα₀_near_uv; linarith
  have hα₀_hi : α₀ ≤ b₀ - (t : ℝ) * Real.pi / (2 * (n : ℝ) * L ^ 3) := by
    have heq : Δ / 2 = (t : ℝ) * Real.pi / (2 * (n : ℝ) * L ^ 3) := by simp only [Δ]; ring
    simp only [v] at hα₀_near_uv; linarith
  refine ⟨g, α₀, hg_deg_lt, hα₀_lo, hα₀_hi, hM_pos, hM_bound, ?_⟩
  intro k hk1 hk2
  have hkA : k ∈ A := by simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hk1, hk2⟩
  simp only [g, gA, Polynomial.eval_mul, Polynomial.eval_prod]
  have h0 : (∏ i ∈ A, (Polynomial.X - Polynomial.C (x i)).eval (x k)) = 0 :=
    Finset.prod_eq_zero hkA (by simp)
  rw [h0, zero_mul]

set_option maxHeartbeats 800000 in
/-- Erdős Lemma 6: if an interval `[a₀, b₀] ⊆ [0, π]` of length `t * π / n` (`t ≥ 3^60`)
adjacent to `θ₀ ∈ {a₀, b₀}` contains at most `t * (1 - 1 / (log t)^2)` nodes, and no
`j ≥ t` has more than `j^3` nodes within `|θ_k - θ₀| ≤ j * π / n`, then there exist
`α₀ ∈ [a₀ + Δ/2, b₀ - Δ/2]` (with `Δ = t * π / (n * (log t)^3)`) and a node `i` outside `[a₀, b₀]`
such that `(t : ℝ) < |(Lagrange.basis Finset.univ x i).eval (Real.cos α₀)|`. -/
private lemma erdos_lemma6 {n t : ℕ} (hn : 1 ≤ n) (ht_ge : 1000 ≤ t)
    (hL60 : (60 : ℝ) ≤ Real.log (t : ℝ))
    (ht_big : 1000 * (Real.log (t : ℝ)) ^ 7 ≤ (t : ℝ))
    {x : Fin n → ℝ} (hx : IsNodeSet x)
    {θ₀ a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀) (hb₀ : b₀ ≤ Real.pi)
    (hlen : b₀ - a₀ = (t : ℝ) * Real.pi / (n : ℝ))
    (hθ₀_in : a₀ ≤ θ₀ ∧ θ₀ ≤ b₀)
    (hsparse : ((Finset.univ.filter fun k : Fin n =>
        a₀ ≤ Real.arccos (x k) ∧ Real.arccos (x k) ≤ b₀).card : ℝ) ≤
      (t : ℝ) * (1 - 1 / (Real.log (t : ℝ)) ^ 2))
    (hnocluster : ∀ j : ℕ, t ≤ j →
      ((Finset.univ.filter fun k : Fin n =>
        |Real.arccos (x k) - θ₀| ≤ (j : ℝ) * (Real.pi / (n : ℝ))).card : ℝ) ≤ (j : ℝ) ^ 3) :
    ∃ (α₀ : ℝ) (i : Fin n),
      a₀ + (t : ℝ) * Real.pi / (2 * (n : ℝ) * (Real.log (t : ℝ)) ^ 3) ≤ α₀ ∧
      α₀ ≤ b₀ - (t : ℝ) * Real.pi / (2 * (n : ℝ) * (Real.log (t : ℝ)) ^ 3) ∧
      ¬ (a₀ ≤ Real.arccos (x i) ∧ Real.arccos (x i) ≤ b₀) ∧
      (t : ℝ) < |(Lagrange.basis Finset.univ x i).eval (Real.cos α₀)| := by
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ht_pos_nat : 0 < t := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hL_pos : 0 < Real.log (t : ℝ) := by linarith
  set L : ℝ := Real.log (t : ℝ)
  have ht_le_n : t ≤ n := by
    by_contra hlt
    push Not at hlt
    have hgt : Real.pi < (t : ℝ) * Real.pi / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos]
      have : (n : ℝ) < (t : ℝ) := by exact_mod_cast hlt
      nlinarith
    linarith
  have ht_le_nr : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht_le_n
  have hL3_ge : (216000 : ℝ) ≤ L ^ 3 := by nlinarith [sq_nonneg L]
  have hL3_pos : 0 < L ^ 3 := by positivity
  have hL6_pos : 0 < L ^ 6 := by positivity
  obtain ⟨g, α₀, hg_deg_lt, hα₀_lo, hα₀_hi, hM_pos, hM_bound, hg_zero⟩ :=
    erdos_lemma6_blended_poly hn ht_ge hL60 ht_big hx ha₀ hb₀ hlen hsparse
  set m : ℕ := Nat.floor ((n : ℝ) * (1 - 1 / L ^ 3))
  have hinvL3_lt : 1 / L ^ 3 < 1 / 1000 := by
    rw [div_lt_div_iff₀ hL3_pos (by norm_num)]; linarith
  have hm_le : (m : ℝ) ≤ (n : ℝ) * (1 - 1 / L ^ 3) := Nat.floor_le (by nlinarith)
  set Δ : ℝ := (t : ℝ) * Real.pi / ((n : ℝ) * L ^ 3)
  have hΔ_pos : 0 < Δ := by positivity
  have hα₀_lo' : a₀ + Δ / 2 ≤ α₀ := by
    have : Δ / 2 = (t : ℝ) * Real.pi / (2 * (n : ℝ) * L ^ 3) := by simp only [Δ]; ring
    linarith
  have hα₀_hi' : α₀ ≤ b₀ - Δ / 2 := by
    have : Δ / 2 = (t : ℝ) * Real.pi / (2 * (n : ℝ) * L ^ 3) := by simp only [Δ]; ring
    linarith
  have hα₀_mem : α₀ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  -- Fejér polynomial F of degree < r, raised to power p
  set r : ℕ := Nat.ceil (8 * (n : ℝ) * L ^ 3 / (t : ℝ))
  set p : ℕ := Nat.floor ((t : ℝ) / (16 * L ^ 6))
  have hr_ge : 8 * (n : ℝ) * L ^ 3 / (t : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_pos_nat : 1 ≤ r := by
    have h1 : (1 : ℝ) ≤ 8 * (n : ℝ) * L ^ 3 / (t : ℝ) := by
      rw [le_div_iff₀ ht_pos]; nlinarith
    have : (1 : ℝ) ≤ (r : ℝ) := le_trans h1 hr_ge
    exact_mod_cast this
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hp_le : (p : ℝ) ≤ (t : ℝ) / (16 * L ^ 6) := Nat.floor_le (by positivity)
  have hp_ge_50L : 50 * L ≤ (p : ℝ) := by
    have h1 : (t : ℝ) / (16 * L ^ 6) - 1 < (p : ℝ) := Nat.sub_one_lt_floor _
    have h2 : 62 * L ≤ (t : ℝ) / (16 * L ^ 6) := by
      rw [le_div_iff₀ (by positivity)]
      have : 62 * L * (16 * L ^ 6) = 992 * L ^ 7 := by ring
      linarith
    linarith
  have hp_ge_2 : 2 ≤ p := by
    have : (2 : ℝ) ≤ (p : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨F, hF_deg, hF_one, hF_nn, hF_decay⟩ := exists_fejer_poly hr_pos_nat hα₀_mem
  have hgz_ne : g.eval (Real.cos α₀) ≠ 0 := abs_pos.mp hM_pos
  let G : Polynomial ℝ := Polynomial.C (1 / g.eval (Real.cos α₀)) * g * F ^ p
  have hG_deg : G.natDegree < n := by
    have hFp_deg : (F ^ p).natDegree ≤ p * F.natDegree := Polynomial.natDegree_pow_le
    have hF_le : F.natDegree ≤ r - 1 := by omega
    have hr1_lt : ((r - 1 : ℕ) : ℝ) < 8 * (n : ℝ) * L ^ 3 / (t : ℝ) := by
      have hceil_lt : (r : ℝ) < 8 * (n : ℝ) * L ^ 3 / (t : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      rw [Nat.cast_sub hr_pos_nat]; push_cast; linarith
    have hpr_lt : (p : ℝ) * ((r - 1 : ℕ) : ℝ) < (n : ℝ) / (2 * L ^ 3) := by
      have h1 : (p : ℝ) * ((r - 1 : ℕ) : ℝ) <
          ((t : ℝ) / (16 * L ^ 6)) * (8 * (n : ℝ) * L ^ 3 / (t : ℝ)) := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hr1_nn : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith [mul_lt_mul_of_pos_left hr1_lt hp_pos,
          mul_le_mul_of_nonneg_right hp_le (by positivity : 0 ≤ 8 * (n : ℝ) * L ^ 3 / (t : ℝ))]
      have h2 : ((t : ℝ) / (16 * L ^ 6)) * (8 * (n : ℝ) * L ^ 3 / (t : ℝ)) = (n : ℝ) / (2 * L ^ 3) := by
        field_simp [ne_of_gt ht_pos, ne_of_gt hL_pos]; ring
      linarith
    have hG_le : G.natDegree ≤ g.natDegree + p * (r - 1) := by
      calc G.natDegree
          ≤ (Polynomial.C (1 / g.eval (Real.cos α₀)) * g).natDegree + (F ^ p).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ (Polynomial.C (1 / g.eval (Real.cos α₀))).natDegree + g.natDegree + p * F.natDegree := by
            have := Polynomial.natDegree_mul_le (p := Polynomial.C (1 / g.eval (Real.cos α₀))) (q := g)
            omega
        _ = g.natDegree + p * F.natDegree := by simp
        _ ≤ g.natDegree + p * (r - 1) := by gcongr
    have hG_lt_r : (G.natDegree : ℝ) < (n : ℝ) := by
      have hcast1 : (G.natDegree : ℝ) ≤ (g.natDegree : ℝ) + (p : ℝ) * ((r - 1 : ℕ) : ℝ) := by
        exact_mod_cast hG_le
      have hcast2 : (g.natDegree : ℝ) < (m : ℝ) := by exact_mod_cast hg_deg_lt
      have heq : (n : ℝ) * (1 - 1 / L ^ 3) + (n : ℝ) / (2 * L ^ 3) =
          (n : ℝ) - (n : ℝ) / (2 * L ^ 3) := by field_simp [ne_of_gt hL3_pos]; ring
      have hpos : 0 < (n : ℝ) / (2 * L ^ 3) := by positivity
      linarith
    exact_mod_cast hG_lt_r
  have hG_z₀ : G.eval (Real.cos α₀) = 1 := by
    simp only [G, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hF_one, one_pow, mul_one]
    exact one_div_mul_cancel hgz_ne
  have hinterp := lagrange_interpolation_eval hx.1 G hG_deg (Real.cos α₀)
  rw [hG_z₀] at hinterp
  let A_out : Finset (Fin n) := Finset.univ.filter fun k => ¬ (a₀ ≤ Real.arccos (x k) ∧ Real.arccos (x k) ≤ b₀)
  have hsum_outside : 1 ≤ ∑ k ∈ A_out, (F.eval (x k)) ^ p *
      |(Lagrange.basis Finset.univ x k).eval (Real.cos α₀)| := by
    have h1 : (1 : ℝ) ≤ ∑ k : Fin n, |G.eval (x k) * (Lagrange.basis Finset.univ x k).eval (Real.cos α₀)| := by
      calc (1 : ℝ) = |∑ k : Fin n, G.eval (x k) * (Lagrange.basis Finset.univ x k).eval (Real.cos α₀)| := by
            rw [← hinterp, abs_one]
        _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    have hsplit : ∑ k : Fin n, |G.eval (x k) * (Lagrange.basis Finset.univ x k).eval (Real.cos α₀)| =
        ∑ k ∈ A_out, |G.eval (x k) * (Lagrange.basis Finset.univ x k).eval (Real.cos α₀)| := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      simp only [A_out, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
      have hg0 : g.eval (x k) = 0 := hg_zero k hk.1 hk.2
      simp [G, hg0]
    rw [hsplit] at h1
    refine le_trans h1 (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    have hGk : |G.eval (x k)| ≤ (F.eval (x k)) ^ p := by
      simp only [G, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, abs_mul, abs_pow]
      have hFk_nn : 0 ≤ F.eval (x k) := by
        have := hF_nn (Real.arccos (x k))
        rwa [Real.cos_arccos (hx.2 k).1 (hx.2 k).2] at this
      rw [abs_of_nonneg hFk_nn]
      have hratio : |1 / g.eval (Real.cos α₀)| * |g.eval (x k)| ≤ 1 := by
        rw [one_div, abs_inv, inv_mul_le_iff₀ hM_pos, mul_one]
        have := hM_bound (Real.arccos (x k))
        rwa [Real.cos_arccos (hx.2 k).1 (hx.2 k).2] at this
      calc |1 / g.eval (Real.cos α₀)| * |g.eval (x k)| * (F.eval (x k)) ^ p
          ≤ 1 * (F.eval (x k)) ^ p := by gcongr
        _ = (F.eval (x k)) ^ p := one_mul _
    gcongr
  have h8p_big : 16 * (t : ℝ) ^ 4 < (8 : ℝ) ^ p := by
    have he2 : Real.exp 2 ≤ 8 := by
      have he3 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      have hsq : (Real.exp 1) ^ 2 ≤ (2.72 : ℝ) ^ 2 := by gcongr
      rw [← Real.exp_nat_mul] at hsq
      norm_num at hsq ⊢; linarith
    have h1 : Real.exp (2 * (p : ℝ)) ≤ (8 : ℝ) ^ p := by
      calc Real.exp (2 * (p : ℝ)) = Real.exp ((p : ℕ) * (2 : ℝ)) := by ring_nf
        _ = (Real.exp 2) ^ p := Real.exp_nat_mul 2 p
        _ ≤ (8 : ℝ) ^ p := by gcongr
    have h2 : (t : ℝ) ^ 100 ≤ Real.exp (2 * (p : ℝ)) := by
      have hexp : (t : ℝ) ^ 100 = Real.exp (100 * L) := by
        rw [show (100 : ℝ) * L = ((100 : ℕ) : ℝ) * L by norm_num, Real.exp_nat_mul, Real.exp_log ht_pos]
      rw [hexp]
      exact Real.exp_le_exp.mpr (by linarith)
    have h3 : 16 * (t : ℝ) ^ 4 < (t : ℝ) ^ 100 := by
      have ht16 : (16 : ℝ) < (t : ℝ) := by exact_mod_cast (show 16 < t by omega)
      have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by linarith only [ht16]
      have hpow : (t : ℝ) ^ 5 ≤ (t : ℝ) ^ 100 := pow_le_pow_right₀ ht_ge1 (by norm_num)
      have hlt5 : 16 * (t : ℝ) ^ 4 < (t : ℝ) ^ 5 := by
        calc 16 * (t : ℝ) ^ 4 < (t : ℝ) * (t : ℝ) ^ 4 := by gcongr
          _ = (t : ℝ) ^ 5 := by ring
      linarith only [hlt5, hpow]
    linarith only [h1, h2, h3]
  have hF_out_le : ∀ k ∈ A_out, F.eval (x k) ≤ 1 / 8 := by
    intro k hk
    simp only [A_out, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    set θk : ℝ := Real.arccos (x k)
    have hθk_mem : θk ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hdist : Δ / 2 ≤ |θk - α₀| := by
      by_cases hlt : θk < a₀
      · rw [abs_of_neg (by linarith only [hlt, hα₀_lo', hΔ_pos])]; linarith only [hlt, hα₀_lo']
      · push Not at hlt
        have hgt : b₀ < θk := by
          by_contra hle; push Not at hle; exact hk ⟨hlt, hle⟩
        rw [abs_of_pos (by linarith only [hgt, hα₀_hi', hΔ_pos])]; linarith only [hgt, hα₀_hi']
    have hne : θk ≠ α₀ := by intro heq; rw [heq, sub_self, abs_zero] at hdist; linarith only [hdist, hΔ_pos]
    have hdec := hF_decay θk hθk_mem hne
    rw [Real.cos_arccos (hx.2 k).1 (hx.2 k).2] at hdec
    have hrdist : 4 * Real.pi ≤ (r : ℝ) * |θk - α₀| := by
      calc 4 * Real.pi = (8 * (n : ℝ) * L ^ 3 / (t : ℝ)) * (Δ / 2) := by
            simp only [Δ]; field_simp [ne_of_gt hn_pos, ne_of_gt ht_pos, ne_of_gt hL3_pos]; ring
        _ ≤ (r : ℝ) * |θk - α₀| := by gcongr
    have hsq : 16 * Real.pi ^ 2 ≤ (r : ℝ) ^ 2 * (θk - α₀) ^ 2 := by
      have h1 : (4 * Real.pi) ^ 2 ≤ ((r : ℝ) * |θk - α₀|) ^ 2 := by gcongr
      rw [mul_pow, mul_pow, sq_abs] at h1
      linarith only [h1, show (4 : ℝ) ^ 2 * Real.pi ^ 2 = 16 * Real.pi ^ 2 by ring]
    calc F.eval (x k)
        ≤ 2 * Real.pi ^ 2 / ((r : ℝ) ^ 2 * (θk - α₀) ^ 2) := hdec
      _ ≤ 2 * Real.pi ^ 2 / (16 * Real.pi ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ = 1 / 8 := by field_simp [ne_of_gt hpi_pos]; ring
  let δ : ℝ := Real.pi / (n : ℝ)
  have hδ_pos : 0 < δ := div_pos hpi_pos hn_pos
  let S0 : Finset (Fin n) := A_out.filter fun k => |Real.arccos (x k) - θ₀| ≤ 2 * (t : ℝ) * δ
  let shell : ℕ → Finset (Fin n) := fun s => A_out.filter fun k =>
    (2 : ℝ) ^ s * (t : ℝ) * δ < |Real.arccos (x k) - θ₀| ∧
    |Real.arccos (x k) - θ₀| ≤ (2 : ℝ) ^ (s + 1) * (t : ℝ) * δ
  have hcover : A_out ⊆ S0 ∪ (Finset.Ico 1 (n + 2)).biUnion shell := by
    intro k hk
    by_cases h0 : |Real.arccos (x k) - θ₀| ≤ 2 * (t : ℝ) * δ
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, h0⟩)
    · push Not at h0
      refine Finset.mem_union_right _ ?_
      rw [Finset.mem_biUnion]
      have hub : |Real.arccos (x k) - θ₀| ≤ (2 : ℝ) ^ (n + 2) * (t : ℝ) * δ := by
        have hle_pi : |Real.arccos (x k) - θ₀| ≤ Real.pi := by
          have h1 := Real.arccos_nonneg (x k)
          have h2 := Real.arccos_le_pi (x k)
          rw [abs_le]; constructor <;> linarith [hθ₀_in.1, hθ₀_in.2]
        have hpow_ge : (n : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
          have : n ≤ 2 ^ (n + 2) := le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
          exact_mod_cast this
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
        have hprod : Real.pi = (n : ℝ) * δ := by simp only [δ]; field_simp [ne_of_gt hn_pos]
        have hnd : (n : ℝ) * δ ≤ (2 : ℝ) ^ (n + 2) * δ := by gcongr
        have hnd2 : (2 : ℝ) ^ (n + 2) * δ ≤ (2 : ℝ) ^ (n + 2) * (t : ℝ) * δ := by
          have : (2 : ℝ) ^ (n + 2) * δ = (2 : ℝ) ^ (n + 2) * 1 * δ := by ring
          rw [this]; gcongr
        linarith only [hle_pi, hprod, hnd, hnd2]
      have hex : ∃ s : ℕ, |Real.arccos (x k) - θ₀| ≤ (2 : ℝ) ^ (s + 1) * (t : ℝ) * δ :=
        ⟨n + 1, hub⟩
      classical
      let s := Nat.find hex
      have hs_spec : |Real.arccos (x k) - θ₀| ≤ (2 : ℝ) ^ (s + 1) * (t : ℝ) * δ := Nat.find_spec hex
      have hs_ge1 : 1 ≤ s := by
        by_contra hlt; push Not at hlt
        have hs0 : s = 0 := by omega
        rw [hs0] at hs_spec; norm_num at hs_spec; linarith
      have hs_lt : s < n + 2 := by
        have hle : s ≤ n + 1 := Nat.find_min' hex hub
        omega
      have hs_lo : (2 : ℝ) ^ s * (t : ℝ) * δ < |Real.arccos (x k) - θ₀| := by
        have hmin := Nat.find_min hex (show s - 1 < s by omega)
        push Not at hmin
        rwa [show s - 1 + 1 = s by omega] at hmin
      exact ⟨s, Finset.mem_Ico.mpr ⟨hs_ge1, hs_lt⟩, Finset.mem_filter.mpr ⟨hk, hs_lo, hs_spec⟩⟩
  have hsum_F_lt : ∑ k ∈ A_out, (F.eval (x k)) ^ p < 1 / (t : ℝ) := by
    have hnn_term : ∀ k : Fin n, 0 ≤ (F.eval (x k)) ^ p := fun k => by
      have h := hF_nn (Real.arccos (x k))
      rw [Real.cos_arccos (hx.2 k).1 (hx.2 k).2] at h
      exact pow_nonneg h p
    have hsum_union_le : ∀ (U V : Finset (Fin n)),
        ∑ k ∈ U ∪ V, (F.eval (x k)) ^ p ≤
        (∑ k ∈ U, (F.eval (x k)) ^ p) + ∑ k ∈ V, (F.eval (x k)) ^ p := by
      intro U V
      have h1 := Finset.sum_union_inter (s₁ := U) (s₂ := V) (f := fun k => (F.eval (x k)) ^ p)
      have h2 : 0 ≤ ∑ k ∈ U ∩ V, (F.eval (x k)) ^ p := Finset.sum_nonneg fun k _ => hnn_term k
      linarith only [h1, h2]
    have hsum_biUnion_le : ∀ (I : Finset ℕ),
        ∑ k ∈ I.biUnion shell, (F.eval (x k)) ^ p ≤
        ∑ s ∈ I, ∑ k ∈ shell s, (F.eval (x k)) ^ p := by
      intro I
      induction I using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        exact le_trans (hsum_union_le _ _) (add_le_add (le_refl _) ih)
    have hstep1 : ∑ k ∈ A_out, (F.eval (x k)) ^ p ≤
        (∑ k ∈ S0, (F.eval (x k)) ^ p) +
        ∑ s ∈ Finset.Ico 1 (n + 2), ∑ k ∈ shell s, (F.eval (x k)) ^ p := by
      calc ∑ k ∈ A_out, (F.eval (x k)) ^ p
          ≤ ∑ k ∈ S0 ∪ (Finset.Ico 1 (n + 2)).biUnion shell, (F.eval (x k)) ^ p :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun k _ _ => hnn_term k)
        _ ≤ (∑ k ∈ S0, (F.eval (x k)) ^ p) +
            ∑ k ∈ (Finset.Ico 1 (n + 2)).biUnion shell, (F.eval (x k)) ^ p :=
            hsum_union_le _ _
        _ ≤ (∑ k ∈ S0, (F.eval (x k)) ^ p) +
            ∑ s ∈ Finset.Ico 1 (n + 2), ∑ k ∈ shell s, (F.eval (x k)) ^ p := by
            gcongr; exact hsum_biUnion_le _
    have hS0_le : ∑ k ∈ S0, (F.eval (x k)) ^ p ≤ 8 * (t : ℝ) ^ 3 / (8 : ℝ) ^ p := by
      have hcard : (S0.card : ℝ) ≤ (2 * (t : ℝ)) ^ 3 := by
        have hsub : S0 ⊆ Finset.univ.filter (fun k => |Real.arccos (x k) - θ₀| ≤ ((2 * t : ℕ) : ℝ) * (Real.pi / (n : ℝ))) := by
          intro k hk
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, δ] at hk ⊢
          push_cast; linarith only [hk.2]
        have hc := hnocluster (2 * t) (by omega)
        have hle : (S0.card : ℝ) ≤ ((Finset.univ.filter fun k =>
            |Real.arccos (x k) - θ₀| ≤ ((2 * t : ℕ) : ℝ) * (Real.pi / (n : ℝ))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hcast : ((2 * t : ℕ) : ℝ) ^ 3 = (2 * (t : ℝ)) ^ 3 := by push_cast; ring
        linarith only [hle, hc, hcast]
      calc ∑ k ∈ S0, (F.eval (x k)) ^ p
          ≤ ∑ _k ∈ S0, (1 / 8 : ℝ) ^ p := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_out : k ∈ A_out := (Finset.mem_filter.mp hk).1
            have hFk_nn : 0 ≤ F.eval (x k) := by
              have h := hF_nn (Real.arccos (x k))
              rwa [Real.cos_arccos (hx.2 k).1 (hx.2 k).2] at h
            exact pow_le_pow_left₀ hFk_nn (hF_out_le k hk_out) p
        _ = (S0.card : ℝ) * (1 / 8 : ℝ) ^ p := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (t : ℝ)) ^ 3 * (1 / 8 : ℝ) ^ p := by gcongr
        _ = 8 * (t : ℝ) ^ 3 / (8 : ℝ) ^ p := by rw [one_div_pow]; ring
    have hshell_le : ∀ s ∈ Finset.Ico 1 (n + 2),
        ∑ k ∈ shell s, (F.eval (x k)) ^ p ≤ (8 * (t : ℝ) ^ 3 / (8 : ℝ) ^ p) * (1 / 2 : ℝ) ^ s := by
      intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
      have hcard : ((shell s).card : ℝ) ≤ ((2 : ℝ) ^ (s + 1) * (t : ℝ)) ^ 3 := by
        have hsub : shell s ⊆ Finset.univ.filter (fun k =>
            |Real.arccos (x k) - θ₀| ≤ ((2 ^ (s + 1) * t : ℕ) : ℝ) * (Real.pi / (n : ℝ))) := by
          intro k hk
          simp only [shell, Finset.mem_filter, Finset.mem_univ, true_and, δ] at hk ⊢
          push_cast; linarith only [hk.2.2]
        have hge : t ≤ 2 ^ (s + 1) * t := Nat.le_mul_of_pos_left t (by positivity)
        have hc := hnocluster (2 ^ (s + 1) * t) hge
        have hle : ((shell s).card : ℝ) ≤ ((Finset.univ.filter fun k =>
            |Real.arccos (x k) - θ₀| ≤ ((2 ^ (s + 1) * t : ℕ) : ℝ) * (Real.pi / (n : ℝ))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hcast : ((2 ^ (s + 1) * t : ℕ) : ℝ) ^ 3 = ((2 : ℝ) ^ (s + 1) * (t : ℝ)) ^ 3 := by
          push_cast; ring
        linarith only [hle, hc, hcast]
      have hterm_s : ∀ k ∈ shell s, (F.eval (x k)) ^ p ≤ (1 / (8 * (4 : ℝ) ^ s)) ^ p := by
        intro k hk
        simp only [shell, Finset.mem_filter] at hk
        set θk : ℝ := Real.arccos (x k)
        have hθk_mem : θk ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        have hαθ : |α₀ - θ₀| ≤ (t : ℝ) * δ := by
          have : b₀ - a₀ = (t : ℝ) * δ := by simp only [δ]; rw [hlen]; ring
          rw [abs_le]; constructor <;> linarith only [hα₀_lo', hα₀_hi', hθ₀_in.1, hθ₀_in.2, hΔ_pos, this]
        have h2s : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
          ring
        have hdist : (2 : ℝ) ^ (s - 1) * (t : ℝ) * δ ≤ |θk - α₀| := by
          have htri : |θk - θ₀| ≤ |θk - α₀| + |α₀ - θ₀| := by
            have := abs_add_le (θk - α₀) (α₀ - θ₀)
            simpa [sub_add_sub_cancel] using this
          have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (s - 1) := one_le_pow₀ (by norm_num)
          have htd_pos : 0 < (t : ℝ) * δ := mul_pos ht_pos hδ_pos
          have h2s_td : 2 * ((2 : ℝ) ^ (s - 1) * (t : ℝ) * δ) = (2 : ℝ) ^ s * (t : ℝ) * δ := by
            rw [h2s]; ring
          nlinarith only [hk.2.1, htri, hαθ, h2s_td, hge1, htd_pos]
        have hdist_pos : 0 < |θk - α₀| := lt_of_lt_of_le (by positivity) hdist
        have hne : θk ≠ α₀ := sub_ne_zero.mp (abs_pos.mp hdist_pos)
        have hdec := hF_decay θk hθk_mem hne
        rw [Real.cos_arccos (hx.2 k).1 (hx.2 k).2] at hdec
        have hrdist : 4 * (2 : ℝ) ^ s * Real.pi ≤ (r : ℝ) * |θk - α₀| := by
          have h1 : (8 * (n : ℝ) * L ^ 3 / (t : ℝ)) * ((2 : ℝ) ^ (s - 1) * (t : ℝ) * δ) =
              4 * (2 : ℝ) ^ s * Real.pi * L ^ 3 := by
            simp only [δ]; rw [h2s]; field_simp [ne_of_gt hn_pos, ne_of_gt ht_pos]; ring
          have h2 : 4 * (2 : ℝ) ^ s * Real.pi ≤ 4 * (2 : ℝ) ^ s * Real.pi * L ^ 3 := by
            have hL3_1 : (1 : ℝ) ≤ L ^ 3 := by linarith only [hL3_ge]
            have hpos : (0 : ℝ) < 4 * (2 : ℝ) ^ s * Real.pi := by positivity
            nlinarith only [hL3_1, hpos]
          have h3 : (8 * (n : ℝ) * L ^ 3 / (t : ℝ)) * ((2 : ℝ) ^ (s - 1) * (t : ℝ) * δ) ≤
              (r : ℝ) * |θk - α₀| := by gcongr
          linarith only [h1, h2, h3]
        have hsq : 16 * (4 : ℝ) ^ s * Real.pi ^ 2 ≤ (r : ℝ) ^ 2 * (θk - α₀) ^ 2 := by
          have h1 : (4 * (2 : ℝ) ^ s * Real.pi) ^ 2 ≤ ((r : ℝ) * |θk - α₀|) ^ 2 := by gcongr
          rw [mul_pow, mul_pow, mul_pow, sq_abs] at h1
          have hpow4 : ((2 : ℝ) ^ s) ^ 2 = (4 : ℝ) ^ s := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [hpow4] at h1
          linarith only [h1, show (4 : ℝ) ^ 2 * (4 : ℝ) ^ s * Real.pi ^ 2 = 16 * (4 : ℝ) ^ s * Real.pi ^ 2 by ring]
        have hF_le_s : F.eval (x k) ≤ 1 / (8 * (4 : ℝ) ^ s) := by
          calc F.eval (x k)
              ≤ 2 * Real.pi ^ 2 / ((r : ℝ) ^ 2 * (θk - α₀) ^ 2) := hdec
            _ ≤ 2 * Real.pi ^ 2 / (16 * (4 : ℝ) ^ s * Real.pi ^ 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
            _ = 1 / (8 * (4 : ℝ) ^ s) := by field_simp [ne_of_gt hpi_pos]; ring
        have hFk_nn : 0 ≤ F.eval (x k) := by
          have h := hF_nn θk
          rwa [Real.cos_arccos (hx.2 k).1 (hx.2 k).2] at h
        exact pow_le_pow_left₀ hFk_nn hF_le_s p
      calc ∑ k ∈ shell s, (F.eval (x k)) ^ p
          ≤ ∑ _k ∈ shell s, (1 / (8 * (4 : ℝ) ^ s)) ^ p := Finset.sum_le_sum hterm_s
        _ = ((shell s).card : ℝ) * (1 / (8 * (4 : ℝ) ^ s)) ^ p := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 : ℝ) ^ (s + 1) * (t : ℝ)) ^ 3 * (1 / (8 * (4 : ℝ) ^ s)) ^ p := by gcongr
        _ = (8 * (t : ℝ) ^ 3 / (8 : ℝ) ^ p) * ((8 : ℝ) / (4 : ℝ) ^ p) ^ s := by
            have h2s1 : (2 : ℝ) ^ (s + 1) = 2 * (2 : ℝ) ^ s := by rw [pow_succ]; ring
            rw [h2s1, mul_pow, mul_pow, one_div_pow, mul_pow]
            have h23 : ((2 : ℝ) ^ s) ^ 3 = (8 : ℝ) ^ s := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            have h4p : ((4 : ℝ) ^ s) ^ p = ((4 : ℝ) ^ p) ^ s := by
              rw [← pow_mul, mul_comm, pow_mul]
            rw [h23, h4p, div_pow]
            field_simp [show (8 : ℝ) ^ p ≠ 0 by positivity, show ((4 : ℝ) ^ p) ^ s ≠ 0 by positivity]
            ring
        _ ≤ (8 * (t : ℝ) ^ 3 / (8 : ℝ) ^ p) * (1 / 2 : ℝ) ^ s := by
            have hbase : (8 : ℝ) / (4 : ℝ) ^ p ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              have h4p_ge : (16 : ℝ) ≤ (4 : ℝ) ^ p := by
                calc (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
                  _ ≤ (4 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) hp_ge_2
              linarith only [h4p_ge]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase s) (by positivity)
    have hgeom : ∑ s ∈ Finset.Ico 1 (n + 2), (1 / 2 : ℝ) ^ s ≤ 1 := by
      have h1 : ∑ s ∈ Finset.Ico 1 (n + 2), (1 / 2 : ℝ) ^ s =
          (∑ s ∈ Finset.range (n + 2), (1 / 2 : ℝ) ^ s) - 1 := by
        have hsplit : Finset.range (n + 2) = insert 0 (Finset.Ico 1 (n + 2)) := by
          ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        norm_num
      rw [h1, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 2) := by positivity
      have halg : ((1 / 2 : ℝ) ^ (n + 2) - 1) / (1 / 2 - 1) - 1 = 1 - 2 * (1 / 2 : ℝ) ^ (n + 2) := by ring
      linarith only [halg, hnn]
    have houter_le : ∑ s ∈ Finset.Ico 1 (n + 2), ∑ k ∈ shell s, (F.eval (x k)) ^ p ≤
        8 * (t : ℝ) ^ 3 / (8 : ℝ) ^ p := by
      calc ∑ s ∈ Finset.Ico 1 (n + 2), ∑ k ∈ shell s, (F.eval (x k)) ^ p
          ≤ ∑ s ∈ Finset.Ico 1 (n + 2), (8 * (t : ℝ) ^ 3 / (8 : ℝ) ^ p) * (1 / 2 : ℝ) ^ s :=
            Finset.sum_le_sum hshell_le
        _ = (8 * (t : ℝ) ^ 3 / (8 : ℝ) ^ p) * ∑ s ∈ Finset.Ico 1 (n + 2), (1 / 2 : ℝ) ^ s := by
            rw [← Finset.mul_sum]
        _ ≤ (8 * (t : ℝ) ^ 3 / (8 : ℝ) ^ p) * 1 :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 8 * (t : ℝ) ^ 3 / (8 : ℝ) ^ p := mul_one _
    have hfinal_lt : 16 * (t : ℝ) ^ 3 / (8 : ℝ) ^ p < 1 / (t : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) ht_pos]
      linarith only [h8p_big, show 16 * (t : ℝ) ^ 3 * (t : ℝ) = 16 * (t : ℝ) ^ 4 by ring]
    linarith only [hstep1, hS0_le, houter_le, hfinal_lt,
      show 8 * (t : ℝ) ^ 3 / (8 : ℝ) ^ p + 8 * (t : ℝ) ^ 3 / (8 : ℝ) ^ p =
        16 * (t : ℝ) ^ 3 / (8 : ℝ) ^ p by ring]
  have hex_i : ∃ i ∈ A_out, (t : ℝ) < |(Lagrange.basis Finset.univ x i).eval (Real.cos α₀)| := by
    by_contra hall
    push Not at hall
    have hle : ∑ k ∈ A_out, (F.eval (x k)) ^ p *
        |(Lagrange.basis Finset.univ x k).eval (Real.cos α₀)| ≤
        (t : ℝ) * ∑ k ∈ A_out, (F.eval (x k)) ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hFk_nn : 0 ≤ (F.eval (x k)) ^ p := by
        have h := hF_nn (Real.arccos (x k))
        rw [Real.cos_arccos (hx.2 k).1 (hx.2 k).2] at h
        exact pow_nonneg h p
      calc (F.eval (x k)) ^ p * |(Lagrange.basis Finset.univ x k).eval (Real.cos α₀)|
          ≤ (F.eval (x k)) ^ p * (t : ℝ) := by gcongr; exact hall k hk
        _ = (t : ℝ) * (F.eval (x k)) ^ p := mul_comm _ _
    have hlt1 : (t : ℝ) * ∑ k ∈ A_out, (F.eval (x k)) ^ p < 1 := by
      calc (t : ℝ) * ∑ k ∈ A_out, (F.eval (x k)) ^ p
          < (t : ℝ) * (1 / (t : ℝ)) := by gcongr
        _ = 1 := mul_one_div_cancel (ne_of_gt ht_pos)
    linarith
  obtain ⟨i, hi_mem, hi_gt⟩ := hex_i
  simp only [A_out, Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
  exact ⟨α₀, i, hα₀_lo, hα₀_hi, hi_mem, hi_gt⟩

/-! ### Section 6: Basis Transfer and Final Three-Case Assembly -/

private lemma sin_bounds_Icc {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi) :
    2 / Real.pi * min u (Real.pi - u) ≤ Real.sin u ∧
      Real.sin u ≤ min u (Real.pi - u) := by
  by_cases h : u ≤ Real.pi / 2
  · have hmin : min u (Real.pi - u) = u := min_eq_left (by linarith)
    rw [hmin]
    exact ⟨Real.mul_le_sin hu0 h, Real.sin_le hu0⟩
  · push Not at h
    have hmin : min u (Real.pi - u) = Real.pi - u := min_eq_right (by linarith)
    rw [hmin, ← Real.sin_pi_sub u]
    exact ⟨Real.mul_le_sin (by linarith) (by linarith), Real.sin_le (by linarith)⟩

private lemma abs_cos_sub_cos_eq {a b : ℝ} (ha0 : 0 ≤ a) (hapi : a ≤ Real.pi)
    (hb0 : 0 ≤ b) (hbpi : b ≤ Real.pi) :
    |Real.cos a - Real.cos b| =
      2 * Real.sin ((a + b) / 2) * Real.sin (|a - b| / 2) := by
  rw [Real.cos_sub_cos]
  have hs1 : 0 ≤ Real.sin ((a + b) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs2 : |Real.sin ((a - b) / 2)| = Real.sin (|a - b| / 2) := by
    rcases le_or_gt 0 (a - b) with hab | hab
    · rw [abs_of_nonneg hab]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    · rw [abs_of_neg hab]
      have hneg : (a - b) / 2 = -((-(a - b)) / 2) := by ring
      rw [hneg, Real.sin_neg, abs_neg]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg hs1, hs2]

/-- Transfer a large Lagrange basis value from `cos α₀` to the nodal-polynomial maximizer `x₀`. -/
private lemma erdos_transfer_basis {n t : ℕ} (hn : 1 ≤ n) (ht_ge : 1000 ≤ t)
    (hL60 : (60 : ℝ) ≤ Real.log (t : ℝ))
    (ht_big : 1000 * (Real.log (t : ℝ)) ^ 7 ≤ (t : ℝ))
    {x : Fin n → ℝ} (hx : IsNodeSet x)
    {x₀ : ℝ} (hx₀_mem : x₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hmax : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |(nodalPoly x).eval z| ≤ |(nodalPoly x).eval x₀|)
    {a₀ b₀ α₀ : ℝ} (ha₀ : 0 ≤ a₀) (hb₀ : b₀ ≤ Real.pi)
    (hlen : b₀ - a₀ = (t : ℝ) * Real.pi / (n : ℝ))
    (hθ₀_in : a₀ ≤ Real.arccos x₀ ∧ Real.arccos x₀ ≤ b₀)
    (hα₀_lo : a₀ + (t : ℝ) * Real.pi / (2 * (n : ℝ) * (Real.log (t : ℝ)) ^ 3) ≤ α₀)
    (hα₀_hi : α₀ ≤ b₀ - (t : ℝ) * Real.pi / (2 * (n : ℝ) * (Real.log (t : ℝ)) ^ 3))
    {i : Fin n} (hi_out : ¬ (a₀ ≤ Real.arccos (x i) ∧ Real.arccos (x i) ≤ b₀))
    (hli_gt : (t : ℝ) < |(Lagrange.basis Finset.univ x i).eval (Real.cos α₀)|) :
    62 * Real.log (t : ℝ) < |(Lagrange.basis Finset.univ x i).eval x₀| := by
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  set L : ℝ := Real.log (t : ℝ)
  have hL_pos : 0 < L := by linarith
  have hL3_pos : 0 < L ^ 3 := by positivity
  have hL6_pos : 0 < L ^ 6 := by positivity
  set Δ : ℝ := (t : ℝ) * Real.pi / ((n : ℝ) * L ^ 3)
  have hΔ_pos : 0 < Δ := by positivity
  have hΔ_half : (t : ℝ) * Real.pi / (2 * (n : ℝ) * L ^ 3) = Δ / 2 := by
    simp only [Δ]; ring
  have hα₀_lo' : a₀ + Δ / 2 ≤ α₀ := by linarith [hα₀_lo, hΔ_half]
  have hα₀_hi' : α₀ ≤ b₀ - Δ / 2 := by linarith [hα₀_hi, hΔ_half]
  have hα₀_0 : 0 ≤ α₀ := by linarith
  have hα₀_pi : α₀ ≤ Real.pi := by linarith
  set θ₀ : ℝ := Real.arccos x₀
  set θi : ℝ := Real.arccos (x i)
  have hθ₀_0 : 0 ≤ θ₀ := Real.arccos_nonneg x₀
  have hθ₀_pi : θ₀ ≤ Real.pi := Real.arccos_le_pi x₀
  have hθi_0 : 0 ≤ θi := Real.arccos_nonneg (x i)
  have hθi_pi : θi ≤ Real.pi := Real.arccos_le_pi (x i)
  have hcos_θ₀ : Real.cos θ₀ = x₀ := Real.cos_arccos hx₀_mem.1 hx₀_mem.2
  have hcos_θi : Real.cos θi = x i := Real.cos_arccos (hx.2 i).1 (hx.2 i).2
  -- α₀ ≠ θi hence cos α₀ ≠ x i
  have hα₀_ne_θi : α₀ ≠ θi := by
    intro heq
    exact hi_out ⟨by linarith, by linarith⟩
  have hcosα₀_ne_xi : Real.cos α₀ ≠ x i := by
    intro heq
    rw [← hcos_θi] at heq
    exact hα₀_ne_θi (Real.injOn_cos ⟨hα₀_0, hα₀_pi⟩ ⟨hθi_0, hθi_pi⟩ heq)
  -- Express l_i(cos α₀) via nodalPoly to get |(nodalPoly x).eval (cos α₀)| > 0 and |ω'(x i)| > 0
  have hlα₀_eq := lagrange_basis_eval_eq_nodal x i hcosα₀_ne_xi
  have hlα₀_pos : 0 < |(Lagrange.basis Finset.univ x i).eval (Real.cos α₀)| := by linarith
  have hωα₀_pos : 0 < |(nodalPoly x).eval (Real.cos α₀)| := by
    by_contra hle
    push Not at hle
    have h0 : (nodalPoly x).eval (Real.cos α₀) = 0 := abs_nonpos_iff.mp hle
    rw [h0, zero_div] at hlα₀_eq
    rw [hlα₀_eq, abs_zero] at hlα₀_pos
    linarith
  have hωx₀_pos : 0 < |(nodalPoly x).eval x₀| :=
    lt_of_lt_of_le hωα₀_pos (hmax (Real.cos α₀) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  have hx₀_ne_xi : x₀ ≠ x i := by
    intro heq
    have h0 : (nodalPoly x).eval x₀ = 0 := by
      rw [heq, nodalPoly_eval]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rw [h0, abs_zero] at hωx₀_pos
    linarith
  have hlx₀_eq := lagrange_basis_eval_eq_nodal x i hx₀_ne_xi
  have hderiv_pos : 0 < |(Polynomial.derivative (nodalPoly x)).eval (x i)| := by
    by_contra hle
    push Not at hle
    have h0 : (Polynomial.derivative (nodalPoly x)).eval (x i) = 0 := abs_nonpos_iff.mp hle
    rw [h0, zero_mul, div_zero] at hlα₀_eq
    rw [hlα₀_eq, abs_zero] at hlα₀_pos
    linarith
  have hdiffα₀_pos : 0 < |Real.cos α₀ - x i| := abs_pos.mpr (sub_ne_zero.mpr hcosα₀_ne_xi)
  have hdiffx₀_pos : 0 < |x₀ - x i| := abs_pos.mpr (sub_ne_zero.mpr hx₀_ne_xi)
  have htransfer_mul :
      |(Lagrange.basis Finset.univ x i).eval (Real.cos α₀)| * |Real.cos α₀ - x i| ≤
        |(Lagrange.basis Finset.univ x i).eval x₀| * |x₀ - x i| := by
    have h1 : |(Lagrange.basis Finset.univ x i).eval (Real.cos α₀)| * |Real.cos α₀ - x i| =
        |(nodalPoly x).eval (Real.cos α₀)| / |(Polynomial.derivative (nodalPoly x)).eval (x i)| := by
      rw [hlα₀_eq, abs_div, abs_mul]
      field_simp [ne_of_gt hderiv_pos, ne_of_gt hdiffα₀_pos]
    have h2 : |(Lagrange.basis Finset.univ x i).eval x₀| * |x₀ - x i| =
        |(nodalPoly x).eval x₀| / |(Polynomial.derivative (nodalPoly x)).eval (x i)| := by
      rw [hlx₀_eq, abs_div, abs_mul]
      field_simp [ne_of_gt hderiv_pos, ne_of_gt hdiffx₀_pos]
    rw [h1, h2]
    exact div_le_div_of_nonneg_right
      (hmax (Real.cos α₀) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) (le_of_lt hderiv_pos)
  -- Compare |x₀ - x i| and |cos α₀ - x i| via trig factorization
  have hθ₀_α₀_diff : |θ₀ - α₀| ≤ L ^ 3 * Δ := by
    have hlen_eq : b₀ - a₀ = L ^ 3 * Δ := by
      rw [hlen]; simp only [Δ]; field_simp [ne_of_gt hL3_pos, ne_of_gt hn_pos]
    rw [abs_le]
    constructor <;> linarith [hθ₀_in.1, hθ₀_in.2, hα₀_lo', hα₀_hi', hlen_eq]
  have hconst_le : Real.pi / 2 * (2 * L ^ 3 + 1) ≤ 4 * L ^ 3 := by
    have hpi32 : Real.pi < 3.2 := lt_trans Real.pi_lt_d2 (by norm_num)
    have hL2 : (3600 : ℝ) ≤ L ^ 2 := by nlinarith only [hL60]
    have hL3_ge : (1000 : ℝ) ≤ L ^ 3 := by nlinarith only [hL2, hL60]
    nlinarith only [hpi32, hpi_pos, hL3_ge]
  -- Ratio bound 1: sin ((θ₀ + θi)/2) ≤ 4 L^3 * sin ((α₀ + θi)/2)
  have hsin_sum_ratio : Real.sin ((θ₀ + θi) / 2) ≤ 4 * L ^ 3 * Real.sin ((α₀ + θi) / 2) := by
    set u₀ : ℝ := (θ₀ + θi) / 2
    set u₁ : ℝ := (α₀ + θi) / 2
    have hu₀_b := sin_bounds_Icc (u := u₀) (by simp only [u₀]; linarith) (by simp only [u₀]; linarith)
    have hu₁_b := sin_bounds_Icc (u := u₁) (by simp only [u₁]; linarith) (by simp only [u₁]; linarith)
    have hu₁_min_ge : Δ / 4 ≤ min u₁ (Real.pi - u₁) := by
      rw [le_min_iff]
      simp only [u₁]
      constructor <;> linarith [hα₀_lo', hα₀_hi', ha₀, hb₀, hθi_0, hθi_pi]
    have hu_diff : |u₀ - u₁| ≤ L ^ 3 * Δ / 2 := by
      have heq : u₀ - u₁ = (θ₀ - α₀) / 2 := by simp only [u₀, u₁]; ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hmin_le : min u₀ (Real.pi - u₀) ≤ (2 * L ^ 3 + 1) * min u₁ (Real.pi - u₁) := by
      rw [abs_le] at hu_diff
      have hstep : min u₀ (Real.pi - u₀) ≤ min u₁ (Real.pi - u₁) + L ^ 3 * Δ / 2 := by
        rcases min_cases u₁ (Real.pi - u₁) with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]; exact le_trans (min_le_left _ _) (by linarith)
        · rw [h1]; exact le_trans (min_le_right _ _) (by linarith)
      nlinarith only [hstep, hu₁_min_ge, hL3_pos]
    have hsin_u₁_ge : min u₁ (Real.pi - u₁) ≤ Real.pi / 2 * Real.sin u₁ := by
      have h := hu₁_b.1
      have : Real.pi / 2 * (2 / Real.pi * min u₁ (Real.pi - u₁)) = min u₁ (Real.pi - u₁) := by
        field_simp [ne_of_gt hpi_pos]
      nlinarith only [h, this, hpi_pos]
    have hsin_u₁_nn : 0 ≤ Real.sin u₁ :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by simp only [u₁]; linarith) (by simp only [u₁]; linarith)
    calc Real.sin u₀ ≤ min u₀ (Real.pi - u₀) := hu₀_b.2
      _ ≤ (2 * L ^ 3 + 1) * min u₁ (Real.pi - u₁) := hmin_le
      _ ≤ (2 * L ^ 3 + 1) * (Real.pi / 2 * Real.sin u₁) :=
          mul_le_mul_of_nonneg_left hsin_u₁_ge (by positivity)
      _ = (Real.pi / 2 * (2 * L ^ 3 + 1)) * Real.sin u₁ := by ring
      _ ≤ (4 * L ^ 3) * Real.sin u₁ := mul_le_mul_of_nonneg_right hconst_le hsin_u₁_nn
  -- Ratio bound 2: sin (|θ₀ - θi|/2) ≤ 4 L^3 * sin (|α₀ - θi|/2)
  have hsin_diff_ratio : Real.sin (|θ₀ - θi| / 2) ≤ 4 * L ^ 3 * Real.sin (|α₀ - θi| / 2) := by
    set v₀ : ℝ := |θ₀ - θi| / 2
    set v₁ : ℝ := |α₀ - θi| / 2
    have hv₀_0 : 0 ≤ v₀ := by positivity
    have hv₀_pi2 : v₀ ≤ Real.pi / 2 := by
      simp only [v₀]
      have : |θ₀ - θi| ≤ Real.pi := by rw [abs_le]; constructor <;> linarith
      linarith
    have hv₁_0 : 0 ≤ v₁ := by positivity
    have hv₁_pi2 : v₁ ≤ Real.pi / 2 := by
      simp only [v₁]
      have : |α₀ - θi| ≤ Real.pi := by rw [abs_le]; constructor <;> linarith
      linarith
    have hv₁_ge : Δ / 4 ≤ v₁ := by
      have hsep : Δ / 2 ≤ |α₀ - θi| := by
        by_cases hlt : θi < a₀
        · rw [abs_of_pos (by linarith)]; linarith
        · push Not at hlt
          have hgt : b₀ < θi := by
            by_contra hle; push Not at hle; exact hi_out ⟨hlt, hle⟩
          rw [abs_of_neg (by linarith)]; linarith
      simp only [v₁]; linarith
    have hv₀_le : v₀ ≤ (2 * L ^ 3 + 1) * v₁ := by
      have htri : |θ₀ - θi| ≤ |α₀ - θi| + |θ₀ - α₀| := by
        calc |θ₀ - θi| = |(θ₀ - α₀) + (α₀ - θi)| := by ring_nf
          _ ≤ |θ₀ - α₀| + |α₀ - θi| := abs_add_le _ _
          _ = |α₀ - θi| + |θ₀ - α₀| := add_comm _ _
      have hv_step : v₀ ≤ v₁ + L ^ 3 * Δ / 2 := by
        simp only [v₀, v₁]; linarith [htri, hθ₀_α₀_diff]
      nlinarith only [hv_step, hv₁_ge, hL3_pos]
    have hsin_v₁_ge : v₁ ≤ Real.pi / 2 * Real.sin v₁ := by
      have h := Real.mul_le_sin hv₁_0 hv₁_pi2
      have : Real.pi / 2 * (2 / Real.pi * v₁) = v₁ := by field_simp [ne_of_gt hpi_pos]
      nlinarith only [h, this, hpi_pos]
    have hsin_v₁_nn : 0 ≤ Real.sin v₁ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hv₁_0 (by linarith)
    calc Real.sin v₀ ≤ v₀ := Real.sin_le hv₀_0
      _ ≤ (2 * L ^ 3 + 1) * v₁ := hv₀_le
      _ ≤ (2 * L ^ 3 + 1) * (Real.pi / 2 * Real.sin v₁) :=
          mul_le_mul_of_nonneg_left hsin_v₁_ge (by positivity)
      _ = (Real.pi / 2 * (2 * L ^ 3 + 1)) * Real.sin v₁ := by ring
      _ ≤ (4 * L ^ 3) * Real.sin v₁ := mul_le_mul_of_nonneg_right hconst_le hsin_v₁_nn
  -- Combine cosine difference ratio
  have hcos_ratio : |x₀ - x i| ≤ 16 * L ^ 6 * |Real.cos α₀ - x i| := by
    rw [← hcos_θ₀, ← hcos_θi,
      abs_cos_sub_cos_eq hθ₀_0 hθ₀_pi hθi_0 hθi_pi,
      abs_cos_sub_cos_eq hα₀_0 hα₀_pi hθi_0 hθi_pi]
    have hs1_nn : 0 ≤ Real.sin ((θ₀ + θi) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hs2_nn : 0 ≤ Real.sin ((α₀ + θi) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hs3_nn : 0 ≤ Real.sin (|α₀ - θi| / 2) := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      have : |α₀ - θi| ≤ Real.pi := by rw [abs_le]; constructor <;> linarith
      linarith
    have hmul : Real.sin ((θ₀ + θi) / 2) * Real.sin (|θ₀ - θi| / 2) ≤
        (4 * L ^ 3 * Real.sin ((α₀ + θi) / 2)) * (4 * L ^ 3 * Real.sin (|α₀ - θi| / 2)) :=
      mul_le_mul hsin_sum_ratio hsin_diff_ratio
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
          have : |θ₀ - θi| ≤ Real.pi := by rw [abs_le]; constructor <;> linarith
          linarith))
        (by positivity)
    linarith only [hmul, show (4 * L ^ 3 * Real.sin ((α₀ + θi) / 2)) *
        (4 * L ^ 3 * Real.sin (|α₀ - θi| / 2)) =
        16 * L ^ 6 * (Real.sin ((α₀ + θi) / 2) * Real.sin (|α₀ - θi| / 2)) by ring]
  -- Finish: (62 L) * (16 L^6) = 992 L^7 < 1000 L^7 ≤ t < |l_i(cos α₀)|
  have hfinal_mul :
      62 * L * (16 * L ^ 6 * |Real.cos α₀ - x i|) <
        |(Lagrange.basis Finset.univ x i).eval x₀| * (16 * L ^ 6 * |Real.cos α₀ - x i|) := by
    have h1 : 62 * L * (16 * L ^ 6) < (t : ℝ) := by
      have : 62 * L * (16 * L ^ 6) = 992 * L ^ 7 := by ring
      have hL7_pos : 0 < L ^ 7 := by positivity
      linarith only [this, ht_big, hL7_pos]
    have h2 : 62 * L * (16 * L ^ 6) * |Real.cos α₀ - x i| <
        |(Lagrange.basis Finset.univ x i).eval (Real.cos α₀)| * |Real.cos α₀ - x i| := by
      have hlt : 62 * L * (16 * L ^ 6) < |(Lagrange.basis Finset.univ x i).eval (Real.cos α₀)| :=
        lt_trans h1 hli_gt
      exact mul_lt_mul_of_pos_right hlt hdiffα₀_pos
    have h3 : |(Lagrange.basis Finset.univ x i).eval x₀| * |x₀ - x i| ≤
        |(Lagrange.basis Finset.univ x i).eval x₀| * (16 * L ^ 6 * |Real.cos α₀ - x i|) :=
      mul_le_mul_of_nonneg_left hcos_ratio (abs_nonneg _)
    linarith only [h2, htransfer_mul, h3,
      show 62 * L * (16 * L ^ 6 * |Real.cos α₀ - x i|) =
        62 * L * (16 * L ^ 6) * |Real.cos α₀ - x i| by ring]
  exact lt_of_mul_lt_mul_right hfinal_mul (by positivity)

private lemma nodalPoly_negRev_abs {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    |(nodalPoly (negRevNodes x)).eval t| = |(nodalPoly x).eval (-t)| := by
  rw [nodalPoly_eval, nodalPoly_eval]
  have h1 : ∏ i : Fin n, (t - negRevNodes x i) =
      ∏ i : Fin n, -(-t - x i.rev) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [negRevNodes]; ring
  rw [h1, Finset.prod_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  congr 1
  exact Fintype.prod_equiv Fin.revPerm _ _ (fun i => rfl)

private lemma thousand_le_three_pow_sixty : 1000 ≤ 3 ^ 60 := by
  calc (1000 : ℕ) ≤ 3 ^ 7 := by norm_num
    _ ≤ 3 ^ 60 := Nat.pow_le_pow_right (by norm_num) (by norm_num)

set_option maxHeartbeats 800000 in
/-- Core proof of Erdős's lower bound assuming `n ≥ 3^60` and the maximizer `x₀` of `|ω|` on `[-1, 1]`
satisfies `0 ≤ x₀ ≤ 1`. -/
private lemma erdos_lower_bound_nonneg_max {n : ℕ} (hn_big : 3 ^ 60 ≤ n)
    {x : Fin n → ℝ} (hx : IsNodeSet x)
    {x₀ : ℝ} (hx₀_0 : 0 ≤ x₀) (hx₀_1 : x₀ ≤ 1)
    (hmax : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |(nodalPoly x).eval z| ≤ |(nodalPoly x).eval x₀|) :
    2 / Real.pi * Real.log (n : ℝ) - (2 / Real.pi * Real.log ((3 ^ 60 : ℕ) : ℝ) + 25) <
      lebesgueConstant x := by
  classical
  set C₀ : ℕ := 3 ^ 60
  have hC₀_ge_1000 : 1000 ≤ C₀ := thousand_le_three_pow_sixty
  have hn_ge_1000 : 1000 ≤ n := le_trans hC₀_ge_1000 hn_big
  have hn_ge_100 : 100 ≤ n := by omega
  have hn_ge_1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hx₀_mem : x₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hx₀_1⟩
  set θ₀ : ℝ := Real.arccos x₀
  have hθ₀_lo : 0 ≤ θ₀ := Real.arccos_nonneg x₀
  have hθ₀_hi : θ₀ ≤ Real.pi / 2 := by
    by_contra hlt
    push Not at hlt
    have hθ₀_lt : θ₀ < Real.pi + Real.pi / 2 :=
      lt_of_le_of_lt (Real.arccos_le_pi x₀) (by linarith)
    have hcos_neg : Real.cos θ₀ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hlt hθ₀_lt
    rw [Real.cos_arccos hx₀_mem.1 hx₀_mem.2] at hcos_neg
    linarith
  have hcos_θ₀ : Real.cos θ₀ = x₀ := Real.cos_arccos hx₀_mem.1 hx₀_mem.2
  -- |(nodalPoly x).eval x₀| > 0 so x k ≠ x₀ and arccos (x k) ≠ θ₀ for all k
  have hωx₀_pos : 0 < |(nodalPoly x).eval x₀| := by
    by_contra hle
    push Not at hle
    have hM0 : |(nodalPoly x).eval x₀| = 0 := le_antisymm hle (abs_nonneg _)
    have hzero : ∀ z ∈ Set.Icc (-1 : ℝ) 1, (nodalPoly x).eval z = 0 := by
      intro z hz
      have := hmax z hz
      rw [hM0] at this
      exact abs_nonpos_iff.mp this
    have hne : nodalPoly x ≠ 0 := (nodalPoly_monic x).ne_zero
    have hfin : (Set.Icc (-1 : ℝ) 1).Finite := by
      refine ((nodalPoly x).roots.toFinset.finite_toSet).subset fun z hz => ?_
      simp [Polynomial.mem_roots hne, hzero z hz]
    exact Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1) hfin
  have hxk_ne_x₀ : ∀ k : Fin n, x k ≠ x₀ := by
    intro k heq
    have h0 : (nodalPoly x).eval x₀ = 0 := by
      rw [← heq, nodalPoly_eval]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
    rw [h0, abs_zero] at hωx₀_pos
    linarith
  have hθk_ne_θ₀ : ∀ k : Fin n, Real.arccos (x k) ≠ θ₀ := by
    intro k heq
    apply hxk_ne_x₀ k
    have := congrArg Real.cos heq
    rwa [Real.cos_arccos (hx.2 k).1 (hx.2 k).2, hcos_θ₀] at this
  -- Base inequality: for any S, the Lemma 2 sum over S is ≤ ∑ k ∈ S, |l_k(x₀)|
  have hsum_le_L : ∀ S : Finset (Fin n),
      (∑ k ∈ S, if x k = Real.cos θ₀ then (0 : ℝ) else
          Real.sin (Real.arccos (x k)) / ((n : ℝ) * |Real.cos θ₀ - x k|)) ≤
        ∑ k ∈ S, |(Lagrange.basis Finset.univ x k).eval x₀| := by
    intro S
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hcos_θ₀]; simp only [hxk_ne_x₀ k, ↓reduceIte]
    have hlb := lagrange_basis_lower_bound hn_ge_1 hx hx₀_mem hmax k
    have hdiff_pos : 0 < (n : ℝ) * |x₀ - x k| :=
      mul_pos hn_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm (hxk_ne_x₀ k))))
    exact le_trans (div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hdiff_pos)) hlb
  have hL_le_const : lebesgueFunction x x₀ ≤ lebesgueConstant x :=
    lebesgueFunction_le_lebesgueConstant x hx₀_mem
  -- Define cluster and sparsity predicates
  let IsCluster : ℕ → Prop := fun j =>
    (j : ℝ) ^ 3 < ((Finset.univ.filter fun k : Fin n =>
      |Real.arccos (x k) - θ₀| ≤ (j : ℝ) * (Real.pi / (n : ℝ))).card : ℝ)
  let IsSparseR : ℕ → Prop := fun t =>
    (t : ℝ) * (Real.pi / (n : ℝ)) ≤ Real.pi - θ₀ ∧
    ((Finset.univ.filter fun k : Fin n =>
      θ₀ ≤ Real.arccos (x k) ∧
      Real.arccos (x k) ≤ θ₀ + (t : ℝ) * (Real.pi / (n : ℝ))).card : ℝ) ≤
      (t : ℝ) * (1 - 1 / (Real.log (t : ℝ)) ^ 2)
  let IsSparseL : ℕ → Prop := fun t =>
    (t : ℝ) * (Real.pi / (n : ℝ)) ≤ θ₀ ∧
    ((Finset.univ.filter fun k : Fin n =>
      θ₀ - (t : ℝ) * (Real.pi / (n : ℝ)) ≤ Real.arccos (x k) ∧
      Real.arccos (x k) ≤ θ₀).card : ℝ) ≤
      (t : ℝ) * (1 - 1 / (Real.log (t : ℝ)) ^ 2)
  let IsSparse : ℕ → Prop := fun t => IsSparseR t ∨ IsSparseL t
  let J_set : Finset ℕ := (Finset.Icc C₀ n).filter IsCluster
  let T_set : Finset ℕ := (Finset.Icc C₀ n).filter IsSparse
  let j_max : ℕ := if hJ : J_set.Nonempty then J_set.max' hJ else 0
  let t_max : ℕ := if hT : T_set.Nonempty then T_set.max' hT else 0
  -- Any j ≥ max C₀ (j_max + 1) satisfies ¬ IsCluster j
  have hno_cluster_gt : ∀ j : ℕ, C₀ ≤ j → j_max < j → ¬ IsCluster j := by
    intro j hjC hjgt hcl
    by_cases hjn : j ≤ n
    · have hj_mem : j ∈ J_set := by
        simp only [J_set, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hjC, hjn⟩, hcl⟩
      have hJne : J_set.Nonempty := ⟨j, hj_mem⟩
      have hle : j ≤ j_max := by
        simp only [j_max, hJne, ↓reduceDIte]
        exact Finset.le_max' J_set j hj_mem
      omega
    · push Not at hjn
      have hcard_le : ((Finset.univ.filter fun k : Fin n =>
          |Real.arccos (x k) - θ₀| ≤ (j : ℝ) * (Real.pi / (n : ℝ))).card : ℝ) ≤ (n : ℝ) := by
        have h1 : (Finset.univ.filter fun k : Fin n =>
            |Real.arccos (x k) - θ₀| ≤ (j : ℝ) * (Real.pi / (n : ℝ))).card ≤ n := by
          calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
            _ = n := by simp
        exact_mod_cast h1
      have hnj3 : (n : ℝ) ≤ (j : ℝ) ^ 3 := by
        have h1 : (n : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_of_lt hjn)
        have h2 : (1 : ℝ) ≤ (j : ℝ) := by
          have : 1 ≤ j := by omega
          exact_mod_cast this
        calc (n : ℝ) ≤ (j : ℝ) := h1
          _ = (j : ℝ) * 1 * 1 := by ring
          _ ≤ (j : ℝ) * (j : ℝ) * (j : ℝ) := by gcongr
          _ = (j : ℝ) ^ 3 := by ring
      exact absurd hcl (not_lt.mpr (le_trans hcard_le hnj3))
  -- Any t ≥ max C₀ (t_max + 1) satisfies ¬ IsSparse t
  have hno_sparse_gt : ∀ t : ℕ, C₀ ≤ t → t_max < t → ¬ IsSparse t := by
    intro t htC htgt hsp
    by_cases htn : t ≤ n
    · have ht_mem : t ∈ T_set := by
        simp only [T_set, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨htC, htn⟩, hsp⟩
      have hTne : T_set.Nonempty := ⟨t, ht_mem⟩
      have hle : t ≤ t_max := by
        simp only [t_max, hTne, ↓reduceDIte]
        exact Finset.le_max' T_set t ht_mem
      omega
    · push Not at htn
      have hgt_pi : Real.pi < (t : ℝ) * (Real.pi / (n : ℝ)) := by
        have h1 : (n : ℝ) < (t : ℝ) := by exact_mod_cast htn
        rw [mul_div_assoc', lt_div_iff₀ hn_pos]
        nlinarith only [h1, hpi_pos]
      rcases hsp with ⟨hR, _⟩ | ⟨hL, _⟩
      · linarith only [hgt_pi, hR, hθ₀_lo]
      · linarith only [hgt_pi, hL, hθ₀_hi, hpi_pos]
  -- Helper: from ¬ IsSparse j, deduce the right/left lower bounds on S = univ \ U with |U| ≤ B
  have hR_from_nosp : ∀ (S : Finset (Fin n)) (B : ℝ),
      ((Finset.univ \ S).card : ℝ) ≤ B →
      ∀ j : ℕ, C₀ ≤ j → t_max < j → (j : ℝ) * (Real.pi / (n : ℝ)) ≤ Real.pi - θ₀ →
        (j : ℝ) * (1 - 1 / (Real.log (j : ℝ)) ^ 2) - B ≤
          ((S.filter fun k => θ₀ < Real.arccos (x k) ∧
            Real.arccos (x k) ≤ θ₀ + (j : ℝ) * (Real.pi / (n : ℝ))).card : ℝ) := by
    intro S B hB_card j hjC hjgt hjR
    have hnotR : ¬ IsSparseR j := fun h => hno_sparse_gt j hjC hjgt (Or.inl h)
    have hall_gt : (j : ℝ) * (1 - 1 / (Real.log (j : ℝ)) ^ 2) <
        ((Finset.univ.filter fun k : Fin n =>
          θ₀ ≤ Real.arccos (x k) ∧
          Real.arccos (x k) ≤ θ₀ + (j : ℝ) * (Real.pi / (n : ℝ))).card : ℝ) := by
      by_contra hle; push Not at hle; exact hnotR ⟨hjR, hle⟩
    have hsub : (Finset.univ.filter fun k : Fin n =>
        θ₀ ≤ Real.arccos (x k) ∧
        Real.arccos (x k) ≤ θ₀ + (j : ℝ) * (Real.pi / (n : ℝ))) ⊆
        (S.filter fun k => θ₀ < Real.arccos (x k) ∧
          Real.arccos (x k) ≤ θ₀ + (j : ℝ) * (Real.pi / (n : ℝ))) ∪ (Finset.univ \ S) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      by_cases hkS : k ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hkS, lt_of_le_of_ne hk.1 (Ne.symm (hθk_ne_θ₀ k)), hk.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkS⟩)
    have hcard_nat : (Finset.univ.filter fun k : Fin n =>
        θ₀ ≤ Real.arccos (x k) ∧
        Real.arccos (x k) ≤ θ₀ + (j : ℝ) * (Real.pi / (n : ℝ))).card ≤
        (S.filter fun k => θ₀ < Real.arccos (x k) ∧
          Real.arccos (x k) ≤ θ₀ + (j : ℝ) * (Real.pi / (n : ℝ))).card +
        (Finset.univ \ S).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hcard_r : ((Finset.univ.filter fun k : Fin n =>
        θ₀ ≤ Real.arccos (x k) ∧
        Real.arccos (x k) ≤ θ₀ + (j : ℝ) * (Real.pi / (n : ℝ))).card : ℝ) ≤
        ((S.filter fun k => θ₀ < Real.arccos (x k) ∧
          Real.arccos (x k) ≤ θ₀ + (j : ℝ) * (Real.pi / (n : ℝ))).card : ℝ) +
        ((Finset.univ \ S).card : ℝ) := by exact_mod_cast hcard_nat
    linarith only [hall_gt, hcard_r, hB_card]
  have hL_from_nosp : ∀ (S : Finset (Fin n)) (B : ℝ),
      ((Finset.univ \ S).card : ℝ) ≤ B →
      ∀ j : ℕ, C₀ ≤ j → t_max < j → (j : ℝ) * (Real.pi / (n : ℝ)) ≤ θ₀ →
        (j : ℝ) * (1 - 1 / (Real.log (j : ℝ)) ^ 2) - B ≤
          ((S.filter fun k => θ₀ - (j : ℝ) * (Real.pi / (n : ℝ)) ≤ Real.arccos (x k) ∧
            Real.arccos (x k) < θ₀).card : ℝ) := by
    intro S B hB_card j hjC hjgt hjL
    have hnotL : ¬ IsSparseL j := fun h => hno_sparse_gt j hjC hjgt (Or.inr h)
    have hall_gt : (j : ℝ) * (1 - 1 / (Real.log (j : ℝ)) ^ 2) <
        ((Finset.univ.filter fun k : Fin n =>
          θ₀ - (j : ℝ) * (Real.pi / (n : ℝ)) ≤ Real.arccos (x k) ∧
          Real.arccos (x k) ≤ θ₀).card : ℝ) := by
      by_contra hle; push Not at hle; exact hnotL ⟨hjL, hle⟩
    have hsub : (Finset.univ.filter fun k : Fin n =>
        θ₀ - (j : ℝ) * (Real.pi / (n : ℝ)) ≤ Real.arccos (x k) ∧
        Real.arccos (x k) ≤ θ₀) ⊆
        (S.filter fun k => θ₀ - (j : ℝ) * (Real.pi / (n : ℝ)) ≤ Real.arccos (x k) ∧
          Real.arccos (x k) < θ₀) ∪ (Finset.univ \ S) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      by_cases hkS : k ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hkS, hk.1, lt_of_le_of_ne hk.2 (hθk_ne_θ₀ k)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkS⟩)
    have hcard_nat : (Finset.univ.filter fun k : Fin n =>
        θ₀ - (j : ℝ) * (Real.pi / (n : ℝ)) ≤ Real.arccos (x k) ∧
        Real.arccos (x k) ≤ θ₀).card ≤
        (S.filter fun k => θ₀ - (j : ℝ) * (Real.pi / (n : ℝ)) ≤ Real.arccos (x k) ∧
          Real.arccos (x k) < θ₀).card +
        (Finset.univ \ S).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hcard_r : ((Finset.univ.filter fun k : Fin n =>
        θ₀ - (j : ℝ) * (Real.pi / (n : ℝ)) ≤ Real.arccos (x k) ∧
        Real.arccos (x k) ≤ θ₀).card : ℝ) ≤
        ((S.filter fun k => θ₀ - (j : ℝ) * (Real.pi / (n : ℝ)) ≤ Real.arccos (x k) ∧
          Real.arccos (x k) < θ₀).card : ℝ) +
        ((Finset.univ \ S).card : ℝ) := by exact_mod_cast hcard_nat
    linarith only [hall_gt, hcard_r, hB_card]
  -- Three-case split on (j_max, t_max)
  by_cases hcase1 : j_max = 0 ∧ t_max = 0
  · -- Case 1: neither cluster nor sparse interval at scale ≥ C₀
    have hlem2 := erdos_lemma2_sum_lower_bound hn_ge_100 hx hθ₀_lo hθ₀_hi
      Finset.univ (T := C₀) (by omega) (B := 0) (le_refl 0)
      (fun j hj hjR => hR_from_nosp Finset.univ 0 (by simp) j hj (by omega) hjR)
      (fun j hj hjL => hL_from_nosp Finset.univ 0 (by simp) j hj (by omega) hjL)
    have hsum := hsum_le_L Finset.univ
    have hzero_term : 3 * (0 : ℝ) / (Real.pi * (C₀ : ℝ)) = 0 := by ring
    change ∑ k ∈ Finset.univ, |(Lagrange.basis Finset.univ x k).eval x₀| ≤ _ at hL_le_const
    linarith only [hlem2, hsum, hL_le_const, hzero_term]
  · by_cases hcase2 : j_max < t_max
    · -- Case 2: t_max > j_max (so t_max ∈ T_set, C₀ ≤ t_max ≤ n)
      have hTne : T_set.Nonempty := by
        by_contra h
        have ht0 : t_max = 0 := by simp only [t_max, h, ↓reduceDIte]
        omega
      have ht_mem : t_max ∈ T_set := by
        simp only [t_max, hTne, ↓reduceDIte]
        exact Finset.max'_mem T_set hTne
      simp only [T_set, Finset.mem_filter, Finset.mem_Icc] at ht_mem
      have htC : C₀ ≤ t_max := ht_mem.1.1
      have ht_ge_1000 : 1000 ≤ t_max := le_trans hC₀_ge_1000 htC
      have hL60 : (60 : ℝ) ≤ Real.log (t_max : ℝ) := log_ge_sixty_of_ge htC
      have ht_big : 1000 * (Real.log (t_max : ℝ)) ^ 7 ≤ (t_max : ℝ) :=
        thousand_mul_log_pow7_le htC
      have hnocl : ∀ j : ℕ, t_max ≤ j →
          ((Finset.univ.filter fun k : Fin n =>
            |Real.arccos (x k) - θ₀| ≤ (j : ℝ) * (Real.pi / (n : ℝ))).card : ℝ) ≤ (j : ℝ) ^ 3 := by
        intro j hj
        have hnot := hno_cluster_gt j (le_trans htC hj) (by omega)
        exact not_lt.mp hnot
      -- Apply Lemma 6 + Transfer on whichever side (right or left) is sparse
      have hex_big_node : ∃ i : Fin n,
          62 * Real.log (t_max : ℝ) < |(Lagrange.basis Finset.univ x i).eval x₀| := by
        rcases ht_mem.2 with ⟨hR_len, hR_sp⟩ | ⟨hL_len, hL_sp⟩
        · set a₀ : ℝ := θ₀
          set b₀ : ℝ := θ₀ + (t_max : ℝ) * (Real.pi / (n : ℝ))
          have hlen : b₀ - a₀ = (t_max : ℝ) * Real.pi / (n : ℝ) := by simp only [a₀, b₀]; ring
          obtain ⟨α₀, i, hα₀_lo, hα₀_hi, hi_out, hli_gt⟩ :=
            erdos_lemma6 hn_ge_1 ht_ge_1000 hL60 ht_big hx
              (a₀ := a₀) (b₀ := b₀) hθ₀_lo (by simp only [b₀]; linarith) hlen
              ⟨le_refl θ₀, by simp only [b₀]; linarith [show (0 : ℝ) ≤ (t_max : ℝ) * (Real.pi / (n : ℝ)) by positivity]⟩ hR_sp hnocl
          exact ⟨i, erdos_transfer_basis hn_ge_1 ht_ge_1000 hL60 ht_big hx hx₀_mem hmax
            hθ₀_lo (by simp only [b₀]; linarith) hlen
            ⟨le_refl θ₀, by simp only [b₀]; linarith [show (0 : ℝ) ≤ (t_max : ℝ) * (Real.pi / (n : ℝ)) by positivity]⟩ hα₀_lo hα₀_hi hi_out hli_gt⟩
        · set a₀ : ℝ := θ₀ - (t_max : ℝ) * (Real.pi / (n : ℝ))
          set b₀ : ℝ := θ₀
          have hlen : b₀ - a₀ = (t_max : ℝ) * Real.pi / (n : ℝ) := by simp only [a₀, b₀]; ring
          obtain ⟨α₀, i, hα₀_lo, hα₀_hi, hi_out, hli_gt⟩ :=
            erdos_lemma6 hn_ge_1 ht_ge_1000 hL60 ht_big hx
              (a₀ := a₀) (b₀ := b₀) (by simp only [a₀]; linarith) (by linarith) hlen
              ⟨by simp only [a₀]; linarith [show (0 : ℝ) ≤ (t_max : ℝ) * (Real.pi / (n : ℝ)) by positivity],
                le_refl θ₀⟩ hL_sp hnocl
          exact ⟨i, erdos_transfer_basis hn_ge_1 ht_ge_1000 hL60 ht_big hx hx₀_mem hmax
            (by simp only [a₀]; linarith) (by linarith) hlen
            ⟨by simp only [a₀]; linarith [show (0 : ℝ) ≤ (t_max : ℝ) * (Real.pi / (n : ℝ)) by positivity],
              le_refl θ₀⟩ hα₀_lo hα₀_hi hi_out hli_gt⟩
      obtain ⟨i, hi_big⟩ := hex_big_node
      set S : Finset (Fin n) := Finset.univ.erase i
      have hS_sdiff : ((Finset.univ \ S).card : ℝ) ≤ 1 := by
        have hsub : Finset.univ \ S ⊆ {i} := by
          intro k hk
          simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, true_and,
            not_and] at hk
          by_contra hne
          exact hk (Finset.mem_singleton.not.mp hne) trivial
        have hle : (Finset.univ \ S).card ≤ 1 := by
          calc (Finset.univ \ S).card ≤ ({i} : Finset (Fin n)).card := Finset.card_le_card hsub
            _ = 1 := Finset.card_singleton i
        exact_mod_cast hle
      have hlem2 := erdos_lemma2_sum_lower_bound hn_ge_100 hx hθ₀_lo hθ₀_hi
        S (T := t_max + 1) (by omega) (B := 1) (by norm_num)
        (fun j hj hjR => hR_from_nosp S 1 hS_sdiff j (by omega) (by omega) hjR)
        (fun j hj hjL => hL_from_nosp S 1 hS_sdiff j (by omega) (by omega) hjL)
      have hsum_S := hsum_le_L S
      have hsplit : lebesgueFunction x x₀ =
          |(Lagrange.basis Finset.univ x i).eval x₀| +
          ∑ k ∈ S, |(Lagrange.basis Finset.univ x k).eval x₀| := by
        simp only [lebesgueFunction, S]
        exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
      -- Show 62 log t_max - 2/π log(t_max + 1) - 3/(π (t_max + 1)) - 20 > 0
      have ht_pos : (0 : ℝ) < (t_max : ℝ) := by positivity
      have hlog_step : Real.log ((t_max + 1 : ℕ) : ℝ) ≤ 2 * Real.log (t_max : ℝ) := by
        have h1 : ((t_max + 1 : ℕ) : ℝ) ≤ (t_max : ℝ) ^ 2 := by
          have ht2 : (2 : ℝ) ≤ (t_max : ℝ) := by exact_mod_cast (show 2 ≤ t_max by omega)
          push_cast; nlinarith only [ht2]
        calc Real.log ((t_max + 1 : ℕ) : ℝ) ≤ Real.log ((t_max : ℝ) ^ 2) :=
              Real.log_le_log (by positivity) h1
          _ = 2 * Real.log (t_max : ℝ) := by rw [Real.log_pow]; ring
      have h2pi_lt1 : 2 / Real.pi < 1 := by rw [div_lt_one hpi_pos]; linarith
      have h3_lt1 : 3 * (1 : ℝ) / (Real.pi * ((t_max + 1 : ℕ) : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]
        have : (1 : ℝ) ≤ ((t_max + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ t_max + 1 by omega)
        nlinarith only [hpi3, this]
      have hC_pos : 0 < 2 / Real.pi * Real.log (C₀ : ℝ) + 25 := by
        have : 0 ≤ Real.log (C₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ C₀ by omega))
        positivity
      have hlog_pos : 0 < Real.log ((t_max + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < t_max + 1 by omega))
      have hterm2 : 2 / Real.pi * Real.log ((t_max + 1 : ℕ) : ℝ) ≤ 2 * Real.log (t_max : ℝ) := by
        nlinarith only [h2pi_lt1, hlog_step, hlog_pos]
      linarith only [hL_le_const, hsplit, hi_big, hsum_S, hlem2, hterm2, h3_lt1, hL60, hC_pos]
    · -- Case 3: t_max ≤ j_max and j_max ≠ 0 (so j_max ∈ J_set, C₀ ≤ j_max ≤ n)
      push Not at hcase2
      have hj_ne0 : j_max ≠ 0 := by
        intro h0
        have ht0 : t_max = 0 := by omega
        exact hcase1 ⟨h0, ht0⟩
      have hJne : J_set.Nonempty := by
        by_contra h
        have hj0 : j_max = 0 := by simp only [j_max, h, ↓reduceDIte]
        exact hj_ne0 hj0
      have hj_mem : j_max ∈ J_set := by
        simp only [j_max, hJne, ↓reduceDIte]
        exact Finset.max'_mem J_set hJne
      simp only [J_set, Finset.mem_filter, Finset.mem_Icc] at hj_mem
      have hjC : C₀ ≤ j_max := hj_mem.1.1
      have hj_pos_nat : 1 ≤ j_max := by omega
      have hj_pos : (0 : ℝ) < (j_max : ℝ) := by positivity
      have hL60 : (60 : ℝ) ≤ Real.log (j_max : ℝ) := log_ge_sixty_of_ge hjC
      have hj_big : 1000 * (Real.log (j_max : ℝ)) ^ 7 ≤ (j_max : ℝ) :=
        thousand_mul_log_pow7_le hjC
      set S_in : Finset (Fin n) := Finset.univ.filter fun k : Fin n =>
        |Real.arccos (x k) - θ₀| ≤ (j_max : ℝ) * (Real.pi / (n : ℝ))
      set S_out : Finset (Fin n) := Finset.univ \ S_in
      have hSin_gt : (j_max : ℝ) ^ 3 < (S_in.card : ℝ) := hj_mem.2
      -- Lower bound on ∑ k ∈ S_in, |l_k(x₀)| via Lemma 1 + Lemma 3
      have hSin_sum : (j_max : ℝ) / (4 * Real.pi ^ 2) <
          ∑ k ∈ S_in, |(Lagrange.basis Finset.univ x k).eval x₀| := by
        have hterm : ∀ k ∈ S_in,
            1 / (4 * Real.pi ^ 2 * (j_max : ℝ) ^ 2) ≤
              |(Lagrange.basis Finset.univ x k).eval x₀| := by
          intro k hk
          simp only [S_in, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have hdist : |Real.arccos (x k) - θ₀| ≤ (j_max : ℝ) * Real.pi / (n : ℝ) := by
            linarith only [hk, show (j_max : ℝ) * (Real.pi / (n : ℝ)) =
              (j_max : ℝ) * Real.pi / (n : ℝ) by ring]
          have h3 := erdos_lemma3_node_bound hn_ge_1 hj_pos_nat
            ⟨hθ₀_lo, by linarith⟩ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
            (hθk_ne_θ₀ k) hdist
          rw [hcos_θ₀, Real.cos_arccos (hx.2 k).1 (hx.2 k).2] at h3
          exact le_trans h3 (lagrange_basis_lower_bound hn_ge_1 hx hx₀_mem hmax k)
        have hsum_ge : (S_in.card : ℝ) * (1 / (4 * Real.pi ^ 2 * (j_max : ℝ) ^ 2)) ≤
            ∑ k ∈ S_in, |(Lagrange.basis Finset.univ x k).eval x₀| := by
          calc (S_in.card : ℝ) * (1 / (4 * Real.pi ^ 2 * (j_max : ℝ) ^ 2))
              = ∑ _k ∈ S_in, (1 / (4 * Real.pi ^ 2 * (j_max : ℝ) ^ 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ k ∈ S_in, |(Lagrange.basis Finset.univ x k).eval x₀| :=
                Finset.sum_le_sum hterm
        have hlt : (j_max : ℝ) / (4 * Real.pi ^ 2) <
            (S_in.card : ℝ) * (1 / (4 * Real.pi ^ 2 * (j_max : ℝ) ^ 2)) := by
          have heq : (j_max : ℝ) / (4 * Real.pi ^ 2) =
              (j_max : ℝ) ^ 3 * (1 / (4 * Real.pi ^ 2 * (j_max : ℝ) ^ 2)) := by
            field_simp [ne_of_gt hpi_pos, ne_of_gt hj_pos]
          rw [heq]
          exact mul_lt_mul_of_pos_right hSin_gt (by positivity)
        exact lt_of_lt_of_le hlt hsum_ge
      -- Upper bound on S_in.card via ¬ IsCluster (j_max + 1)
      set T_val : ℕ := (j_max + 1) ^ 3
      have hSin_le : (S_in.card : ℝ) ≤ (T_val : ℝ) := by
        have hnot_cl : ¬ IsCluster (j_max + 1) :=
          hno_cluster_gt (j_max + 1) (by omega) (by omega)
        have hle1 : ((Finset.univ.filter fun k : Fin n =>
            |Real.arccos (x k) - θ₀| ≤ ((j_max + 1 : ℕ) : ℝ) * (Real.pi / (n : ℝ))).card : ℝ) ≤
            ((j_max + 1 : ℕ) : ℝ) ^ 3 := not_lt.mp hnot_cl
        have hsub : S_in ⊆ Finset.univ.filter fun k : Fin n =>
            |Real.arccos (x k) - θ₀| ≤ ((j_max + 1 : ℕ) : ℝ) * (Real.pi / (n : ℝ)) := by
          intro k hk
          simp only [S_in, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          have h1 : (j_max : ℝ) ≤ ((j_max + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j_max
          exact le_trans hk (mul_le_mul_of_nonneg_right h1 (by positivity))
        have hcard_le : (S_in.card : ℝ) ≤ ((Finset.univ.filter fun k : Fin n =>
            |Real.arccos (x k) - θ₀| ≤ ((j_max + 1 : ℕ) : ℝ) * (Real.pi / (n : ℝ))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hcast : (((j_max + 1 : ℕ) : ℝ) ^ 3) = (T_val : ℝ) := by
          simp only [T_val]; push_cast; ring
        linarith only [hcard_le, hle1, hcast]
      have hSout_sdiff : ((Finset.univ \ S_out).card : ℝ) ≤ (T_val : ℝ) := by
        have heq : Finset.univ \ S_out = S_in := by
          ext k; simp [S_out]
        rw [heq]; exact hSin_le
      have hT_ge_j1 : j_max + 1 ≤ T_val := by
        simp only [T_val]
        calc j_max + 1 = (j_max + 1) ^ 1 := (pow_one _).symm
          _ ≤ (j_max + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hlem2 := erdos_lemma2_sum_lower_bound hn_ge_100 hx hθ₀_lo hθ₀_hi
        S_out (T := T_val) (by omega) (B := (T_val : ℝ)) (by positivity)
        (fun j hj hjR => hR_from_nosp S_out (T_val : ℝ) hSout_sdiff j (by omega) (by omega) hjR)
        (fun j hj hjL => hL_from_nosp S_out (T_val : ℝ) hSout_sdiff j (by omega) (by omega) hjL)
      have hsum_Sout := hsum_le_L S_out
      have hsplit : lebesgueFunction x x₀ =
          (∑ k ∈ S_in, |(Lagrange.basis Finset.univ x k).eval x₀|) +
          (∑ k ∈ S_out, |(Lagrange.basis Finset.univ x k).eval x₀|) := by
        simp only [lebesgueFunction, S_out]
        rw [← Finset.sum_union disjoint_sdiff_self_right]
        congr 1; ext k; simp
      -- Show j_max / (4 π^2) > 2/π log T_val + 3 T_val / (π T_val) + 20
      have hT_pos : (0 : ℝ) < (T_val : ℝ) := by positivity
      have h3T : 3 * (T_val : ℝ) / (Real.pi * (T_val : ℝ)) < 1 := by
        have heq : 3 * (T_val : ℝ) / (Real.pi * (T_val : ℝ)) = 3 / Real.pi := by
          field_simp [ne_of_gt hT_pos, ne_of_gt hpi_pos]
        rw [heq, div_lt_one hpi_pos]; exact hpi3
      have hlogT : Real.log (T_val : ℝ) ≤ 6 * Real.log (j_max : ℝ) := by
        have hTcast : (T_val : ℝ) = ((j_max + 1 : ℕ) : ℝ) ^ 3 := by
          simp only [T_val]; push_cast; ring
        rw [hTcast, Real.log_pow]
        have h1 : ((j_max + 1 : ℕ) : ℝ) ≤ (j_max : ℝ) ^ 2 := by
          have hj2 : (2 : ℝ) ≤ (j_max : ℝ) := by exact_mod_cast (show 2 ≤ j_max by omega)
          push_cast; nlinarith only [hj2]
        have h2 : Real.log ((j_max + 1 : ℕ) : ℝ) ≤ 2 * Real.log (j_max : ℝ) := by
          calc Real.log ((j_max + 1 : ℕ) : ℝ) ≤ Real.log ((j_max : ℝ) ^ 2) :=
                Real.log_le_log (by positivity) h1
            _ = 2 * Real.log (j_max : ℝ) := by rw [Real.log_pow]; ring
        push_cast at h2 ⊢; linarith only [h2]
      have h2pi_lt1 : 2 / Real.pi < 1 := by rw [div_lt_one hpi_pos]; linarith
      have hlogT_nn : 0 ≤ Real.log (T_val : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ T_val by omega))
      have hterm2 : 2 / Real.pi * Real.log (T_val : ℝ) ≤ 6 * Real.log (j_max : ℝ) := by
        nlinarith only [h2pi_lt1, hlogT, hlogT_nn]
      have hj_div_big : 15 * Real.log (j_max : ℝ) ≤ (j_max : ℝ) / (4 * Real.pi ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have h4pi2 : 4 * Real.pi ^ 2 < 64 := by nlinarith only [hpi4, hpi_pos]
        have hL_le_L7 : Real.log (j_max : ℝ) ≤ (Real.log (j_max : ℝ)) ^ 7 := by
          have h1 : (1 : ℝ) ≤ (Real.log (j_max : ℝ)) ^ 6 := by
            have : (1 : ℝ) ≤ Real.log (j_max : ℝ) := by linarith
            exact one_le_pow₀ this
          calc Real.log (j_max : ℝ) = Real.log (j_max : ℝ) * 1 := (mul_one _).symm
            _ ≤ Real.log (j_max : ℝ) * (Real.log (j_max : ℝ)) ^ 6 := by gcongr
            _ = (Real.log (j_max : ℝ)) ^ 7 := by ring
        nlinarith only [h4pi2, hj_big, hL_le_L7, hL60]
      have hC_pos : 0 < 2 / Real.pi * Real.log (C₀ : ℝ) + 25 := by
        have : 0 ≤ Real.log (C₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ C₀ by omega))
        positivity
      linarith only [hL_le_const, hsplit, hSin_sum, hsum_Sout, hlem2, hterm2, h3T,
        hj_div_big, hL60, hC_pos]

/-- Erdős [Er61c, Theorem 1]: there is an absolute constant $C$ such that for all
$-1\le x_1<\cdots<x_n\le 1$ with $n\ge 1$,
$$\max_{x\in[-1,1]}\sum_k\lvert l_k(x)\rvert>\frac{2}{\pi}\log n-C.$$ -/
theorem erdos_1129.variants.erdos_lower_bound :
    ∃ C : ℝ, ∀ (n : ℕ) (x : Fin n → ℝ), 1 ≤ n → IsNodeSet x →
      2 / Real.pi * Real.log n - C < lebesgueConstant x := by
  refine ⟨2 / Real.pi * Real.log ((3 ^ 60 : ℕ) : ℝ) + 25, ?_⟩
  intro n x hn hx
  by_cases hn_small : n < 3 ^ 60
  · have h1 : 1 ≤ lebesgueConstant x := one_le_lebesgueConstant hn hx
    have hlog_le : Real.log (n : ℝ) ≤ Real.log ((3 ^ 60 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast le_of_lt hn_small)
    have h2pi_pos : 0 < 2 / Real.pi := by positivity
    have hmul : 2 / Real.pi * Real.log (n : ℝ) ≤ 2 / Real.pi * Real.log ((3 ^ 60 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le (le_of_lt h2pi_pos)
    linarith only [h1, hmul]
  · push Not at hn_small
    have hcont : Continuous fun z : ℝ => |(nodalPoly x).eval z| :=
      (nodalPoly x).continuous.abs
    obtain ⟨x₀, hx₀_mem, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hcont.continuousOn
    by_cases hx₀_nn : 0 ≤ x₀
    · exact erdos_lower_bound_nonneg_max hn_small hx hx₀_nn hx₀_mem.2 hmax
    · push Not at hx₀_nn
      rw [← lebesgueConstant_negRev x]
      refine erdos_lower_bound_nonneg_max hn_small (isNodeSet_negRev hx)
        (by linarith : 0 ≤ -x₀) (by linarith [hx₀_mem.1] : -x₀ ≤ 1) ?_
      intro z hz
      rw [nodalPoly_negRev_abs, nodalPoly_negRev_abs, neg_neg]
      exact hmax ⟨by linarith [hz.2], by linarith [hz.1]⟩

end Erdos1129
