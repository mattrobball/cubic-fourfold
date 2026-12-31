module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.ring_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.bulk_finite
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Neighborhoods
public import Mathlib.Topology.Continuous
public import Mathlib.Topology.Instances.Complex
public import Mathlib.Algebra.BigOperators.Finprod

public noncomputable section

open scoped Classical Topology
open Filter

namespace HodgeAtoms

/-- An additive homomorphism to `ℂ` that vanishes on a neighbourhood of `0` is continuous,
so it sends a convergent unordered sum to the sum of its images. If the image family has
finite support, the image of the sum is the finsum of the images. -/
theorem HasSum.finsum_map_of_eventually_zero {ι A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A]
    {f : ι → A} {a : A} (h : HasSum f a) (φ : A →+ ℂ)
    (hφ : ∀ᶠ x in 𝓝 (0 : A), φ x = 0)
    (hsupp : (Function.support fun i => φ (f i)).Finite) :
    φ a = ∑ᶠ i, φ (f i) := by
  rw [eventually_nhds_iff] at hφ
  obtain ⟨U, hUf, hUo, h0U⟩ := hφ
  have hcont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro y
    rw [ContinuousAt, tendsto_nhds]
    intro V hVopen hVy
    refine mem_nhds_iff.2 ⟨{t | t - y ∈ U}, ?_, ?_, ?_⟩
    · intro t ht
      show φ t ∈ V
      have hfty : φ t = φ y := by
        have e : t = y + (t - y) := by abel
        conv_lhs => rw [e]
        rw [map_add, hUf (t - y) ht, add_zero]
      rw [hfty]
      exact hVy
    · exact hUo.preimage (by fun_prop)
    · show y - y ∈ U
      rw [sub_self]
      exact h0U
  have h2 : HasSum (fun i : ι => φ (f i)) (φ a) := by
    have key : (fun s : Finset ι => ∑ i ∈ s, φ (f i)) = φ ∘ fun s => ∑ i ∈ s, f i :=
      funext fun s => (map_sum φ f s).symm
    show Tendsto _ _ _
    rw [key]
    exact (hcont.tendsto a).comp h
  have h3 : ∑' i, φ (f i) = φ a := h2.tsum_eq
  have h4 : ∑' i, φ (f i) = ∑ᶠ i, φ (f i) := tsum_eq_finsum hsupp
  rw [← h4, h3]

/-- The terms of an unconditionally summable family tend to zero: only finitely many of
them lie outside any open neighbourhood of `0`. -/
theorem HasSum.finite_notMem {ι A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] {f : ι → A} {a : A} (h : HasSum f a) {U : Set A}
    (hU : IsOpen U) (h0 : 0 ∈ U) : {i | f i ∉ U}.Finite := by
  have hsub : Continuous (fun p : A × A => p.1 - p.2) := by fun_prop
  obtain ⟨V, hVnhd, h0V, hVU⟩ : ∃ V : Set A, V ∈ 𝓝 (0 : A) ∧ 0 ∈ V ∧
      ∀ x ∈ V, ∀ y ∈ V, x - y ∈ U := by
    have hmem : {p : A × A | p.1 - p.2 ∈ U} ∈ 𝓝 ((0, 0) : A × A) :=
      (hU.preimage hsub).mem_nhds (by simpa using h0)
    rw [nhds_prod_eq, mem_prod_iff_left] at hmem
    obtain ⟨W, hWn, hWh⟩ := hmem
    rw [eventually_nhds_iff] at hWh
    obtain ⟨Y, hYf, hYopen, h0Y⟩ := hWh
    have h0W : 0 ∈ W := mem_of_mem_nhds hWn
    refine ⟨W ∩ U ∩ Y, ?_, ⟨⟨h0W, h0⟩, h0Y⟩, fun x hx y hy => ?_⟩
    · exact inter_mem (inter_mem hWn (hU.mem_nhds h0)) (hYopen.mem_nhds h0Y)
    · obtain ⟨⟨hxW, -⟩, hxY⟩ := hx
      obtain ⟨⟨hyW, -⟩, hyY⟩ := hy
      exact hYf y hyY x hxW
  obtain ⟨V', hV'sub, hV'open, h0V'⟩ := mem_nhds_iff.1 hVnhd
  set O : Set A := {b | b - a ∈ V'} with hO
  have hOopen : IsOpen O := hV'open.preimage (by fun_prop)
  have hOa : O ∈ 𝓝 a := hOopen.mem_nhds (by
    show a - a ∈ V'
    rw [sub_self]
    exact h0V')
  have ht : {s : Finset ι | ∑ i ∈ s, f i ∈ O} ∈ atTop := by
    rw [← SummationFilter.unconditional_filter]
    exact h hOa
  obtain ⟨s₀, hs₀⟩ := mem_atTop_sets.1 ht
  refine (Finset.finite_toSet s₀).subset fun i hi => ?_
  by_contra hcon
  rw [Finset.mem_coe] at hcon
  rw [Set.mem_ofPred_eq] at hi
  have h1 : (∑ j ∈ s₀, f j) - a ∈ V' := hs₀ s₀ (le_refl s₀)
  have h2 : (∑ j ∈ insert i s₀, f j) - a ∈ V' := hs₀ _ (Finset.subset_insert i s₀)
  rw [Finset.sum_insert hcon] at h2
  have hfi : f i ∈ U := by
    have e : f i = ((f i + ∑ j ∈ s₀, f j) - a) - ((∑ j ∈ s₀, f j) - a) := by abel
    rw [e]
    exact hVU _ (hV'sub h2) _ (hV'sub h1)
  exact hi hfi

/-- The coefficients of `W * E d` at an admissible exponent `s` come from finitely many
curve classes. -/
theorem support_coeff_w_mul_comm {G D : Type*} [AddCommMonoid G] {T : TwistData G}
    (E : D → TwistSeries T) (hEfin : ∀ s, {d | (E d).coeff s ≠ 0}.Finite)
    (W : TwistSeries T) (s : G) :
    (Function.support fun d => (W * E d).coeff s).Finite := by
  classical
  refine ((T.anti s).biUnion fun p => (hEfin p.2).toFinset).finite_toSet.subset ?_
  intro d hd
  rw [Function.mem_support] at hd
  obtain ⟨p, hp, h1, h2⟩ := TwistSeries.exists_of_coeff_mul_ne_zero W (E d) s hd
  exact Finset.mem_biUnion.mpr ⟨p, hp, (Set.Finite.mem_toFinset _).mpr h2⟩

/-- A pointwise finsum of scalar multiples of the Novikov series may be pulled out of a
triple product: the coefficient of `W * h * M` is the finsum of the coefficients of
`E d * W * M`. -/
theorem coeff_mul_finsum_comm {G D : Type*} [AddCommMonoid G] {T : TwistData G}
    (E : D → TwistSeries T) (hEcomm : ∀ d (f : TwistSeries T), E d * f = f * E d)
    (hEfin : ∀ s, {d | (E d).coeff s ≠ 0}.Finite)
    (W M : TwistSeries T) (g : D → ℂ) (h : TwistSeries T)
    (hhom : ∀ s, h.coeff s = ∑ᶠ d, g d * (E d).coeff s) (s : G) :
    (W * (h * M)).coeff s = ∑ᶠ d, g d * (E d * W * M).coeff s := by
  by_cases hs : s ∈ T.K ∧ T.good s
  swap
  · rw [(W * (h * M)).coeff_eq_zero s hs, ← finsum_zero]
    exact finsum_congr fun d => by rw [(E d * W * M).coeff_eq_zero s hs, mul_zero]
  have step : ∀ p ∈ T.anti s, (W * h).coeff p.1 = ∑ᶠ d, g d * (W * E d).coeff p.1 := by
    intro p hp
    obtain ⟨hpK1, hpK2, hpS⟩ := (T.mem_anti s p).mp hp
    have hp1adm : p.1 ∈ T.K ∧ T.good p.1 := ⟨hpK1, T.good_left p.1 p.2 (hpS.symm ▸ hs.2)⟩
    have e2 : (∑ p' ∈ T.anti p.1, T.sgn p'.1 p'.2 * W.coeff p'.1 * h.coeff p'.2) =
        ∑ p' ∈ T.anti p.1, T.sgn p'.1 p'.2 * W.coeff p'.1 * (∑ᶠ d, g d * (E d).coeff p'.2) :=
      Finset.sum_congr rfl fun p' _ => by rw [hhom p'.2]
    have e3 : (∑ p' ∈ T.anti p.1, T.sgn p'.1 p'.2 * W.coeff p'.1 * (∑ᶠ d, g d * (E d).coeff p'.2)) =
        ∑ᶠ d, ∑ p' ∈ T.anti p.1, T.sgn p'.1 p'.2 * W.coeff p'.1 * (g d * (E d).coeff p'.2) := by
      rw [finsum_sum_comm (T.anti p.1) (fun d p' => T.sgn p'.1 p'.2 * W.coeff p'.1 *
          (g d * (E d).coeff p'.2)) ?_]
      exact Finset.sum_congr rfl fun p' _ => by rw [mul_finsum]
      intro p' _
      refine (hEfin p'.2).subset fun d hd => ?_
      rw [Function.mem_support] at hd
      by_contra hd0
      exact hd (by rw [not_not.mp hd0, mul_zero, mul_zero])
    have e4 : (∑ᶠ d, ∑ p' ∈ T.anti p.1, T.sgn p'.1 p'.2 * W.coeff p'.1 * (g d * (E d).coeff p'.2)) =
        ∑ᶠ d, g d * (W * E d).coeff p.1 := by
      refine finsum_congr fun d => ?_
      rw [TwistSeries.coeff_mul _ _ hp1adm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p' _ => ?_
      ring
    rw [TwistSeries.coeff_mul _ _ hp1adm, e2, e3, e4]
  have hstep2 : (∑ p ∈ T.anti s, T.sgn p.1 p.2 * (W * h).coeff p.1 * M.coeff p.2) =
      ∑ᶠ d, g d * ∑ p ∈ T.anti s, T.sgn p.1 p.2 * (W * E d).coeff p.1 * M.coeff p.2 := by
    have hstep2a : (∑ p ∈ T.anti s, T.sgn p.1 p.2 * (W * h).coeff p.1 * M.coeff p.2) =
        ∑ p ∈ T.anti s, T.sgn p.1 p.2 * (∑ᶠ d, g d * (W * E d).coeff p.1) * M.coeff p.2 :=
      Finset.sum_congr rfl fun p hp => by rw [step p hp]
    have hstep2b : ∀ p ∈ T.anti s,
        (T.sgn p.1 p.2 * ∑ᶠ d, g d * (W * E d).coeff p.1) * M.coeff p.2 =
          ∑ᶠ d, T.sgn p.1 p.2 * ((g d * (W * E d).coeff p.1) * M.coeff p.2) := fun p _ => by
      rw [mul_assoc, finsum_mul, mul_finsum]
    rw [hstep2a]
    rw [Finset.sum_congr rfl (fun p hp => hstep2b p hp)]
    rw [← finsum_sum_comm (T.anti s) (fun d p => T.sgn p.1 p.2 *
        ((g d * (W * E d).coeff p.1) * M.coeff p.2)) ?_]
    · refine finsum_congr fun d => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    · intro p hp
      refine (support_coeff_w_mul_comm E hEfin W p.1).subset fun d hd => ?_
      · intro hd0
        rw [Function.mem_support] at hd
        exact hd (by rw [show (W * E d).coeff p.1 = 0 from hd0, mul_zero, zero_mul, mul_zero])
  have hstep3 : (∑ᶠ d, g d * ((E d * W) * M).coeff s) =
      ∑ᶠ d, g d * ∑ p ∈ T.anti s, T.sgn p.1 p.2 * (W * E d).coeff p.1 * M.coeff p.2 := by
    refine finsum_congr fun d => ?_
    congr 1
    rw [TwistSeries.coeff_mul _ _ hs]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hEcomm d W]
  rw [← mul_assoc, TwistSeries.coeff_mul _ _ hs, hstep2, hstep3]

/-- The coefficient of the image of a Hessian factor times a super-monomial is the finsum
over curve classes of the Hessian constants against the coefficients of the product with the
series. This is the per-monomial form of the Hessian identity used in the assembly. -/
theorem coeff_hessian_superMonomial
    {G D A : Type} [AddCommMonoid G] {T : TwistData G} [Zero D]
    [Ring A] [Algebra ℂ A] {L : ℕ}
    (Ψ : A →ₐ[ℂ] TwistSeries T)
    (E : D → TwistSeries T) (hEfin : ∀ s, {d | (E d).coeff s ≠ 0}.Finite)
    (g : Fin L → Fin L → ℕ → (Fin L →₀ ℕ) → D → ℂ)
    (hess : Fin L → Fin L → ℕ → (Fin L →₀ ℕ) → A)
    (hhess : ∀ t c k P s, (Ψ (hess t c k P)).coeff s = ∑ᶠ d, g t c k P d * (E d).coeff s)
    (τ : Fin L → A)
    (t c : Fin L) (k : ℕ) (P : Fin L →₀ ℕ) (p2 : G) :
    (Ψ (hess t c k P * superMonomial τ P)).coeff p2 =
      ∑ᶠ d, g t c k P d * (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p2 := by
  have e1 : Ψ (superMonomial τ P) = superMonomial (fun i => Ψ (τ i)) P :=
    map_superMonomial Ψ.toRingHom τ P
  rw [map_mul, e1]
  exact TwistSeries.coeff_mul_of_finsum (Ψ (hess t c k P))
    (superMonomial (fun i => Ψ (τ i)) P) (g t c k P) E hEfin (fun s' => hhess t c k P s') p2

/-- Only finitely many Hessian monomials contribute to a given coefficient of the image of the
defining series. -/
theorem finite_support_coeff_hessian_superMonomial
    {G D A : Type} [AddCommMonoid G] {T : TwistData G} [Zero D]
    [Ring A] [Algebra ℂ A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] {L : ℕ}
    (Ψ : A →ₐ[ℂ] TwistSeries T)
    (hΨ : ∀ s, ∀ᶠ x in 𝓝 (0 : A), (Ψ x).coeff s = 0)
    (hess : Fin L → Fin L → ℕ → (Fin L →₀ ℕ) → A)
    (τ : Fin L → A)
    (hsum : ∀ t c k, Summable fun P => hess t c k P * superMonomial τ P)
    (t c : Fin L) (k : ℕ) (p2 : G) :
    {P : Fin L →₀ ℕ | (Ψ (hess t c k P * superMonomial τ P)).coeff p2 ≠ 0}.Finite := by
  obtain ⟨U, hUf, hUo, h0U⟩ := eventually_nhds_iff.1 (hΨ p2)
  have hsub : {P : Fin L →₀ ℕ | (Ψ (hess t c k P * superMonomial τ P)).coeff p2 ≠ 0} ⊆
      {P | hess t c k P * superMonomial τ P ∉ U} := by
    intro P hP hPU
    exact hP (hUf _ hPU)
  exact (HasSum.finite_notMem (Summable.hasSum (hsum t c k)) hUo h0U).subset hsub



/-- The coefficients of a point given by the columns of a Hessian are the values of the fundamental
solution. `A` is a topological algebra which is read through an algebra homomorphism `Ψ` into a
ring of series with locally constant coefficients. The numbers `g t c k P d` are the coefficients
of the Hessian at the primary monomial `P` and the curve class `d`. -/
theorem hessianPoint_coeff_eq_twistValue
    {G D H A : Type} [AddCommMonoid G] {T : TwistData G} [Zero D]
    [AddCommGroup H] [Module ℂ H]
    [Ring A] [Algebra ℂ A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
    (Ψ : A →ₐ[ℂ] TwistSeries T) (hΨ : ∀ s, ∀ᶠ x in 𝓝 (0 : A), (Ψ x).coeff s = 0)
    {L : ℕ} (degree : Fin L → ℕ) (b : Module.Basis (Fin L) ℂ H)
    (E : D → TwistSeries T) (hE0 : E 0 = 1) (hE : ∀ d f, E d * f = f * E d)
    (S : Fin L → D × (Fin L →₀ ℕ) → ℕ → H) (dual : Fin L → Fin L → ℂ)
    (g : Fin L → Fin L → ℕ → (Fin L →₀ ℕ) → D → ℂ)
    (hS0 : ∀ t d P a, b.repr (S t (d, P) 0) a = if d = 0 ∧ P = 0 ∧ t = a then 1 else 0)
    (hS : ∀ t d P k a, b.repr (S t (d, P) (k + 1)) a =
      ∑ c, dual c a * (-1 : ℂ) ^ (k + degree c) * g t c k P d)
    (hess : Fin L → Fin L → ℕ → (Fin L →₀ ℕ) → A)
    (hhess : ∀ t c k P s, (Ψ (hess t c k P)).coeff s = ∑ᶠ d, g t c k P d * (E d).coeff s)
    (τ : Fin L → A) (v : ℕ → Fin L → A)
    (hsum : ∀ t c k, Summable fun P => hess t c k P * superMonomial τ P)
    (hEfin : ∀ s, {d | (E d).coeff s ≠ 0}.Finite)
    (hfin : ∀ s, {q : (D × (Fin L →₀ ℕ)) × (ℕ × Fin L) |
      (E q.1.1 * Ψ (v q.2.1 q.2.2) * superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s ≠ 0}.Finite)
    (n : ℤ) (a : Fin L) (p : A)
    (hp : HasSum
      (fun l : ℕ × Fin L => v l.1 l.2 *
        (if n ≤ (l.1 : ℤ) then
          ∑ c, algebraMap ℂ A (dual c a) * (-1 : A) ^ (((l.1 : ℤ) - n).toNat + degree c) *
            ∑' P, hess l.2 c ((l.1 : ℤ) - n).toNat P * superMonomial τ P
        else 0))
      (p - (if 1 ≤ n then v (n - 1).toNat a else 0)))
    (s : G) :
    (Ψ p).coeff s =
      b.repr (twistValue E S (fun i => Ψ (τ i)) (fun k t => Ψ (v k t)) (n - 1) s) a := by
  classical
  by_cases hs : s ∈ T.K ∧ T.good s
  swap
  · rw [(Ψ p).coeff_eq_zero s hs, twistValue_def]
    have hzero : ∀ q : (D × (Fin L →₀ ℕ)) × (ℕ × Fin L),
        (if n - 1 ≤ (q.2.1 : ℤ) then
            (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
              superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s •
              S q.2.2 q.1 ((q.2.1 : ℤ) - (n - 1)).toNat else 0) = 0 := by
      intro q
      by_cases hq : n - 1 ≤ (q.2.1 : ℤ)
      · rw [ite_eq_left hq,
          show ((fun k t => Ψ (v k t)) q.2.1 q.2.2) = Ψ (v q.2.1 q.2.2) from rfl,
          (E q.1.1 * Ψ (v q.2.1 q.2.2) *
            superMonomial (fun i => Ψ (τ i)) q.1.2).coeff_eq_zero s hs,
          zero_smul]
      · rw [ite_eq_right hq]
    rw [finsum_congr hzero, finsum_zero, map_zero, Finsupp.zero_apply]
  -- main branch
  have hcomp : ∀ t : G, ∀ x : A,
      ((TwistSeries.coeffHom T t).toAddMonoidHom.comp Ψ.toAddMonoidHom) x = (Ψ x).coeff t :=
    fun t x => TwistSeries.coeffHom_apply t (Ψ x)
  have hΨp : ∀ t : G, (Ψ p).coeff t = ((TwistSeries.coeffHom T t).toAddMonoidHom.comp
      Ψ.toAddMonoidHom) p := fun t => (hcomp t p).symm
  set corr : A := if 1 ≤ n then v (n - 1).toNat a else 0 with hcorr
  set F : ℕ × Fin L → A := fun l => v l.1 l.2 *
      (if n ≤ (l.1 : ℤ) then
        ∑ c, algebraMap ℂ A (dual c a) * (-1 : A) ^ (((l.1 : ℤ) - n).toNat + degree c) *
          ∑' P, hess l.2 c ((l.1 : ℤ) - n).toNat P * superMonomial τ P
      else 0) with hF
  obtain ⟨U, hUf, hUo, h0U⟩ := eventually_nhds_iff.1 (hΨ s)
  have hsupF : (Function.support fun l =>
      ((TwistSeries.coeffHom T s).toAddMonoidHom.comp Ψ.toAddMonoidHom) (F l)).Finite := by
    refine (HasSum.finite_notMem hp hUo h0U).subset fun l hl => ?_
    rw [Function.mem_support] at hl
    rw [Set.mem_ofPred_eq]
    intro hlU
    exact hl ((hcomp s (F l)).trans (hUf (F l) hlU))
  have hφF : ((TwistSeries.coeffHom T s).toAddMonoidHom.comp Ψ.toAddMonoidHom) (p - corr) =
      ∑ᶠ l, ((TwistSeries.coeffHom T s).toAddMonoidHom.comp Ψ.toAddMonoidHom) (F l) := by
    have hφ : ∀ᶠ x in 𝓝 (0 : A),
        ((TwistSeries.coeffHom T s).toAddMonoidHom.comp Ψ.toAddMonoidHom) x = 0 := by
      filter_upwards [hΨ s] with x hx
      rw [hcomp s x]
      exact hx
    exact HasSum.finsum_map_of_eventually_zero hp _ hφ hsupF
  have hΞ : ∀ (t : Fin L) (c : Fin L) (k : ℕ) (p2 : G),
      (Ψ (∑' P, hess t c k P * superMonomial τ P)).coeff p2 =
        ∑ᶠ P, ∑ᶠ d, g t c k P d *
          (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p2 := by
    intro t c k p2
    obtain ⟨U, hUf2, hUo2, h0U2⟩ := eventually_nhds_iff.1 (hΨ p2)
    have hsup : (Function.support fun P =>
        ((TwistSeries.coeffHom T p2).toAddMonoidHom.comp Ψ.toAddMonoidHom)
          (hess t c k P * superMonomial τ P)).Finite := by
      refine (HasSum.finite_notMem (Summable.hasSum (hsum t c k)) hUo2 h0U2).subset
        fun P hP => ?_
      rw [Function.mem_support] at hP
      rw [Set.mem_ofPred_eq]
      intro hPU
      exact hP ((hcomp p2 _).trans (hUf2 _ hPU))
    have hφ2 : ∀ᶠ x in 𝓝 (0 : A),
        ((TwistSeries.coeffHom T p2).toAddMonoidHom.comp Ψ.toAddMonoidHom) x = 0 := by
      filter_upwards [hΨ p2] with x hx
      rw [hcomp p2 x]
      exact hx
    have h1 := HasSum.finsum_map_of_eventually_zero (Summable.hasSum (hsum t c k)) _ hφ2 hsup
    rw [← hcomp p2 (∑' P, hess t c k P * superMonomial τ P), h1]
    refine finsum_congr fun P => ?_
    have e1 : Ψ (superMonomial τ P) = superMonomial (fun i => Ψ (τ i)) P :=
      map_superMonomial Ψ.toRingHom τ P
    rw [hcomp p2 (hess t c k P * superMonomial τ P), map_mul, e1]
    exact TwistSeries.coeff_mul_of_finsum (Ψ (hess t c k P))
      (superMonomial (fun i => Ψ (τ i)) P) (g t c k P) E hEfin
      (fun s' => hhess t c k P s') p2
  have hFl : ∀ l : ℕ × Fin L, (Ψ (F l)).coeff s =
      if n ≤ (l.1 : ℤ) then
        ∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
          (∑ c, (dual c a * (-1 : ℂ) ^ (((l.1 : ℤ) - n).toNat + degree c)) *
            (∑ᶠ P, ∑ᶠ d, g l.2 c ((l.1 : ℤ) - n).toNat P d *
              (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2))
      else 0 := by
    intro l
    by_cases hl : n ≤ (l.1 : ℤ)
    · rw [ite_eq_left hl, hF]
      show (Ψ (v l.1 l.2 * if n ≤ (l.1 : ℤ) then
          ∑ c, algebraMap ℂ A (dual c a) * (-1 : A) ^ (((l.1 : ℤ) - n).toNat + degree c) *
            ∑' P, hess l.2 c ((l.1 : ℤ) - n).toNat P * superMonomial τ P
        else 0)).coeff s = _
      rw [ite_eq_left hl]
      show (Ψ (v l.1 l.2 * ∑ c, algebraMap ℂ A (dual c a) *
          (-1 : A) ^ (((l.1 : ℤ) - n).toNat + degree c) *
          ∑' P, hess l.2 c ((l.1 : ℤ) - n).toNat P * superMonomial τ P)).coeff s = _
      rw [map_mul, TwistSeries.coeff_mul _ _ hs]
      have hSig : (Ψ (∑ c, algebraMap ℂ A (dual c a) * (-1 : A) ^ (((l.1 : ℤ) - n).toNat + degree c) *
            ∑' P, hess l.2 c ((l.1 : ℤ) - n).toNat P * superMonomial τ P)) =
          ∑ c, (algebraMap ℂ (TwistSeries T) (dual c a * (-1 : ℂ) ^
              (((l.1 : ℤ) - n).toNat + degree c))) *
            Ψ (∑' P, hess l.2 c ((l.1 : ℤ) - n).toNat P * superMonomial τ P) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_mul, map_mul]
        congr 1
        have hneg1 : algebraMap ℂ (TwistSeries T) (-1 : ℂ) = -1 := by rw [map_neg, map_one]
        rw [map_mul, AlgHom.commutes, map_pow, map_neg, map_one, ← hneg1, ← map_pow, ← map_mul]
      rw [hSig]
      refine Finset.sum_congr rfl fun p hp => ?_
      congr 1
      conv_lhs => rw [← TwistSeries.coeffHom_apply p.2]
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      show TwistSeries.coeffHom T p.2
        ((algebraMap ℂ (TwistSeries T) (dual c a * (-1 : ℂ) ^
            (((l.1 : ℤ) - n).toNat + degree c))) *
          Ψ (∑' P, hess l.2 c ((l.1 : ℤ) - n).toNat P * superMonomial τ P)) =
        dual c a * (-1 : ℂ) ^ (((l.1 : ℤ) - n).toNat + degree c) *
          ∑ᶠ P, ∑ᶠ d, g l.2 c ((l.1 : ℤ) - n).toNat P d *
            (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        LinearMap.map_smul, TwistSeries.coeffHom_apply, smul_eq_mul]
      congr 1
      rw [hΞ l.2 c ((l.1 : ℤ) - n).toNat p.2]
    · rw [ite_eq_right hl, hF]
      show (Ψ (v l.1 l.2 * if n ≤ (l.1 : ℤ) then
          ∑ c, algebraMap ℂ A (dual c a) * (-1 : A) ^ (((l.1 : ℤ) - n).toNat + degree c) *
            ∑' P, hess l.2 c ((l.1 : ℤ) - n).toNat P * superMonomial τ P
        else 0)).coeff s = 0
      rw [ite_eq_right hl, mul_zero, map_zero, TwistSeries.coeff_zero s]
  -- ===== final assembly =====
  have hcorrcoeff : (Ψ corr).coeff s = if 1 ≤ n then (Ψ (v (n - 1).toNat a)).coeff s else 0 := by
    rw [hcorr]
    by_cases h1 : 1 ≤ n
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1, map_zero, TwistSeries.coeff_zero s]
  have hLHS1 : (Ψ p).coeff s = (Ψ corr).coeff s + ∑ᶠ l, (Ψ (F l)).coeff s := by
    rw [show p = corr + (p - corr) by abel, map_add, TwistSeries.coeff_add,
      ← hcomp s corr, ← hcomp s (p - corr), hφF]
    congr 1
    exact finsum_congr fun l => hcomp s (F l)
  set L₀ := hsupF.toFinset with hL₀
  have hLHS2 : (Ψ p).coeff s = (Ψ corr).coeff s + ∑ l ∈ L₀, (Ψ (F l)).coeff s := by
    rw [hLHS1]
    congr 1
    refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
    rw [Finset.mem_coe, hL₀, Set.Finite.mem_toFinset hsupF, Function.mem_support, hcomp s (F l)]
    exact hl
  set F' := (hfin s).toFinset with hF'h
  have hF' : ∀ q ∉ F',
      (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
        superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s = 0 := by
    intro q hq
    show (E q.1.1 * Ψ (v q.2.1 q.2.2) * superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s = 0
    by_contra h
    exact hq (Set.Finite.mem_toFinset (hfin s) |>.mpr h)
  have htv : twistValue E S (fun i => Ψ (τ i)) (fun k t => Ψ (v k t)) (n - 1) s =
      ∑ q ∈ F', if n - 1 ≤ (q.2.1 : ℤ) then
        (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
          superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s •
            S q.2.2 q.1 ((q.2.1 : ℤ) - (n - 1)).toNat else 0 :=
    twistValue_eq_sum E S (fun i => Ψ (τ i)) (fun k t => Ψ (v k t)) (n - 1) s F' hF'
  have hrepr' : b.repr (twistValue E S (fun i => Ψ (τ i)) (fun k t => Ψ (v k t)) (n - 1) s) =
      ∑ q ∈ F', if n - 1 ≤ (q.2.1 : ℤ) then
        (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
          superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s •
            b.repr (S q.2.2 q.1 ((q.2.1 : ℤ) - (n - 1)).toNat) else 0 := by
    rw [htv, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : n - 1 ≤ (q.2.1 : ℤ)
    · rw [ite_eq_left hq, map_smul, ite_eq_left hq]
    · rw [ite_eq_right hq, map_zero, ite_eq_right hq]
  have hrepr : (b.repr (twistValue E S (fun i => Ψ (τ i)) (fun k t => Ψ (v k t)) (n - 1) s)) a =
      ∑ q ∈ F', if n - 1 ≤ (q.2.1 : ℤ) then
        (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
          superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s *
            (b.repr (S q.2.2 q.1 ((q.2.1 : ℤ) - (n - 1)).toNat) a) else 0 := by
    rw [hrepr', Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : n - 1 ≤ (q.2.1 : ℤ)
    · rw [ite_eq_left hq, Finsupp.smul_apply, smul_eq_mul, ite_eq_left hq]
    · rw [ite_eq_right hq, Finsupp.zero_apply, ite_eq_right hq]
  -- ===== final assembly =====
  -- the per-`P` form of the Hessian coefficient identity
  have hΞP : ∀ (t : Fin L) (c : Fin L) (k : ℕ) (P : Fin L →₀ ℕ) (p2 : G),
      (Ψ (hess t c k P * superMonomial τ P)).coeff p2 =
        ∑ᶠ d, g t c k P d * (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p2 :=
    fun t c k P p2 =>
      coeff_hessian_superMonomial (G := G) (D := D) (A := A) (T := T) (L := L)
        Ψ E hEfin g hess hhess τ t c k P p2
  have hsupP : ∀ (t : Fin L) (c : Fin L) (k : ℕ) (p2 : G),
      {P : Fin L →₀ ℕ | (Ψ (hess t c k P * superMonomial τ P)).coeff p2 ≠ 0}.Finite :=
    fun t c k p2 =>
      finite_support_coeff_hessian_superMonomial (G := G) (D := D) (A := A) (T := T)
        (L := L) Ψ hΨ hess τ hsum t c k p2
  -- a uniformly bounded set of curve classes for the `d`-finsums
  set Dstar : Finset D := (T.anti s).biUnion fun p =>
    (T.anti p.2).biUnion fun r => (hEfin r.2).toFinset with hDstar
  have hDstar_bound : ∀ {d : D} {X : TwistSeries T} {p : G × G}, p ∈ T.anti s →
      (E d * X).coeff p.2 ≠ 0 → d ∈ Dstar := by
    intro d X p hp hd
    rw [hE d X] at hd
    obtain ⟨r, hr, -, hr2⟩ := TwistSeries.exists_of_coeff_mul_ne_zero X (E d) p.2 hd
    rw [hDstar, Finset.mem_biUnion]
    exact ⟨p, hp, Finset.mem_biUnion.mpr ⟨r, hr, (Set.Finite.mem_toFinset (hEfin r.2)).mpr hr2⟩⟩
  -- splitting the `twistValue` sum at `j = 0` and at `j >= 1`
  have htermsplit : ∀ q : (D × (Fin L →₀ ℕ)) × (ℕ × Fin L),
      (if n - 1 ≤ (q.2.1 : ℤ) then
        (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
          superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s *
            (b.repr (S q.2.2 q.1 ((q.2.1 : ℤ) - (n - 1)).toNat) a) else 0) =
      (if (q.2.1 : ℤ) = n - 1 then
        (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
          superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s *
            (b.repr (S q.2.2 q.1 ((q.2.1 : ℤ) - (n - 1)).toNat) a) else 0) +
      (if n ≤ (q.2.1 : ℤ) then
        (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
          superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s *
            (b.repr (S q.2.2 q.1 ((q.2.1 : ℤ) - (n - 1)).toNat) a) else 0) := by
    intro q
    by_cases h1 : (q.2.1 : ℤ) = n - 1
    · rw [ite_eq_left h1, ite_eq_left (by omega : n - 1 ≤ (q.2.1 : ℤ)),
        ite_eq_right (by omega : ¬ n ≤ (q.2.1 : ℤ)), add_zero]
    · by_cases h2 : n ≤ (q.2.1 : ℤ)
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (by omega : n - 1 ≤ (q.2.1 : ℤ)), zero_add]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega : ¬ n - 1 ≤ (q.2.1 : ℤ)), add_zero]
  have hsplit : ∑ q ∈ F', (if n - 1 ≤ (q.2.1 : ℤ) then
        (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
          superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s *
            (b.repr (S q.2.2 q.1 ((q.2.1 : ℤ) - (n - 1)).toNat) a) else 0) =
      ∑ q ∈ F'.filter (fun q => (q.2.1 : ℤ) = n - 1),
        (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
          superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s *
            (b.repr (S q.2.2 q.1 ((q.2.1 : ℤ) - (n - 1)).toNat) a) +
      ∑ q ∈ F'.filter (fun q => n ≤ (q.2.1 : ℤ)),
        (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
          superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s *
            (b.repr (S q.2.2 q.1 ((q.2.1 : ℤ) - (n - 1)).toNat) a) := by
    rw [Finset.sum_congr rfl (fun q _ => htermsplit q), Finset.sum_add_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter]
  -- the `j = 0` part is the `v (n - 1)` summand
  have hA : ∑ q ∈ F'.filter (fun q => (q.2.1 : ℤ) = n - 1),
        (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
          superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s *
            (b.repr (S q.2.2 q.1 ((q.2.1 : ℤ) - (n - 1)).toNat) a) =
      if 1 ≤ n then (Ψ (v (n - 1).toNat a)).coeff s else 0 := by
    by_cases hn : 1 ≤ n
    · rw [ite_eq_left hn]
      set q₀ : (D × (Fin L →₀ ℕ)) × (ℕ × Fin L) := ((0, 0), ((n - 1).toNat, a)) with hq₀def
      have hscalar0 : (E q₀.1.1 * (fun k t => Ψ (v k t)) q₀.2.1 q₀.2.2 *
            superMonomial (fun i => Ψ (τ i)) q₀.1.2).coeff s =
          (Ψ (v (n - 1).toNat a)).coeff s := by
        show (E (0 : D) * Ψ (v (n - 1).toNat a) *
            superMonomial (fun i => Ψ (τ i)) (0 : Fin L →₀ ℕ)).coeff s =
          (Ψ (v (n - 1).toNat a)).coeff s
        rw [hE0, one_mul, superMonomial_zero, mul_one]
      have hterm : ∀ q ∈ F'.filter (fun q => (q.2.1 : ℤ) = n - 1),
          (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
            superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s *
              (b.repr (S q.2.2 q.1 ((q.2.1 : ℤ) - (n - 1)).toNat) a) =
          (if q = q₀ then (Ψ (v (n - 1).toNat a)).coeff s else 0) := by
        intro q hq
        obtain ⟨⟨d, P⟩, ⟨l, t⟩⟩ := q
        rw [Finset.mem_filter] at hq
        have hq2 : (l : ℤ) = n - 1 := hq.2
        have hz : (l : ℤ) - (n - 1) = 0 := by omega
        rw [hz, Int.toNat_zero]
        by_cases h1 : d = 0 ∧ P = 0 ∧ t = a
        · obtain ⟨hd, hP, ht⟩ := h1
          rw [hS0 t d P a, ite_eq_left ⟨hd, hP, ht⟩, mul_one]
          have hqeq : ⟨⟨d, P⟩, ⟨l, t⟩⟩ = q₀ := by
            have hl : l = (n - 1).toNat := by omega
            rw [hq₀def, hd, hP, ht, hl]
          rw [ite_eq_left hqeq, hd, hP, ht]
          have hl : l = (n - 1).toNat := by omega
          rw [hl, hE0, one_mul, superMonomial_zero, mul_one]
        · rw [hS0 t d P a, ite_eq_right h1, mul_zero]
          have hqne : ⟨⟨d, P⟩, ⟨l, t⟩⟩ ≠ q₀ := by
            intro hqeq
            rw [hq₀def] at hqeq
            simp only [Prod.mk.injEq] at hqeq
            obtain ⟨⟨hd0, hP0⟩, ⟨-, ht0⟩⟩ := hqeq
            exact h1 ⟨hd0, hP0, ht0⟩
          rw [ite_eq_right hqne]
      rw [Finset.sum_congr rfl (fun q hq => hterm q hq),
        Finset.sum_ite_eq' (F'.filter (fun q => (q.2.1 : ℤ) = n - 1)) q₀
          (fun _ => (Ψ (v (n - 1).toNat a)).coeff s)]
      by_cases hmem : q₀ ∈ F'
      · rw [ite_eq_left (Finset.mem_filter.mpr
          ⟨hmem, Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ n - 1)⟩)]
      · rw [ite_eq_right (fun h => hmem (Finset.mem_filter.mp h).1)]
        have hΨv : (Ψ (v (n - 1).toNat a)).coeff s = 0 := by
          rw [← hscalar0]
          exact hF' q₀ hmem
        rw [hΨv]
    · rw [ite_eq_right hn]
      have hFA : F'.filter (fun q => (q.2.1 : ℤ) = n - 1) = ∅ := by
        apply Finset.filter_false_of_mem
        intro q _ h2
        have h3 : (0 : ℤ) ≤ (q.2.1 : ℤ) := by exact_mod_cast Nat.zero_le _
        omega
      rw [hFA, Finset.sum_empty]
  -- ===== the scalar of any tuple as a sum over `T.anti s` =====
  have hscalarAll : ∀ (l : ℕ × Fin L) (q : (D × (Fin L →₀ ℕ)) × (ℕ × Fin L)), q.2 = l →
      (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
        superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s =
        ∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
          (E q.1.1 * superMonomial (fun i => Ψ (τ i)) q.1.2).coeff p.2 := by
    intro l q hq2
    obtain ⟨⟨d, P⟩, ⟨l', t'⟩⟩ := q
    have hq2' : (l', t') = l := hq2
    have hl1 : l' = l.1 := (Prod.ext_iff.mp hq2').1
    have ht2 : t' = l.2 := (Prod.ext_iff.mp hq2').2
    have hcomm : E d * Ψ (v l' t') * superMonomial (fun i => Ψ (τ i)) P =
        Ψ (v l' t') * (E d * superMonomial (fun i => Ψ (τ i)) P) := by
      rw [hE d (Ψ (v l' t')), ← mul_assoc]
    show (E d * Ψ (v l' t') * superMonomial (fun i => Ψ (τ i)) P).coeff s = _
    rw [hcomm, TwistSeries.coeff_mul _ _ hs, hl1, ht2]
  -- the `b.repr` factor on the fibre of `q ↦ q.2` over `l`, for `n ≤ l.1`
  have hreprq : ∀ (l : ℕ × Fin L), n ≤ (l.1 : ℤ) →
      ∀ q ∈ F'.filter (fun q => q.2 = l),
      b.repr (S q.2.2 q.1 ((q.2.1 : ℤ) - (n - 1)).toNat) a =
        ∑ c, dual c a * (-1 : ℂ) ^ (((l.1 : ℤ) - n).toNat + degree c) *
          g l.2 c ((l.1 : ℤ) - n).toNat q.1.2 q.1.1 := by
    intro l hl q hq
    obtain ⟨⟨d, P⟩, ⟨l', t'⟩⟩ := q
    have hq2' : (l', t') = l := (Finset.mem_filter.mp hq).2
    have hl1 : l' = l.1 := (Prod.ext_iff.mp hq2').1
    have ht2 : t' = l.2 := (Prod.ext_iff.mp hq2').2
    have hj : ((l' : ℤ) - (n - 1)).toNat = ((l.1 : ℤ) - n).toNat + 1 := by
      have e : (l' : ℤ) = (l.1 : ℤ) := by exact_mod_cast hl1
      omega
    rw [hj, ht2]
    exact hS l.2 d P ((l.1 : ℤ) - n).toNat a
  -- every curve class carrying mass lies in `Dstar`
  have hdsupp : ∀ (p : G × G), p ∈ T.anti s → (t : Fin L) → (c : Fin L) → (k : ℕ) →
      (P : Fin L →₀ ℕ) →
      Function.support (fun d => g t c k P d *
        (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2) ⊆ ↑Dstar := by
    intro p hp t c k P d hd
    rw [Function.mem_support] at hd
    have hMD : (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2 ≠ 0 := by
      intro hMD0
      exact hd (by rw [hMD0, mul_zero])
    exact hDstar_bound hp hMD
  -- the Hessian inner finsum as a finite sum
  have hInner' : ∀ (l : ℕ × Fin L) (c : Fin L) (p : G × G), p ∈ T.anti s →
      (∑ᶠ P, ∑ᶠ d, g l.2 c ((l.1 : ℤ) - n).toNat P d *
        (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2) =
      ∑ P ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset,
        ∑ d ∈ Dstar, g l.2 c ((l.1 : ℤ) - n).toNat P d *
          (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2 := by
    intro l c p hp
    rw [finsum_eq_sum_of_support_subset (fun P =>
      ∑ᶠ d, g l.2 c ((l.1 : ℤ) - n).toNat P d *
        (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2)
      (s := (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset) (fun P hP => ?_)]
    · refine Finset.sum_congr rfl fun P _ => ?_
      rw [finsum_eq_sum_of_support_subset (fun d =>
        g l.2 c ((l.1 : ℤ) - n).toNat P d *
          (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2)
        (s := Dstar) (fun d hd => hdsupp p hp l.2 c ((l.1 : ℤ) - n).toNat P hd)]
    · rw [Function.mem_support] at hP
      have hPne : (Ψ (hess l.2 c ((l.1 : ℤ) - n).toNat P * superMonomial τ P)).coeff p.2 ≠ 0 := fun h0 =>
        hP ((hΞP l.2 c ((l.1 : ℤ) - n).toNat P p.2).symm.trans h0)
      exact Set.Finite.mem_toFinset (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2) |>.mpr hPne
  -- ===== the per-c identity between the Hessian and the fibre sums =====
  have hc : ∀ (l : ℕ × Fin L) (c : Fin L), n ≤ (l.1 : ℤ) →
      ∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
        (∑ᶠ P, ∑ᶠ d, g l.2 c ((l.1 : ℤ) - n).toNat P d *
          (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2) =
      ∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
        ∑ q ∈ F'.filter (fun q => q.2 = l),
          (E q.1.1 * superMonomial (fun i => Ψ (τ i)) q.1.2).coeff p.2 *
            g l.2 c ((l.1 : ℤ) - n).toNat q.1.2 q.1.1 := by
    intro l c hl
    -- reindex the q-fibre as a monomial image
    set F'f := F'.filter (fun q => q.2 = l)
    have himg : Set.InjOn (fun q => (q.1.2, q.1.1)) (↑F'f : Set ((D × (Fin L →₀ ℕ)) × (ℕ × Fin L))) := by
      intro q hq q' hq' h
      obtain ⟨⟨d, P⟩, ⟨l', t'⟩⟩ := q
      obtain ⟨⟨d', P'⟩, ⟨l'', t''⟩⟩ := q'
      have hq2 : (l', t') = l := (Finset.mem_filter.mp hq).2
      have hq2' : (l'', t'') = l := (Finset.mem_filter.mp hq').2
      have hl1 : l' = l'' := (Prod.ext_iff.mp (hq2.trans hq2'.symm)).1
      have ht2 : t' = t'' := (Prod.ext_iff.mp (hq2.trans hq2'.symm)).2
      rw [Prod.ext_iff] at h
      obtain ⟨hP, hd⟩ := h
      refine Prod.ext ?_ ?_
      · exact Prod.ext hd hP
      · exact Prod.ext hl1 ht2
    set img := F'f.image (fun q => (q.1.2, q.1.1))
    have hsumimg : ∀ p ∈ T.anti s,
        ∑ q ∈ F'f, (E q.1.1 * superMonomial (fun i => Ψ (τ i)) q.1.2).coeff p.2 *
          g l.2 c ((l.1 : ℤ) - n).toNat q.1.2 q.1.1 =
        ∑ pd ∈ img, (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2 *
          g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 := by
      intro p hp
      rw [show img = F'f.image (fun q => (q.1.2, q.1.1)) from rfl, Finset.sum_image himg]
    set img1 := img.filter (fun pd => pd.2 ∈ Dstar)
    have hsumimg1 : ∀ p ∈ T.anti s,
        ∑ pd ∈ img, (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2 *
          g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 =
        ∑ pd ∈ img1, (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2 *
          g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 := by
      intro p hp
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro pd hpd hpd1
      have hd : pd.2 ∉ Dstar := fun hmem => hpd1 (Finset.mem_filter.mpr ⟨hpd, hmem⟩)
      have hMD : (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2 = 0 := by
        by_contra hne
        exact hd (hDstar_bound hp hne)
      rw [hMD, zero_mul]
    -- the common finite bounding set
    set N_P := (T.anti s).biUnion (fun p => (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset) ∪
      F'f.image (fun q => q.1.2)
    have hPfinsub : ∀ p ∈ T.anti s, (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset ⊆ N_P := by
      intro p hp P hP
      apply Finset.mem_union.mpr; left
      rw [Finset.mem_biUnion]
      exact ⟨p, hp, hP⟩
    have himg1sub : img1 ⊆ N_P ×ˢ Dstar := by
      intro pd hpd
      have hpd' := Finset.mem_filter.mp hpd
      refine Finset.mem_product.mpr ⟨?_, hpd'.2⟩
      apply Finset.mem_union.mpr; right
      rw [Finset.mem_image]
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hpd'.1
      exact ⟨q, hq, rfl⟩
    -- the Hessian mass of `P` equals the `d`-sum over `Dstar`
    have hPz : ∀ p ∈ T.anti s, ∀ P : Fin L →₀ ℕ,
        P ∉ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset →
        (Ψ (hess l.2 c ((l.1 : ℤ) - n).toNat P * superMonomial τ P)).coeff p.2 = 0 := by
      intro p hp P hPnot
      by_contra hne
      apply hPnot
      exact Set.Finite.mem_toFinset _ |>.mpr hne
    have hHS : ∀ p ∈ T.anti s, ∀ P : Fin L →₀ ℕ,
        ∑ d ∈ Dstar, g l.2 c ((l.1 : ℤ) - n).toNat P d *
          (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2 =
        (Ψ (hess l.2 c ((l.1 : ℤ) - n).toNat P * superMonomial τ P)).coeff p.2 := by
      intro p hp P
      rw [← finsum_eq_sum_of_support_subset (fun d => g l.2 c ((l.1 : ℤ) - n).toNat P d *
          (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2)
        (s := Dstar) (fun d hd => hdsupp p hp l.2 c ((l.1 : ℤ) - n).toNat P hd)]
      exact (hΞP l.2 c ((l.1 : ℤ) - n).toNat P p.2).symm
    have hHSzero : ∀ p ∈ T.anti s, ∀ P : Fin L →₀ ℕ,
        P ∉ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset →
        ∑ d ∈ Dstar, g l.2 c ((l.1 : ℤ) - n).toNat P d *
          (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2 = 0 := by
      intro p hp P hPnot
      rw [hHS p hp P]
      exact hPz p hp P hPnot
    -- rewrite the Hessian finsum with the finite Hessian support
    have hL0 : ∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
        (∑ᶠ P, ∑ᶠ d, g l.2 c ((l.1 : ℤ) - n).toNat P d *
          (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2) =
      ∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
        (∑ P ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset,
          ∑ d ∈ Dstar, g l.2 c ((l.1 : ℤ) - n).toNat P d *
            (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2) :=
      Finset.sum_congr rfl fun p hp => by rw [hInner' l c p hp]
    -- pad the `P`-sum from `Pfin` to `N_P` with an indicator
    have hL1 : ∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
        (∑ P ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset,
          ∑ d ∈ Dstar, g l.2 c ((l.1 : ℤ) - n).toNat P d *
            (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2) =
      ∑ p ∈ T.anti s, ∑ P ∈ N_P,
        (if P ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset
        then T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
          ∑ d ∈ Dstar, g l.2 c ((l.1 : ℤ) - n).toNat P d *
            (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2
        else 0) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mul_sum]
      have h2 : ∑ P ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset,
            (if P ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset
              then T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
                ∑ d ∈ Dstar, g l.2 c ((l.1 : ℤ) - n).toNat P d *
                  (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2
              else 0) =
          ∑ P ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset,
            T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
              ∑ d ∈ Dstar, g l.2 c ((l.1 : ℤ) - n).toNat P d *
                (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2 :=
        Finset.sum_congr rfl fun P hP => ite_eq_left hP
      exact h2.symm.trans (Finset.sum_subset (hPfinsub p hp) fun P _ hnot => ite_eq_right hnot)
    -- distribute the indicator past the `d`-sum
    have hL3 : ∑ P ∈ N_P, ∑ p ∈ T.anti s,
        (if P ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset
        then T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
          ∑ d ∈ Dstar, g l.2 c ((l.1 : ℤ) - n).toNat P d *
            (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2
        else 0) =
      ∑ P ∈ N_P, ∑ p ∈ T.anti s, ∑ d ∈ Dstar,
        (if P ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset
        then T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
          (g l.2 c ((l.1 : ℤ) - n).toNat P d *
            (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2)
        else 0) := by
      refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun p _ => ?_
      by_cases hfinP : P ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset
      · rw [ite_eq_left hfinP, Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by rw [ite_eq_left hfinP]
      · rw [ite_eq_right hfinP]
        exact (Finset.sum_eq_zero fun d _ => ite_eq_right hfinP).symm
    -- swap the two sums, then repackage as one sum over products
    have hL3b : ∑ P ∈ N_P, ∑ p ∈ T.anti s, ∑ d ∈ Dstar,
        (if P ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset
        then T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
          (g l.2 c ((l.1 : ℤ) - n).toNat P d *
            (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2)
        else 0) =
      ∑ P ∈ N_P, ∑ d ∈ Dstar, ∑ p ∈ T.anti s,
        (if P ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset
        then T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
          (g l.2 c ((l.1 : ℤ) - n).toNat P d *
            (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2)
        else 0) :=
      Finset.sum_congr rfl fun P _ => Finset.sum_comm
    have hL4 : ∑ P ∈ N_P, ∑ d ∈ Dstar, ∑ p ∈ T.anti s,
        (if P ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset
        then T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
          (g l.2 c ((l.1 : ℤ) - n).toNat P d *
            (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2)
        else 0) =
      ∑ pd ∈ N_P ×ˢ Dstar, ∑ p ∈ T.anti s,
        (if pd.1 ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset
        then T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
          (g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 *
            (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2)
        else 0) :=
      (Finset.sum_product N_P Dstar (fun pd => ∑ p ∈ T.anti s,
        if pd.1 ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset
        then T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
          (g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 *
            (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2)
        else 0)).symm
    have hLfull : ∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
        (∑ᶠ P, ∑ᶠ d, g l.2 c ((l.1 : ℤ) - n).toNat P d *
          (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2) =
      ∑ pd ∈ N_P ×ˢ Dstar, ∑ p ∈ T.anti s,
        (if pd.1 ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset
        then T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
          (g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 *
            (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2)
        else 0) :=
      hL0.trans (hL1.trans (Finset.sum_comm.trans (hL3.trans (hL3b.trans hL4))))
    -- reindex the fibre `F'` over `l` as a monomial image, then pad to `N`
    have hR0 : ∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
        ∑ q ∈ F'f, (E q.1.1 * superMonomial (fun i => Ψ (τ i)) q.1.2).coeff p.2 *
          g l.2 c ((l.1 : ℤ) - n).toNat q.1.2 q.1.1 =
      ∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
        ∑ pd ∈ img1, (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2 *
          g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 :=
      Finset.sum_congr rfl fun p hp => by rw [hsumimg p hp, hsumimg1 p hp]
    have hR1 : ∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
        ∑ pd ∈ img1, (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2 *
          g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 =
      ∑ p ∈ T.anti s, ∑ pd ∈ img1,
        T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
          ((E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2 *
            g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2) :=
      Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
    have hR2 : ∑ p ∈ T.anti s, ∑ pd ∈ img1,
        T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
          ((E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2 *
            g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2) =
      ∑ p ∈ T.anti s, ∑ pd ∈ N_P ×ˢ Dstar,
        (if pd ∈ img1
          then T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
            ((E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2 *
              g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2)
          else 0) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      have h2 : ∑ pd ∈ img1,
            (if pd ∈ img1
              then T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
                ((E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2 *
                  g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2)
              else 0) =
          ∑ pd ∈ img1,
            T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
              ((E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2 *
                g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2) :=
        Finset.sum_congr rfl fun pd hpd => ite_eq_left hpd
      exact h2.symm.trans (Finset.sum_subset himg1sub fun pd _ hnot => ite_eq_right hnot)
    have hRfull : ∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
        ∑ q ∈ F'f, (E q.1.1 * superMonomial (fun i => Ψ (τ i)) q.1.2).coeff p.2 *
          g l.2 c ((l.1 : ℤ) - n).toNat q.1.2 q.1.1 =
      ∑ pd ∈ N_P ×ˢ Dstar, ∑ p ∈ T.anti s,
        (if pd ∈ img1
          then T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
            ((E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2 *
              g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2)
          else 0) :=
      hR0.trans (hR1.trans (hR2.trans Finset.sum_comm))
    -- per `pd`, the Hessian fibre splits off `g * sigma` minus the complement terms
    have hptL : ∀ pd ∈ N_P ×ˢ Dstar,
        (∑ p ∈ T.anti s, (if pd.1 ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset
          then T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
            (g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 *
              (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2)
          else 0)) =
        g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 *
          (∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
            (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2) -
        g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 *
          (∑ p ∈ T.anti s, (if pd.1 ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset
            then (0 : ℂ)
            else T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
              (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2)) := by
      intro pd _hpd
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hfinP : pd.1 ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset
      · rw [ite_eq_left hfinP, ite_eq_left hfinP]
        ring
      · rw [ite_eq_right hfinP, ite_eq_right hfinP]
        ring
    -- the complement contribution vanishes after summation over `Dstar`
    have hTz : ∑ pd ∈ N_P ×ˢ Dstar, g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 *
        ∑ p ∈ T.anti s, (if pd.1 ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset
          then (0 : ℂ)
          else T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
            (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2) = 0 := by
      rw [Finset.sum_product]
      refine Finset.sum_eq_zero fun P _ => ?_
      have h1 : ∑ d ∈ Dstar, g l.2 c ((l.1 : ℤ) - n).toNat P d *
          ∑ p ∈ T.anti s, (if P ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset
            then (0 : ℂ)
            else T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
              (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2) =
        ∑ d ∈ Dstar, ∑ p ∈ T.anti s, g l.2 c ((l.1 : ℤ) - n).toNat P d *
          (if P ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset
            then (0 : ℂ)
            else T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
              (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2) :=
        Finset.sum_congr rfl fun d _ => Finset.mul_sum _ _ _
      rw [h1, Finset.sum_comm]
      refine Finset.sum_eq_zero fun p hp => ?_
      by_cases hfinP : P ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset
      · refine Finset.sum_eq_zero fun d _ => ?_
        rw [ite_eq_left hfinP, mul_zero]
      · have h3 : ∑ d ∈ Dstar, g l.2 c ((l.1 : ℤ) - n).toNat P d *
            (if P ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset
              then (0 : ℂ)
              else T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
                (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2) =
          ∑ d ∈ Dstar, g l.2 c ((l.1 : ℤ) - n).toNat P d *
            (T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
              (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2) :=
          Finset.sum_congr rfl fun d _ => by rw [ite_eq_right hfinP]
        have h2 : ∑ d ∈ Dstar, g l.2 c ((l.1 : ℤ) - n).toNat P d *
            (T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
              (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2) =
          T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
            ∑ d ∈ Dstar, g l.2 c ((l.1 : ℤ) - n).toNat P d *
              (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ => by ring
        rw [h3, h2, hHS p hp P, hPz p hp P hfinP, mul_zero]
    -- the scalar of any off-image tuple vanishes, since it is not in the support finset
    have hσ0 : ∀ pd ∈ N_P ×ˢ Dstar, pd ∉ img1 →
        ∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
          (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2 = 0 := by
      intro pd hpd hnot1
      have hd : pd.2 ∈ Dstar := (Finset.mem_product.mp hpd).2
      have hQ : ((pd.2, pd.1), l) ∉ F' := by
        intro hQF
        apply hnot1
        have hqf : ((pd.2, pd.1), l) ∈ F'f :=
          Finset.mem_filter.mpr ⟨hQF, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨((pd.2, pd.1), l), hqf, rfl⟩, hd⟩
      have hscal := hscalarAll l ((pd.2, pd.1), l) rfl
      rw [hF' ((pd.2, pd.1), l) hQ] at hscal
      exact hscal.symm
    -- pull `g` out of the `p`-sum and restrict to `img1`
    have hRL : ∀ pd ∈ N_P ×ˢ Dstar,
        (∑ p ∈ T.anti s, (if pd ∈ img1
          then T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
            ((E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2 *
              g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2)
          else 0)) =
        if pd ∈ img1 then g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 *
          (∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
            (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2) else 0 := by
      intro pd _hpd
      by_cases him : pd ∈ img1
      · rw [Finset.sum_congr rfl fun p _ => ite_eq_left him]
        have hR : (if pd ∈ img1 then g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 *
            (∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
              (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2) else 0) =
          g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 *
            (∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
              (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2) := ite_eq_left him
        rw [hR, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      · have hL0 : ∀ p ∈ T.anti s,
            (if pd ∈ img1
              then T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
                ((E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2 *
                  g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2)
              else 0) = (0 : ℂ) := fun p _ => ite_eq_right him
        have hR0 : (if pd ∈ img1 then g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 *
            (∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
              (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2) else 0) =
          (0 : ℂ) := ite_eq_right him
        rw [Finset.sum_congr rfl hL0, Finset.sum_eq_zero fun p _ => rfl, hR0]
    have hR' : ∑ pd ∈ N_P ×ˢ Dstar, (∑ p ∈ T.anti s, (if pd ∈ img1
        then T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
          ((E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2 *
            g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2)
        else 0)) =
      ∑ pd ∈ img1, g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 *
        (∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
          (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2) :=
      (Finset.sum_congr rfl fun pd hpd => hRL pd hpd).trans
        ((Finset.sum_subset himg1sub fun pd _ hnot => ite_eq_right hnot).symm.trans
          (Finset.sum_congr rfl fun pd hpd => ite_eq_left hpd))
    have hσsum : ∑ pd ∈ N_P ×ˢ Dstar, g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 *
        (∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
          (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2) =
      ∑ pd ∈ img1, g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 *
        (∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
          (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2) :=
      (Finset.sum_subset himg1sub fun pd hpd hnot => by rw [hσ0 pd hpd hnot, mul_zero]).symm
    -- assemble both sides
    rw [hLfull, hRfull]
    calc ∑ pd ∈ N_P ×ˢ Dstar, ∑ p ∈ T.anti s, (if pd.1 ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset
          then T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
            (g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 *
              (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2)
          else 0)
        = ∑ pd ∈ N_P ×ˢ Dstar, (g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 *
            (∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
              (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2) -
          g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 *
            (∑ p ∈ T.anti s, (if pd.1 ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset
              then (0 : ℂ)
              else T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
                (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2))) :=
          Finset.sum_congr rfl fun pd hpd => hptL pd hpd
      _ = ∑ pd ∈ N_P ×ˢ Dstar, g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 *
            (∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
              (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2) -
          ∑ pd ∈ N_P ×ˢ Dstar, g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 *
            (∑ p ∈ T.anti s, (if pd.1 ∈ (hsupP l.2 c ((l.1 : ℤ) - n).toNat p.2).toFinset
              then (0 : ℂ)
              else T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
                (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2)) :=
          Finset.sum_sub_distrib _ _
      _ = ∑ pd ∈ img1, g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2 *
            (∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
              (E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2) := by
          rw [hσsum, hTz, sub_zero]
      _ = ∑ pd ∈ N_P ×ˢ Dstar, (∑ p ∈ T.anti s, (if pd ∈ img1
            then T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
              ((E pd.2 * superMonomial (fun i => Ψ (τ i)) pd.1).coeff p.2 *
                g l.2 c ((l.1 : ℤ) - n).toNat pd.1 pd.2)
            else 0)) := hR'.symm
  -- ===== per-`l` evaluation of the fibre of the `corrector` =====
  have hcore : ∀ l : ℕ × Fin L, n ≤ (l.1 : ℤ) →
      (∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
        (∑ c, (dual c a * (-1 : ℂ) ^ (((l.1 : ℤ) - n).toNat + degree c)) *
          (∑ᶠ P, ∑ᶠ d, g l.2 c ((l.1 : ℤ) - n).toNat P d *
            (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2))) =
      ∑ q ∈ F'.filter (fun q => q.2 = l),
        (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
          superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s *
            (b.repr (S q.2.2 q.1 ((q.2.1 : ℤ) - (n - 1)).toNat) a) := by
    intro l hl
    -- push the `c`-sum out on the Hessian side
    have hL : ∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
        (∑ c, (dual c a * (-1 : ℂ) ^ (((l.1 : ℤ) - n).toNat + degree c)) *
          (∑ᶠ P, ∑ᶠ d, g l.2 c ((l.1 : ℤ) - n).toNat P d *
            (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2)) =
      ∑ c, (dual c a * (-1 : ℂ) ^ (((l.1 : ℤ) - n).toNat + degree c)) *
        ∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
          (∑ᶠ P, ∑ᶠ d, g l.2 c ((l.1 : ℤ) - n).toNat P d *
            (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2) := by
      rw [Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    -- push the `c`-sum out on the fibre side
    have hR : ∑ q ∈ F'.filter (fun q => q.2 = l),
        (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
          superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s *
            (b.repr (S q.2.2 q.1 ((q.2.1 : ℤ) - (n - 1)).toNat) a) =
      ∑ c, (dual c a * (-1 : ℂ) ^ (((l.1 : ℤ) - n).toNat + degree c)) *
        ∑ q ∈ F'.filter (fun q => q.2 = l),
          (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
            superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s *
              g l.2 c ((l.1 : ℤ) - n).toNat q.1.2 q.1.1 := by
      rw [Finset.sum_congr rfl fun q hq => by
        rw [hreprq l hl q hq, Finset.mul_sum]]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    -- rewrite the Hessian finsum with `hc`
    have hdist : ∀ c : Fin L,
        (dual c a * (-1 : ℂ) ^ (((l.1 : ℤ) - n).toNat + degree c)) *
          ∑ p ∈ T.anti s, T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
            (∑ᶠ P, ∑ᶠ d, g l.2 c ((l.1 : ℤ) - n).toNat P d *
              (E d * superMonomial (fun i => Ψ (τ i)) P).coeff p.2) =
        ∑ p ∈ T.anti s, ∑ q ∈ F'.filter (fun q => q.2 = l),
          T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
            ((dual c a * (-1 : ℂ) ^ (((l.1 : ℤ) - n).toNat + degree c)) *
              ((E q.1.1 * superMonomial (fun i => Ψ (τ i)) q.1.2).coeff p.2 *
                g l.2 c ((l.1 : ℤ) - n).toNat q.1.2 q.1.1)) := by
      intro c
      rw [hc l c hl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    -- expand the scalar of `q` as a `p`-sum
    have hScexpand : ∀ c : Fin L,
        (dual c a * (-1 : ℂ) ^ (((l.1 : ℤ) - n).toNat + degree c)) *
          ∑ q ∈ F'.filter (fun q => q.2 = l),
            (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
              superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s *
                g l.2 c ((l.1 : ℤ) - n).toNat q.1.2 q.1.1 =
        ∑ q ∈ F'.filter (fun q => q.2 = l), ∑ p ∈ T.anti s,
          T.sgn p.1 p.2 * (Ψ (v l.1 l.2)).coeff p.1 *
            ((dual c a * (-1 : ℂ) ^ (((l.1 : ℤ) - n).toNat + degree c)) *
              ((E q.1.1 * superMonomial (fun i => Ψ (τ i)) q.1.2).coeff p.2 *
                g l.2 c ((l.1 : ℤ) - n).toNat q.1.2 q.1.1)) := by
      intro c
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq2 : q.2 = l := (Finset.mem_filter.mp hq).2
      rw [hscalarAll l q hq2, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [hL, hR]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hdist c, hScexpand c, Finset.sum_comm]
  -- ===== fibres over `n ≤ l.1` carry the full sum =====
  set U : Finset (ℕ × Fin L) := L₀.filter (fun l => n ≤ (l.1 : ℤ)) ∪
    (F'.filter (fun q => n ≤ (q.2.1 : ℤ))).image (fun q => q.2) with hU
  have hUn : ∀ l ∈ U, n ≤ (l.1 : ℤ) := by
    intro l hl
    rcases Finset.mem_union.mp hl with h1 | h1
    · exact (Finset.mem_filter.mp h1).2
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h1
      exact (Finset.mem_filter.mp hq).2
  have hVanish : ∀ l ∈ U, l ∉ L₀.filter (fun l => n ≤ (l.1 : ℤ)) →
      (Ψ (F l)).coeff s = 0 := by
    intro l hl hnot
    have hnotF : l ∉ Function.support fun l =>
        ((TwistSeries.coeffHom T s).toAddMonoidHom.comp Ψ.toAddMonoidHom) (F l) := by
      intro hmem
      apply hnot
      exact Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset hsupF).mpr hmem, hUn l hl⟩
    have hz : ((TwistSeries.coeffHom T s).toAddMonoidHom.comp Ψ.toAddMonoidHom)
        (F l) = 0 := by
      by_contra h
      exact hnotF (Function.mem_support.mpr h)
    exact (hcomp s (F l)).symm.trans hz
  have hzero2 : ∑ l ∈ L₀.filter (fun l => ¬ n ≤ (l.1 : ℤ)), (Ψ (F l)).coeff s = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    have hfl := hFl l
    rw [ite_eq_right (Finset.mem_filter.mp hl).2] at hfl
    exact hfl
  have hkey1 : ∑ l ∈ L₀.filter (fun l => n ≤ (l.1 : ℤ)), (Ψ (F l)).coeff s =
      ∑ l ∈ U, (Ψ (F l)).coeff s :=
    Finset.sum_subset Finset.subset_union_left fun l hl hnot => hVanish l hl hnot
  have hcore' : ∀ l ∈ U, (Ψ (F l)).coeff s =
      ∑ q ∈ F'.filter (fun q => q.2 = l),
        (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
          superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s *
            (b.repr (S q.2.2 q.1 ((q.2.1 : ℤ) - (n - 1)).toNat) a) := by
    intro l hl
    have h1 := hFl l
    rw [ite_eq_left (hUn l hl)] at h1
    exact h1.trans (hcore l (hUn l hl))
  have hRM : ∀ l ∈ U, F'.filter (fun q => q.2 = l) =
      (F'.filter (fun q => n ≤ (q.2.1 : ℤ))).filter (fun q => q.2 = l) := by
    intro l hl
    ext q
    constructor
    · intro hq
      have hqf := Finset.mem_filter.mp hq
      have hql : q.2 = l := hqf.2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hqf.1, by rw [hql]; exact hUn l hl⟩, hql⟩
    · intro hq
      have hqf := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqf.1).1, hqf.2⟩
  have hkey3 : ∑ l ∈ U, (∑ q ∈ F'.filter (fun q => q.2 = l),
        (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
          superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s *
            (b.repr (S q.2.2 q.1 ((q.2.1 : ℤ) - (n - 1)).toNat) a)) =
      ∑ q ∈ F'.filter (fun q => n ≤ (q.2.1 : ℤ)),
        (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
          superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s *
            (b.repr (S q.2.2 q.1 ((q.2.1 : ℤ) - (n - 1)).toNat) a) := by
    have hdiff : ∀ l ∈ U, (∑ q ∈ F'.filter (fun q => q.2 = l),
          (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
            superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s *
              (b.repr (S q.2.2 q.1 ((q.2.1 : ℤ) - (n - 1)).toNat) a)) =
        ∑ q ∈ (F'.filter (fun q => n ≤ (q.2.1 : ℤ))).filter (fun q => q.2 = l),
          (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 *
            superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s *
              (b.repr (S q.2.2 q.1 ((q.2.1 : ℤ) - (n - 1)).toNat) a) := by
      intro l hl
      rw [hRM l hl]
    rw [Finset.sum_congr rfl fun l hl => hdiff l hl]
    have hmaps : ∀ q ∈ F'.filter (fun q => n ≤ (q.2.1 : ℤ)), (fun q => q.2) q ∈ U :=
      fun q hq => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
    exact Finset.sum_fiberwise_of_maps_to hmaps (fun q =>
      (E q.1.1 * (fun k t => Ψ (v k t)) q.2.1 q.2.2 * superMonomial (fun i => Ψ (τ i)) q.1.2).coeff s *
        (b.repr (S q.2.2 q.1 ((q.2.1 : ℤ) - (n - 1)).toNat) a))
  have hL₀split : ∑ l ∈ L₀, (Ψ (F l)).coeff s =
      ∑ l ∈ L₀.filter (fun l => n ≤ (l.1 : ℤ)), (Ψ (F l)).coeff s := by
    rw [← Finset.sum_filter_add_sum_filter_not L₀ (fun l => n ≤ (l.1 : ℤ))
      (fun l => (Ψ (F l)).coeff s), hzero2, add_zero]
  -- ===== close the goal =====
  rw [hLHS2, hcorrcoeff, hrepr, hsplit, hA]
  congr 1
  rw [hL₀split]
  exact hkey1.trans ((Finset.sum_congr rfl fun l hl => hcore' l hl).trans hkey3)
end HodgeAtoms
