module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection.smooth_pair_etale_coordinates.smooth_closed_pair_regular_immersion
import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

public section

/-- Let `A` be a commutative ring and `f₁, …, f_r ∈ A` a regular sequence.  For
`I = (f₁, …, f_r)`, the conormal module `I/I² = Ideal.Cotangent I` is a finite
projective module over `A/I` (equivalently: finite locally free). -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.smooth_pair_regular_immersion.regular_sequence_cotangent_finite_locally_free"]
theorem HodgeAtoms.regular_sequence_cotangent_finite_locally_free
    {A : Type*} [CommRing A] (rs : List A)
    (_h : RingTheory.Sequence.IsRegular A rs) :
    Module.Finite (A ⧸ Ideal.ofList rs) (Ideal.ofList rs).Cotangent ∧
      Module.Projective (A ⧸ Ideal.ofList rs) (Ideal.ofList rs).Cotangent := by
  classical
  -- Index the sequence by `ℕ`: `s j = rs[j]` for `j < N`, and `J n = (s 0, …, s (n-1))`.
  set I := Ideal.ofList rs with hI
  set N := rs.length with hN
  set s : ℕ → A := fun j => rs.getD j 0 with hs
  have hsucc : ∀ n, Ideal.span (s '' Set.Iio (n + 1)) =
      Ideal.span (s '' Set.Iio n) ⊔ Ideal.span {s n} := by
    intro n
    have : Set.Iio (n + 1) = insert n (Set.Iio n) := by
      ext i; simp
    rw [this, Set.image_insert_eq, Ideal.span_insert, sup_comm]
  have hsum_mem : ∀ n (c : ℕ → A),
      ∑ i ∈ Finset.range n, c i * s i ∈ Ideal.span (s '' Set.Iio n) := fun n c =>
    Ideal.sum_mem _ fun i hi => Ideal.mul_mem_left _ _
      (Ideal.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)
  have hcoeff : ∀ n {x : A}, x ∈ Ideal.span (s '' Set.Iio n) →
      ∃ c : ℕ → A, x = ∑ i ∈ Finset.range n, c i * s i := by
    intro n
    induction n with
    | zero =>
      intro x hx
      refine ⟨0, ?_⟩
      simpa using hx
    | succ n ih =>
      intro x hx
      rw [hsucc, Submodule.mem_sup] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      obtain ⟨c, rfl⟩ := ih hy
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hz
      refine ⟨Function.update c n d, ?_⟩
      rw [Finset.sum_range_succ, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.mem_range.1 hi).ne]
  -- `J i = ofList (rs.take i)` for `i ≤ N`.
  have htake : ∀ i, i ≤ N → Ideal.ofList (rs.take i) = Ideal.span (s '' Set.Iio i) := by
    intro i hi
    unfold Ideal.ofList
    congr 1
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iio, List.mem_take_iff_getElem]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, by omega, (List.getElem_eq_getD 0).symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, by omega, List.getElem_eq_getD 0⟩
  have hIJ : I = Ideal.span (s '' Set.Iio N) := by
    rw [hI, ← htake N le_rfl, List.take_length]
  -- Regularity: `s i` is a nonzerodivisor modulo `J i`.
  have hreg : ∀ i < N, ∀ x : A, s i * x ∈ Ideal.span (s '' Set.Iio i) →
      x ∈ Ideal.span (s '' Set.Iio i) := by
    intro i hi x hx
    have hr := _h.toIsWeaklyRegular.regular_mod_prev i hi
    have hsi : rs[i] = s i := List.getElem_eq_getD 0
    rw [htake i hi.le, hsi] at hr
    have hJ : (Ideal.span (s '' Set.Iio i) • ⊤ : Submodule A A) =
        Ideal.span (s '' Set.Iio i) := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
    have h0 : (Submodule.Quotient.mk x :
        A ⧸ (Ideal.span (s '' Set.Iio i) • ⊤ : Submodule A A)) = 0 := by
      apply hr
      change s i • Submodule.Quotient.mk x = s i • 0
      rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hJ]
      exact hx
    rwa [Submodule.Quotient.mk_eq_zero, hJ] at h0
  -- Degree-one quasi-regularity (Stacks 061M in degree one), by induction on the
  -- length of the initial segment: if `∑ c i * s i ∈ J n ^ 2` then every `c i ∈ J n`.
  have hquasi : ∀ n ≤ N, ∀ c : ℕ → A,
      ∑ i ∈ Finset.range n, c i * s i ∈ Ideal.span (s '' Set.Iio n) ^ 2 →
      ∀ i < n, c i ∈ Ideal.span (s '' Set.Iio n) := by
    intro n
    induction n with
    | zero => intro _ c _ i hi; exact absurd hi (Nat.not_lt_zero i)
    | succ n ih =>
      intro hn c hc
      rw [hsucc] at hc ⊢
      have hle : (Ideal.span (s '' Set.Iio n) ⊔ Ideal.span {s n}) ^ 2 ≤
          Ideal.span (s '' Set.Iio n) ^ 2 ⊔
            Ideal.span {s n} * (Ideal.span (s '' Set.Iio n) ⊔ Ideal.span {s n}) := by
        rw [pow_two, pow_two, Ideal.sup_mul, Ideal.mul_sup]
        refine sup_le (sup_le le_sup_left ?_) le_sup_right
        rw [mul_comm]
        exact le_sup_of_le_right (Ideal.mul_mono_right le_sup_left)
      obtain ⟨k2, hk2, z, hz, hsum⟩ := Submodule.mem_sup.1 (hle hc)
      obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 hz
      rw [Finset.sum_range_succ] at hsum
      have hk2K : k2 ∈ Ideal.span (s '' Set.Iio n) := Ideal.pow_le_self two_ne_zero hk2
      have hmem : s n * (c n - y) ∈ Ideal.span (s '' Set.Iio n) := by
        have : s n * (c n - y) = k2 - ∑ i ∈ Finset.range n, c i * s i := by
          linear_combination -hsum
        rw [this]
        exact Ideal.sub_mem _ hk2K (hsum_mem n c)
      have hk' : c n - y ∈ Ideal.span (s '' Set.Iio n) := hreg n (by omega) _ hmem
      obtain ⟨d, hd⟩ := hcoeff n hk'
      have hsumK : ∑ i ∈ Finset.range n, (c i + s n * d i) * s i ∈
          Ideal.span (s '' Set.Iio n) ^ 2 := by
        have : ∑ i ∈ Finset.range n, (c i + s n * d i) * s i = k2 := by
          simp only [add_mul, Finset.sum_add_distrib]
          rw [show ∑ i ∈ Finset.range n, s n * d i * s i =
              s n * ∑ i ∈ Finset.range n, d i * s i by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
          rw [← hd]
          linear_combination -hsum
        rw [this]
        exact hk2
      have hIH := ih (by omega) (fun i => c i + s n * d i) hsumK
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · have h1 : c i + s n * d i ∈ Ideal.span (s '' Set.Iio n) ⊔ Ideal.span {s n} :=
          Ideal.mem_sup_left (hIH i hi)
        have h2 : s n * d i ∈ Ideal.span (s '' Set.Iio n) ⊔ Ideal.span {s n} :=
          Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
        simpa using Ideal.sub_mem _ h1 h2
      · rw [hi]
        have h1 : c n - y ∈ Ideal.span (s '' Set.Iio n) ⊔ Ideal.span {s n} :=
          Ideal.mem_sup_left hk'
        simpa using Ideal.add_mem _ h1 hy
  -- The classes of `s 0, …, s (N-1)` form an `A ⧸ I`-basis of `I / I ^ 2`.
  have hsI : ∀ j, j < N → s j ∈ I := fun j hj => by
    rw [hIJ]; exact Ideal.subset_span ⟨j, hj, rfl⟩
  let g : Fin N → I.Cotangent := fun i => I.toCotangent ⟨s i, hsI i i.2⟩
  have hli : LinearIndependent (A ⧸ I) g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    obtain ⟨a, ha⟩ : ∃ a : Fin N → A, ∀ i, Ideal.Quotient.mk I (a i) = c i :=
      ⟨fun i => (Ideal.Quotient.mk_surjective (c i)).choose,
        fun i => (Ideal.Quotient.mk_surjective (c i)).choose_spec⟩
    have hc' : I.toCotangent (∑ i, a i • (⟨s i, hsI i i.2⟩ : I)) = 0 := by
      rw [map_sum, ← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← ha i, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
    rw [Ideal.toCotangent_eq_zero] at hc'
    simp only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul] at hc'
    let a' : ℕ → A := fun j => if h : j < N then a ⟨j, h⟩ else 0
    have hsum : ∑ i : Fin N, a i * s i = ∑ j ∈ Finset.range N, a' j * s j := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => a' j * s j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [a', i.2]
    rw [hsum, hIJ] at hc'
    have hai := hquasi N le_rfl a' hc' i i.2
    rw [← hIJ] at hai
    simp only [a', i.2, dite_true] at hai
    rw [← ha i, Ideal.Quotient.eq_zero_iff_mem]
    exact hai
  have hsp : ⊤ ≤ Submodule.span (A ⧸ I) (Set.range g) := by
    rintro m -
    obtain ⟨x, rfl⟩ := I.toCotangent_surjective m
    have hx2 : (x : A) ∈ Ideal.span (s '' Set.Iio N) := hIJ ▸ x.2
    obtain ⟨c, hc⟩ := hcoeff N hx2
    have hx : x = ∑ i : Fin N, c i • (⟨s i, hsI i i.2⟩ : I) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul]
      rw [hc, ← Fin.sum_univ_eq_sum_range (fun j => c j * s j)]
    rw [hx, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, ← algebraMap_smul (A ⧸ I) (c i)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b := Module.Basis.mk hli hsp
  exact ⟨Module.Finite.of_basis b, Module.Projective.of_basis b⟩

/-- For every smooth connected projective complex variety `X` and every smooth
connected closed subvariety `Z ⊂ X` of codimension `r ≥ 2`, the closed
immersion `i : Z ⟶ X` is a regular closed immersion and the conormal module
`C_{Z/X} = I_Z / I_Z²` is finite locally free: at every point of `Z` there is
an affine open neighbourhood `U` of `i z` in `X` on which
`(ker i)(U) / (ker i)(U)²` is a finite projective module over
`𝒪_X(U) / (ker i)(U)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.smooth_pair_regular_immersion"]
theorem HodgeAtoms.smooth_pair_regular_immersion
    (X Z : Scheme) (i : Z ⟶ X) (r : ℕ)
    (f : X ⟶ Spec (CommRingCat.of ℂ))
    (gZ : Z ⟶ Spec (CommRingCat.of ℂ)) (hcomp : i ≫ f = gZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z]
    [Smooth f] [IsProjective f] [Smooth gZ] [IsProjective gZ]
    [IsClosedImmersion i]
    (_hr : 2 ≤ r)
    (hcodim : ∀ z : Z, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (i z)) :
    HodgeAtoms.IsRegularClosedImmersion i ∧
      ∀ z : Z, ∃ U : X.affineOpens, i z ∈ (U : X.Opens) ∧
        Module.Finite (Γ(X, U) ⧸ i.ker.ideal U) (i.ker.ideal U).Cotangent ∧
        Module.Projective (Γ(X, U) ⧸ i.ker.ideal U) (i.ker.ideal U).Cotangent := by
  classical
  have hreg : HodgeAtoms.IsRegularClosedImmersion i := by
    refine ⟨inferInstance, fun z => ?_⟩
    obtain ⟨U, hU, hz, s, hrs, hspan⟩ :=
      smooth_closed_pair_regular_immersion X Z i r f gZ hcomp hcodim z
    refine ⟨⟨U, hU⟩, hz, List.ofFn s, hrs, ?_⟩
    refine Eq.trans ?_ hspan
    dsimp [Ideal.ofList]
    congr 1
    ext x
    simp [List.mem_ofFn]
  refine ⟨hreg, fun z => ?_⟩
  obtain ⟨U, hzU, rs, hrs, hspan⟩ := hreg.2 z
  refine ⟨U, hzU, ?_⟩
  exact hspan ▸ HodgeAtoms.regular_sequence_cotangent_finite_locally_free rs hrs
