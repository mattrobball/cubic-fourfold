module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-- A nonempty closed subscheme of `ℙⁿ_K = Proj K[x₀, …, xₙ]` over a field `K` has topological
Krull dimension a natural number `m ≤ n`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.closedSubscheme_projectiveSpace_topologicalKrullDim_le"]
theorem closedSubscheme_projectiveSpace_topologicalKrullDim_le {K : Type u} [Field K] (n : ℕ)
    (X : Scheme.{u}) (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))
    [IsClosedImmersion i] [Nonempty X] :
    ∃ m : ℕ, m ≤ n ∧ topologicalKrullDim X = (m : WithBot ℕ∞) := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K
  let x : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K := MvPolynomial.X
  have hx : Algebra.adjoin (𝒜 0) (Set.range x) = ⊤ := by
    apply top_unique
    intro p hp
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a =>
        exact (Algebra.adjoin (𝒜 0) (Set.range x)).algebraMap_mem
          ⟨MvPolynomial.C a, by exact MvPolynomial.isHomogeneous_C _ _⟩
    | add p q hp hq => exact add_mem hp hq
    | mul_X p j hp =>
        exact mul_mem hp (Algebra.subset_adjoin ⟨j, rfl⟩)
  have hxcover : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ Ideal.span (Set.range x) := by
    rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
    intro r hr
    simp only [Set.mem_iUnion] at hr
    obtain ⟨d, hd⟩ := hr
    obtain ⟨hd0, hr⟩ := hd
    have hrpow : r ∈ Ideal.span (Set.range x) ^ d := by
      rw [Ideal.span_pow_eq_map_homogeneousSubmodule]
      exact ⟨MvPolynomial.map MvPolynomial.C r, hr.map _, by simp [x]⟩
    exact Ideal.pow_le_self hd0.ne' hrpow
  let 𝒰 : (Proj 𝒜).AffineOpenCover :=
    Proj.affineOpenCoverOfIrrelevantLESpan 𝒜 x
      (fun j => by dsimp [x]; exact MvPolynomial.isHomogeneous_X _ j)
      (fun _ => zero_lt_one) hxcover
  have hchart (j : Fin (n + 1)) :
    topologicalKrullDim (𝒰.openCover.X j) ≤ (n : WithBot ℕ∞) := by
    let R := HomogeneousLocalization.Away 𝒜 (x j)
    let c : K →+* R := (algebraMap (𝒜 0) R).comp (algebraMap K (𝒜 0))
    have hX (k : Fin (n + 1)) : x k ∈ 𝒜 1 := by
      simpa [x, 𝒜] using MvPolynomial.isHomogeneous_X K k
    let chart (k : Fin (n + 1)) : R :=
      HomogeneousLocalization.Away.mk 𝒜 (hX j) 1 (x k) (by simpa using hX k)
    let f : Fin n → R := fun k => chart (j.succAbove k)
    let φ : MvPolynomial (Fin n) K →+* R := MvPolynomial.eval₂Hom c f
    have hself : chart j = 1 := by
      rw [HomogeneousLocalization.ext_iff_val]
      unfold chart
      rw [HomogeneousLocalization.Away.val_mk]
      simp [x]
    have hratio (k : Fin (n + 1)) : chart k ∈ (φ.range : Set R) := by
      rcases Fin.eq_self_or_eq_succAbove j k with h | ⟨k', h⟩
      · subst k
        rw [hself]
        exact ⟨1, by simp [φ]⟩
      · subst k
        refine ⟨MvPolynomial.X k', ?_⟩
        simp [φ, f, chart]
    have hprodMem (a : ℕ) (ai : Fin (n + 1) → ℕ)
        (hai : ∑ k, ai k • (1 : ℕ) = a • 1) :
        ∏ k, x k ^ ai k ∈ 𝒜 (a • 1) := by
      rw [← hai]
      exact SetLike.prod_pow_mem_graded 𝒜 (fun _ => (1 : ℕ)) x ai
        (F := Finset.univ) (fun k _ => hX k)
    let S : Set R := {z | ∃ (a : ℕ) (ai : Fin (n + 1) → ℕ)
        (hai : ∑ k, ai k • (1 : ℕ) = a • 1) (_ : ∀ k, ai k ≤ 1),
          HomogeneousLocalization.Away.mk 𝒜 (hX j) a
            (∏ k, x k ^ ai k) (hprodMem a ai hai) = z}
    have hchartProd (a : ℕ) (ai : Fin (n + 1) → ℕ)
        (hai : ∑ k, ai k = a) :
        HomogeneousLocalization.Away.mk (𝒜 := 𝒜)
          (hX j) a (∏ k, x k ^ ai k)
          (hprodMem a ai (by simp [hai])) = ∏ k, chart k ^ ai k := by
      rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.Away.val_mk,
        show (∏ k, chart k ^ ai k).val = ∏ k, (chart k).val ^ ai k by
          induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction with
          | empty => exact HomogeneousLocalization.val_one
          | @insert k s hks ih =>
              rw [Finset.prod_insert hks, Finset.prod_insert hks,
                HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow, ih]]
      simp only [chart, HomogeneousLocalization.Away.val_mk]
      simp_rw [Localization.mk_pow]
      rw [Localization.mk_prod (Finset.univ : Finset (Fin (n + 1)))]
      apply Localization.mk_eq_mk_iff.mpr
      rw [Localization.r_iff_exists]
      simp [Finset.prod_pow_eq_pow_sum, hai]
    have hAway : Algebra.adjoin (𝒜 0) S = ⊤ := by
      change Algebra.adjoin (𝒜 0)
        {z | ∃ (a : ℕ) (ai : Fin (n + 1) → ℕ)
          (hai : ∑ k, ai k • (1 : ℕ) = a • 1) (_ : ∀ k, ai k ≤ 1),
            HomogeneousLocalization.Away.mk 𝒜 (hX j) a
              (∏ k, x k ^ ai k) (hprodMem a ai hai) = z} = ⊤
      exact HomogeneousLocalization.Away.adjoin_mk_prod_pow_eq_top
        (f := x j) (d := 1) (hX j)
        (ι' := Fin (n + 1)) x hx (fun _ => (1 : ℕ))
        (fun k => hX k)
    have hcoeff (a : 𝒜 0) : algebraMap (𝒜 0) R a ∈ (φ.range : Set R) := by
      let r : K := (a : MvPolynomial (Fin (n + 1)) K).coeff 0
      have ha : (a : MvPolynomial (Fin (n + 1)) K) = MvPolynomial.C r := by
        have hdeg : (a : MvPolynomial (Fin (n + 1)) K).totalDegree = 0 :=
          (MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin (n + 1))).mpr a.2
        exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
      have ha' : a = algebraMap K (𝒜 0) r := by
        apply Subtype.ext
        simpa [r] using ha
      refine ⟨MvPolynomial.C r, ?_⟩
      change φ (MvPolynomial.C r) = algebraMap (𝒜 0) R a
      rw [ha']
      simp [φ, c]
    let T : Subalgebra (𝒜 0) R :=
      { carrier := Set.range φ
        zero_mem' := ⟨0, by simp [φ]⟩
        one_mem' := ⟨1, by simp [φ]⟩
        add_mem' := by
          rintro a b ⟨a', rfl⟩ ⟨b', rfl⟩
          exact ⟨a' + b', by simp [φ]⟩
        mul_mem' := by
          rintro a b ⟨a', rfl⟩ ⟨b', rfl⟩
          exact ⟨a' * b', by simp [φ]⟩
        algebraMap_mem' := hcoeff }
    have hle : Algebra.adjoin (𝒜 0) S ≤ T := by
      refine Algebra.adjoin_le ?_
      intro z hz
      change z ∈ S at hz
      rcases hz with ⟨a, ai, hai, hbound, rfl⟩
      have hai' : ∑ k, ai k = a := by simpa using hai
      rw [hchartProd a ai hai']
      exact T.prod_mem fun k hk => T.pow_mem (hratio k) _
    have hT : T = ⊤ := by
      apply top_unique
      intro z hz
      clear hz
      have hz : z ∈ Algebra.adjoin (𝒜 0) S := by
        rw [hAway]
        trivial
      exact hle hz
    have hsurj : Function.Surjective φ := by
      intro z
      have hz : z ∈ (T : Set R) := by rw [hT]; trivial
      change z ∈ Set.range φ at hz
      exact hz
    have hdimR : ringKrullDim R ≤ (n : WithBot ℕ∞) := by
      calc ringKrullDim R
          = ringKrullDim (MvPolynomial (Fin n) K ⧸ RingHom.ker φ) :=
            (ringKrullDim_eq_of_ringEquiv
              (RingHom.quotientKerEquivOfSurjective hsurj)).symm
        _ ≤ ringKrullDim (MvPolynomial (Fin n) K) := ringKrullDim_quotient_le _
        _ = (n : WithBot ℕ∞) := by
            rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
              ringKrullDim_eq_zero_of_field]
            simp
    change topologicalKrullDim (Spec ↧R) ≤ (n : WithBot ℕ∞)
    change topologicalKrullDim (PrimeSpectrum R) ≤ (n : WithBot ℕ∞)
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact hdimR
  have hproj : topologicalKrullDim (Proj 𝒜) ≤ (n : WithBot ℕ∞) := by
    rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_iSup_openCover 𝒰.openCover]
    exact iSup_le hchart
  have hi : (0 : WithBot ℕ∞) ≤ topologicalKrullDim X := by
    rw [topologicalKrullDim]
    have hne : Nonempty (TopologicalSpace.IrreducibleCloseds X) := by
      obtain ⟨x₀⟩ := ‹Nonempty X›
      exact ⟨⟨closure ({x₀} : Set X), IsIrreducible.closure isIrreducible_singleton,
        isClosed_closure⟩⟩
    exact Order.krullDim_nonneg_iff.mpr hne
  have hbound : topologicalKrullDim X ≤ (n : WithBot ℕ∞) := by
    exact i.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le |>.trans hproj
  cases hdim : topologicalKrullDim X with
  | bot =>
      have := hi
      simp [hdim] at this
  | coe d =>
      cases d with
      | top =>
          have := hbound
          simp [hdim] at this
          have hn : (n : WithBot ENat) ≠ ⊤ := by
            intro h
            exact WithTop.coe_ne_top (WithBot.coe_injective h)
          exact False.elim (hn this)
      | coe m =>
          refine ⟨m, ?_, ?_⟩
          · simpa [hdim] using hbound
          · rfl
