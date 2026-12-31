module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import HodgeAtoms.Nodes.«def».countable_union_complement.very_general_nonrational_interpretation
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.«def».countable_union_complement.closed_loci.api
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint.api
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.linear_ideal_restriction.factor_through_restriction.scheme_hypersurface_definition.api
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# From the project's two main theorems to cubic forms, in Mathlib's terms

The project's main theorems speak of its own scheme of smooth cubics and its own cubic hypersurfaces.
This file turns them into statements about cubic forms that use Mathlib's definitions only. The main
theorems are not imported: their propositions are hypotheses.
-/

public section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace CubicFourfold.Bridge

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "Poly" => MvPolynomial (Fin 6) ℂ

local notation "forms" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

local notation "CubicMonomial" => {d : Fin 6 →₀ ℕ // d.degree = 3}

/-- The space of cubic forms. -/
local notation "V₃" => forms 3

/-- The polynomial functions on cubic forms, graded by degree. -/
local notation "𝒮" => TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (V₃ →ₗ[ℂ] ℂ)

/-- The project's projective space of cubic forms, with its locus of smooth cubics. -/
local notation "𝒫" => «def.parameter_space_of_cubics»

/-- Isomorphic schemes over `S` are birational over `S`. -/
private theorem birationalOver_of_iso {S X Y : Scheme.{0}} (e : X ≅ Y) (sX : X ⟶ S) (sY : Y ⟶ S)
    (h : e.hom ≫ sY = sX) : Scheme.BirationalOver sX sY :=
  Scheme.Hom.birationalOver e.hom sY sX h

/-- Affine 4-space over `ℂ` is birational over `ℂ` to projective 4-space. -/
private theorem affineSpace_birationalOver_projectiveSpace :
    Scheme.BirationalOver (𝔸(Fin 4; Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ))
      (_root_.ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ))) := by
  let r : MvPolynomial (Fin 4) ℂ ≃ₐ[ℂ] MvPolynomial {i : Fin 5 // i ≠ 0} ℂ :=
    MvPolynomial.renameEquiv ℂ (finSuccAboveEquiv (0 : Fin 5))
  let e₁ : Spec (CommRingCat.of (MvPolynomial (Fin 4) ℂ)) ≅
      Spec (CommRingCat.of (MvPolynomial {i : Fin 5 // i ≠ 0} ℂ)) :=
    (Scheme.Spec.mapIso r.toRingEquiv.toCommRingCatIso.op).symm
  let c := HodgeAtoms.projectiveStandardChart (Fin 5) ℂ 0
  obtain ⟨hopen, hbase, -, -⟩ := HodgeAtoms.projectiveStandardChart_props (Fin 5) ℂ 0
  have hopen' : IsOpenImmersion c := hopen
  have hint : IsIntegral (_root_.ProjectiveSpace (Fin 5) (Spec (CommRingCat.of ℂ))) :=
    HodgeAtoms.TwistInvariance.projectiveSpace_fin_isIntegral ℂ 4
  let f := (AffineSpace.SpecIso (Fin 4) (CommRingCat.of ℂ)).hom ≫ e₁.hom ≫ c
  have hf : IsOpenImmersion f := inferInstance
  have hne : Nonempty (𝔸(Fin 4; Spec (CommRingCat.of ℂ))) :=
    ⟨(AffineSpace.SpecIso (Fin 4) (CommRingCat.of ℂ)).inv (Classical.arbitrary (PrimeSpectrum _))⟩
  have hdom : IsDominant f := ⟨f.opensRange.isOpen.dense (Set.range_nonempty f)⟩
  refine Scheme.Hom.birationalOver f _ _ ?_
  have h₁ : e₁.hom ≫ c ≫ _root_.ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ)) =
      Spec.map (CommRingCat.ofHom MvPolynomial.C) := by
    rw [show c ≫ _root_.ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ)) = _ from hbase]
    change Spec.map (CommRingCat.ofHom r.symm.toRingEquiv.toRingHom) ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    exact congrArg (fun g => Spec.map (CommRingCat.ofHom g)) (RingHom.ext r.symm.commutes)
  change ((AffineSpace.SpecIso (Fin 4) (CommRingCat.of ℂ)).hom ≫ e₁.hom ≫ c) ≫ _ = _
  rw [Category.assoc, Category.assoc, h₁]
  exact (Iso.eq_inv_comp _).1 (AffineSpace.SpecIso_inv_over (CommRingCat.of ℂ)).symm

/-- `Proj` and its map to `Spec ℂ` depend only on the graded pieces. -/
private theorem exists_proj_iso_of_eq {A : Type} [CommRing A] [Algebra ℂ A] {ℬ ℬ' : ℕ → Submodule ℂ A}
    (i : GradedAlgebra ℬ) (i' : GradedAlgebra ℬ') (h : ℬ = ℬ') :
    ∃ e : Proj ℬ ≅ Proj ℬ', e.hom ≫ Proj.toSpecCoeff ℬ' = Proj.toSpecCoeff ℬ := by
  subst h
  have hi : i = i' := by
    cases i
    cases i'
    congr
    exact Subsingleton.elim _ _
  subst hi
  exact ⟨Iso.refl _, Category.id_comp _⟩

/-- For every grading of `ℂ[x₀, …, x₅] / (F)` by the classes of forms, its `Proj` is the project's
cubic hypersurface, over `Spec ℂ`. -/
private theorem exists_hypersurface_iso {F : Poly} (h0 : F ≠ 0) (hF : F.IsHomogeneous 3)
    (ℬ : ℕ → Submodule ℂ (Poly ⧸ Ideal.span {F})) (i : GradedAlgebra ℬ)
    (hℬ : ∀ n, ℬ n = (forms n).map (Ideal.Quotient.mkₐ ℂ (Ideal.span {F})).toLinearMap) :
    ∃ e : Proj ℬ ≅ («def.parameter_space_of_cubics.cubic_hypersurface» F h0 hF).1.left,
      e.hom ≫ («def.parameter_space_of_cubics.cubic_hypersurface» F h0 hF).1.hom =
        Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (ℬ 0))) := by
  let I : Ideal Poly := Ideal.span {F}
  have hI : I.IsHomogeneous forms :=
    Ideal.homogeneous_span forms {F} (by rintro _ rfl; exact ⟨3, hF⟩)
  let ℬ' := TauCeti.GradedAlgebra.quotientPiece forms I
  let i' : GradedAlgebra ℬ' := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece forms I hI
  have hH : («def.parameter_space_of_cubics.cubic_hypersurface» F h0 hF).1.hom =
      Proj.toSpecCoeff ℬ' :=
    (HodgeAtoms.cubicHypersurface_structureMap_eq F h0 hF).trans
      (scheme_hypersurface_subscheme_ι_toSpecCoeff forms F 3 hF)
  obtain ⟨e, he⟩ := exists_proj_iso_of_eq i i'
    (funext fun n => (hℬ n).trans (TauCeti.GradedAlgebra.quotientPiece_def forms I n).symm)
  refine ⟨e, ?_⟩
  rw [hH]
  exact he.trans (Proj.toSpecCoeff_def ℬ)

/-- The coefficients of a cubic form, as a basis of the dual space. -/
private noncomputable def coeffBasis : Module.Basis CubicMonomial ℂ (V₃ →ₗ[ℂ] ℂ) := by
  classical
  letI : Fintype CubicMonomial := Fintype.ofFinite _
  exact (TauCeti.homogeneousMonomialBasis (σ := Fin 6) (R := ℂ) 3).dualBasis

private theorem coeffBasis_apply (d : CubicMonomial) (F : V₃) : coeffBasis d F = F.1.coeff d.1 := by
  classical
  let : Fintype CubicMonomial := Fintype.ofFinite _
  change (TauCeti.homogeneousMonomialBasis (σ := Fin 6) (R := ℂ) 3).dualBasis d F = _
  rw [Module.Basis.dualBasis_apply, TauCeti.homogeneousMonomialBasis_repr_apply]

/-- A polynomial function on cubic forms is evaluated by plugging in the coefficients. -/
private theorem eval_equivMvPolynomial (F : V₃) (s : SymmetricAlgebra ℂ (V₃ →ₗ[ℂ] ℂ)) :
    MvPolynomial.eval (fun d : CubicMonomial => F.1.coeff d.1)
        (SymmetricAlgebra.equivMvPolynomial coeffBasis s) =
      SymmetricAlgebra.lift (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) F) s := by
  let φ : SymmetricAlgebra ℂ (V₃ →ₗ[ℂ] ℂ) →ₐ[ℂ] ℂ :=
    (MvPolynomial.aeval fun d : CubicMonomial => F.1.coeff d.1).comp
      (SymmetricAlgebra.equivMvPolynomial coeffBasis).toAlgHom
  have hφ : φ = SymmetricAlgebra.lift (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) F) := by
    apply SymmetricAlgebra.algHom_ext
    refine coeffBasis.ext fun k => ?_
    have h1 : φ (SymmetricAlgebra.ι ℂ _ (coeffBasis k)) = F.1.coeff k.1 := by
      simp [φ]
    change φ (SymmetricAlgebra.ι ℂ _ (coeffBasis k)) =
      SymmetricAlgebra.lift (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) F)
        (SymmetricAlgebra.ι ℂ _ (coeffBasis k))
    rw [h1, SymmetricAlgebra.lift_ι_apply, LinearMap.applyₗ_apply_apply, coeffBasis_apply]
  rw [← hφ]
  simp [φ, MvPolynomial.aeval_eq_eval]

/-- Every nonzero cubic form `F` gives a complex point `[F]` of the projective space of forms. -/
private theorem exists_formPoint {F : Poly} (h0 : F ≠ 0) (hF : F ∈ forms 3) :
    ∃ b : Spec (CommRingCat.of ℂ) ⟶ «def.parameter_space_of_cubics.projective_space_of_forms».left,
      HodgeAtoms.IsCubicFormPoint F hF b := by
  let F' : V₃ := ⟨F, hF⟩
  let φ := SymmetricAlgebra.lift (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) F')
  obtain ⟨j, hj⟩ : ∃ j : CubicMonomial, F.coeff j.1 ≠ 0 := by
    by_contra! h
    refine h0 (MvPolynomial.ext _ _ fun d => ?_)
    by_cases hd : d.degree = 3
    · exact h ⟨d, hd⟩
    · exact MvPolynomial.IsHomogeneous.coeff_eq_zero hF hd
  let x := SymmetricAlgebra.ι ℂ (V₃ →ₗ[ℂ] ℂ) (coeffBasis j)
  have hx : x ∈ 𝒮 1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _
  have hφx : φ x = F.coeff j.1 := by
    dsimp only [φ, x]
    rw [SymmetricAlgebra.lift_ι_apply, LinearMap.applyₗ_apply_apply, coeffBasis_apply]
  have hφ : IsUnit (φ x) := isUnit_iff_ne_zero.mpr (hφx ▸ hj)
  let α : Away 𝒮 x →+* ℂ := Away.lift 𝒮 φ.toRingHom hφ
  let g : Spec (CommRingCat.of (Away 𝒮 x)) ⟶
      «def.parameter_space_of_cubics.projective_space_of_forms».left := Proj.awayι 𝒮 x hx one_pos
  let z : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of (Away 𝒮 x)) :=
    Spec.map (CommRingCat.ofHom α)
  let c := IsLocalRing.closedPoint ℂ
  have hsec : g ≫ «def.parameter_space_of_cubics.projective_space_of_forms».hom =
      Spec.map (CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom 𝒮
        (Submonoid.powers x)).comp (algebraMap ℂ (𝒮 0)))) :=
    TauCeti.SymmetricAlgebra.awayι_projToSpec ℂ _ hx one_pos
  have hzsec : (z ≫ g) ≫ «def.parameter_space_of_cubics.projective_space_of_forms».hom = 𝟙 _ := by
    rw [Category.assoc, hsec, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext r
    change α (HomogeneousLocalization.fromZeroRingHom 𝒮 _ (algebraMap ℂ (𝒮 0) r)) = r
    rw [← HomogeneousLocalization.algebraMap_eq, Away.lift_algebraMap]
    exact φ.commutes r
  refine ⟨z ≫ g, HodgeAtoms.IsCubicFormPoint.of_section_and_ideal _ _ _ ⟨hzsec, fun d t ht => ?_⟩⟩
  let pt : ProjectiveSpectrum 𝒮 := g (z c)
  change t ∈ pt.asHomogeneousIdeal ↔ φ t = 0
  have key : ∀ (m : ℕ) (u : SymmetricAlgebra ℂ (V₃ →ₗ[ℂ] ℂ)) (_ : u ∈ 𝒮 m), 0 < m →
      (u ∈ pt.asHomogeneousIdeal ↔ φ u = 0) := by
    intro m u hu hm
    have hpre := Proj.awayι_preimage_basicOpen 𝒮 hx one_pos hu hm
    have hiff : g (z c) ∈ Proj.basicOpen 𝒮 u ↔
        z c ∈ PrimeSpectrum.basicOpen (Away.isLocalizationElem hx hu) := by
      rw [← hpre]
      rfl
    have hz : Away.isLocalizationElem hx hu ∈ (z c).asIdeal ↔ φ u = 0 := by
      change α (Away.isLocalizationElem hx hu) ∈ IsLocalRing.maximalIdeal ℂ ↔ _
      rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
      dsimp only [α, Away.isLocalizationElem]
      rw [Away.lift_mk, Units.mul_left_eq_zero, pow_one]
      rfl
    have hnot : u ∉ pt.asHomogeneousIdeal ↔
        Away.isLocalizationElem hx hu ∉ (z c).asIdeal := hiff
    exact (not_iff_not.mp hnot).trans hz
  have hxj : x ∉ pt.asHomogeneousIdeal := by
    rw [key 1 x hx one_pos]
    exact hφ.ne_zero
  have htx := key (d + 1) (t * x) (SetLike.mul_mem_graded ht hx) (Nat.succ_pos d)
  rw [map_mul, mul_eq_zero, or_iff_left hφ.ne_zero] at htx
  rw [← htx]
  exact ⟨fun h => Ideal.mul_mem_right _ _ h, fun h => (pt.isPrime.mem_or_mem h).resolve_right hxj⟩

/-- A proper closed set of smooth cubics is avoided wherever some nonzero polynomial in the
coefficients does not vanish. -/
private theorem exists_polynomial_of_isClosed (Z : Set (𝒫).2.1.toScheme) (hZ : IsClosed Z)
    (hne : Z ≠ Set.univ) :
    ∃ G : MvPolynomial CubicMonomial ℂ, G ≠ 0 ∧
      ∀ (F : Poly) (hF : F ∈ forms 3) (b : Spec (CommRingCat.of ℂ) ⟶ (𝒫).2.1.toScheme),
        HodgeAtoms.IsCubicFormPoint F hF (b ≫ (𝒫).2.1.ι) →
          MvPolynomial.eval (fun d : CubicMonomial => F.coeff d.1) G ≠ 0 →
            b (IsLocalRing.closedPoint ℂ) ∉ Z := by
  obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem Z).1 hne
  let W : Set (ProjectiveSpectrum 𝒮) := (𝒫).2.1.ι '' Zᶜ
  have hW : IsOpen W := (𝒫).2.1.ι.isOpenEmbedding.isOpenMap _ hZ.isOpen_compl
  let y' : ProjectiveSpectrum 𝒮 := (𝒫).2.1.ι y
  have hy' : y' ∈ W := ⟨y, hy, rfl⟩
  obtain ⟨_, ⟨s, rfl⟩, hys, hsW⟩ :=
    (ProjectiveSpectrum.isTopologicalBasis_basic_opens 𝒮).exists_subset_of_mem_open hy' hW
  have hys' : y' ∈ ProjectiveSpectrum.basicOpen 𝒮 s := hys
  rw [ProjectiveSpectrum.basicOpen_eq_union_of_projection, TopologicalSpace.Opens.mem_iSup] at hys'
  obtain ⟨n, hn⟩ := hys'
  have hsub : ProjectiveSpectrum.basicOpen 𝒮 (GradedRing.proj 𝒮 n s) ≤
      ProjectiveSpectrum.basicOpen 𝒮 s := by
    rw [ProjectiveSpectrum.basicOpen_eq_union_of_projection 𝒮 s]
    exact le_iSup (fun i => ProjectiveSpectrum.basicOpen 𝒮 (GradedRing.proj 𝒮 i s)) n
  have hmem : GradedRing.proj 𝒮 n s ∈ 𝒮 n := SetLike.coe_mem _
  generalize GradedRing.proj 𝒮 n s = t at hn hsub hmem
  rw [ProjectiveSpectrum.mem_basicOpen] at hn
  refine ⟨SymmetricAlgebra.equivMvPolynomial coeffBasis t, ?_, ?_⟩
  · intro h
    rw [EmbeddingLike.map_eq_zero_iff] at h
    exact hn (h ▸ Submodule.zero_mem _)
  · intro F hF b hb hG hbZ
    rw [eval_equivMvPolynomial ⟨F, hF⟩ t] at hG
    have h := ((HodgeAtoms.IsCubicFormPoint.section_and_ideal F hF _ hb).2 n t hmem).not.2 hG
    have hp : (𝒫).2.1.ι (b (IsLocalRing.closedPoint ℂ)) ∈ W := hsW (hsub h)
    obtain ⟨w, hw, hwb⟩ := hp
    exact hw ((𝒫).2.1.ι.isOpenEmbedding.injective hwb ▸ hbZ)

/-- The proposition proved by the project's main theorem implies that a very general complex cubic
fourfold is not birational to affine 4-space, for `Proj` of `ℂ[x₀, …, x₅] / (F)` with any grading by
the classes of forms. The project's main theorem is a hypothesis here, so the axioms of this theorem
are those of this file alone. -/
theorem very_general_not_rational_of_root
    (hroot : «def.countable_union_complement.very_general_nonrational_interpretation».{0}.2.2) :
    ∃ G : ℕ → MvPolynomial {d : Fin 6 →₀ ℕ // d.degree = 3} ℂ, (∀ i, G i ≠ 0) ∧
      ∀ (F : MvPolynomial (Fin 6) ℂ), F.IsHomogeneous 3 → F ≠ 0 →
        ∀ (ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ ⧸ Ideal.span {F})) [GradedAlgebra ℬ],
          (∀ n, ℬ n = (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ n).map
            (Ideal.Quotient.mkₐ ℂ (Ideal.span {F})).toLinearMap) →
          Smooth (Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (ℬ 0)))) →
          (∀ i, MvPolynomial.eval (fun d => F.coeff d.1) (G i) ≠ 0) →
            ¬ Scheme.BirationalOver
              (Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (ℬ 0))))
              (𝔸(Fin 4; Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ)) := by
  obtain ⟨U, hU, hnot⟩ := hroot
  obtain ⟨I, hI, Z, hZ, rfl⟩ := HodgeAtoms.exists_closed_loci hU
  have hI' : Countable I := hI
  choose G₀ hG₀ hG₀Z using fun i => exists_polynomial_of_isClosed (Z i) (hZ i).1 (hZ i).2
  obtain ⟨e, he⟩ := exists_surjective_nat (Option I)
  refine ⟨fun n => (e n).elim 1 G₀, fun n => ?_, ?_⟩
  · change (e n).elim 1 G₀ ≠ 0
    cases e n with
    | none => exact one_ne_zero
    | some i => exact hG₀ i
  intro F hF h0 ℬ i hℬ hsm hG hbir
  have hF' : F ∈ forms 3 := hF
  obtain ⟨b, hb⟩ := exists_formPoint h0 hF'
  have hfib := «def.cubic_fourfold.fiber_identification» F h0 hF'
  obtain ⟨-, -, -, -, -, -, hsmooth, hrestr⟩ := hfib
  obtain ⟨eH, heH⟩ := exists_hypersurface_iso h0 hF ℬ i hℬ
  have hsmH : Smooth («def.parameter_space_of_cubics.cubic_hypersurface» F h0 hF').1.hom := by
    have : eH.inv ≫ Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (ℬ 0))) =
        («def.parameter_space_of_cubics.cubic_hypersurface» F h0 hF').1.hom := by
      rw [← heH, Iso.inv_hom_id_assoc]
    rw [← this]
    infer_instance
  obtain ⟨bB, hbB⟩ := (hsmooth b hb).1 hsmH
  obtain ⟨eX, -⟩ := hrestr b hb bB hbB hsmH
  have hb₁ : b ≫ (𝒫).1.hom = 𝟙 _ := (HodgeAtoms.IsCubicFormPoint.section_and_ideal F hF' b hb).1
  let pB : ComplexPoint (Over.mk ((𝒫).2.1.ι ≫ (𝒫).1.hom)) :=
    Over.homMk bB (by
      change bB ≫ (𝒫).2.1.ι ≫ (𝒫).1.hom = 𝟙 _
      rw [← Category.assoc, hbB]
      exact hb₁)
  refine hnot pB (fun i => ?_) ?_
  · refine hG₀Z i F hF' bB (hbB.symm ▸ hb) ?_
    obtain ⟨n, hn⟩ := he (some i)
    simpa [hn] using hG n
  · have h₁ : Scheme.BirationalOver (Limits.pullback.snd (𝒫).2.2.2 bB)
        («def.parameter_space_of_cubics.cubic_hypersurface» F h0 hF').1.hom :=
      birationalOver_of_iso ((Over.forget _).mapIso eX) _ _ (Over.w eX.hom)
    have h₂ := birationalOver_of_iso eH _ _ heH
    exact ((h₁.trans h₂.symm).trans hbir).trans affineSpace_birationalOver_projectiveSpace

/-- The proposition of `HodgeAtoms.existsNonrationalCubicFourfold` implies that some smooth complex
cubic fourfold is not birational to affine 4-space, for `Proj` of `ℂ[x₀, …, x₅] / (F)` with any
grading by the classes of forms. That theorem is a hypothesis here, so the axioms of this theorem are
those of this file alone. -/
theorem exists_not_rational_of_nonempty
    (hroot : ∃ (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
      (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
      (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2),
      ¬ Scheme.BirationalOver ((«def.cubic_fourfold» F hF hhom hsmooth).2.1).hom
        (_root_.ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ)))) :
    ∃ F : MvPolynomial (Fin 6) ℂ, F.IsHomogeneous 3 ∧ F ≠ 0 ∧
      ∀ (ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ ⧸ Ideal.span {F})) [GradedAlgebra ℬ],
        (∀ n, ℬ n = (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ n).map
          (Ideal.Quotient.mkₐ ℂ (Ideal.span {F})).toLinearMap) →
        Smooth (Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (ℬ 0)))) ∧
          ¬ Scheme.BirationalOver
            (Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (ℬ 0))))
            (𝔸(Fin 4; Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ)) := by
  obtain ⟨F, h0, hhom, hsmooth, hnot⟩ := hroot
  refine ⟨F, hhom, h0, fun ℬ i hℬ => ?_⟩
  obtain ⟨e, he⟩ := exists_hypersurface_iso h0 hhom ℬ i hℬ
  have hsm : Smooth («def.parameter_space_of_cubics.cubic_hypersurface» F h0 hhom).1.hom :=
    (HodgeAtoms.cubicHypersurface_smooth_iff F h0 hhom).1 hsmooth
  refine ⟨?_, fun hbir => hnot ?_⟩
  · rw [← he]
    infer_instance
  · exact ((birationalOver_of_iso e _ _ he).symm.trans hbir).trans
      affineSpace_birationalOver_projectiveSpace

end CubicFourfold.Bridge
