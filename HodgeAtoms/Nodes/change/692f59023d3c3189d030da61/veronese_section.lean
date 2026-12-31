module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.cubic_inclusion_structure
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.Topology.Algebra.Projectivization
public import Mathlib.Topology.Category.TopPair
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.linear_ideal_restriction.factor_through_restriction.scheme_hypersurface_definition.api
import TauCeti.Geometry.Manifold.Projectivization.Veronese
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.ContMDiff.Pullback
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Pullback
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Hironaka.Algebra.Proj.BaseChange

@[expose] public section

open AlgebraicGeometry CategoryTheory Topology
open scoped LinearAlgebra.Projectivization Manifold ContDiff

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The cubic inclusion is a coordinate hyperplane section in a closed model of projective
five-space. The affine part of the model is a complex five-manifold holomorphically immersed
in the ambient affine chart. -/
@[blueprint "cubic_analytic_veronese_section"]
theorem cubicAnalyticVeroneseSection
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    let X := complexAnalytification.obj
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let P5 := complexAnalytification.obj
      (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
    let i : X ⟶ P5 := complexAnalytification.map
      (Over.homMk (cubicHypersurfaceInclusion F hF hhom)
        (HodgeAtoms.cubicHypersurfaceInclusion_comp_structure F hF hhom))
    ∀ hi : IsEmbedding i,
      ∃ (S : Set (ℙ ℂ (Fin (55 + 1) → ℂ))) (j : Fin (55 + 1)),
        IsClosed S ∧
        Nonempty (TopPair.of i hi ≅ TopPair.ofSubset (X := TopCat.of S)
          {x : S | (x : ℙ ℂ (Fin (55 + 1) → ℂ)) ∉ Projectivization.affineOpen j}) ∧
        let A := Projectivization.affineChart j '' (S ∩ Projectivization.affineOpen j)
        ∃ charts : ChartedSpace (Fin 5 → ℂ) A,
          letI := charts
          IsManifold 𝓘(ℂ, Fin 5 → ℂ) ∞ A ∧
            ContMDiff 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, Fin 55 → ℂ) ∞
              (Subtype.val : A → Fin 55 → ℂ) ∧
            ∀ a : A, Function.Injective
              (mfderiv 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, Fin 55 → ℂ) Subtype.val a) := by
  intro X P5 i hi
  -- Step 1: Dimension and linear equivalence making the cubic linear form a coordinate projection.
  have hdim : TauCeti.veroneseDim 6 3 = 55 + 1 := by
    let eCard : Fin (TauCeti.veroneseDim 6 3) ≃ ↥(Finset.Nat.antidiagonalTuple 6 3) :=
      (TauCeti.veroneseExponentEquiv 6 3).trans
        { toFun := fun α => ⟨α.1, Finset.Nat.mem_antidiagonalTuple.mpr α.2⟩
          invFun := fun α => ⟨α.1, Finset.Nat.mem_antidiagonalTuple.mp α.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hcard := Fintype.card_congr eCard
    rw [Fintype.card_fin, Fintype.card_coe] at hcard
    exact hcard.trans (by decide)
  have hhom' : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule 3 F).mp hhom
  let c : Fin (TauCeti.veroneseDim 6 3) → ℂ := fun k =>
    F.coeff (Finsupp.equivFunOnFinite.symm (TauCeti.veroneseExponent 6 3 k))
  have hc_ne : ∃ k₀ : Fin (TauCeti.veroneseDim 6 3), c k₀ ≠ 0 := by
    obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hF
    have hdeg : ∑ r : Fin 6, Finsupp.equivFunOnFinite d r = 3 := by
      have h1 : d.degree = 3 := by
        rw [Finsupp.degree_eq_weight_one]
        exact hhom' (MvPolynomial.mem_support_iff.mp hd)
      simpa [Finsupp.degree_eq_sum] using h1
    refine ⟨(TauCeti.veroneseExponentEquiv 6 3).symm ⟨Finsupp.equivFunOnFinite d, hdeg⟩, ?_⟩
    simpa [c] using MvPolynomial.mem_support_iff.mp hd
  obtain ⟨k₀, hk₀⟩ := hc_ne
  let fLin : (Fin (TauCeti.veroneseDim 6 3) → ℂ) ≃ₗ[ℂ] (Fin (TauCeti.veroneseDim 6 3) → ℂ) :=
    { toFun := fun y k => if k = k₀ then ∑ m, c m * y m else y k
      map_add' := fun x y => by
        ext k
        by_cases hk : k = k₀
        · simp [hk, mul_add, Finset.sum_add_distrib]
        · simp [hk]
      map_smul' := fun a x => by
        ext k
        by_cases hk : k = k₀
        · simp only [hk, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
        · simp [hk]
      invFun := fun z k =>
        if k = k₀ then (c k₀)⁻¹ * (z k₀ - ∑ m ∈ Finset.univ.erase k₀, c m * z m) else z k
      left_inv := fun y => by
        ext k
        by_cases hk : k = k₀
        · subst hk
          simp only [↓reduceIte]
          have hsum : ∑ m ∈ Finset.univ.erase k, c m * (if m = k then ∑ n, c n * y n else y m) =
              ∑ m ∈ Finset.univ.erase k, c m * y m := by
            refine Finset.sum_congr rfl fun m hm => ?_
            simp [Finset.ne_of_mem_erase hm]
          rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_sub_cancel_right,
            inv_mul_cancel_left₀ hk₀]
        · simp [hk]
      right_inv := fun z => by
        ext k
        by_cases hk : k = k₀
        · subst hk
          simp only [↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          simp only [↓reduceIte]
          have hsum : ∑ m ∈ Finset.univ.erase k,
              c m * (if m = k then (c k)⁻¹ * (z k - ∑ n ∈ Finset.univ.erase k, c n * z n)
                else z m) =
              ∑ m ∈ Finset.univ.erase k, c m * z m := by
            refine Finset.sum_congr rfl fun m hm => ?_
            simp [Finset.ne_of_mem_erase hm]
          rw [hsum, mul_inv_cancel_left₀ hk₀, sub_add_cancel]
        · simp [hk] }
  let L : (Fin (TauCeti.veroneseDim 6 3) → ℂ) ≃ₗ[ℂ] (Fin (55 + 1) → ℂ) :=
    fLin.trans (LinearEquiv.funCongrLeft ℂ ℂ (finCongr hdim).symm)
  let j : Fin (55 + 1) := finCongr hdim k₀
  have hLj : ∀ v : Fin 6 → ℂ, L (TauCeti.veroneseMonomials 3 v) j = MvPolynomial.eval v F := by
    intro v
    have h1 : L (TauCeti.veroneseMonomials 3 v) j =
        ∑ m, c m * TauCeti.veroneseMonomials 3 v m := by
      simp [L, fLin, j]
    rw [h1, ← TauCeti.eval_veroneseLinearForm 3 F (TauCeti.veroneseMonomials 3 v),
      TauCeti.eval_veroneseMonomials_veroneseLinearForm hhom' v]
  -- Step 2: Veronese embedding composed with `L`.
  let φ : ℙ ℂ (Fin (5 + 1) → ℂ) → ℙ ℂ (Fin (55 + 1) → ℂ) :=
    Projectivization.map L.toLinearMap L.injective ∘ Projectivization.veronese ℂ 3
  have hφ_closed : IsClosedEmbedding φ :=
    Projectivization.isClosedEmbedding_map_comp_veronese (by norm_num) L.toLinearMap L.injective
  let S : Set (ℙ ℂ (Fin (55 + 1) → ℂ)) := Set.range φ
  have hS : IsClosed S := hφ_closed.isClosed_range
  have hφ_notMem : ∀ (v : Fin (5 + 1) → ℂ) (hv : v ≠ 0),
      φ (Projectivization.mk ℂ v hv) ∉ Projectivization.affineOpen j ↔
        MvPolynomial.eval v F = 0 := by
    intro v hv
    simp only [φ, Function.comp_apply, Projectivization.veronese_mk, Projectivization.map_mk,
      Projectivization.mk_mem_affineOpen_iff, LinearEquiv.coe_toLinearMap, hLj, not_not]
  -- Step 3: Homeomorphism between `P5` and `ℙ ℂ (Fin (5 + 1) → ℂ)` matching `Set.range i` with `F = 0`.
  have hP5_homeo : ∃ hP : P5 ≃ₜ ℙ ℂ (Fin (5 + 1) → ℂ),
      ∀ (v : Fin (5 + 1) → ℂ) (hv : v ≠ 0),
        hP.symm (Projectivization.mk ℂ v hv) ∈ Set.range i ↔
          MvPolynomial.eval v F = 0 := by
    let 𝒜 : ℕ → Submodule ℂ (MvPolynomial (Fin (5 + 1)) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin (5 + 1)) ℂ
    let R := ULift.{0, 0} ℤ
    let aR : R →+* ℂ := (Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom
    let : Algebra R ℂ := aR.toAlgebra
    let t : Spec (.of R) ≅ ⊤_ Scheme :=
      specULiftZIsTerminal.uniqueUpToIso Limits.terminalIsTerminal
    have hpb := @Proj.isPullback_projMap (Fin (5 + 1)) R _ ℂ _ aR.toAlgebra
    have hpb' := hpb.of_iso
      (P' := Proj 𝒜)
      (X' := Spec (.of ℂ))
      (Y' := Proj (MvPolynomial.homogeneousSubmodule (Fin (5 + 1)) R))
      (Z' := ⊤_ Scheme)
      (fst' := Proj.projToSpec (Fin (5 + 1)) ℂ)
      (snd' := @Proj.projMap (Fin (5 + 1)) R _ ℂ _ aR.toAlgebra)
      (f' := Limits.terminal.from (Spec (.of ℂ)))
      (g' := Limits.terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (5 + 1)) R)))
      (Iso.refl _) (Iso.refl _) (Iso.refl _) t
      (by simp) (by simp) (by exact Subsingleton.elim _ _) (by exact Subsingleton.elim _ _)
    let eScheme : Proj 𝒜 ≅ ProjectiveSpace.{0, 0} (Fin (5 + 1)) (Spec (.of ℂ)) := hpb'.isoPullback
    have heScheme_fst : eScheme.hom ≫ ProjectiveSpace.toBase (Fin (5 + 1)) (Spec (.of ℂ)) =
        Proj.toSpecCoeff 𝒜 := by
      change hpb'.isoPullback.hom ≫ Limits.pullback.fst _ _ = Proj.toSpecCoeff 𝒜
      rw [IsPullback.isoPullback_hom_fst, Proj.toSpecCoeff_def]
      rfl
    have heScheme_snd : eScheme.hom ≫ Limits.pullback.snd
          (Limits.terminal.from (Spec (.of ℂ)))
          (Limits.terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (5 + 1)) R))) =
        @Proj.projMap (Fin (5 + 1)) R _ ℂ _ aR.toAlgebra :=
      IsPullback.isoPullback_hom_snd hpb'
    let P5Obj := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
      (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
    let P5Std : Over (Spec (.of ℂ)) :=
      Over.mk (ProjectiveSpace.toBase (Fin (5 + 1)) (Spec (.of ℂ)))
    let eOver : P5Obj ≅ P5Std := Over.isoMk eScheme heScheme_fst
    let hAn : P5 ≃ₜ ComplexPoint P5Std :=
      TopCat.homeoOfIso (complexAnalytification.mapIso eOver)
    have hX_mem : ∀ k : Fin (5 + 1), MvPolynomial.X k ∈ 𝒜 1 := fun k =>
      (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X ℂ k)
    have hX_memU : ∀ k : Fin (5 + 1),
        MvPolynomial.X k ∈ ComplexProjectiveSpace.UniversalGrading 5 1 := fun k =>
      (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X (ULift ℤ) k)
    -- Step 3b: `projectivizationToComplexPoint` is a homeomorphism `ℙ ℂ (Fin (5 + 1) → ℂ) ≃ₜ ComplexPoint P5Std`.
    have hinj_proj : Function.Injective
        (ComplexProjectiveSpace.projectivizationToComplexPoint (n := 5)) := by
      intro x y hxy
      induction x using Projectivization.ind with | h v hv =>
      induction y using Projectivization.ind with | h w hw =>
      rw [ComplexProjectiveSpace.projectivizationToComplexPoint_mk,
        ComplexProjectiveSpace.projectivizationToComplexPoint_mk] at hxy
      have hq : ComplexProjectiveSpace.chartIntegralProj v hv =
          ComplexProjectiveSpace.chartIntegralProj w hw := by
        have h1 := congrArg (fun z : ComplexPoint P5Std => z.left ≫ Limits.pullback.snd
          (Limits.terminal.from (Spec ↧ℂ))
          (Limits.terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading 5)))) hxy
        simpa [ComplexProjectiveSpace.vectorToComplexPoint,
          ComplexProjectiveSpace.vectorToProjectiveSpace_toProj] using h1
      obtain ⟨r, hvr⟩ := ComplexProjectiveSpace.exists_coordinate_ne_zero v hv
      obtain ⟨s, hws⟩ := ComplexProjectiveSpace.exists_coordinate_ne_zero w hw
      have hq' : ComplexProjectiveSpace.chartIntegralProjAt v r hvr =
          ComplexProjectiveSpace.chartIntegralProjAt w s hws := by
        rw [← ComplexProjectiveSpace.chartIntegralProj_eq_chartIntegralProjAt v hv r hvr,
          ← ComplexProjectiveSpace.chartIntegralProj_eq_chartIntegralProjAt w hw s hws, hq]
      have hwr : w r ≠ 0 := by
        have hmem_v : (ComplexProjectiveSpace.chartIntegralProjAt v r hvr)
            (IsLocalRing.closedPoint ℂ) ∈
            Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 5) (MvPolynomial.X r) := by
          rw [← Proj.opensRange_awayι (ComplexProjectiveSpace.UniversalGrading 5)
            (MvPolynomial.X r) (hX_memU r) zero_lt_one]
          exact ⟨Spec.map (CommRingCat.ofHom
            (ComplexProjectiveSpace.awayCoordinateEvaluation v r hvr))
              (IsLocalRing.closedPoint ℂ), rfl⟩
        rw [hq'] at hmem_v
        have hmem_w : Spec.map (CommRingCat.ofHom
            (ComplexProjectiveSpace.awayCoordinateEvaluation w s hws))
            (IsLocalRing.closedPoint ℂ) ∈
            Proj.awayι (ComplexProjectiveSpace.UniversalGrading 5) (MvPolynomial.X s)
              (hX_memU s) zero_lt_one ⁻¹ᵁ
              Proj.basicOpen (ComplexProjectiveSpace.UniversalGrading 5) (MvPolynomial.X r) :=
          hmem_v
        rw [Proj.awayι_preimage_basicOpen (ComplexProjectiveSpace.UniversalGrading 5)
          (hX_memU s) zero_lt_one (hX_memU r)] at hmem_w
        have hne : ComplexProjectiveSpace.awayCoordinateEvaluation w s hws
            (HomogeneousLocalization.Away.isLocalizationElem
              (𝒜 := ComplexProjectiveSpace.UniversalGrading 5)
              (hX_memU s) (hX_memU r)) ≠ 0 := by
          intro hzero
          have hbot : (IsLocalRing.closedPoint ℂ).asIdeal = ⊥ :=
            Ideal.eq_bot_of_prime (IsLocalRing.closedPoint ℂ).asIdeal
          have : ComplexProjectiveSpace.awayCoordinateEvaluation w s hws
              (HomogeneousLocalization.Away.isLocalizationElem
                (𝒜 := ComplexProjectiveSpace.UniversalGrading 5)
                (hX_memU s) (hX_memU r)) ∉
              (IsLocalRing.closedPoint ℂ).asIdeal := hmem_w
          rw [hzero, hbot] at this
          exact this rfl
        have hisLoc_eq : HomogeneousLocalization.Away.isLocalizationElem
              (𝒜 := ComplexProjectiveSpace.UniversalGrading 5)
              (hX_memU s) (hX_memU r) =
            HomogeneousLocalization.Away.mk (ComplexProjectiveSpace.UniversalGrading 5)
              (hX_memU s) 1 (MvPolynomial.X r) (by simpa only [smul_eq_mul, mul_one] using hX_memU r) := by
          rw [HomogeneousLocalization.ext_iff_val]
          simp [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.val_mk]
        have hval : ComplexProjectiveSpace.awayCoordinateEvaluation w s hws
            (HomogeneousLocalization.Away.isLocalizationElem
              (𝒜 := ComplexProjectiveSpace.UniversalGrading 5)
              (hX_memU s) (hX_memU r)) =
            w r * (w s)⁻¹ ^ 1 := by
          rw [hisLoc_eq]
          simpa using ComplexProjectiveSpace.awayCoordinateEvaluation_mk w s hws 1
            (MvPolynomial.X r) (hX_memU r)
        rw [hval, pow_one] at hne
        exact left_ne_zero_of_mul hne
        exact zero_lt_one
      have hq_r : ComplexProjectiveSpace.chartIntegralProjAt v r hvr =
          ComplexProjectiveSpace.chartIntegralProjAt w r hwr := by
        rw [hq', ComplexProjectiveSpace.chartIntegralProjAt_independent w s r hws hwr]
      have hspec : Spec.map (CommRingCat.ofHom
          (ComplexProjectiveSpace.awayCoordinateEvaluation v r hvr)) =
          Spec.map (CommRingCat.ofHom
            (ComplexProjectiveSpace.awayCoordinateEvaluation w r hwr)) := by
        have : IsOpenImmersion (Proj.awayι (ComplexProjectiveSpace.UniversalGrading 5)
            (MvPolynomial.X r) (hX_memU r) zero_lt_one) :=
          Proj.instIsOpenImmersionAwayι _ _ _ _
        exact cancel_mono (Proj.awayι (ComplexProjectiveSpace.UniversalGrading 5)
          (MvPolynomial.X r) (hX_memU r) zero_lt_one) |>.mp hq_r
      have hring : ComplexProjectiveSpace.awayCoordinateEvaluation v r hvr =
          ComplexProjectiveSpace.awayCoordinateEvaluation w r hwr := by
        have := congrArg (fun f => (Spec.preimage f).hom) hspec
        simpa [Spec.preimage_map] using this
      refine (Projectivization.mk_eq_mk_iff' ℂ v w hv hw).mpr ⟨v r * (w r)⁻¹, funext fun k => ?_⟩
      have hk := congrArg (fun f => f (ComplexProjectiveSpace.chartCoordinate r k)) hring
      have hkv : ComplexProjectiveSpace.awayCoordinateEvaluation v r hvr
          (ComplexProjectiveSpace.chartCoordinate r k) = v k * (v r)⁻¹ := by
        simpa [ComplexProjectiveSpace.chartCoordinate] using
          ComplexProjectiveSpace.awayCoordinateEvaluation_mk v r hvr 1 (MvPolynomial.X k)
            (hX_memU k)
      have hkw : ComplexProjectiveSpace.awayCoordinateEvaluation w r hwr
          (ComplexProjectiveSpace.chartCoordinate r k) = w k * (w r)⁻¹ := by
        simpa [ComplexProjectiveSpace.chartCoordinate] using
          ComplexProjectiveSpace.awayCoordinateEvaluation_mk w r hwr 1 (MvPolynomial.X k)
            (hX_memU k)
      rw [hkv, hkw] at hk
      simp only [Pi.smul_apply, smul_eq_mul]
      calc (v r * (w r)⁻¹) * w k = (w k * (w r)⁻¹) * v r := by ring
        _ = (v k * (v r)⁻¹) * v r := by rw [hk]
        _ = v k := inv_mul_cancel_right₀ hvr (v k)
    let hProj : ℙ ℂ (Fin (5 + 1) → ℂ) ≃ₜ ComplexPoint P5Std :=
      Continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofBijective ComplexProjectiveSpace.projectivizationToComplexPoint
          ⟨hinj_proj, ComplexProjectiveSpace.surjective_projectivizationToComplexPoint⟩)
        ComplexProjectiveSpace.continuous_projectivizationToComplexPoint
    let hP : P5 ≃ₜ ℙ ℂ (Fin (5 + 1) → ℂ) := hAn.trans hProj.symm
    refine ⟨hP, fun v hv => ?_⟩
    -- Step 3c: Identify `hP.symm [v]` explicitly in a chart `D₊(X_r)` where `v r ≠ 0`.
    obtain ⟨r, hvr⟩ := ComplexProjectiveSpace.exists_coordinate_ne_zero v hv
    let evalAwayC : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X r) →+* ℂ :=
      (IsLocalization.Away.lift
        (S := Localization.Away (MvPolynomial.X r : MvPolynomial (Fin (5 + 1)) ℂ))
        (MvPolynomial.X r)
        (show IsUnit ((MvPolynomial.eval v) (MvPolynomial.X r)) by
          simpa using isUnit_iff_ne_zero.mpr hvr)).comp
        (algebraMap (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X r))
          (Localization.Away (MvPolynomial.X r : MvPolynomial (Fin (5 + 1)) ℂ)))
    have hevalAwayC_mk : ∀ (d : ℕ) (p : MvPolynomial (Fin (5 + 1)) ℂ) (hp : p ∈ 𝒜 d),
        evalAwayC (HomogeneousLocalization.Away.mk 𝒜 (hX_mem r) d p
          (by simpa only [smul_eq_mul, mul_one] using hp)) = MvPolynomial.eval v p * (v r)⁻¹ ^ d := by
      intro d p hp
      simp only [evalAwayC, RingHom.coe_comp, Function.comp_apply]
      change (Localization.awayLift (MvPolynomial.eval v) (MvPolynomial.X r) _)
        (Localization.mk p ⟨MvPolynomial.X r ^ d, ⟨d, rfl⟩⟩) = _
      rw [Localization.awayLift_mk (MvPolynomial.eval v) (MvPolynomial.X r) p (v r)⁻¹]
      simpa using mul_inv_cancel₀ hvr
    let zC : Spec (.of ℂ) ⟶ Proj 𝒜 :=
      Spec.map (CommRingCat.ofHom evalAwayC) ≫
        Proj.awayι 𝒜 (MvPolynomial.X r) (hX_mem r) zero_lt_one
    have hzC_over : zC ≫ Proj.toSpecCoeff 𝒜 = 𝟙 (Spec (.of ℂ)) := by
      rw [Proj.toSpecCoeff_def]
      change Spec.map (CommRingCat.ofHom evalAwayC) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (5 + 1)) ℂ)
          (MvPolynomial.X r) (hX_mem r) zero_lt_one ≫
          Proj.projToSpec (Fin (5 + 1)) ℂ = 𝟙 _
      rw [Proj.awayι_projToSpec, ← Spec.map_comp]
      have hcomp : CommRingCat.ofHom (algebraMap ℂ (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X r))) ≫
          CommRingCat.ofHom evalAwayC = 𝟙 (CommRingCat.of ℂ) := by
        apply CommRingCat.hom_ext
        ext c
        have hc0 : MvPolynomial.C c ∈ 𝒜 0 :=
          (MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (MvPolynomial.isHomogeneous_C (Fin (5 + 1)) c)
        have hmk : algebraMap ℂ (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X r)) c =
            HomogeneousLocalization.Away.mk 𝒜 (hX_mem r) 0
              (MvPolynomial.C c) (by simpa only [smul_eq_mul, mul_one] using hc0) := by
          rw [HomogeneousLocalization.ext_iff_val]
          simp only [HomogeneousLocalization.Away.val_mk, pow_zero]
          change algebraMap ℂ (Localization (Submonoid.powers (MvPolynomial.X r))) c =
            Localization.mk (MvPolynomial.C c) 1
          rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin (5 + 1)) ℂ),
            ← Localization.mk_one_eq_algebraMap]
          rfl
        simpa [hmk] using hevalAwayC_mk 0 (MvPolynomial.C c) hc0
      rw [hcomp, Spec.map_id]
    let zPt : ComplexPoint P5Obj := Over.homMk zC hzC_over
    have hzPt_eq : hP.symm (Projectivization.mk ℂ v hv) = zPt := by
      apply hAn.injective
      change hAn (hAn.symm (hProj (Projectivization.mk ℂ v hv))) = hAn zPt
      rw [hAn.apply_symm_apply]
      apply Over.OverMorphism.ext
      apply Limits.pullback.hom_ext
      · change ComplexProjectiveSpace.vectorToProjectiveSpace v hv ≫
          ProjectiveSpace.toBase (Fin (5 + 1)) (Spec ↧ℂ) =
          (zC ≫ eScheme.hom) ≫ ProjectiveSpace.toBase (Fin (5 + 1)) (Spec ↧ℂ)
        rw [ComplexProjectiveSpace.vectorToProjectiveSpace_toBase, Category.assoc,
          heScheme_fst, hzC_over]
      · have h_lhs : ComplexProjectiveSpace.vectorToProjectiveSpace v hv ≫ Limits.pullback.snd
            (Limits.terminal.from (Spec ↧ℂ))
            (Limits.terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading 5))) =
            ComplexProjectiveSpace.chartIntegralProjAt v r hvr := by
          rw [ComplexProjectiveSpace.vectorToProjectiveSpace_toProj,
            ComplexProjectiveSpace.chartIntegralProj_eq_chartIntegralProjAt v hv r hvr]
        have h_rhs : (zC ≫ eScheme.hom) ≫ Limits.pullback.snd
            (Limits.terminal.from (Spec ↧ℂ))
            (Limits.terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading 5))) =
            zC ≫ @Proj.projMap (Fin (5 + 1)) R _ ℂ _ aR.toAlgebra := by
          rw [Category.assoc]
          exact congrArg (zC ≫ ·) heScheme_snd
        change ComplexProjectiveSpace.vectorToProjectiveSpace v hv ≫ Limits.pullback.snd _ _ =
          (zC ≫ eScheme.hom) ≫ Limits.pullback.snd _ _
        rw [h_lhs, h_rhs]
        unfold ComplexProjectiveSpace.chartIntegralProjAt
        have hpb_away := @Proj.isPullback_awayι_projMap (Fin (5 + 1)) R _ ℂ _ aR.toAlgebra r
        have hgrXr : (@Proj.gradedMap (Fin (5 + 1)) R _ ℂ _ aR.toAlgebra) (MvPolynomial.X r) =
            MvPolynomial.X r := Proj.gradedMap_X R ℂ r
        let xr' : MvPolynomial (Fin (5 + 1)) ℂ :=
          (@Proj.gradedMap (Fin (5 + 1)) R _ ℂ _ aR.toAlgebra) (MvPolynomial.X r)
        have hxr'_mem : xr' ∈ 𝒜 1 :=
          (@Proj.gradedMap (Fin (5 + 1)) R _ ℂ _ aR.toAlgebra).map_mem (hX_memU r)
        let evalAwayC' : HomogeneousLocalization.Away 𝒜 xr' →+* ℂ :=
          (IsLocalization.Away.lift (S := Localization.Away xr') xr'
            (show IsUnit ((MvPolynomial.eval v) xr') by
              rw [show xr' = MvPolynomial.X r from hgrXr]
              simpa using isUnit_iff_ne_zero.mpr hvr)).comp
            (algebraMap (HomogeneousLocalization.Away 𝒜 xr') (Localization.Away xr'))
        have hevalAwayC'_mk : ∀ (d : ℕ) (p : MvPolynomial (Fin (5 + 1)) ℂ) (hp : p ∈ 𝒜 d),
            evalAwayC' (HomogeneousLocalization.Away.mk 𝒜 hxr'_mem d p
              (by simpa only [smul_eq_mul, mul_one] using hp)) =
              MvPolynomial.eval v p * (v r)⁻¹ ^ d := by
          intro d p hp
          simp only [evalAwayC', RingHom.coe_comp, Function.comp_apply]
          change (Localization.awayLift (MvPolynomial.eval v) xr' _)
            (Localization.mk p ⟨xr' ^ d, ⟨d, rfl⟩⟩) = _
          rw [Localization.awayLift_mk (MvPolynomial.eval v) xr' p (v r)⁻¹]
          rw [show xr' = MvPolynomial.X r from hgrXr]
          simpa using mul_inv_cancel₀ hvr
        have hzC_eq : zC = Spec.map (CommRingCat.ofHom evalAwayC') ≫
            Proj.awayι 𝒜 xr' hxr'_mem zero_lt_one := by
          have hAwayEq : ∀ {f₁ f₂ : MvPolynomial (Fin (5 + 1)) ℂ}
              (hf₁ : f₁ ∈ 𝒜 1) (hf₂ : f₂ ∈ 𝒜 1) (heq : f₁ = f₂)
              (φ₁ : HomogeneousLocalization.Away 𝒜 f₁ →+* ℂ)
              (φ₂ : HomogeneousLocalization.Away 𝒜 f₂ →+* ℂ),
              (∀ d p (hp : p ∈ 𝒜 d),
                φ₁ (HomogeneousLocalization.Away.mk 𝒜 hf₁ d p
                  (by simpa only [smul_eq_mul, mul_one] using hp)) =
                φ₂ (HomogeneousLocalization.Away.mk 𝒜 hf₂ d p
                  (by simpa only [smul_eq_mul, mul_one] using hp))) →
              Spec.map (CommRingCat.ofHom φ₁) ≫ Proj.awayι 𝒜 f₁ hf₁ zero_lt_one =
                Spec.map (CommRingCat.ofHom φ₂) ≫ Proj.awayι 𝒜 f₂ hf₂ zero_lt_one := by
            rintro f₁ _ hf₁ hf₂ rfl φ₁ φ₂ hφ
            congr 1; congr 1; apply CommRingCat.hom_ext; ext y
            obtain ⟨d, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hf₁ y
            exact hφ d p (by simpa only [smul_eq_mul, mul_one] using hp)
          exact hAwayEq (hX_mem r) hxr'_mem hgrXr.symm evalAwayC evalAwayC' fun d p hp => by
            rw [hevalAwayC_mk d p hp, hevalAwayC'_mk d p hp]
        rw [hzC_eq, Category.assoc, hpb_away.w.symm, ← Category.assoc, ← Spec.map_comp]
        congr 1
        congr 1
        rw [← CommRingCat.ofHom_comp]
        apply CommRingCat.hom_ext
        dsimp only [CommRingCat.hom_ofHom]
        apply ComplexProjectiveSpace.awayRingHom_ext r
        · intro b
          exact DFunLike.congr_fun (ComplexProjectiveSpace.degreeZero_ringHom_unique
            ((ComplexProjectiveSpace.awayCoordinateEvaluation v r hvr).comp
              (HomogeneousLocalization.fromZeroRingHom (ComplexProjectiveSpace.UniversalGrading 5)
                (Submonoid.powers (MvPolynomial.X r))))
            ((evalAwayC'.comp (HomogeneousLocalization.Away.map
                (@Proj.gradedMap (Fin (5 + 1)) R _ ℂ _ aR.toAlgebra) (MvPolynomial.X r))).comp
              (HomogeneousLocalization.fromZeroRingHom (ComplexProjectiveSpace.UniversalGrading 5)
                (Submonoid.powers (MvPolynomial.X r))))) b
        · intro k
          have hk1 : ComplexProjectiveSpace.awayCoordinateEvaluation v r hvr
              (ComplexProjectiveSpace.chartCoordinate r k) = v k * (v r)⁻¹ := by
            simpa [ComplexProjectiveSpace.chartCoordinate] using
              ComplexProjectiveSpace.awayCoordinateEvaluation_mk v r hvr 1 (MvPolynomial.X k)
                (hX_memU k)
          rw [hk1]
          symm
          change evalAwayC' (HomogeneousLocalization.Away.map
            (@Proj.gradedMap (Fin (5 + 1)) R _ ℂ _ aR.toAlgebra) (MvPolynomial.X r)
              (ComplexProjectiveSpace.chartCoordinate r k)) = _
          have hchart_eq : ComplexProjectiveSpace.chartCoordinate r k =
              HomogeneousLocalization.Away.mk (ComplexProjectiveSpace.UniversalGrading 5)
                (hX_memU r) 1 (MvPolynomial.X k)
                (by simpa only [smul_eq_mul, mul_one] using hX_memU k) := rfl
          rw [hchart_eq, HomogeneousLocalization.Away.map_mk]
          have hgrX : (@Proj.gradedMap (Fin (5 + 1)) R _ ℂ _ aR.toAlgebra) (MvPolynomial.X k) =
              MvPolynomial.X k := Proj.gradedMap_X R ℂ k
          have hmk2 : HomogeneousLocalization.Away.mk 𝒜 hxr'_mem 1
              ((@Proj.gradedMap (Fin (5 + 1)) R _ ℂ _ aR.toAlgebra) (MvPolynomial.X k))
              ((@Proj.gradedMap (Fin (5 + 1)) R _ ℂ _ aR.toAlgebra).map_mem
                (by simpa only [smul_eq_mul, mul_one] using hX_memU k)) =
              HomogeneousLocalization.Away.mk 𝒜 hxr'_mem 1
                (MvPolynomial.X k) (by simpa only [smul_eq_mul, mul_one] using hX_mem k) := by
            rw [HomogeneousLocalization.ext_iff_val]
            simp [HomogeneousLocalization.Away.val_mk, hgrX]
          rw [hmk2, hevalAwayC'_mk 1 (MvPolynomial.X k) (hX_mem k)]
          simp
    rw [hzPt_eq]
    -- Step 3d: `zPt ∈ Set.range i ↔ MvPolynomial.eval v F = 0`.
    have hI : Ideal.IsHomogeneous 𝒜 (Ideal.span {F}) := by
      apply Ideal.homogeneous_span 𝒜 {F}
      intro x hx
      rcases hx with rfl
      exact ⟨3, hhom⟩
    let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
    let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 (Ideal.span {F})
    let : GradedRing ℬ :=
      TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 (Ideal.span {F}) hI
    let fGr : 𝒜 →+*ᵍ ℬ :=
      { toRingHom := q.toRingHom
        map_mem := fun {d x} hx => TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) hx }
    have hfIrr : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map fGr := by
      show (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ ((HomogeneousIdeal.irrelevant 𝒜).map fGr).toIdeal
      rw [HomogeneousIdeal.toIdeal_irrelevant_le]
      intro d hd y hy
      obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 (Ideal.span {F})).1 hy
      exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd hx)
    have hinc_eq : cubicHypersurfaceInclusion F hF hhom = Proj.map fGr hfIrr := rfl
    constructor
    · rintro ⟨x, hx⟩
      let xL : Spec (.of ℂ) ⟶ Proj ℬ := x.left
      have hxleft : xL ≫ Proj.map fGr hfIrr = zC := congrArg (·.left) hx
      have hmem_x : xL (IsLocalRing.closedPoint ℂ) ∈
          Proj.basicOpen ℬ (fGr (MvPolynomial.X r)) := by
        rw [← Proj.map_preimage_basicOpen fGr hfIrr (MvPolynomial.X r)]
        change (xL ≫ Proj.map fGr hfIrr) (IsLocalRing.closedPoint ℂ) ∈
          Proj.basicOpen 𝒜 (MvPolynomial.X r)
        rw [hxleft, ← Proj.opensRange_awayι 𝒜 (MvPolynomial.X r) (hX_mem r) zero_lt_one]
        exact ⟨Spec.map (CommRingCat.ofHom evalAwayC) (IsLocalRing.closedPoint ℂ), rfl⟩
      let awayB := Proj.awayι ℬ (fGr (MvPolynomial.X r)) (fGr.map_mem (hX_mem r)) zero_lt_one
      have : IsOpenImmersion awayB := Proj.instIsOpenImmersionAwayι _ _ _ _
      have hRangeX : Set.range xL ⊆ Set.range awayB := by
        change Set.range xL ⊆ awayB.opensRange
        dsimp only [awayB]
        rw [Proj.opensRange_awayι]
        rintro _ ⟨pt, rfl⟩
        obtain rfl := Subsingleton.elim pt (IsLocalRing.closedPoint ℂ)
        exact hmem_x
      let l : Spec (.of ℂ) ⟶
          Spec (.of (HomogeneousLocalization.Away ℬ (fGr (MvPolynomial.X r)))) :=
        IsOpenImmersion.lift awayB xL hRangeX
      have hl_fac : l ≫ awayB = xL := IsOpenImmersion.lift_fac awayB xL hRangeX
      have hcomp_spec : Spec.map (Spec.preimage l) ≫
          Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map fGr (MvPolynomial.X r))) =
          Spec.map (CommRingCat.ofHom evalAwayC) := by
        have h1 : (l ≫ awayB) ≫ Proj.map fGr hfIrr = zC := by rw [hl_fac, hxleft]
        rw [Category.assoc, Proj.awayι_comp_map fGr hfIrr zero_lt_one (MvPolynomial.X r)
          (hX_mem r), ← Category.assoc] at h1
        have : IsOpenImmersion (Proj.awayι 𝒜 (MvPolynomial.X r) (hX_mem r) zero_lt_one) :=
          Proj.instIsOpenImmersionAwayι _ _ _ _
        have h2 := cancel_mono (Proj.awayι 𝒜 (MvPolynomial.X r) (hX_mem r) zero_lt_one) |>.mp h1
        simpa [Spec.map_preimage] using h2
      have hcomp_ring : (Spec.preimage l).hom.comp
          (HomogeneousLocalization.Away.map fGr (MvPolynomial.X r)) = evalAwayC := by
        have h3 := congrArg (fun m => (Spec.preimage m).hom) hcomp_spec
        simpa [← Spec.map_comp, Spec.preimage_map] using h3
      have hFmk := congrArg (fun g => g (HomogeneousLocalization.Away.mk 𝒜
        (hX_mem r) 3 F (by simpa only [smul_eq_mul, mul_one] using hhom))) hcomp_ring
      rw [hevalAwayC_mk 3 F hhom] at hFmk
      have hmap0 : HomogeneousLocalization.Away.map fGr (MvPolynomial.X r)
          (HomogeneousLocalization.Away.mk 𝒜 (hX_mem r) 3 F
            (by simpa only [smul_eq_mul, mul_one] using hhom)) = 0 := by
        rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.ext_iff_val]
        have hfF : fGr F = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        simp only [HomogeneousLocalization.Away.val_mk, hfF, HomogeneousLocalization.val_zero]
        exact Localization.mk_zero _
      rw [RingHom.comp_apply, hmap0, map_zero] at hFmk
      exact (mul_eq_zero.mp hFmk.symm).resolve_right (pow_ne_zero 3 (inv_ne_zero hvr))
    · intro hFv
      have hker : Ideal.span {F} ≤ RingHom.ker (MvPolynomial.eval v) := by
        rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
        exact hFv
      let ψ : MvPolynomial (Fin (5 + 1)) ℂ ⧸ Ideal.span {F} →+* ℂ :=
        Ideal.Quotient.lift (Ideal.span {F}) (MvPolynomial.eval v) (fun p hp => hker hp)
      have hψ_comp : ψ.comp fGr.toRingHom = MvPolynomial.eval v :=
        RingHom.ext fun _ => rfl
      have hψ_xr : ψ (fGr (MvPolynomial.X r)) = v r := by
        simpa using DFunLike.congr_fun hψ_comp (MvPolynomial.X r)
      let evalAwayB : HomogeneousLocalization.Away ℬ (fGr (MvPolynomial.X r)) →+* ℂ :=
        (IsLocalization.Away.lift
          (S := Localization.Away (fGr (MvPolynomial.X r)))
          (fGr (MvPolynomial.X r))
          (show IsUnit (ψ (fGr (MvPolynomial.X r))) by
            rw [hψ_xr]; exact isUnit_iff_ne_zero.mpr hvr)).comp
          (algebraMap (HomogeneousLocalization.Away ℬ (fGr (MvPolynomial.X r)))
            (Localization.Away (fGr (MvPolynomial.X r))))
      have heval_comp : evalAwayB.comp (HomogeneousLocalization.Away.map fGr (MvPolynomial.X r)) =
          evalAwayC := by
        ext z
        obtain ⟨d, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 (hX_mem r) z
        have hp' : p ∈ 𝒜 d := by simpa only [smul_eq_mul, mul_one] using hp
        rw [RingHom.comp_apply, HomogeneousLocalization.Away.map_mk fGr (MvPolynomial.X r)
          (hX_mem r) d p hp, hevalAwayC_mk d p hp']
        simp only [evalAwayB, RingHom.coe_comp, Function.comp_apply]
        change (Localization.awayLift ψ (fGr (MvPolynomial.X r)) _)
          (Localization.mk (fGr p) ⟨fGr (MvPolynomial.X r) ^ d, ⟨d, rfl⟩⟩) = _
        rw [Localization.awayLift_mk ψ (fGr (MvPolynomial.X r)) (fGr p) (v r)⁻¹
          (by rw [hψ_xr]; exact mul_inv_cancel₀ hvr)]
        have hψp : ψ (fGr p) = MvPolynomial.eval v p := DFunLike.congr_fun hψ_comp p
        rw [hψp]
      let xLeft : Spec (.of ℂ) ⟶ Proj ℬ :=
        Spec.map (CommRingCat.ofHom evalAwayB) ≫
          Proj.awayι ℬ (fGr (MvPolynomial.X r)) (fGr.map_mem (hX_mem r)) zero_lt_one
      have hx_comp : xLeft ≫ cubicHypersurfaceInclusion F hF hhom = zC := by
        rw [hinc_eq]
        dsimp only [xLeft, zC]
        rw [Category.assoc, Proj.awayι_comp_map fGr hfIrr zero_lt_one (MvPolynomial.X r)
          (hX_mem r), ← Category.assoc, ← Spec.map_comp]
        congr 1
        congr 1
        exact CommRingCat.hom_ext heval_comp
      have hx_over : xLeft ≫ («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom =
          𝟙 (Spec (.of ℂ)) := by
        rw [cubicHypersurface_structureMap_eq F hF hhom,
          scheme_hypersurface_subscheme_ι_eq_proj_map, ← Category.assoc]
        have hx_proj : xLeft ≫ Proj.map fGr hfIrr = zC :=
          (congrArg (fun g => xLeft ≫ g) hinc_eq).symm.trans hx_comp
        exact (congrArg (fun g => g ≫ Proj.toSpecCoeff 𝒜) hx_proj).trans hzC_over
      refine ⟨Over.homMk xLeft hx_over, ?_⟩
      exact Over.OverMorphism.ext hx_comp
  obtain ⟨hP, hP_range⟩ := hP5_homeo
  refine ⟨S, j, hS, ?_, ?_⟩
  · -- Step 4: Topological pair isomorphism.
    let eS : ℙ ℂ (Fin (5 + 1) → ℂ) ≃ₜ S := hφ_closed.isEmbedding.toHomeomorph
    let eFst : P5 ≃ₜ S := hP.trans eS
    let B : Set S := {x : S | (x : ℙ ℂ (Fin (55 + 1) → ℂ)) ∉ Projectivization.affineOpen j}
    have hRangeEq : eFst '' Set.range i = B := by
      ext ⟨y, hy⟩
      obtain ⟨p, rfl⟩ := hy
      induction p using Projectivization.ind with | h v hv =>
      constructor
      · rintro ⟨z, hz, hze⟩
        have hpz : hP z = Projectivization.mk ℂ v hv :=
          hφ_closed.injective (congrArg Subtype.val hze)
        have hz' : hP.symm (Projectivization.mk ℂ v hv) ∈ Set.range i := by
          simpa [← hpz] using hz
        exact (hφ_notMem v hv).mpr ((hP_range v hv).mp hz')
      · intro hB
        have hz : hP.symm (Projectivization.mk ℂ v hv) ∈ Set.range i :=
          (hP_range v hv).mpr ((hφ_notMem v hv).mp hB)
        refine ⟨hP.symm (Projectivization.mk ℂ v hv), hz, ?_⟩
        ext
        change φ (hP (hP.symm (Projectivization.mk ℂ v hv))) = φ (Projectivization.mk ℂ v hv)
        rw [hP.apply_symm_apply]
    let eSnd : X ≃ₜ B :=
      (hi.toHomeomorph).trans ((eFst.image (Set.range i)).trans (Homeomorph.setCongr hRangeEq))
    have heSnd_val : ∀ x : X, (eSnd x : S) = eFst (i x) := fun _ => rfl
    refine ⟨{
      hom := TopPair.ofHom (TopCat.ofHom ⟨eFst, eFst.continuous⟩)
        (TopCat.ofHom ⟨eSnd, eSnd.continuous⟩) (by
          ext x
          exact heSnd_val x)
      inv := TopPair.ofHom (TopCat.ofHom ⟨eFst.symm, eFst.symm.continuous⟩)
        (TopCat.ofHom ⟨eSnd.symm, eSnd.symm.continuous⟩) (by
          ext y
          apply eFst.injective
          have h := heSnd_val (eSnd.symm (y : B))
          have h2 : (eSnd (eSnd.symm (y : B)) : S) = (y : B).val :=
            congrArg Subtype.val (eSnd.apply_symm_apply (y : B))
          change eFst (i (eSnd.symm (y : B))) = eFst (eFst.symm (y : B).val)
          rw [eFst.apply_symm_apply, ← h, h2])
      hom_inv_id := by
        apply MorphismProperty.Arrow.Hom.ext
        · ext x; exact eSnd.symm_apply_apply x
        · ext x; exact eFst.symm_apply_apply x
      inv_hom_id := by
        apply MorphismProperty.Arrow.Hom.ext
        · ext x; exact eSnd.apply_symm_apply x
        · ext x; exact eFst.apply_symm_apply x }⟩
  · -- Step 5: Complex 5-manifold structure on the affine part `A`.
    dsimp only
    let _ : TopologicalSpace (ℙ ℂ (Fin (5 + 1) → ℂ)) := Projectivization.instTopologicalSpace
    let _ : TopologicalSpace (ℙ ℂ (Fin (55 + 1) → ℂ)) := Projectivization.instTopologicalSpace
    let A : Set (Fin 55 → ℂ) :=
      Projectivization.affineChart j '' (S ∩ Projectivization.affineOpen j)
    let U : TopologicalSpace.Opens (ℙ ℂ (Fin (5 + 1) → ℂ)) :=
      ⟨φ ⁻¹' Projectivization.affineOpen j,
        (Projectivization.isOpen_affineOpen j).preimage hφ_closed.continuous⟩
    have hImg : S ∩ Projectivization.affineOpen j = φ '' (U : Set _) := by
      ext y
      simp only [S, U, Set.mem_inter_iff, Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨⟨x, rfl⟩, hy⟩; exact ⟨x, hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, rfl⟩, hx⟩
    let eUA : U ≃ₜ A :=
      ((hφ_closed.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph.trans
        (Homeomorph.setCongr (by rw [Set.range_comp, Subtype.range_coe, ← hImg]))).trans
        (Projectivization.interAffineOpenHomeomorph rfl)
    have heUA_val : ∀ u : U, (eUA u : Fin 55 → ℂ) = Projectivization.affineChart j (φ u.1) := by
      intro u
      change ((Projectivization.interAffineOpenHomeomorph (i := j) rfl)
        (((hφ_closed.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph.trans
          (Homeomorph.setCongr _)) u) : Fin 55 → ℂ) = Projectivization.affineChart j (φ u.1)
      rw [Projectivization.coe_interAffineOpenHomeomorph_apply]
      rfl
    refine ⟨eUA.symm.pullbackChartedSpace, ?_, ?_, ?_⟩
    · exact eUA.symm.pullback_isManifold 𝓘(ℂ, Fin 5 → ℂ) ∞
    · let _ := eUA.symm.pullbackChartedSpace (H := Fin 5 → ℂ)
      have hg_val : (Subtype.val : A → Fin 55 → ℂ) =
          (Projectivization.affineChart j ∘ φ ∘ Subtype.val) ∘ (eUA.symm : A → U) := by
        ext1 b
        rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, ← heUA_val,
          Homeomorph.apply_symm_apply]
      rw [hg_val, eUA.symm.contMDiff_comp_pullbackChartedSpace_iff]
      exact (Projectivization.contMDiffOn_affineChart j ∞).comp_contMDiff
        ((Projectivization.contMDiff_map_comp_veronese L.toLinearMap L.injective ∞).comp
          contMDiff_subtypeVal) (fun u => u.2)
    · let _ := eUA.symm.pullbackChartedSpace (H := Fin 5 → ℂ)
      have _ : IsManifold 𝓘(ℂ, Fin 5 → ℂ) ∞ A :=
        eUA.symm.pullback_isManifold 𝓘(ℂ, Fin 5 → ℂ) ∞
      have hg_val : (Subtype.val : A → Fin 55 → ℂ) =
          (Projectivization.affineChart j ∘ φ ∘ Subtype.val) ∘ (eUA.symm : A → U) := by
        ext1 b
        rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, ← heUA_val,
          Homeomorph.apply_symm_apply]
      have himm : Manifold.IsImmersion 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, Fin 55 → ℂ) ∞
          (Subtype.val : A → Fin 55 → ℂ) := by
        rw [hg_val]
        refine eUA.symm.isImmersion_comp_pullbackChartedSpace_iff.2 ?_
        refine TauCeti.isImmersion_isLocalDiffeomorphAt_comp (fun x => ?_) ?_
        · rw [← Projectivization.coe_affineOpenPartialHomeomorph]
          exact (Projectivization.affineOpenPartialHomeomorph j).isLocalDiffeomorphAt_of_mem_maximalAtlas
            (IsManifold.subset_maximalAtlas (I := 𝓘(ℂ, Fin 55 → ℂ)) (n := ∞)
              (Projectivization.affineOpenPartialHomeomorph_mem_atlas j))
            (by
              have hx : φ x.1 ∈ Projectivization.affineOpen j := x.property
              simpa using hx)
        · exact TauCeti.isImmersion_comp_isLocalDiffeomorph
            TauCeti.isLocalDiffeomorph_subtype_val
            (Projectivization.isImmersion_map_comp_veronese (by norm_num)
              L.toLinearMap L.injective (by simp))
      exact fun a => himm.mfderiv_injective (by simp) a

end HodgeAtoms
