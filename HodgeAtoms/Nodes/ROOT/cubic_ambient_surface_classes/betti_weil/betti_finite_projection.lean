module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_divisor_axiom
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree
public import StacksFrontier.AlgebraicGeometry.WeilDeRham.TraceAxiomAlgClosed
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.hyperplane_degree_const
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.zero_cycle_degree_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization.fixed_center_degree_two_specialization.center_path_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.cap_pow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.intersection_cup_pairing.cap_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.inclusion_gysin_equivariance
import HodgeAtoms.Nodes.change.f9c2b36de02e2b3dd7b0ea71.borel_projection_formula
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
import StacksFrontier.AlgebraicGeometry.Properties.NormalConnectedIntegral
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity
import StacksFrontier.AlgebraicGeometry.WeilDeRham.FiniteProjectionToProjectiveSpace
import StacksFrontier.AlgebraicGeometry.WeilDeRham.ProjectiveSpacePointClass
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.AlgebraicTopology.Singular.Reduced

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DirectSum MonoidalCategory
open Stacks.WeilCohomology Stacks.WeilCohomology.SmoothProjectiveScheme
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

namespace HodgeAtoms.BettiWeil

/-- For a smooth projective integral complex variety `X` of dimension `d`, Kronecker pairing
against the rational fundamental class `[X]_ℚ` is a bijection `H^{2d}(X(ℂ); ℚ) ≃ ℚ`. -/
theorem kronecker_fundamentalClass_bijective
    (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (d : ℕ)
    [AlgebraicGeometry.IsIntegral X.obj.left] [SmoothOfRelativeDimension d X.obj.hom]
    [AlgebraicGeometry.IsProjective X.obj.hom] :
    Function.Bijective fun α : bettiNatPiece X (2 * d) =>
      ((bettiSpace X).singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ)
        ℚ (2 * d) α).hom (HodgeAtoms.rationalFundamentalClass d X.obj) := by
  have : Smooth X.obj.hom := X.property.1
  have : T2Space (ComplexPoint X.obj) := IsProjective.complexPoint_t2Space
  have : CompactSpace (ComplexPoint X.obj) := IsProjective.complexPoint_compactSpace
  have : ConnectedSpace X.obj.left := IrreducibleSpace.connectedSpace X.obj.left
  have hPC : PathConnectedSpace (ComplexPoint X.obj) :=
    HodgeAtoms.smoothConnectedProjectiveComplexPointsPathConnected X.obj
  let x₀ : ComplexPoint X.obj := hPC.nonempty.some
  let hCX := HodgeAtoms.complexChartTauOrientation d (ComplexPoint X.obj)
  let : ChartedSpace (Fin (2 * d) → ℝ) (ComplexPoint X.obj) := Classical.choose hCX
  let oX := Classical.choose (Classical.choose_spec hCX)
  have hcapBij := HodgeAtoms.tauCap_capFundamentalClass_bijective (K := ℚ)
    (M := ComplexPoint X.obj) (2 * d) 0 rfl oX
  have hεIso : IsIso ((bettiSpace X).singularHomology₀ε (ModuleCat.of ℚ ℚ)) :=
    ⟨⟨TauCeti.singularHomology₀Section (X := bettiSpace X) (ModuleCat.of ℚ ℚ) x₀,
      TauCeti.singularHomology₀ε_singularHomology₀Section (X := bettiSpace X) (R := ModuleCat.of ℚ ℚ) x₀,
      TauCeti.singularHomology₀Section_singularHomology₀ε (X := bettiSpace X) (R := ModuleCat.of ℚ ℚ) x₀⟩⟩
  have hεBij := ConcreteCategory.bijective_of_isIso
    ((bettiSpace X).singularHomology₀ε (ModuleCat.of ℚ ℚ))
  have hcomp : (fun α : bettiNatPiece X (2 * d) =>
      ((bettiSpace X).singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ)
        ℚ (2 * d) α).hom (HodgeAtoms.rationalFundamentalClass d X.obj)) =
      ((bettiSpace X).singularHomology₀ε (ModuleCat.of ℚ ℚ)).hom ∘
        (fun α : bettiNatPiece X (2 * d) =>
          ((bettiSpace X).singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
            (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom (2 * d) 0 (2 * d) rfl α).hom
            (HodgeAtoms.coefficientFundamentalClass ℚ (2 * d) (ComplexPoint X.obj) oX)) := by
    funext α
    dsimp only [Function.comp_apply]
    rw [← HodgeAtoms.rationalFundamentalClass_eq_coeff d X.obj]
    have hu : (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv = (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).inv :=
      unitors_inv_equal
    have hμ : (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom = (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom :=
      unitors_equal
    rw [hu, hμ]
    have hK := TopCat.singularCap_comp_singularHomology₀ε (bettiSpace X) ℚ (2 * d) rfl α
    exact (congrArg (fun φ : _ ⟶ 𝟙_ (ModuleCat.{0} ℚ) =>
      φ.hom (HodgeAtoms.rationalFundamentalClass d X.obj)) hK).symm
  rw [hcomp]
  exact hεBij.comp hcapBij

/-- On a smooth projective integral complex variety `X` of dimension `d`, two `ℚ`-linear
functionals on `H^{2d}(X(ℂ); ℚ)` that agree on a class with nonzero Kronecker pairing against
`[X]_ℚ` are equal. -/
theorem kronecker_eq_of_eval_ne_zero
    (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (d : ℕ)
    [AlgebraicGeometry.IsIntegral X.obj.left] [SmoothOfRelativeDimension d X.obj.hom]
    [AlgebraicGeometry.IsProjective X.obj.hom]
    (φ ψ : bettiNatPiece X (2 * d) →ₗ[ℚ] ℚ) (v : bettiNatPiece X (2 * d))
    (hv : ((bettiSpace X).singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ)
      ℚ (2 * d) v).hom (HodgeAtoms.rationalFundamentalClass d X.obj) ≠ 0)
    (heq : φ v = ψ v) : φ = ψ := by
  have hbij := kronecker_fundamentalClass_bijective X d
  let K : bettiNatPiece X (2 * d) →ₗ[ℚ] ℚ :=
    { toFun := fun α => ((bettiSpace X).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ (2 * d) α).hom (HodgeAtoms.rationalFundamentalClass d X.obj)
      map_add' := fun a b => by
        rw [map_add, ModuleCat.hom_add, LinearMap.add_apply]
      map_smul' := fun r a => by
        rw [map_smul, ModuleCat.hom_smul, LinearMap.smul_apply, RingHom.id_apply] }
  ext α
  set c : ℚ := K α / K v
  have hdiff : K (α - c • v) = 0 := by
    dsimp only [c]
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (show K v ≠ 0 from hv), sub_self]
  have hα : α = c • v := by
    have h0 : α - c • v = 0 := hbij.1 (hdiff.trans (map_zero K).symm)
    exact sub_eq_zero.mp h0
  rw [hα, map_smul, map_smul, heq]

/-- For an invertible sheaf `L` on a smooth projective integral complex variety `X` of dimension
`d`, the Kronecker pairing of `c₁(L)^d` with `[X]_ℚ` equals the Stacks self-intersection number
`(L^d · X)`. -/
theorem kronecker_c1_pow_eq_selfIntersectionNumber
    (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (d : ℕ)
    [AlgebraicGeometry.IsIntegral X.obj.left] [SmoothOfRelativeDimension d X.obj.hom]
    [AlgebraicGeometry.IsProjective X.obj.hom]
    (L : X.obj.left.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible X.obj.left.presheaf
      X.obj.left.ringCatSheaf.property L) :
    have hdim : topologicalKrullDim X.obj.left = (d : WithBot ℕ∞) :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension X.obj.hom
    have : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.obj.left.presheaf
        X.obj.left.ringCatSheaf.property L :=
      (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
        X.obj.left.presheaf X.obj.left.ringCatSheaf.property L).1 hL
    ((bettiSpace X).singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ)
      ℚ (2 * d)
      ((HodgeAtoms.singularCohomologyCupPower (bettiSpace X) (bettiC1OfSheaf X L hL)).1 d)).hom
      (HodgeAtoms.rationalFundamentalClass d X.obj) =
      (Stacks.AlgebraicGeometry.selfIntersectionNumber ℂ X.obj.hom (𝟙 X.obj.left) d hdim.le L : ℚ) := by
  classical
  have : Smooth X.obj.hom := X.property.1
  have : AlgebraicGeometry.IsProjective X.obj.hom := bettiIsProjective X
  have : LocallyOfFiniteType (X.obj.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.obj.hom)
  have : IsLocallyNoetherian X.obj.left := inferInstance
  have : IsProper (X.obj.left ↘ Spec (CommRingCat.of ℂ)) := inferInstanceAs (IsProper X.obj.hom)
  have : IsSeparated X.obj.hom := inferInstance
  have hSepX : X.obj.left.IsSeparated :=
    ⟨by rw [show terminal.from X.obj.left = X.obj.hom ≫ terminal.from _ from
      terminal.hom_ext _ _]; infer_instance⟩
  have : T2Space (ComplexPoint X.obj) := IsProjective.complexPoint_t2Space
  have : SecondCountableTopology (ComplexPoint X.obj) :=
    generalAnalyticLineBundle_finite_type_second_countable X.obj
  have hdim : topologicalKrullDim X.obj.left = (d : WithBot ℕ∞) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension X.obj.hom
  have hL_ag : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.obj.left.presheaf
      X.obj.left.ringCatSheaf.property L :=
    (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
      X.obj.left.presheaf X.obj.left.ringCatSheaf.property L).1 hL
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.obj.left.presheaf
      X.obj.left.ringCatSheaf.property L := hL_ag
  have hLtau_inv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.obj.left L :=
    toTauCetiInvertible_obj L hL ▸ (toTauCetiInvertible L hL).property
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.obj.left L := hLtau_inv
  let Ltau : InvertibleSheaf X.obj.left := ⟨L, hLtau_inv⟩
  have hLtau_eq : toTauCetiInvertible L hL = Ltau :=
    ObjectProperty.FullSubcategory.ext (toTauCetiInvertible_obj L hL)
  have hc1_eq : bettiC1OfSheaf X L hL =
      HodgeAtoms.rationalAlgebraicLineBundleFirstChernClass X.obj hSepX Ltau := by
    rw [bettiC1OfSheaf_eq X L hL hSepX, hLtau_eq]
  have hgen : genericPoint X.obj.left ∈ pointsOfDimension X.obj.left (d : ℤ) :=
    HodgeAtoms.genericPoint_mem_pointsOfDimension_of_smooth X.obj d
  let γ0 : cyclesOfDimension X.obj.left ((0 + d : ℕ) : ℤ) :=
    ⟨Function.locallyFinsuppWithin.single (genericPoint X.obj.left) (1 : ℤ),
      HodgeAtoms.Chow.single_mem_cyclesOfDimension (by simpa only [zero_add] using hgen)⟩
  let T := bettiSpace X
  let one := T.singularCohomologyZeroOne (k := ℚ)
  have hK := HodgeAtoms.ChernPairing.kronecker_cup_chernCapPow X.obj d hSepX Ltau d 0 one
    (cycleClass γ0)
  let z0 : ChowGroup X.obj.left 0 :=
    HodgeAtoms.ChernOperators.chernCapPow ℂ L d 0
      (Eq.mp (congrArg (ChowGroup X.obj.left) (show ((0 + d : ℕ) : ℤ) = (0 : ℤ) + d by omega))
        (cycleClass γ0))
  have hdeg : (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 0
      one).hom (projectiveCycleClass X.obj 0 ((1 : ℚ) ⊗ₜ[ℤ] z0)) =
      (HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ X.obj.left).2 ((1 : ℚ) ⊗ₜ[ℤ] z0) := by
    apply (algebraMap ℚ ℂ).injective
    rw [← HodgeAtoms.ChernPairing.changeQC_mixedKronecker T 0,
      HodgeAtoms.ChernPairing.changeQC_zeroOne,
      HodgeAtoms.zero_cycle_degree_trace X.obj ((1 : ℚ) ⊗ₜ[ℤ] z0)]
  have hstep1 : ((bettiSpace X).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ (2 * d)
        ((HodgeAtoms.singularCohomologyCupPower (bettiSpace X) (bettiC1OfSheaf X L hL)).1 d)).hom
        (HodgeAtoms.rationalFundamentalClass d X.obj) =
      ((HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ X.obj.left).1 z0 : ℚ) := by
    rw [hc1_eq]
    have hFund : projectiveCycleClass X.obj (d : ℤ)
        ((1 : ℚ) ⊗ₜ[ℤ] cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint X.obj.left) (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hgen⟩) =
        HodgeAtoms.rationalFundamentalClass d X.obj := by
      have h1 := HodgeAtoms.integralCycleClass_genericPoint X.obj d hgen
      rwa [HodgeAtoms.integralCycleClass_apply] at h1
    have hK' : (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ (2 * d)
        ((HodgeAtoms.singularCohomologyCupPower T
          (HodgeAtoms.rationalAlgebraicLineBundleFirstChernClass X.obj hSepX Ltau)).1 d)).hom
        (HodgeAtoms.rationalFundamentalClass d X.obj) =
        (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 0 one).hom
          (projectiveCycleClass X.obj 0 ((1 : ℚ) ⊗ₜ[ℤ] z0)) := by
      have h0d : (0 + d : ℕ) = d := zero_add d
      have hK_d : (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ (2 * d)
          (T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
            (2 * d) (2 * 0) (2 * d) (by omega)
            ((HodgeAtoms.singularCohomologyCupPower T
              (HodgeAtoms.rationalAlgebraicLineBundleFirstChernClass X.obj hSepX Ltau)).1 d) one)).hom
          (projectiveCycleClass X.obj (d : ℤ)
            ((1 : ℚ) ⊗ₜ[ℤ] cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint X.obj.left) (1 : ℤ),
              HodgeAtoms.Chow.single_mem_cyclesOfDimension hgen⟩)) =
          (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 0 one).hom
            (projectiveCycleClass X.obj 0 ((1 : ℚ) ⊗ₜ[ℤ] z0)) := by
        have hgen_cast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (hm1 : m₁ = d)
            (α₁ : ChowGroup X.obj.left (m₁ : ℤ)) (α₂ : ChowGroup X.obj.left (m₂ : ℤ))
            (hα : HEq α₁ α₂)
            (u : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * d)),
            (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ (2 * m₁)
              (T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
                (2 * d) (2 * 0) (2 * m₁) (by omega) u one)).hom
              (projectiveCycleClass X.obj (m₁ : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] α₁)) =
            (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ (2 * m₂)
              (T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
                (2 * d) (2 * 0) (2 * m₂) (by omega) u one)).hom
              (projectiveCycleClass X.obj (m₂ : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] α₂)) := by
          rintro m₁ _ rfl _ α₁ _ rfl u; rfl
        have hheq : HEq (cycleClass γ0)
            (cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint X.obj.left) (1 : ℤ),
              HodgeAtoms.Chow.single_mem_cyclesOfDimension hgen⟩) := by
          have : ∀ (a b : ℤ) (hab : a = b) (c₁ : cyclesOfDimension X.obj.left a)
              (c₂ : cyclesOfDimension X.obj.left b),
              (c₁ : AlgebraicCycle X.obj.left ℤ) = (c₂ : AlgebraicCycle X.obj.left ℤ) →
              HEq (cycleClass c₁) (cycleClass c₂) := by
            rintro a _ rfl c₁ c₂ h; cases Subtype.ext h; rfl
          exact this _ _ (by omega) _ _ rfl
        rw [← hgen_cast (0 + d) d h0d h0d _ _ hheq]
        exact hK
      have hone : T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
          (2 * d) (2 * 0) (2 * d) (by omega)
          ((HodgeAtoms.singularCohomologyCupPower T
            (HodgeAtoms.rationalAlgebraicLineBundleFirstChernClass X.obj hSepX Ltau)).1 d) one =
          (HodgeAtoms.singularCohomologyCupPower T
            (HodgeAtoms.rationalAlgebraicLineBundleFirstChernClass X.obj hSepX Ltau)).1 d :=
        T.singularCup_singularCohomologyZeroOne_right (by omega) _
      rw [hone, hFund] at hK_d
      exact hK_d
    exact hK'.trans (hdeg.trans (HodgeAtoms.properDegreeOfZeroCycles_snd_one_tmul ℂ X.obj.left z0))
  rw [hstep1]
  congr 1
  -- Match `(properDegreeOfZeroCycles ℂ X.obj.left).1 z0` with `selfIntersectionNumber`
  have hmap : HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv (X.obj.left ↘ Spec (CommRingCat.of ℂ)) (d : ℤ)
      (Eq.mp (congrArg (ChowGroup X.obj.left) (show ((0 + d : ℕ) : ℤ) = (d : ℤ) by omega))
        (cycleClass γ0)) =
      QuotientAddGroup.mk' (Stacks.Chow.rationalEquivalences (Stacks.Chow.fieldChowSituation ℂ)
        (X.obj.left ↘ Spec (CommRingCat.of ℂ)) d)
        (Stacks.Chow.cycleAssociatedToClosedSubscheme (Stacks.Chow.fieldChowSituation ℂ)
          (X.obj.left ↘ Spec (CommRingCat.of ℂ)) (𝟙 X.obj.left) d) := by
    have hγ0 : Eq.mp (congrArg (ChowGroup X.obj.left) (show ((0 + d : ℕ) : ℤ) = (d : ℤ) by omega))
        (cycleClass γ0) =
        cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint X.obj.left) (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hgen⟩ := by
      have : ∀ (a b : ℤ) (h : a = b) (c : cyclesOfDimension X.obj.left a),
          Eq.mp (congrArg (ChowGroup X.obj.left) h) (cycleClass c) =
            cycleClass ⟨(c : AlgebraicCycle X.obj.left ℤ), h ▸ c.property⟩ := by
        rintro a _ rfl c; rfl
      exact (this _ _ (by omega) γ0).trans (congrArg cycleClass (Subtype.ext rfl))
    rw [hγ0]
    exact HodgeAtoms.tauCeti_chowEquiv_genericPoint (k := ℂ) (X := X.obj.left) d hgen
  have hcap := HodgeAtoms.capDegree_tauCeti_chowEquiv (k := ℂ) (X := X.obj.left) L d
    (Eq.mp (congrArg (ChowGroup X.obj.left) (show ((0 + d : ℕ) : ℤ) = (d : ℤ) by omega))
      (cycleClass γ0))
  rw [hmap] at hcap
  change (HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ X.obj.left).1 z0 =
    Stacks.AlgebraicGeometry.intersectionNumber ℂ X.obj.hom (𝟙 X.obj.left) d hdim.le (fun _ => L)
  rw [Stacks.AlgebraicGeometry.intersectionNumber_eq_chowDegree_iteratedFirstChernCap
    ℂ X.obj.hom (𝟙 X.obj.left) d hdim (fun _ => L)]
  change (HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ X.obj.left).1 z0 =
    Stacks.AlgebraicGeometry.capDegree ℂ (X.obj.left ↘ Spec (CommRingCat.of ℂ)) (fun _ => L)
      (QuotientAddGroup.mk' (Stacks.Chow.rationalEquivalences (Stacks.Chow.fieldChowSituation ℂ)
        (X.obj.left ↘ Spec (CommRingCat.of ℂ)) d)
        (Stacks.Chow.cycleAssociatedToClosedSubscheme (Stacks.Chow.fieldChowSituation ℂ)
          (X.obj.left ↘ Spec (CommRingCat.of ℂ)) (𝟙 X.obj.left) d))
  rw [hcap]
  congr 1
  have hcast : Eq.mp (congrArg (ChowGroup X.obj.left) (zero_add ((d : ℕ) : ℤ)).symm)
      (Eq.mp (congrArg (ChowGroup X.obj.left) (show ((0 + d : ℕ) : ℤ) = (d : ℤ) by omega))
        (cycleClass γ0)) =
      Eq.mp (congrArg (ChowGroup X.obj.left) (show ((0 + d : ℕ) : ℤ) = (0 : ℤ) + d by omega))
        (cycleClass γ0) := by
    have : ∀ (a b c : ℤ) (h1 : a = b) (h2 : b = c) (h3 : a = c) (x : ChowGroup X.obj.left a),
        Eq.mp (congrArg (ChowGroup X.obj.left) h2) (Eq.mp (congrArg (ChowGroup X.obj.left) h1) x) =
          Eq.mp (congrArg (ChowGroup X.obj.left) h3) x := by
      rintro a _ _ rfl rfl _ x; rfl
    exact this ((0 + d : ℕ) : ℤ) (d : ℤ) ((0 : ℤ) + d)
      (show ((0 + d : ℕ) : ℤ) = (d : ℤ) by omega)
      (zero_add ((d : ℕ) : ℤ)).symm
      (show ((0 + d : ℕ) : ℤ) = (0 : ℤ) + d by omega)
      (cycleClass γ0)
  rw [hcast]

/-- **(FIN)** for rational Betti cohomology: every irreducible smooth projective complex variety
`X` of relative dimension `d` admits a morphism `f : X ⟶ ℙ^d_ℂ` whose pullback is injective on
`H^{2d}(ℙ^d_ℂ; ℚ)`. -/
theorem betti_finiteProjectionInjective :
    Stacks.WeilDeRham.FiniteProjectionInjective bettiFirstChernClassData := by
  classical
  intro X d hIrr hd
  have : IrreducibleSpace X.obj.left := hIrr
  have : ConnectedSpace X.obj.left := IrreducibleSpace.connectedSpace X.obj.left
  have : Smooth X.obj.hom := X.property.1
  have : AlgebraicGeometry.IsProjective X.obj.hom := bettiIsProjective X
  have : AlgebraicGeometry.IsIntegral X.obj.left :=
    Stacks.AlgebraicGeometry.isIntegral_of_smooth_of_connectedSpace X.obj.hom
  have hdimX : topologicalKrullDim X.obj.left = (d : WithBot ℕ∞) :=
    Stacks.AlgebraicGeometry.topologicalKrullDim_eq_of_relativeDimension X.obj.hom hd
  have : SmoothOfRelativeDimension d X.obj.hom :=
    TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq X.obj.hom hdimX
  obtain ⟨f₀, hf₀, hfin, _, _, _, _⟩ :=
    Stacks.WeilDeRham.exists_isFinite_syntomic_toProjectiveSpace_of_relativeDimension
      X.obj.hom X.property.2 d hd
  have : IsFinite f₀ := hfin
  let P := Stacks.WeilDeRham.projectiveSpace ℂ d
  let f : X ⟶ P := ObjectProperty.homMk (Over.homMk f₀ hf₀)
  have : AlgebraicGeometry.IsProjective P.obj.hom := bettiIsProjective P
  have : AlgebraicGeometry.IsIntegral P.obj.left :=
    Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj ℂ d
  have : SmoothOfRelativeDimension d P.obj.hom :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff ℂ d
  have hdimP : topologicalKrullDim P.obj.left = (d : WithBot ℕ∞) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension P.obj.hom
  let O1 : P.obj.left.Modules :=
    Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading ℂ d) 1
  have hO1_ag : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible P.obj.left.presheaf
      P.obj.left.ringCatSheaf.property O1 :=
    Stacks.WeilDeRham.isInvertible_twistingSheaf_polyGrading (R := ℂ) (d := d) 1
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible P.obj.left.presheaf
      P.obj.left.ringCatSheaf.property O1 := hO1_ag
  have hO1 : Stacks.SheafOfModules.IsInvertible P.obj.left.presheaf
      P.obj.left.ringCatSheaf.property O1 :=
    (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
      P.obj.left.presheaf P.obj.left.ringCatSheaf.property O1).2 hO1_ag
  have : Stacks.Ample.IsInvertibleModule P.obj.left O1 :=
    (Stacks.InvertibleRankOneScheme.isInvertibleModule_iff_isLocallyTrivial P.obj.left O1).2
      ((Stacks.InvertibleRankOneScheme.stacksIsInvertible_iff_isLocallyTrivial P.obj.left O1).1 hO1)
  let fO1 : X.obj.left.Modules := (Scheme.Modules.pullback f₀).obj O1
  have hfO1_ag : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.obj.left.presheaf
      X.obj.left.ringCatSheaf.property fO1 := isInvertible_pullback_obj f₀ O1 hO1_ag
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.obj.left.presheaf
      X.obj.left.ringCatSheaf.property fO1 := hfO1_ag
  have hfO1 : Stacks.SheafOfModules.IsInvertible X.obj.left.presheaf
      X.obj.left.ringCatSheaf.property fO1 :=
    (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
      X.obj.left.presheaf X.obj.left.ringCatSheaf.property fO1).2 hfO1_ag
  have hO1_ample : Stacks.AlgebraicGeometry.Scheme.Modules.IsAmple P.obj.left O1 :=
    (Stacks.AmpleBridge.isAmple_iff_isAmple P.obj.left O1).1
      (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one ℂ d)
  have hfO1_ample : Stacks.AlgebraicGeometry.Scheme.Modules.IsAmple X.obj.left fO1 :=
    Stacks.AlgebraicGeometry.isAmple_pullback_of_isFinite f₀ O1 hO1_ample
  have hposP : (0 : ℤ) < Stacks.AlgebraicGeometry.selfIntersectionNumber ℂ P.obj.hom
      (𝟙 P.obj.left) d hdimP.le O1 :=
    Stacks.AlgebraicGeometry.selfIntersectionNumber_pos ℂ P.obj.hom (𝟙 P.obj.left) d hdimP O1 hO1_ample
  have hposX : (0 : ℤ) < Stacks.AlgebraicGeometry.selfIntersectionNumber ℂ X.obj.hom
      (𝟙 X.obj.left) d hdimX.le fO1 :=
    Stacks.AlgebraicGeometry.selfIntersectionNumber_pos ℂ X.obj.hom (𝟙 X.obj.left) d hdimX fO1 hfO1_ample
  let vP : bettiNatPiece P (2 * d) :=
    (HodgeAtoms.singularCohomologyCupPower (bettiSpace P) (bettiC1OfSheaf P O1 hO1)).1 d
  let vX : bettiNatPiece X (2 * d) :=
    (HodgeAtoms.singularCohomologyCupPower (bettiSpace X) (bettiC1OfSheaf X fO1 hfO1)).1 d
  have hvP_ne : ((bettiSpace P).singularKronecker (R := ModuleCat.of ℚ ℚ)
      (M := ModuleCat.of ℚ ℚ) ℚ (2 * d) vP).hom
      (HodgeAtoms.rationalFundamentalClass d P.obj) ≠ 0 := by
    rw [kronecker_c1_pow_eq_selfIntersectionNumber P d O1 hO1]
    exact Int.cast_ne_zero.mpr (ne_of_gt hposP)
  have hvX_ne : vX ≠ 0 := by
    intro h0
    have hK := kronecker_c1_pow_eq_selfIntersectionNumber X d fO1 hfO1
    change ((bettiSpace X).singularKronecker (R := ModuleCat.of ℚ ℚ)
      (M := ModuleCat.of ℚ ℚ) ℚ (2 * d) vX).hom
      (HodgeAtoms.rationalFundamentalClass d X.obj) = _ at hK
    rw [h0, map_zero, ModuleCat.hom_zero, LinearMap.zero_apply] at hK
    exact (Int.cast_ne_zero.mpr (ne_of_gt hposX)) hK.symm
  -- Pullback maps `vP` to `vX`
  have hc1_pull : (TopCat.singularCohomologyMap (bettiMap f) 2).hom (bettiC1OfSheaf P O1 hO1) =
      bettiC1OfSheaf X fO1 hfO1 := by
    have hpb := betti_pullbackAxiom f O1 hO1_ag
    have hpb_u := congrArg (bettiUntwist (bettiCohomology X) 1) hpb
    rw [bettiUntwist_tateTwistMap, bettiUntwist_bettiC1, bettiUntwist_bettiC1] at hpb_u
    change bettiPull f (DirectSum.of (bettiNatPiece P) 2
        (bettiC1Piece P (Stacks.SheafOfModules.picardClass _ _ O1 hO1))) =
      DirectSum.of (bettiNatPiece X) 2
        (bettiC1Piece X (Stacks.SheafOfModules.picardClass _ _ fO1 hfO1)) at hpb_u
    rw [bettiC1Piece_picardClass, bettiC1Piece_picardClass] at hpb_u
    have h2 := congrArg (fun z : bettiCohomology X => z 2) hpb_u
    rw [bettiPull_apply, DirectSum.of_eq_same, DirectSum.of_eq_same] at h2
    exact h2
  have hv_pull : (TopCat.singularCohomologyMap (bettiMap f) (2 * d)).hom vP = vX := by
    have hpow : ∀ n : ℕ, (TopCat.singularCohomologyMap (bettiMap f) (2 * n)).hom
        ((HodgeAtoms.singularCohomologyCupPower (bettiSpace P) (bettiC1OfSheaf P O1 hO1)).1 n) =
        (HodgeAtoms.singularCohomologyCupPower (bettiSpace X) (bettiC1OfSheaf X fO1 hfO1)).1 n := by
      intro n
      induction n with
      | zero =>
        rw [(HodgeAtoms.singularCohomologyCupPower (bettiSpace P) _).2.1,
          (HodgeAtoms.singularCohomologyCupPower (bettiSpace X) _).2.1]
        exact TopCat.singularCohomologyMap_homologyπ_constSingularCocycle (bettiMap f) ℚ _
      | succ n ih =>
        rw [(HodgeAtoms.singularCohomologyCupPower (bettiSpace P) _).2.2.1 n,
          (HodgeAtoms.singularCohomologyCupPower (bettiSpace X) _).2.2.1 n]
        have hnat := (TopCat.singularCup_naturality (bettiMap f) ℚ
          (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
          (2 * n) 2 (2 * (n + 1)) (by omega)
          ((HodgeAtoms.singularCohomologyCupPower (bettiSpace P) (bettiC1OfSheaf P O1 hO1)).1 n)
          (bettiC1OfSheaf P O1 hO1)).symm
        exact hnat.trans (congrArg₂ (fun a b => (bettiSpace X).singularCup ℚ
          (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
          (2 * n) 2 (2 * (n + 1)) (by omega) a b) ih hc1_pull)
    exact hpow d
  refine ⟨f, fun (a : bettiCohomology P) ha hfa => ?_⟩
  -- Extract `a = DirectSum.of (bettiNatPiece P) (2 * d) (a (2 * d))` via `DirectSum.decompose`
  let : DirectSum.Decomposition (bettiGrade P) := (bettiGradedAlgebra P).toDecomposition
  have ha_eq : a = DirectSum.of (bettiNatPiece P) (2 * d) (a (2 * d)) := by
    have hdec1 : DirectSum.decompose (bettiGrade P) a =
        DirectSum.of (fun z : ℤ => bettiGrade P z) (2 * (d : ℤ)) ⟨a, ha⟩ :=
      DirectSum.decompose_of_mem (bettiGrade P) ha
    have hdec2 : DirectSum.decompose (bettiGrade P) a =
        ∑ n ∈ a.support, DirectSum.of (fun z : ℤ => bettiGrade P z) (n : ℤ)
          ⟨DirectSum.of (bettiNatPiece P) n (a n), of_mem_bettiGrade P n (a n)⟩ := by
      rw [← DirectSum.decomposeAddEquiv_apply]
      conv_lhs => rw [← DirectSum.sum_support_of a]
      rw [map_sum]
      exact Finset.sum_congr rfl fun n _ =>
        (DirectSum.decomposeAddEquiv_apply (bettiGrade P) _).trans
          (DirectSum.decompose_of_mem (bettiGrade P) (of_mem_bettiGrade P n (a n)))
    have hval := congrArg (fun s : ⨁ z : ℤ, bettiGrade P z => (s (2 * (d : ℤ)) : bettiCohomology P))
      (hdec1.symm.trans hdec2)
    rw [DirectSum.of_eq_same] at hval
    have hof_eq : ∀ (z₁ z₂ : ℤ) (hz : z₁ = z₂) (v : bettiGrade P z₁),
        ((DirectSum.of (fun z : ℤ => bettiGrade P z) z₁ v) z₂ : bettiCohomology P) =
          (v : bettiCohomology P) := by
      rintro z₁ _ rfl v; rw [DirectSum.of_eq_same]
    have hsum_eval : ((∑ n ∈ a.support, DirectSum.of (fun z : ℤ => bettiGrade P z) (n : ℤ)
        ⟨DirectSum.of (bettiNatPiece P) n (a n), of_mem_bettiGrade P n (a n)⟩) (2 * (d : ℤ)) :
        bettiCohomology P) =
        DirectSum.of (bettiNatPiece P) (2 * d) (a (2 * d)) := by
      have happ : ∀ (S : Finset ℕ),
          ((∑ n ∈ S, DirectSum.of (fun z : ℤ => bettiGrade P z) (n : ℤ)
            ⟨DirectSum.of (bettiNatPiece P) n (a n), of_mem_bettiGrade P n (a n)⟩)
            (2 * (d : ℤ)) : bettiCohomology P) =
          if 2 * d ∈ S then DirectSum.of (bettiNatPiece P) (2 * d) (a (2 * d)) else 0 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert m S hm ih =>
          rw [Finset.sum_insert hm, DirectSum.add_apply, Submodule.coe_add, ih]
          by_cases hmd : m = 2 * d
          · subst hmd
            have h1 : (2 * d : ℕ) ∈ insert (2 * d) S := Finset.mem_insert_self _ _
            have h2 : (2 * d : ℕ) ∉ S := hm
            simp only [h1, h2, ↓reduceIte, add_zero]
            exact hof_eq ((2 * d : ℕ) : ℤ) (2 * (d : ℤ)) (by push_cast; ring) _
          · have hne : (m : ℤ) ≠ 2 * (d : ℤ) := by omega
            rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne), ZeroMemClass.coe_zero, zero_add]
            simp only [Finset.mem_insert, Ne.symm hmd, false_or]
      rw [happ a.support]
      by_cases hmem : 2 * d ∈ a.support
      · simp [hmem]
      · simp only [hmem, ↓reduceIte]
        have h0 : a (2 * d) = 0 := DFinsupp.notMem_support_iff.mp hmem
        rw [h0, map_zero]
    exact hval.trans hsum_eval
  set α : bettiNatPiece P (2 * d) := a (2 * d)
  rw [ha_eq] at hfa ⊢
  have hα0 : (TopCat.singularCohomologyMap (bettiMap f) (2 * d)).hom α = 0 := by
    have h2d := congrArg (fun z : bettiCohomology X => z (2 * d)) hfa
    rw [bettiPull_apply, DirectSum.of_eq_same, DirectSum.zero_apply] at h2d
    exact h2d
  -- Express `α` as a scalar multiple of `vP` using bijectivity of Kronecker pairing on `ℙ^d_ℂ`
  let K : bettiNatPiece P (2 * d) →ₗ[ℚ] ℚ :=
    { toFun := fun β => ((bettiSpace P).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ (2 * d) β).hom (HodgeAtoms.rationalFundamentalClass d P.obj)
      map_add' := fun x y => by rw [map_add, ModuleCat.hom_add, LinearMap.add_apply]
      map_smul' := fun r x => by rw [map_smul, ModuleCat.hom_smul, LinearMap.smul_apply, RingHom.id_apply] }
  set c : ℚ := K α / K vP
  have hα_eq : α = c • vP := by
    have hdiff : K (α - c • vP) = 0 := by
      dsimp only [c]
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (show K vP ≠ 0 from hvP_ne), sub_self]
    exact sub_eq_zero.mp ((kronecker_fundamentalClass_bijective P d).1 (hdiff.trans (map_zero K).symm))
  have hc0 : c = 0 := by
    rw [hα_eq, map_smul, hv_pull] at hα0
    exact (smul_eq_zero.mp hα0).resolve_right hvX_ne
  rw [hα_eq, hc0, zero_smul, map_zero]

end HodgeAtoms.BettiWeil
