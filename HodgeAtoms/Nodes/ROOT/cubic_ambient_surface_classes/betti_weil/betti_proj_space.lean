module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_first_chern_data
public import StacksFrontier.AlgebraicGeometry.WeilDeRham.TraceAxiomAlgClosedProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.DeRham.HodgeWeil.HodgeTrivialProjectiveBundle
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.FibreProjectiveSpace
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothProjectiveVariety
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
import StacksFrontier.AlgebraicGeometry.Blowup.GlobalExceptionalCurveDifferentials
import StacksFrontier.AlgebraicGeometry.ProjNoetherian.AmpleDegree
import StacksFrontier.AlgebraicGeometry.ProjTwistRank.Basic
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity
import StacksFrontier.AlgebraicGeometry.WeilDeRham.ProjectiveSpacePointClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.projective_space_analytic_point_homeomorph.projective_space_complex_points_homeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.cap_pow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.zero_cycle_degree_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.intersection_cup_pairing.cap_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild2
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle_integral
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DirectSum MonoidalCategory
open Stacks.WeilCohomology Stacks.WeilCohomology.SmoothProjectiveScheme

namespace HodgeAtoms.BettiWeil

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [-instance] HodgeAtoms.singularCohomologyGSemiring

/-- For a smooth projective integral `ℂ`-variety `X` of dimension `d` and an ample invertible
sheaf `L` on `X`, pairing `c₁(L)^d` with `[X(ℂ)]` equals the positive polarized degree
`deg_L(X) > 0`. In particular `(DirectSum.of _ 2 (c₁ L))^d ≠ 0`. -/
theorem ample_c1_pow_ne_zero (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (d : ℕ)
    [AlgebraicGeometry.IsIntegral X.obj.left]
    [SmoothOfRelativeDimension d X.obj.hom]
    (hDim : topologicalKrullDim X.obj.left = (d : WithBot ℕ∞))
    (L : X.obj.left.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible X.obj.left.presheaf X.obj.left.ringCatSheaf.property L)
    (hL_ag : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      X.obj.left.presheaf X.obj.left.ringCatSheaf.property L)
    (hAmple : Stacks.AlgebraicGeometry.Scheme.Modules.IsAmple X.obj.left L) :
    (DirectSum.of (bettiNatPiece X) 2 (bettiC1OfSheaf X L hL)) ^ d ≠ 0 := by
  classical
  have : Smooth X.obj.hom := X.property.1
  have : AlgebraicGeometry.IsProjective X.obj.hom := bettiIsProjective X
  have : IsProper X.obj.hom := inferInstance
  have : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  let : X.obj.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.obj.hom⟩
  have : IsProper (X.obj.left ↘ Spec (CommRingCat.of ℂ)) := inferInstanceAs (IsProper X.obj.hom)
  have : LocallyOfFiniteType (X.obj.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.obj.hom)
  have : QuasiCompact X.obj.hom := inferInstance
  have : T2Space (ComplexPoint X.obj) := IsProjective.complexPoint_t2Space
  have : SecondCountableTopology (ComplexPoint X.obj) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology X.obj
  have : IsSeparated X.obj.hom := inferInstance
  have hSep : X.obj.left.IsSeparated :=
    ⟨by rw [show terminal.from X.obj.left = X.obj.hom ≫ terminal.from _ from
      terminal.hom_ext _ _]; infer_instance⟩
  let T : TopCat.{0} := bettiSpace X
  let LT : TauCeti.AlgebraicGeometry.InvertibleSheaf X.obj.left := toTauCetiInvertible L hL
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.obj.left L :=
    toTauCetiInvertible_obj L hL ▸ LT.property
  let c1 : bettiNatPiece X 2 := bettiC1OfSheaf X L hL
  have hc1_eq : c1 = rationalAlgebraicLineBundleFirstChernClass X.obj hSep LT :=
    bettiC1OfSheaf_eq X L hL hSep
  let one : bettiNatPiece X 0 := T.singularCohomologyZeroOne (k := ℚ)
  let a : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.obj.left (d : ℤ) :=
    HodgeAtoms.Chow.closedSubschemeCycle (𝟙 X.obj.left) (d : ℤ)
  have h0d : ((0 + d : ℕ) : ℤ) = (d : ℤ) := by simp
  let γch : TauCeti.AlgebraicGeometry.Chow.ChowGroup X.obj.left ((0 + d : ℕ) : ℤ) :=
    Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.obj.left) h0d.symm)
      (TauCeti.AlgebraicGeometry.Chow.cycleClass a)
  have hK := ChernPairing.kronecker_cup_chernCapPow X.obj d hSep LT d 0 one γch
  rw [← hc1_eq] at hK
  let γ0d : TauCeti.AlgebraicGeometry.Chow.ChowGroup X.obj.left ((0 : ℤ) + (d : ℤ)) :=
    Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.obj.left)
      (show ((0 + d : ℕ) : ℤ) = (0 : ℤ) + (d : ℤ) by omega)) γch
  have hcap_LT :
      (haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.obj.left LT.obj := LT.property
       ChernOperators.chernCapPow ℂ LT.obj d ((0 : ℕ) : ℤ) γ0d) =
      ChernOperators.chernCapPow ℂ L d 0 γ0d := by
    have hgen : ∀ (M : X.obj.left.Modules)
        [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.obj.left M],
        M = L → ChernOperators.chernCapPow ℂ M d ((0 : ℕ) : ℤ) γ0d =
          ChernOperators.chernCapPow ℂ L d 0 γ0d := by
      rintro _ _ rfl; rfl
    have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.obj.left LT.obj := LT.property
    exact hgen LT.obj (toTauCetiInvertible_obj L hL)
  have hK0 : (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ (2 * (0 + d))
      (T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
        (2 * d) (2 * 0) (2 * (0 + d)) (by omega)
        ((singularCohomologyCupPower T c1).1 d) one)).hom
      (projectiveCycleClass X.obj ((0 + d : ℕ) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] γch)) =
      ((HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ X.obj.left).1
        (ChernOperators.chernCapPow ℂ L d 0 γ0d) : ℚ) := by
    refine hK.trans ?_
    rw [hcap_LT]
    have hdeg : (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ (2 * 0)
        one).hom (projectiveCycleClass X.obj ((0 : ℕ) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ]
          (ChernOperators.chernCapPow ℂ L d 0 γ0d))) =
        (HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ X.obj.left).2
          ((1 : ℚ) ⊗ₜ[ℤ] (ChernOperators.chernCapPow ℂ L d 0 γ0d)) := by
      apply (algebraMap ℚ ℂ).injective
      change (algebraMap ℚ ℂ) ((T.singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ 0 one).hom (projectiveCycleClass X.obj 0
          ((1 : ℚ) ⊗ₜ[ℤ] (ChernOperators.chernCapPow ℂ L d 0 γ0d)))) = _
      rw [← ChernPairing.changeQC_mixedKronecker T 0, ChernPairing.changeQC_zeroOne,
        zero_cycle_degree_trace X.obj _]
    refine hdeg.trans ?_
    simp [HodgeAtoms.Chow.properDegreeOfZeroCycles]
  have hξ : genericPoint X.obj.left ∈
      TauCeti.AlgebraicGeometry.Chow.pointsOfDimension X.obj.left (d : ℤ) := by
    rw [TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension]
    refine ⟨d, ?_, rfl⟩
    have hco : Order.coheight (genericPoint X.obj.left) = 0 :=
      Order.coheight_eq_zero.mpr fun y _ => genericPoint_specializes y
    have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim
      ℂ (genericPoint X.obj.left)
    simp only [hco, WithBot.coe_zero, zero_add, hDim] at hsum
    exact WithBot.coe_injective hsum
  have hcycle : a = ⟨Function.locallyFinsuppWithin.single (genericPoint X.obj.left) (1 : ℤ),
      HodgeAtoms.Chow.single_mem_cyclesOfDimension hξ⟩ := by
    simpa [a] using HodgeAtoms.Chow.closedSubschemeCycle_eq_single_genericPoint (𝟙 X.obj.left) d hDim
  have hmap : HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv X.obj.hom (d : ℤ)
      (TauCeti.AlgebraicGeometry.Chow.cycleClass a) =
      QuotientAddGroup.mk' (Stacks.Chow.rationalEquivalences (Stacks.Chow.fieldChowSituation ℂ)
        X.obj.hom d)
        (Stacks.Chow.cycleAssociatedToClosedSubscheme (Stacks.Chow.fieldChowSituation ℂ)
          X.obj.hom (𝟙 X.obj.left) d) := by
    rw [hcycle]
    exact tauCeti_chowEquiv_genericPoint (k := ℂ) (X := X.obj.left) d hξ
  have hcap := capDegree_tauCeti_chowEquiv (k := ℂ) (X := X.obj.left) L d
    (TauCeti.AlgebraicGeometry.Chow.cycleClass a)
  change (Stacks.AlgebraicGeometry.capDegree ℂ X.obj.hom fun _ => L)
      (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv X.obj.hom (d : ℤ)
        (TauCeti.AlgebraicGeometry.Chow.cycleClass a)) = _ at hcap
  rw [hmap] at hcap
  have hdeg_eq : Stacks.AlgebraicGeometry.degreeWithRespectTo ℂ X.obj.hom (𝟙 X.obj.left) d hDim
      L hAmple =
      (HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ X.obj.left).1
        (ChernOperators.chernCapPow ℂ L d 0
          (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.obj.left)
            (zero_add (d : ℤ)).symm) (TauCeti.AlgebraicGeometry.Chow.cycleClass a))) := by
    rw [Stacks.AlgebraicGeometry.degreeWithRespectTo_eq_chowDegree_iteratedFirstChernCap
      ℂ X.obj.hom (𝟙 X.obj.left) d hDim L hAmple]
    exact hcap
  have hpos : (0 : ℤ) < Stacks.AlgebraicGeometry.degreeWithRespectTo ℂ X.obj.hom (𝟙 X.obj.left)
      d hDim L hAmple :=
    Stacks.AlgebraicGeometry.degreeWithRespectTo_pos ℂ X.obj.hom (𝟙 X.obj.left) d hDim L hAmple
  have hne_pow : (singularCohomologyCupPower T c1).1 d ≠ 0 := by
    intro h0
    rw [h0, map_zero, LinearMap.zero_apply, map_zero, ModuleCat.hom_zero,
      LinearMap.zero_apply] at hK0
    have hγeq : γ0d =
        Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.obj.left)
          (zero_add (d : ℤ)).symm) (TauCeti.AlgebraicGeometry.Chow.cycleClass a) := by
      simp [γ0d, γch]
    rw [hγeq] at hK0
    have hdeg0 : ((HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ X.obj.left).1
        (ChernOperators.chernCapPow ℂ L d 0
          (Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.obj.left)
            (zero_add (d : ℤ)).symm) (TauCeti.AlgebraicGeometry.Chow.cycleClass a))) : ℚ) = 0 :=
      hK0.symm
    have : Stacks.AlgebraicGeometry.degreeWithRespectTo ℂ X.obj.hom (𝟙 X.obj.left) d hDim
        L hAmple = 0 := by
      rw [hdeg_eq]
      exact_mod_cast hdeg0
    omega
  have hpow_eq : ∀ n : ℕ, (DirectSum.of (bettiNatPiece X) 2 c1) ^ n =
      DirectSum.of (bettiNatPiece X) (2 * n) ((singularCohomologyCupPower T c1).1 n) := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, Nat.mul_zero]
      change (1 : DirectSum ℕ fun k =>
        (T.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) k : Type 0)) = _
      rw [TopCat.one_singularCohomology]
      congr 1
      rw [TopCat.singularCohomologyZeroOne_def]
      exact (singularCohomologyCupPower T c1).2.1.symm
    | succ n ih =>
      rw [pow_succ, ih]
      change DirectSum.of (fun k =>
          (T.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) k : Type 0))
          (2 * n) ((singularCohomologyCupPower T c1).1 n) *
        DirectSum.of (fun k =>
          (T.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) k : Type 0))
          2 c1 = _
      rw [TopCat.of_mul_of_singularCohomology]
      exact congrArg (DirectSum.of (bettiNatPiece X) (2 * (n + 1)))
        ((singularCohomologyCupPower T c1).2.2.1 n).symm
  rw [hpow_eq d]
  intro h0
  exact hne_pow (DirectSum.of_injective (2 * d) (h0.trans (map_zero _).symm))

/-- Complex points of `Stacks.WeilDeRham.projectiveSpace ℂ r` are homeomorphic to
`TauCeti.ComplexProjectiveSpace r`. -/
theorem projectiveSpace_homeo_CP (r : ℕ) :
    Nonempty (ComplexPoint (Stacks.WeilDeRham.projectiveSpace ℂ r).obj ≃ₜ
      TauCeti.ComplexProjectiveSpace r) := by
  let e := Stacks.ProjectiveCohomology.projModelIso ℂ r
  have he : e.hom ≫ ProjectiveSpace.toBase (Fin (r + 1)) (Spec (CommRingCat.of ℂ)) =
      (Stacks.WeilDeRham.projectiveSpace ℂ r).obj.hom := by
    change e.hom ≫ pullback.fst (terminal.from (Spec (CommRingCat.of ℂ)))
        (terminal.from (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{0} r)) =
      Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ r
    rw [Stacks.ProjectiveCohomology.projModelIso_hom_structureMorphism,
      Stacks.ProjectiveBundleFibre.projToSpecCoeff_eq_projModelToSpec]
  let eOver : (Stacks.WeilDeRham.projectiveSpace ℂ r).obj ≅
      Over.mk (ProjectiveSpace.toBase (Fin (r + 1)) (Spec (CommRingCat.of ℂ))) :=
    Over.isoMk e he
  let eHomeo1 : ComplexPoint (Stacks.WeilDeRham.projectiveSpace ℂ r).obj ≃ₜ
      ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin (r + 1)) (Spec (CommRingCat.of ℂ)))) :=
    { toFun := Point.map eOver.hom
      invFun := Point.map eOver.inv
      left_inv := fun z => Over.OverMorphism.ext (by
        change (z.left ≫ eOver.hom.left) ≫ eOver.inv.left = z.left
        rw [Category.assoc, show eOver.hom.left ≫ eOver.inv.left = 𝟙 _ from
          congrArg Over.Hom.left eOver.hom_inv_id, Category.comp_id])
      right_inv := fun z => Over.OverMorphism.ext (by
        change (z.left ≫ eOver.inv.left) ≫ eOver.hom.left = z.left
        rw [Category.assoc, show eOver.inv.left ≫ eOver.hom.left = 𝟙 _ from
          congrArg Over.Hom.left eOver.inv_hom_id, Category.comp_id])
      continuous_toFun := Point.continuous_map eOver.hom
      continuous_invFun := Point.continuous_map eOver.inv }
  exact ⟨eHomeo1.trans (projectiveSpaceComplexPointsHomeomorph r).some⟩

/-- The `ℚ`-dimension of `H^d(ℙ^r(ℂ), ℚ)` is `1` for even `d ≤ 2r` and `0` otherwise. -/
theorem projectiveSpace_betti_finrank (r d : ℕ) :
    Module.finrank ℚ (bettiNatPiece (Stacks.WeilDeRham.projectiveSpace ℂ r) d) =
      if Even d ∧ d ≤ 2 * r then 1 else 0 := by
  let h := (projectiveSpace_homeo_CP r).some
  let eTop : bettiSpace (Stacks.WeilDeRham.projectiveSpace ℂ r) ≅
      TopCat.of (TauCeti.ComplexProjectiveSpace r) := TopCat.isoOfHomeo h
  let eCoh := (TauCeti.singularCohomologyFunctor (𝟙_ (ModuleCat.{0} ℚ)) ℚ
    (𝟙_ (ModuleCat.{0} ℚ)) d).mapIso eTop.op
  change Module.finrank ℚ ((TauCeti.singularCohomologyFunctor (𝟙_ (ModuleCat.{0} ℚ)) ℚ
    (𝟙_ (ModuleCat.{0} ℚ)) d).obj (Opposite.op (bettiSpace (Stacks.WeilDeRham.projectiveSpace ℂ r)))) = _
  rw [eCoh.symm.toLinearEquiv.finrank_eq]
  exact TauCeti.ComplexProjectiveSpace.finrank_singularCohomology (n := r) ℚ d

/-- On `ℙ^r_ℂ`, the powers `c₁(𝒪(1))^i` (`0 ≤ i ≤ r`) are all nonzero in Betti cohomology. -/
theorem projectiveSpace_c1_pow_ne_zero (r : ℕ) {i : ℕ} (hi : i ≤ r) :
    (DirectSum.of (bettiNatPiece (Stacks.WeilDeRham.projectiveSpace ℂ r)) 2
      (bettiC1OfSheaf (Stacks.WeilDeRham.projectiveSpace ℂ r)
        (Stacks.ProjectiveBundleDeRham.projectiveTwistOne ℂ r)
        ((Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible _ _ _).2
          (Stacks.ProjectiveBundleDeRham.isInvertible_projectiveTwistOne ℂ r)))) ^ i ≠ 0 := by
  let P := Stacks.WeilDeRham.projectiveSpace ℂ r
  let L := Stacks.ProjectiveBundleDeRham.projectiveTwistOne ℂ r
  have hL_ag := Stacks.ProjectiveBundleDeRham.isInvertible_projectiveTwistOne ℂ r
  have hL := (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
    P.obj.left.presheaf P.obj.left.ringCatSheaf.property L).2 hL_ag
  let e : P.obj.left ≅ Stacks.AlgebraicGeometry.projectiveSpaceOverRing r (.of ℂ) :=
    Stacks.ProjectiveCohomology.projModelIso ℂ r
  have he : e.hom ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOverRing r (.of ℂ) ↘ Spec (.of ℂ)) =
      P.obj.hom :=
    (Stacks.ProjectiveCohomology.projModelIso_hom_structureMorphism ℂ r).trans
      (Stacks.ProjectiveBundleFibre.projToSpecCoeff_eq_projModelToSpec ℂ r).symm
  have : SmoothOfRelativeDimension r P.obj.hom :=
    Stacks.AlgebraicGeometry.smoothOfRelativeDimension_of_iso P.obj.hom
      (Stacks.AlgebraicGeometry.projectiveSpaceOverRing r (.of ℂ) ↘ Spec (.of ℂ))
      e.symm (Iso.refl _)
      (by rw [Iso.symm_hom, ← he, Iso.inv_hom_id_assoc, Iso.refl_hom, Category.comp_id])
  have : AlgebraicGeometry.IsIntegral P.obj.left :=
    @AlgebraicGeometry.IsIntegral.of_isIso _ _ _ e.inv (Iso.isIso_inv e)
  have : AlgebraicGeometry.IsProjective P.obj.hom := bettiIsProjective P
  have hDim : topologicalKrullDim P.obj.left = (r : WithBot ℕ∞) :=
    HodgeAtoms.topologicalKrullDim_eq_of_smoothOfRelativeDimension P.obj r
  have hAmple : Stacks.AlgebraicGeometry.Scheme.Modules.IsAmple P.obj.left L :=
    Stacks.AlgebraicGeometry.ProjAmpleDegree.isAmple_twistingSheaf
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading ℂ r) (d := 1) one_pos
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading ℂ r)
  have htop := ample_c1_pow_ne_zero P r hDim L hL hL_ag hAmple
  intro h0
  apply htop
  rw [show r = i + (r - i) by omega, pow_add, h0, zero_mul]

end HodgeAtoms.BettiWeil
