module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cleared_fiber.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.capped_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_ratio
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_law
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.transferred_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moment_geometry
public noncomputable section
open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget T (W).stack (W).action

theorem bigJFixed_mixed_moment (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y.over] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (hd : d ≠ 0 ∨ 3 ≤ n)
    (j : representedStableMapNumericalFiber Y d) [orig : ModObj (T).X Y.over] :
    letI : MulAction (𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Y.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
    orig = liftedTorusModObj Y.over →
    ∀ (ins : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ),
    let β := j.val.2
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let good := fun (s : ℕ) (stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)) =>
      IsGeometricStableMapBorelStage Y n β s stage
    ∀ b : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
    let hres := bigJFixed_restrict_action Y b.val n β
    letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
        let C := ConnectedComponents (StackPoints R.stackOver.X)
    ∀ (incl : ∀ c : C, FixedComponentLocalizationInclusion X R.toOriginalOver c) (c : C),
      let I := incl c
      let F := trivialEquivariantDMStack I.stack I.isDM 1
      let G := F.toStackOver
       ∀ (proper : dmFiniteTypeProperStacks.IsProperStack G)
          (U : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom G (StackOver.ofAlgSpace U))
          (hcoarse : coarseModuliSpaceDMStack G I.isDM.1 I.isDM.2.1 I.isDM.2.2 U.left π.left),
        let A : TopCat.{0} := complexAlgebraicSpaceRealization.obj U
        letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
        letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
        let p := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
        let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
        let ev := fun i : Fin n =>
          let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
            R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i)
          let f := (coarseModuliFactorOver I.isDM π hcoarse
            (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component mark)).val
          cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
        ∀ he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u,
        let poly :=
            ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
              (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (ins i))).prod)
        ∀ (i : LocalizedTrivialActionBettiIndex 1 I.stack) (s : ℕ)
          (hc : X₀.toStackOver.chowDimension - (i.2.1 : ℤ) < ((s+1 : ℕ) : ℤ)),
        let a₀ := mkStandardStablePair (k := ℂ) (r := 1) (i.2.1 : ℤ) X₀.toStackOver.chowDimension (s+1) hc
        ∀ D : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
          (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s),
        good s D → a₀.mixed (qMap X₀) = D.M PUnit.unit →
    let t := i.2.1+s
    ∀ (dCov : ℕ) (zD : rationalChowGroup (D.M PUnit.unit).X (t : ℤ)),
    bigJFixed_cover_data b.val X₀ I.stack I.isDM i.1.2 X I.equivariant I.proper
      (i.2.1 : ℤ) i.2.2 s hc (D.M PUnit.unit) (t : ℤ) zD dCov →
    let x := fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)
    letI := D.hausdorff
    letI := D.charts
    letI := D.compact
    letI := D.integral
    letI := D.noetherian
    letI := D.projective
    letI := D.finiteType
    let cl : rationalChowGroup (D.M PUnit.unit).X (t : ℤ) →ₗ[ℚ]
        Homology ℚ (TopCat.of (ComplexPoint D.P)) (2 * t) :=
      (show _ →ₗ[ℚ] Homology ℚ (TopCat.of (ComplexPoint D.P)) (2 * t) from
        projectiveCycleClass D.P (t : ℤ)).comp
          (((exists_addEquiv_chowGroup_schemeStack ℂ D.P.left (t : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ).comp
            (chowProperPushforward ℂ (t : ℤ) (D.hM PUnit.unit) D.hP
              (D.ev PUnit.unit) (D.proper PUnit.unit)))
    let B := borelApproximation PUnit.{1} s
    let l := borelStageRestriction PUnit.{1} s (borelLambda PUnit ℂ)
    ∀ r ≤ s, mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint D.P)) (2*t)
      (((ordinaryCohomologyPullback ℂ D.p.hom l) ^ r *
        externalCupProduct ℂ n D.pr x) (2*t)) (cl ((dCov : ℚ) • zD)) =
      (dCov : ℂ) * mixedKroneckerPairing ℂ A (2*i.2.1) ((poly.coeff (s-r)) (2*i.2.1))
        (properDMStackBettiCycleClass I.isDM proper π hcoarse i.2.1 i.2.2) := by
  intro ho ins β hT X₀ good b hres X R C incl c I F G proper U π hcoarse A p cmp ev he poly i s hc a₀ D hgood heq t dCov zD hcov
  let : MulAction (𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  with_reducible have geom := bigJFixed_moment_geometry Y n d hd j (orig := orig) ho b R incl c proper U π hcoarse he i s hc D hgood heq dCov zD hcov
  exact bigJFixed_cover_pairing (G := G) (U := U) (Y := ComplexPoint Y.over) (s := s) (n := n) I.isDM π D i.2.1 dCov i.2.2 zD proper hcoarse ev he geom ins

end HodgeAtoms
