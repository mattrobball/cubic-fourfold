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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_integral
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.monomial
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_proper_cap_public.equivariantChowProperCap
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_law.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.original_parameter
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_of_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lift_integral
import HodgeAtoms.Nodes.Concepts.borel_stage_unfold.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.homological_bijective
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
/-- Integrate ordinary lifts from a single proper fixed component. -/
theorem bigJFixed_fixed_integral (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y.over] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (hd : d ≠ 0 ∨ 3 ≤ n)
    (j : representedStableMapNumericalFiber Y d) [orig : ModObj (T).X Y.over] :
    letI : MulAction (𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Y.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
    let integrate : ∀ (M : TopCat.{0}) (v : ℕ), Homology ℚ M v → Polynomial (OrdinaryCohomologyRing M ℂ) → Laur := fun (M : TopCat.{0}) (v : ℕ) (z : Homology ℚ M v)
        (P : Polynomial (OrdinaryCohomologyRing M ℂ)) =>
      ∑ l ∈ P.support, LaurentPolynomial.T (l : ℤ) *
        algebraMap ℂ Laur (mixedKroneckerPairing ℂ M v ((P.coeff l) v) z)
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
    ∀ (coeff : Localization (equivariantChowDenominators.{0} 1) →+* LaurentPolynomial ℂ)
          (χ : ULift.{0} (Fin 1) →₀ ℤ),
        (b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
          TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ →
        coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
          (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 →
        let C := ConnectedComponents (StackPoints R.stackOver.X)
    ∀ (incl : ∀ c : C, FixedComponentLocalizationInclusion X R.toOriginalOver c) (c : C),
      let I := incl c
      let F := trivialEquivariantDMStack I.stack I.isDM 1
      ∀ (s₀ : Finset (LocalizedTrivialActionBettiIndex 1 I.stack))
        (a : LocalizedTrivialActionBettiIndex 1 I.stack → EquivariantChowCoefficients.{0} 1),
      ∀ term : Laur,
      (let G := F.toStackOver
       ∃ (proper : dmFiniteTypeProperStacks.IsProperStack G)
          (U : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom G (StackOver.ofAlgSpace U))
          (hc : coarseModuliSpaceDMStack G I.isDM.1 I.isDM.2.1 I.isDM.2.2 U.left π.left),
        let A : TopCat.{0} := complexAlgebraicSpaceRealization.obj U
        letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
        letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
        let p := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
        let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
        let ev := fun i : Fin n =>
          let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
            R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i)
          let f := (coarseModuliFactorOver I.isDM π hc
            (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component mark)).val
          cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
        ∃ he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u,
        let poly :=
            ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
              (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (ins i))).prod)
        term = ∑ i ∈ s₀, coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
            (a i)) *
          integrate A (2 * i.2.1)
            (properDMStackBettiCycleClass I.isDM proper π hc i.2.1 i.2.2) poly) →
    ∀ (hX : Nonempty (GeometricPoint X₀.toStackOver.X)),
    let E := (bigJFixed_total_restriction b.val b.property X₀ X hres).choose
    ∀ t : ℕ,
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
      ∀ D : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s),
      good s D → ∀ (Φ : equivariantChowTotalModule X₀ →+ OrdinaryCohomologyRing (borelApproximation PUnit.{1} s) ℂ), bigJFixed_stage_law D
        (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) X₀ hX Φ →
      bigJFixed_shifted_test s t term
        (Φ (E.symm (bigJFixed_lifted_sum X I.stack I.isDM I.equivariant I.proper s₀ a))) := by
  intro integrate ho ins β hT X₀ good b hres X R coeff χ hb hc C incl c I F s₀ a term ht hX E t
  obtain ⟨hproper, U, piF, hcoarse, hev, hterm⟩ := ht
  exact bigJFixed_fixed_of_base Y n d hd j (orig := orig)
    integrate ho ins b R coeff χ hb hc incl c
    s₀ a term hproper U piF hcoarse _ hterm hX
    (bigJFixed_lift_integral Y n d hd j (orig := orig) ho ins b R incl c hproper U piF hcoarse hev hX) t

end HodgeAtoms
