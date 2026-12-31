module

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.family
import all HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.restrict_group.api
public meta import HodgeAtoms.Blueprint.Attr
public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

attribute [local irreducible] pointedQuotientEvaluationFunctor coherentActionUnitLabelledDiagram

attribute [local irreducible] stackActionQuotientForget actionQuotientUnderlyingTestMarking

variable (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X X.over] {r : ℕ} (ρ : GTor(r) ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))

include hT in
/-- Restricting the torus action along the chosen homomorphism preserves
the principal section construction over the canonical base. -/
theorem mixedSectionFamily_restrictGroup
    (a : EdidinGrahamStablePair (K := ℂ) r 1 0)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y) :
    letI := degreeStableMapProperty_isClosed X n β
    let M := stableMapEquivariantChowStack X T hT n β ρ
    let q := stackActionQuotientForget GTor(r) M.stack M.action
    letI := a.pair.torsorObject.act
    let U := a.pair.torsorObject.E
    IsAlgebraicAssociatedBundle (ModObj.smul (M := (GTor(r)).X) (X := U))
      ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over)) a.pair.torsorObject.π Y cover →
    goodPairSectionTest a M.stack M.action (fun p =>
      ∃ Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n),
      Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)) ≅
        (StackOver.twoFibreProductSnd q a.classifying).left) ∧
      mixedSectionCurveComparison X n β a.pair.quotient.hom U Y cover
        (a.principalProjection q).left (fun x => x.fiber.snd.down.as) p Φ) := by
  intro M q U ha
  let := degreeStableMapProperty_isClosed X n β
  let := stableMapObjectProperty_isClosed Y.hom n
  have hg (V : (Over a.pair.quotient.left)ᵒᵖ) :
      IsGroupoid ((stableMapSlicePseudofunctor Y.hom n).obj ⟨V⟩) := by
    let Q := stableMapObjectProperty Y.hom n
    have hFull := CategoryTheory.ObjectProperty.fullyFaithfulι (Q.prop ⟨V⟩)
    refine @isGroupoid_of_reflects_iso _ _ _ _ (Q.prop ⟨V⟩).ι hFull.reflectsIsomorphisms ?_
    change IsGroupoid (MarkedMapObject Y.hom V.unop.hom n)
    infer_instance
  let test (A : CoherentGroupPresheafAction (yonedaGrp.obj GTor(r)) M.stack.val) :=
    let q' := stackActionQuotientForget GTor(r) M.stack A
    goodPairSectionTest a M.stack A (fun p =>
      ∃ Φ : (a.mixed q').X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n),
      Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)) ≅
        (StackOver.twoFibreProductSnd q' a.classifying).left) ∧
      mixedSectionCurveComparison X n β a.pair.quotient.hom U Y cover
        (a.principalProjection q').left (fun x => x.fiber.snd.down.as) p Φ)
  let hT' : IsSplitTorusOver GTor(r) := ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let : ModObj (GTor(r)).X X.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom X.over
  refine Eq.mpr (congrArg test (degreeStableMapCoherentAction_restrictGroup X T hT GTor(r) hT' ρ n β)) ?_
  let A := TargetPresheafAction.ofModObj GTor(r) X.over
  exact mixedSectionFamilyExists X n β a Y cover (fun V g ξ hξ =>
    degreeStableMapProperty_intro (Y := X) (n := n) (β := β)
      (torus_postcomp_preserves_degree X GTor(r) hT' n β V g ξ
        (degreeStableMapProperty_degree (Y := X) (n := n) (β := β) hξ))
      ((isStableMap_postcomp_iff ξ.of.obj (A.act V g).hom (A.act_snd V g)).2
        (degreeStableMapProperty_stable (Y := X) (n := n) (β := β) hξ))) M.stack.property hg ha

include hT in
/-- The associated target carries the natural mixed stable-map family
over the canonical projection to the quotient of the good pair. -/
theorem naturalMixedStableMap_exists {v d : ℤ}
    (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y) :
    let M := stableMapEquivariantChowStack X T hT n β ρ
    let q := stackActionQuotientForget GTor(r) M.stack M.action
    letI := a.pair.torsorObject.act
    let U := a.pair.torsorObject.E
    IsAlgebraicAssociatedBundle (ModObj.smul (M := (GTor(r)).X) (X := U))
      ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over)) a.pair.torsorObject.π Y cover →
    ∃ Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n),
      Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)) ≅
        (StackOver.twoFibreProductSnd q a.classifying).left) ∧
      IsNaturalMixedStableMap X T hT ρ n β a Y cover Φ := by
  intro M q U ha
  let a' : EdidinGrahamStablePair (K := ℂ) r 1 0 :=
    ⟨a.codim, by omega, a.pair, a.classifying, a.classifies⟩
  exact naturalMixedStableMap_of_section_family X T hT ρ n β a' Y cover
    (fun Φ => Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)) ≅
      (StackOver.twoFibreProductSnd q a.classifying).left))
    (mixedSectionFamily_restrictGroup X T hT ρ n β a' Y cover ha)

end HodgeAtoms
