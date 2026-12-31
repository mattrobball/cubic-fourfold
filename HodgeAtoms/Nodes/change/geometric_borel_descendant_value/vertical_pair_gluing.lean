module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_gluing_exists
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_lift

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation stackActionQuotientForget sliceExtension sliceExtensionTotalComparison
set_option cleanup.letToHave false

set_option backward.isDefEq.respectTransparency false
open Pseudofunctor.CoGrothendieck (map)

/-- A gluing to the classifying point can realize any prescribed
torsor map lying over that point of the good pair quotient. -/
theorem mixedCanonicalTorsorMap_exists {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val) :
    let S := Spec (CommRingCat.of k)
    let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let P := stackActionQuotientSlicePresentation G F A
    let q := stackActionQuotientForget G F A
    let W : (sliceExtension P.1).CoGrothendieck ⥤ StackActionQuotientTotal G A := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    ∀ (V : Scheme.{0}) (x : (sliceExtension P.1).obj ⟨op V⟩)
      (y : (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))).X.toSchPseudofunctor.obj ⟨op V⟩)
      (m : (W.obj ⟨V,x⟩).base ⟶ t),
      (totalProj H).IsHomLift (show V ⟶ t.base.left from y.down.as) m →
      ∃ i : (q.left.app ⟨op V⟩).toFunctor.obj x ≅
        (a.classifying.left.app ⟨op V⟩).toFunctor.obj y,
        (mixedCanonicalTorsorMap a F A).app ⟨V,⟨x,y,i⟩⟩ = m := by
  intro S G H P q W t V x y m hm
  have hH : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩) := by
    intro U
    exact inferInstanceAs (IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop))
  obtain ⟨hv,hu⟩ := mixedCanonicalComparisonLifts (r := r) F A ⟨V,x⟩

  let R : StackActionQuotientTotal G A ⥤ H.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.forget _
  rw [mixedCanonicalTorsorMap_eq]
  exact mixedCanonicalGluingExists H hH q.left a.classifying.left
    (D := P.1.CoGrothendieck) (T := StackActionQuotientTotal G A)
    (sliceExtensionTotalComparison P.1) (map (stackActionQuotientSliceForget G F A))
    (stackActionQuotientForgetComparison (r := r) F A).symm
    P.2.val.functor R
    (stackActionQuotientSlicePresentationForgetIso G F A).symm t
    (classifyingToPairTorsor a) V x y y.down.as m hv hu hm
    (classifyingToPairTorsor_isHomLift a ⟨V,y⟩)

end HodgeAtoms.Stack
