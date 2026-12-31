module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.canonical_witness
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.mixedProjectionTwist_isEquivalence
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_normalized_arrow
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open TauCeti.Stack.twoFiberProduct (fst snd lift iso)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] sliceExtensionTotalComparison sliceExtension stackActionQuotientForget
set_option cleanup.letToHave false

open TauCeti.Stack.twoFiberProduct (liftIso)

/-- In a mixed quotient where gluing twists are equivalences, arrows of
the total presentation preserving a chosen torsor map lift uniquely. -/
theorem mixedTorsorArrowLiftOfTwist {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val) :
    let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let q := stackActionQuotientForget G F A
    let H := quotientSlice G.X (Over.mk (𝟙 (Spec (CommRingCat.of k))))
    let P := stackActionQuotientSlicePresentation G F A
    let c := map (fst.{1,0} q.left a.classifying.left)
    let D := TauCeti.Stack.twoFiberProduct.{1,0} q.left a.classifying.left
    let W : D.CoGrothendieck ⥤ StackActionQuotientTotal G A := c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let χ := (actionQuotientUnderlyingTestMarking G F A).val
    ∀ (_ : ∀ L : StackOver.Hom (StackOver.twoFibreProduct q a.classifying) (StackOver.twoFibreProduct q a.classifying),
        L.left.vcomp (StackOver.twoFibreProductFst q a.classifying).left =
          (StackOver.twoFibreProductFst q a.classifying).left →
        L.left.vcomp (StackOver.twoFibreProductSnd q a.classifying).left =
          (StackOver.twoFibreProductSnd q a.classifying).left →
        L.left.IsFiberwiseEquiv)
      (ψ : W ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t),
      (∀ x, (totalProj H).IsHomLift
        (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ψ.app x)) →
      ∀ (V : Scheme.{0}) (x y : D.obj ⟨op V⟩)
        (m : W.obj ⟨V,x⟩ ⟶ W.obj ⟨V,y⟩) (g : x.snd ⟶ y.snd),
        m.base.base.left ≫ χ.hom.app ⟨V,y.fst⟩ = χ.hom.app ⟨V,x.fst⟩ →
        m.base ≫ ψ.app ⟨V,y⟩ = ψ.app ⟨V,x⟩ →
        ∃! k : x ⟶ y, k.snd = g ∧
          W.map ((Pseudofunctor.CoGrothendieck.ι D V).map k) = m := by
  intro G q H P c D W t χ hM ψ hψ V x y m g hm hr
  have hi : (sliceExtensionTotalComparison P.1).IsEquivalence :=
    sliceExtensionTotalComparison_isEquivalence P.1
  let E := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
  let hE : E.IsEquivalence :=
    ((sliceExtensionTotalComparison P.1).asEquivalence.trans P.2.val).isEquivalence_functor
  let R : StackActionQuotientTotal G A ⥤ H.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.forget _
  let r₀ := classifyingToPairTorsor a
  exact mixedWitnessArrowOfNormalization q a.classifying
    (D := P.1.CoGrothendieck) (T := StackActionQuotientTotal G A) (Z := H.CoGrothendieck)
    (sliceExtensionTotalComparison H) (sliceExtensionTotalComparison P.1)
    (map (stackActionQuotientSliceForget G F A))
    (stackActionQuotientForgetComparison (r := r) F A).symm
    P.2.val.functor R
    (stackActionQuotientSlicePresentationForgetIso G F A).symm
    t (classifyingToPairTorsor a) (totalProj H) χ
    (mixedCanonicalTorsorMap a F A) ψ (mixedCanonicalTorsorMap_eq a F A) hM
    (mixedCanonicalWitnessTwist a F A ψ hψ) V x y m g
    (mixedTorsorVerticalInjective G V ((q.left.app ⟨op V⟩).toFunctor.obj x.fst)
      ((a.classifying.left.app ⟨op V⟩).toFunctor.obj y.snd) t (r₀.app ⟨V,y.snd⟩)) hm hr

end HodgeAtoms
