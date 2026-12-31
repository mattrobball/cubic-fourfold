module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map

import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.fibre_lift
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_lift

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension
  sliceExtensionTotalComparison
set_option cleanup.letToHave false

/-- The canonical torsor map of a mixed space is one comparison over the identity of each test,
followed by the 2-cell of the fibre product and the map to the torsor of the pair. -/
theorem exists_mixedCanonicalComparison {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val) :
    let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let H := quotientSlice G.X (Over.mk (𝟙 (Spec (CommRingCat.of k))))
    let q := stackActionQuotientForget G F A
    let P := stackActionQuotientSlicePresentation G F A
    let W := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    ∃ θ : Pseudofunctor.CoGrothendieck.map q.left ⋙ sliceExtensionTotalComparison H ≅
        W ⋙ Pseudofunctor.CoGrothendieck.forget _,
      (∀ x, (totalProj H).IsHomLift (𝟙 x.base) (θ.inv.app x)) ∧
      ∀ x : (TauCeti.Stack.twoFiberProduct.{1, 0} q.left a.classifying.left).CoGrothendieck,
        (mixedCanonicalTorsorMap a F A).app x =
          θ.inv.app ((Pseudofunctor.CoGrothendieck.map
              (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q.left a.classifying.left)).obj x) ≫
            (sliceExtensionTotalComparison H).map
              ((Pseudofunctor.CoGrothendieck.ι (sliceExtension H) x.base).map x.fiber.iso.hom) ≫
            (classifyingToPairTorsor a).app ((Pseudofunctor.CoGrothendieck.map
              (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q.left a.classifying.left)).obj x) := by
  intro G H q P W
  rw [mixedCanonicalTorsorMap_eq a F A]
  exact exists_comparison_of_canonicalGen (stackActionQuotientForget G F A).left a.classifying.left
    (sliceExtensionTotalComparison P.1) (sliceExtensionTotalComparison H)
    (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A))
    (stackActionQuotientForgetComparison (r := r) F A) P.2.val.functor
    (Pseudofunctor.CoGrothendieck.forget _) (stackActionQuotientSlicePresentationForgetIso G F A)
    ⟨a.pair.quotient, a.pair.torsorObject⟩ (classifyingToPairTorsor a) (totalProj H)
    (fun x => x.base) (mixedCanonicalComparisonLifts F A) _ rfl

/-- Maps to a quotient stack are determined by natural maps of the classified torsors to one
torsor. -/
theorem exists_classifyingIso_of_toConst {S : Scheme.{0}} (G P : Over S) [GrpObj G] [ModObj G P]
    [IsAffineHom G.hom] (t : (quotientSlice G P).CoGrothendieck) {V : SchPseudofunctor.{0}}
    (α β : V ⟶ (quotientStackOver G P).X.toSchPseudofunctor)
    (ρ₁ : Pseudofunctor.CoGrothendieck.map α ⋙ sliceExtensionTotalComparison (quotientSlice G P) ⟶
      (Functor.const _).obj t)
    (ρ₂ : Pseudofunctor.CoGrothendieck.map β ⋙ sliceExtensionTotalComparison (quotientSlice G P) ⟶
      (Functor.const _).obj t)
    (f : ∀ x : V.CoGrothendieck, x.base ⟶ t.base.left)
    (h₁ : ∀ x, (totalProj (quotientSlice G P)).IsHomLift (f x) (ρ₁.app x))
    (h₂ : ∀ x, (totalProj (quotientSlice G P)).IsHomLift (f x) (ρ₂.app x)) :
    ∃ e : α ≅ β, ∀ x : V.CoGrothendieck,
      (sliceExtensionTotalComparison (quotientSlice G P)).map
        ((Pseudofunctor.CoGrothendieck.ι (quotientStackOver G P).X.toSchPseudofunctor x.base).map
          ((e.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)) ≫ ρ₂.app x = ρ₁.app x :=
  exists_strongTransIso_of_toConst (Z := quotientSlice G P)
    (fun U => inferInstanceAs (IsGroupoid (QuotientStackObj G P U))) α β t ρ₁ ρ₂ f h₁ h₂

/-- A map to the action quotient, a map to the base of a good pair and a natural
torsor map between them lift to the mixed space, with the given canonical torsor map. -/
theorem mixedLiftOfTorsorMap {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val) :
    let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let H := quotientSlice G.X (Over.mk (𝟙 (Spec (CommRingCat.of k))))
    let q := stackActionQuotientForget G F A
    let P := stackActionQuotientSlicePresentation G F A
    let W := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    ∀ {V : StackOver (Spec (CommRingCat.of k))} (h : StackOver.Hom V (stackActionQuotient G F A))
      (y : StackOver.Hom V (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))))
      (σ : (Pseudofunctor.CoGrothendieck.map h.left ⋙ W) ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶
        (Functor.const _).obj t),
      (∀ x, (totalProj H).IsHomLift
        (show x.base ⟶ a.pair.quotient.left from
          ((Pseudofunctor.CoGrothendieck.map y.left).obj x).fiber.down.as) (σ.app x)) →
      ∃ g : StackOver.Hom V (a.mixed q),
        g.left.vcomp (a.toQuotient q).left = h.left ∧
        g.left.vcomp (StackOver.twoFibreProductSnd q a.classifying).left = y.left ∧
        ∀ x, HEq ((mixedCanonicalTorsorMap a F A).app
          ((Pseudofunctor.CoGrothendieck.map g.left).obj x)) (σ.app x) := by
  intro G H q P W t V h y σ hσ
  exact exists_overLift_of_fibreLift q a.classifying h y
    (fun l => ∀ x, HEq ((mixedCanonicalTorsorMap a F A).app
      ((Pseudofunctor.CoGrothendieck.map l).obj x)) (σ.app x))
    (exists_fibreLift_of_torsorMap q.left a.classifying.left (sliceExtensionTotalComparison H)
      (totalProj H) t (exists_classifyingIso_of_toConst G.X (Over.mk (𝟙 (Spec (CommRingCat.of k)))) t) W (Pseudofunctor.CoGrothendieck.forget _)
      (classifyingToPairTorsor a) (fun z => z.fiber.down.as) (classifyingToPairTorsor_isHomLift a)
      (mixedCanonicalTorsorMap a F A) (exists_mixedCanonicalComparison a F A) h.left y.left σ hσ)

end HodgeAtoms.Stack
