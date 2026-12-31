module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.natural_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.total_iso

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Two maps into a separated mixed space with the same second projection are isomorphic if they
become isomorphic on a cover of a base of the source by a flat map with geometrically connected
fibres. -/
theorem mixedIso_of_connected_cover {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    (b : EdidinGrahamStablePair (K := k) r v d) {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (hB : IsSeparatedDMFiniteType (b.mixed q))
    {M : StackInGroupoids.{0}} {U B : Scheme.{0}}
    (p : StackInGroupoids.Hom M (schemeStack B)) (π : U ⟶ B)
    [GeometricallyConnected π] [Flat π] [LocallyOfFinitePresentation π]
    (f g : M.toSchPseudofunctor ⟶ (b.mixed q).X.toSchPseudofunctor)
    (hs : Nonempty ((f ≫ (StackOver.twoFibreProductSnd q b.classifying).left :
        M.toSchPseudofunctor ⟶ (schemeStack b.pair.quotient.left).toSchPseudofunctor) ≅
      g ≫ (StackOver.twoFibreProductSnd q b.classifying).left)) :
    let z := TauCeti.Stack.twoFiberProduct.fst.{1, 0} p (schemeStackMap π)
    Nonempty (z ≫ f ≅ z ≫ g) → Nonempty (f ≅ g) := by
  intro z
  rintro ⟨e⟩
  obtain ⟨j⟩ := hs
  let L := map z
  have loc : ∃ t : L ⋙ map f ≅ L ⋙ map g, ∀ x, (t.hom.app x).base = 𝟙 x.base := by
    refine ⟨(mapCompIso z f).symm ≪≫ coGrothendieckMapIsoOfIso e ≪≫ mapCompIso z g,
      fun x => ?_⟩
    change (Pseudofunctor.CoGrothendieck.forget (b.mixed q).X.toSchPseudofunctor).map
      (𝟙 _ ≫ (coGrothendieckMapIsoOfIso e).hom.app x ≫ 𝟙 _) = _
    rw [Category.id_comp, Category.comp_id]
    rw [coGrothendieckMapIsoOfIso_hom_app]
    rfl
  obtain ⟨t, ht⟩ := loc
  refine strongTransIso_of_connected_scheme_cover hB.1 hB.2.1 p π f g ?_ t ht
  intro x
  let s := StackOver.twoFibreProductSnd q b.classifying
  have hx := hom_eq (yoneda.obj b.pair.quotient.left)
    ((j.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)
  exact (s.str_app x.base ((map f).obj x).fiber).symm.trans
    ((congrArg (fun t : x.base ⟶ b.pair.quotient.left => t ≫ b.pair.quotient.hom) hx).trans (s.str_app x.base ((map g).obj x).fiber))

end HodgeAtoms.Stack
