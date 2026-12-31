module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_morphism_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_first_projection

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

/-- A base-changed action maps to the original action over the base change map, through the
first projection of the fibre product. -/
@[blueprint "action_morphism_over_pullback"]
theorem PointedContractingA1Action.exists_actionMorphismOver_pullback {S : Scheme.{u}}
    {X Y Z : StackInGroupoids.{u}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z π p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    ∃ (P : ActionMorphismOver A g (A.pullback g pY gOver))
      (hq : P.q = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π g),
      ∀ (T : Scheme.{u}) (w : (twoFibreProductStack π g).toSchPseudofunctor.obj ⟨op T⟩),
        (P.over.hom.as.app ⟨op T⟩).toNatTrans.app w =
          eqToHom (by rw [hq]; rfl) ≫ w.iso.hom := by
  obtain ⟨⟨eProj, mProj⟩, hOver, hmOver, hunit, hzero, hmul, hres⟩ :=
    A.existsPullbackFirstProjections g pY gOver
  let P : ActionMorphismOver A g (A.pullback g pY gOver) :=
    { q := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π g
      over := twoFibreProductComm.{u, u + 1} π g
      zeroMod := eProj
      actMod := mProj
      zeroMod_over := fun T y => hOver T y
      actMod_over := fun T s w => hmOver T s w
      respectUnit := fun T w => hunit T w
      respectZero := fun T w => hzero T w
      respectAssoc := fun T s t w => hmul T s t w
      actMod_natural := fun {T T'} f s w => by
        have hn : ∀ x : (twoFibreProductStack π g).toSchPseudofunctor.obj ⟨op T⟩,
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π g).naturality
              f.op.toLoc).hom.toNatTrans.app x = 𝟙 _ := fun _ => rfl
        rw [hn, hn]
        erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp]
        exact hres f s w }
  refine ⟨P, rfl, fun T w => ?_⟩
  change w.iso.hom = 𝟙 _ ≫ w.iso.hom
  rw [Category.id_comp]

end HodgeAtoms.Cones
