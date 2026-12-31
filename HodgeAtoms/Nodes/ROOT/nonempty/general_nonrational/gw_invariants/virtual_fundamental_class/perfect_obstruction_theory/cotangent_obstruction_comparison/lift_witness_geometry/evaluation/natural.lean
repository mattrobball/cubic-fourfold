module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_point_value_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.evaluation.pair.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.evaluation.hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.evaluation.restriction
import HodgeAtoms.Nodes.def.stack_layer.representation_projection.toBase_app

import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

theorem stableMapInducedYPoint_exists_map {S Y : Scheme.{u}} {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    {T' : Scheme.{u}} (h' : StackInGroupoids.Hom (schemeStack T') B)
    (a : moduli.X.toSchPseudofunctor.obj ⟨op T'⟩)
    (η : (p.app ⟨op T'⟩).toFunctor.obj a ≅
      (h'.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T'))))
    (R' : SpaceRep q h') :
    ∃ k : R'.space ⟶ yoneda.obj Y, ∀ (W : Scheme.{u}) (w : W ⟶ T') (z : R'.space.obj (op W))
      (hz : ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd =
        (⟨⟨w ≫ 𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩)),
      (stableMapInducedYPoint p q F h' T' (𝟙 T') a η R' W w z hz).down.as = k.app (op W) z := by
  let b (W : Scheme.{u}) (z : R'.space.obj (op W)) : W ⟶ T' := R'.toBase.app (op W) z
  have hb (W : Scheme.{u}) (z : R'.space.obj (op W)) :
      ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd =
        (⟨⟨b W z ≫ 𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩) := by
    rw [Category.comp_id]
    rfl
  let k (W : Scheme.{u}) (z : R'.space.obj (op W)) : W ⟶ Y :=
    (stableMapInducedYPoint p q F h' T' (𝟙 T') a η R' W (b W z) z (hb W z)).down.as
  have nat (W D : Scheme.{u}) (d : D ⟶ W) (z : R'.space.obj (op W)) :
      k D (R'.space.map d.op z) = d ≫ k W z := by
    let z' := R'.space.map d.op z
    let x : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} p h' (op T') := ⟨a, ⟨⟨𝟙 T'⟩⟩, η⟩
    let X := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p h' (b W z).op).obj x
    let Z := (R'.equiv (op W)).obj ⟨⟨z⟩⟩
    let e : X.snd = Z.snd := (hb W z).symm
    let U : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} p q (op W) :=
      ⟨X.fst, Z.fst, X.iso ≪≫ (h'.app ⟨op W⟩).toFunctor.mapIso (eqToIso e) ≪≫ Z.iso.symm⟩
    have hd : (b W z).op ≫ d.op = (b D z').op :=
      congrArg Quiver.Hom.op (R'.toBase.naturality_apply d.op z).symm
    let m := (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} p h' (b W z).op d.op
      (b D z').op hd).hom.app x
    let n := (R'.naturality d.op).hom.app ⟨⟨z⟩⟩
    let r := ((schemeStack T').toSchPseudofunctor.map d.op.toLoc).toFunctor
    obtain ⟨l⟩ := twoFibrePair_hom (p.app ⟨op D⟩).toFunctor (q.app ⟨op D⟩).toFunctor
      (h'.app ⟨op D⟩).toFunctor m n (eqToIso (hb D z').symm)
        (eqToIso (congrArg r.obj e)) (HodgeAtoms.schemeStack_hom_subsingleton (S := T') ⟨op D⟩ _ _)
    have E := twoFibrePair_map p q h' d X Z e
    let l' := l ≫ eqToHom E.symm
    have hl := (F.app ⟨op D⟩).toFunctor.map l' ≫ (F.naturality d.op.toLoc).hom.toNatTrans.app U
    unfold k
    rw [stableMapInducedYPoint_eq_pair, stableMapInducedYPoint_eq_pair]
    exact Discrete.eq_of_hom hl
  refine ⟨{ app := fun W => TypeCat.ofHom (k W.unop)
            naturality := ?_ }, ?_⟩
  · intro W D d
    apply ConcreteCategory.hom_ext
    intro z
    exact nat W.unop D.unop d.unop z
  · intro W w z hz
    have hw : b W z = w := by
      unfold b
      rw [SpaceRep.toBase_app]
      change (((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd).down.as = _
      rw [hz]
      exact Category.comp_id w
    subst w
    rfl

end HodgeAtoms.Stack
