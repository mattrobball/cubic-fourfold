module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_point_value_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.evaluation.pair.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.evaluation.hom

import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

theorem stableMapInducedYPoint_restrict {S Y : Scheme.{u}} {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    {T T' : Scheme.{u}} (i : T ⟶ T') (h' : StackInGroupoids.Hom (schemeStack T') B)
    (a : moduli.X.toSchPseudofunctor.obj ⟨op T'⟩)
    (η : (p.app ⟨op T'⟩).toFunctor.obj a ≅
      (h'.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T'))))
    (g : moduli.X.toSchPseudofunctor.obj ⟨op T⟩)
    (ε : (p.app ⟨op T⟩).toFunctor.obj g ≅
      (h'.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk i)))
    (R' : SpaceRep q h') (k : R'.space ⟶ yoneda.obj Y)
    (hk : ∀ (W : Scheme.{u}) (w : W ⟶ T') (z : R'.space.obj (op W))
      (hz : ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd =
        (⟨⟨w ≫ 𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩)),
      (stableMapInducedYPoint p q F h' T' (𝟙 T') a η R' W w z hz).down.as = k.app (op W) z) :
    let I : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩ := ⟨⟨𝟙 T'⟩⟩
    let c : ((schemeStack T').toSchPseudofunctor.map i.op.toLoc).toFunctor.obj I ≅
        (⟨⟨i⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T⟩) :=
      eqToIso (congrArg (fun f : T ⟶ T' => ULift.up (Discrete.mk f)) (Category.comp_id i))
    let δ := (h'.app ⟨op T⟩).toFunctor.mapIso c.symm ≪≫
      (Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app I
    ∀ e : (moduli.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a ≅ g,
    (p.app ⟨op T⟩).toFunctor.map e.hom ≫ (ε ≪≫ δ).hom =
      ((Cat.Hom.toNatIso (p.naturality i.op.toLoc)).app a).hom ≫
        (B.toSchPseudofunctor.map i.op.toLoc).toFunctor.map η.hom →
    ∀ (W : Scheme.{u}) (w : W ⟶ T) (z : R'.space.obj (op W))
      (hz : ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd =
        (⟨⟨w ≫ i⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩)),
      (stableMapInducedYPoint p q F h' T i g ε R' W w z hz).down.as = k.app (op W) z := by
  intro I c δ e he W w z hz
  let x : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} p h' (op T') := ⟨a, I, η⟩
  let y : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} p h' (op T) := ⟨g, ⟨⟨i⟩⟩, ε⟩
  let m : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p h' i.op).obj x ⟶ y := by
    refine ⟨e.hom, c.hom, ?_⟩
    let u := (Cat.Hom.toNatIso (p.naturality i.op.toLoc)).app a
    let v := (B.toSchPseudofunctor.map i.op.toLoc).toFunctor.mapIso η
    let t := (Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app I
    let H := (h'.app ⟨op T⟩).toFunctor
    change (p.app ⟨op T⟩).toFunctor.map e.hom ≫ ε.hom =
      (u.hom ≫ v.hom ≫ t.inv) ≫ H.map c.hom
    change (p.app ⟨op T⟩).toFunctor.map e.hom ≫ ε.hom ≫ δ.hom = u.hom ≫ v.hom at he
    rw [← Category.assoc] at he
    rw [← (Iso.comp_inv_eq δ).mpr he.symm]
    simp only [δ, Iso.trans_inv, Category.assoc]
    rfl
  let m' := (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} p h' i.op w.op
    (w ≫ i).op rfl).hom.app x ≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p h' w.op).map m
  have hz' : ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd =
      (⟨⟨(w ≫ i) ≫ 𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩) := by
    rw [Category.comp_id]
    exact hz
  obtain ⟨l⟩ := twoFibrePair_hom (p.app ⟨op W⟩).toFunctor (q.app ⟨op W⟩).toFunctor
    (h'.app ⟨op W⟩).toFunctor m' (𝟙 ((R'.equiv (op W)).obj ⟨⟨z⟩⟩))
    (eqToIso hz'.symm) (eqToIso hz.symm) (HodgeAtoms.schemeStack_hom_subsingleton (S := T') ⟨op W⟩ _ _)
  rw [← hk W (w ≫ i) z hz', stableMapInducedYPoint_eq_pair, stableMapInducedYPoint_eq_pair]
  exact (Discrete.eq_of_hom ((F.app ⟨op W⟩).toFunctor.map l)).symm

end HodgeAtoms.Stack
