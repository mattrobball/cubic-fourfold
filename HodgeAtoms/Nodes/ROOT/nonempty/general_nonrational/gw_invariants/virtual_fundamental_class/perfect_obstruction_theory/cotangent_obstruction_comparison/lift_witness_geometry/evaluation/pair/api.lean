module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_point_value_hom
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_point_value_hom

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

theorem stableMapInducedYPoint_eq_pair {S Y : Scheme.{u}} {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    {T' : Scheme.{u}} (h' : StackInGroupoids.Hom (schemeStack T') B)
    (V : Scheme.{u}) (v : V ⟶ T')
    (a : moduli.X.toSchPseudofunctor.obj ⟨op V⟩)
    (η : (p.app ⟨op V⟩).toFunctor.obj a ≅
      (h'.app ⟨op V⟩).toFunctor.obj
        (ULift.up (Discrete.mk v) : (schemeStack T').toSchPseudofunctor.obj ⟨op V⟩))
    (R' : SpaceRep q h')
    (W : Scheme.{u}) (w : W ⟶ V) (z : R'.space.obj (op W))
    (hz : ((R'.equiv (op W)).obj (ULift.up (Discrete.mk z))).snd =
      (ULift.up (Discrete.mk (w ≫ v)) :
        (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩)) :
    let x := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p h' w.op).obj ⟨a, ⟨⟨v⟩⟩, η⟩
    let c := (R'.equiv (op W)).obj ⟨⟨z⟩⟩
    stableMapInducedYPoint p q F h' V v a η R' W w z hz =
      (F.app ⟨op W⟩).toFunctor.obj
        ⟨x.fst, c.fst, x.iso ≪≫ (h'.app ⟨op W⟩).toFunctor.mapIso (eqToIso hz.symm) ≪≫ c.iso.symm⟩ := by
  intro x c
  let i := (Cat.Hom.toNatIso (p.naturality w.op.toLoc)).app a
  let j := (B.toSchPseudofunctor.map w.op.toLoc).toFunctor.mapIso η
  let l := ((Cat.Hom.toNatIso (h'.naturality w.op.toLoc)).app
    (ULift.up (Discrete.mk v))).symm
  let m := (h'.app ⟨op W⟩).toFunctor.mapIso (eqToIso hz.symm) ≪≫ c.iso.symm
  have h : i ≪≫ j ≪≫ l ≪≫ m = (i ≪≫ j ≪≫ l) ≪≫ m :=
    ((Iso.trans_assoc i (j ≪≫ l) m).trans
      (congrArg (fun d => i ≪≫ d) (Iso.trans_assoc j l m))).symm
  exact congrArg (fun d => (F.app ⟨op W⟩).toFunctor.obj ⟨x.fst, c.fst, d⟩) h

end HodgeAtoms.Stack
