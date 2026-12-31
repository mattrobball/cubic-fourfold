module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_open_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.evaluation.pair.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

theorem stableMapInducedYPoint_base {S Y : Scheme.{u}} (y : Y ⟶ S)
    {moduli : StackOver S} {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (eF : Cell(twoFibreProductStack p q, schemeStack S; F.vcomp (schemeStackMap y),
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q).vcomp h))
    {T' : Scheme.{u}}
    (h' : StackInGroupoids.Hom (schemeStack T') B)
    (v' : T' ⟶ S)
    (hv' : Cell(twoFibreProductStack q h', schemeStack S;
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h').vcomp (schemeStackMap v'),
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h').vcomp h))
    (R' : SpaceRep q h')
    (a : moduli.X.toSchPseudofunctor.obj ⟨op T'⟩)
    (η : (p.app ⟨op T'⟩).toFunctor.obj a ≅
      (h'.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T'))))
    (k : R'.space ⟶ yoneda.obj Y)
    (hk : ∀ (W : Scheme.{u}) (w : W ⟶ T') (z : R'.space.obj (op W))
      (hz : ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd =
        (⟨⟨w ≫ 𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩)),
      (stableMapInducedYPoint p q F h' T' (𝟙 T') a η R' W w z hz).down.as = k.app (op W) z) :
    k ≫ yoneda.map y = R'.toBase ≫ yoneda.map v' := by
  apply presheaf_ext_yoneda
  intro W z
  let w : W ⟶ T' := R'.toBase.app (op W) z
  let Z := (R'.equiv (op W)).obj ⟨⟨z⟩⟩
  have hz : Z.snd = (⟨⟨w ≫ 𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩) := by
    rw [Category.comp_id]
    rfl
  let x := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p h' w.op).obj ⟨a, ⟨⟨𝟙 T'⟩⟩, η⟩
  let U : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} p q (op W) :=
    ⟨x.fst, Z.fst, x.iso ≪≫ (h'.app ⟨op W⟩).toFunctor.mapIso (eqToIso hz.symm) ≪≫ Z.iso.symm⟩
  have m := (eF.hom.as.app ⟨op W⟩).toNatTrans.app U
  have n := (hv'.inv.as.app ⟨op W⟩).toNatTrans.app Z
  change k.app (op W) z ≫ y = w ≫ v'
  rw [← hk W w z hz, stableMapInducedYPoint_eq_pair]
  exact (Discrete.eq_of_hom m).trans (Discrete.eq_of_hom n)

end HodgeAtoms.Stack
