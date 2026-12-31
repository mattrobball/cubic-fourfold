module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property.api
import HodgeAtoms.Nodes.def.stack_layer.representation_projection.toBase_app
import Mathlib.AlgebraicGeometry.OpenImmersion

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option backward.isDefEq.respectTransparency false in
/-- A prescribed map on the curve comes from a stable map as soon as it does
after a surjective base change, in particular on the reduction of a thickening. -/
theorem stableMapUniversalOpenProperty_extend {S Y : Scheme.{u}} (y : Y ⟶ S)
    {moduli : StackOver S} {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (ho : stableMapUniversalOpenProperty y p q h F)
    {T T' : Scheme.{u}} (i : T ⟶ T') (hi : Function.Surjective i)
    (h' : StackInGroupoids.Hom (schemeStack T') B)
    (v' : T' ⟶ S)
    (hv' : Cell(twoFibreProductStack q h', schemeStack S;
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h').vcomp (schemeStackMap v'),
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h').vcomp h))
    (R' : SpaceRep q h') (k : R'.space ⟶ yoneda.obj Y)
    (hk : k ≫ yoneda.map y = R'.toBase ≫ yoneda.map v') :
    let realizes := fun (W : Scheme.{u}) (w : W ⟶ T') =>
      ∃ (a : moduli.X.toSchPseudofunctor.obj ⟨op W⟩)
        (η : (p.app ⟨op W⟩).toFunctor.obj a ≅
          (h'.app ⟨op W⟩).toFunctor.obj (ULift.up (Discrete.mk w))),
        ∀ (D : Scheme.{u}) (d : D ⟶ W) (z : R'.space.obj (op D))
          (hz : ((R'.equiv (op D)).obj (ULift.up (Discrete.mk z))).snd =
            (ULift.up (Discrete.mk (d ≫ w)) :
              (schemeStack T').toSchPseudofunctor.obj ⟨op D⟩)),
          (stableMapInducedYPoint p q F h' W w a η R' D d z hz).down.as = k.app (op D) z
    realizes T i → realizes T' (𝟙 T') := by
  intro realizes hred
  rw [stableMapUniversalOpenProperty_iff] at ho
  let f := pullback.fst R'.toBase (yoneda.map (𝟙 T'))
  let s := pullback.snd R'.toBase (yoneda.map (𝟙 T'))
  have hfs : f ≫ R'.toBase = s := by
    exact (show f ≫ R'.toBase = s ≫ yoneda.map (𝟙 T') from pullback.condition).trans
      ((congrArg (fun a : yoneda.obj T' ⟶ yoneda.obj T' => s ≫ a) (yoneda.map_id T')).trans
        (Category.comp_id s))
  have hbase : (f ≫ k) ≫ yoneda.map y = s ≫ yoneda.map (𝟙 T' ≫ v') := by
    rw [Category.assoc, hk, ← Category.assoc, hfs, Category.id_comp]
  obtain ⟨U, hu⟩ := (ho T' h' v' hv' R').2 T' (𝟙 T') (f ≫ k) hbase
  have criterion (W : Scheme.{u}) (w : W ⟶ T') :
      realizes W (w ≫ 𝟙 T') ↔ ∃ g : W ⟶ U.toScheme, g ≫ U.ι = w := by
    refine Iff.trans ?_ (hu W w)
    constructor
    · rintro ⟨a, η, he⟩
      refine ⟨a, η, ?_⟩
      intro D d z hz pt _ hfst
      rw [he, NatTrans.comp_app_apply, hfst]
    · rintro ⟨a, η, he⟩
      refine ⟨a, η, ?_⟩
      intro D d z hz
      let l := pullback.lift (𝟙 R'.space) R'.toBase
        (show (𝟙 R'.space) ≫ R'.toBase = R'.toBase ≫ yoneda.map (𝟙 T') by
          rw [Category.id_comp, yoneda.map_id, Category.comp_id])
      have hl : l ≫ f = 𝟙 _ := pullback.lift_fst _ _ _
      have hr : l ≫ s = R'.toBase := pullback.lift_snd _ _ _
      have hfst : f.app (op D) (l.app (op D) z) = z :=
        congrArg (fun m => m.app (op D) z) hl
      have hto : R'.toBase.app (op D) z = d ≫ w := by
        rw [SpaceRep.toBase_app]
        change (((R'.equiv (op D)).obj (ULift.up (Discrete.mk z))).snd).down.as = _
        rw [hz]
        exact congrArg (fun u => d ≫ u) (Category.comp_id w)
      have hsnd : s.app (op D) (l.app (op D) z) = d ≫ w :=
        (congrArg (fun m => m.app (op D) z) hr).trans hto
      have e := he D d z hz (l.app (op D) z) hsnd hfst
      change _ = k.app (op D) (f.app (op D) (l.app (op D) z)) at e
      rw [hfst] at e
      exact e
  simp only [Category.comp_id] at criterion
  obtain ⟨g, hg⟩ := (criterion T i).mp hred
  apply (criterion T' (𝟙 T')).mpr
  have hrange : Set.range (𝟙 T' : T' ⟶ T') ⊆ Set.range U.ι := by
    intro x _
    obtain ⟨t, rfl⟩ := hi x
    exact ⟨g t, congrArg (fun u : T ⟶ T' => u t) hg⟩
  exact ⟨IsOpenImmersion.lift U.ι (𝟙 T') hrange, IsOpenImmersion.lift_fac _ _ _⟩

end HodgeAtoms.Stack
