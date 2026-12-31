module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.evaluation.reduce

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

theorem squareZeroLift_realizes_iff {S Y : Scheme.{u}} (y : Y ⟶ S)
    {moduli : StackOver S} {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (ho : stableMapUniversalOpenProperty y p q h F)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    (h' : StackInGroupoids.Hom (schemeStack T') B)
    (v' : T' ⟶ S)
    (hv' : Cell(twoFibreProductStack q h', schemeStack S;
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h').vcomp (schemeStackMap v'),
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h').vcomp h))
    (R' : SpaceRep q h')
    (a : moduli.X.toSchPseudofunctor.obj ⟨op T'⟩)
    (η : (p.app ⟨op T'⟩).toFunctor.obj a ≅
      (h'.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T'))))
    (g : moduli.X.toSchPseudofunctor.obj ⟨op T⟩)
    (ε : (p.app ⟨op T⟩).toFunctor.obj g ≅
      (h'.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk i)))
    (k : R'.space ⟶ yoneda.obj Y)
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
    (∃ e : (moduli.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a ≅ g,
      (p.app ⟨op T⟩).toFunctor.map e.hom ≫ (ε ≪≫ δ).hom =
        ((Cat.Hom.toNatIso (p.naturality i.op.toLoc)).app a).hom ≫
          (B.toSchPseudofunctor.map i.op.toLoc).toFunctor.map η.hom) ↔
    ∀ (W : Scheme.{u}) (w : W ⟶ T) (z : R'.space.obj (op W))
      (hz : ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd =
        (⟨⟨w ≫ i⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩)),
      (stableMapInducedYPoint p q F h' T i g ε R' W w z hz).down.as = k.app (op W) z := by
  intro I c δ
  constructor
  · rintro ⟨e, he⟩
    exact stableMapInducedYPoint_restrict p q F i h' a η g ε R' k hk e he
  · intro hr
    let a₀ := (moduli.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a
    let l := (Cat.Hom.toNatIso (p.naturality i.op.toLoc)).app a ≪≫
      (B.toSchPseudofunctor.map i.op.toLoc).toFunctor.mapIso η
    let η₀ := l ≪≫ δ.symm
    have h₀ : (p.app ⟨op T⟩).toFunctor.map (𝟙 a₀) ≫ (η₀ ≪≫ δ).hom = l.hom := by
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
      simp only [η₀, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hr₀ := stableMapInducedYPoint_restrict p q F i h' a η a₀ η₀ R' k hk (Iso.refl a₀) h₀
    rw [stableMapUniversalOpenProperty_iff] at ho
    obtain ⟨e, he⟩ := ((ho T' h' v' hv' R').1 T i a₀ g η₀ ε (by
      intro W w z hz
      exact ULift.ext (Discrete.ext ((hr₀ W w z hz).trans (hr W w z hz).symm)))).exists
    refine ⟨e, ?_⟩
    change (p.app ⟨op T⟩).toFunctor.map e.hom ≫ ε.hom = l.hom ≫ δ.inv at he
    change _ ≫ ε.hom ≫ δ.hom = l.hom
    rw [← Category.assoc, he, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end HodgeAtoms.Stack
