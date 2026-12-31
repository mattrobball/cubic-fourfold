module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_point_value_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_open_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property.extend
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.evaluation.base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.evaluation.criterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.evaluation.natural

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

theorem squareZeroLiftClasses_equiv_maps {S Y : Scheme.{u}} (y : Y ⟶ S)
    {moduli : StackOver S} {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (eF : Cell(twoFibreProductStack p q, schemeStack S; F.vcomp (schemeStackMap y),
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q).vcomp h))
    (ho : stableMapUniversalOpenProperty y p q h F)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    (hi : Function.Surjective i)
    (hp : (p.app ⟨op T⟩).toFunctor.Faithful)
    (h' : StackInGroupoids.Hom (schemeStack T') B)
    (v' : T' ⟶ S)
    (hv' : Cell(twoFibreProductStack q h', schemeStack S;
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h').vcomp (schemeStackMap v'),
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h').vcomp h))
    (R' : SpaceRep q h')
    (g : moduli.X.toSchPseudofunctor.obj ⟨op T⟩)
    (ε : (p.app ⟨op T⟩).toFunctor.obj g ≅
      (h'.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk i)))
    (P : (R'.space ⟶ yoneda.obj Y) → Prop)
    (hP : ∀ k, P k ↔
    ∀ (W : Scheme.{u}) (w : W ⟶ T) (z : R'.space.obj (op W))
      (hz : ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd =
        (⟨⟨w ≫ i⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩)),
      (stableMapInducedYPoint p q F h' T i g ε R' W w z hz).down.as = k.app (op W) z) :
    let I : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩ := ⟨⟨𝟙 T'⟩⟩
    let c : ((schemeStack T').toSchPseudofunctor.map i.op.toLoc).toFunctor.obj I ≅
        (⟨⟨i⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T⟩) :=
      eqToIso (congrArg (fun f : T ⟶ T' => ULift.up (Discrete.mk f)) (Category.comp_id i))
    let δ := (h'.app ⟨op T⟩).toFunctor.mapIso c.symm ≪≫
      (Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app I
    let L := squareZeroLiftCategory i p g
      ((h'.app ⟨op T'⟩).toFunctor.obj I) (ε ≪≫ δ)
    ∃ E : isomorphismClasses.obj L ≃
      {k : R'.space ⟶ yoneda.obj Y // P k ∧ k ≫ yoneda.map y = R'.toBase ≫ yoneda.map v'},
    let π := CategoricalPullback.π₂ (p.app ⟨op T⟩).toFunctor
      (B.toSchPseudofunctor.map i.op.toLoc).toFunctor
    ∀ (u : L.α) (W : Scheme.{u}) (w : W ⟶ T') (z : R'.space.obj (op W))
      (hz : ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd =
        (⟨⟨w ≫ 𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩)),
      (stableMapInducedYPoint p q F h' T' (𝟙 T') u.fst (π.mapIso u.iso) R' W w z hz).down.as =
        (E (Quotient.mk (isIsomorphicSetoid L.α) u)).val.app (op W) z := by
  intro I c δ L
  let b := (h'.app ⟨op T'⟩).toFunctor.obj I
  let π := CategoricalPullback.π₂ (p.app ⟨op T⟩).toFunctor
    (B.toSchPseudofunctor.map i.op.toLoc).toFunctor
  let K := {k : R'.space ⟶ yoneda.obj Y // P k ∧ k ≫ yoneda.map y = R'.toBase ≫ yoneda.map v'}
  let val := fun (a : L.α) (k : K) =>
    ∀ (W : Scheme.{u}) (w : W ⟶ T') (z : R'.space.obj (op W))
      (hz : ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd =
        (⟨⟨w ≫ 𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩)),
      (stableMapInducedYPoint p q F h' T' (𝟙 T') a.fst (π.mapIso a.iso) R' W w z hz).down.as = k.val.app (op W) z
  have total (a : L.α) : ∃ k : K, val a k := by
    let η := π.mapIso a.iso
    obtain ⟨k, hk⟩ := stableMapInducedYPoint_exists_map p q F h' a.fst η R'
    have hb := stableMapInducedYPoint_base y p q h F eF h' v' hv' R' a.fst η k hk
    have hr := (squareZeroLift_realizes_iff y p q h F ho i h' v' hv' R' a.fst η g ε k hk).mp
      ⟨(CategoricalPullback.π₁ _ _).mapIso a.iso, a.iso.hom.w⟩
    exact ⟨⟨k, (hP k).mpr hr, hb⟩, hk⟩
  have onto (k : K) : ∃ a : L.α, val a k := by
    have hr := (hP k.val).mp k.property.1
    obtain ⟨a, η, hk⟩ := stableMapUniversalOpenProperty_extend y p q h F ho i hi
      h' v' hv' R' k.val k.property.2 ⟨g, ε, hr⟩
    obtain ⟨e, he⟩ := (squareZeroLift_realizes_iff y p q h F ho i h' v' hv' R'
      a η g ε k.val hk).mpr hr
    let l : L.α := ⟨a, ⟨PUnit.unit⟩, CategoricalPullback.mkIso e η he⟩
    exact ⟨l, hk⟩
  let s := isIsomorphicSetoid L.α
  have compare (a a' : L.α) (k k' : K) (ha : val a k) (ha' : val a' k') :
      Quotient.mk s a = Quotient.mk s a' ↔ k = k' := by
    refine Iff.trans (squareZeroLiftClass_eq_iff_inducedPoints y p q h F ho i hp h' v' hv'
      R' g (ε ≪≫ δ) a a') ?_
    constructor
    · intro he
      apply Subtype.ext
      apply presheaf_ext_yoneda
      intro W z
      let w : W ⟶ T' := R'.toBase.app (op W) z
      have hz : ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd =
          (⟨⟨w ≫ 𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩) := by
        rw [Category.comp_id]
        rfl
      rw [← ha W w z hz, ← ha' W w z hz, he W w z hz]
    · rintro rfl W w z hz
      exact ULift.ext (Discrete.ext ((ha W w z hz).trans (ha' W w z hz).symm))
  choose f hf using total
  have eq (a a' : L.α) := compare a a' (f a) (f a') (hf a) (hf a')
  let u : Quotient s → K := Quotient.lift f (fun a a' hrel => (eq a a').mp (Quotient.sound hrel))
  refine ⟨Equiv.ofBijective u ⟨?_, ?_⟩, ?_⟩
  · intro x y
    exact Quotient.inductionOn₂ x y (fun a a' => (eq a a').mpr)
  · intro k
    obtain ⟨a, ha⟩ := onto k
    exact ⟨Quotient.mk s a, (compare a a (f a) k (hf a) ha).mp rfl⟩
  · exact hf

end HodgeAtoms.Stack
