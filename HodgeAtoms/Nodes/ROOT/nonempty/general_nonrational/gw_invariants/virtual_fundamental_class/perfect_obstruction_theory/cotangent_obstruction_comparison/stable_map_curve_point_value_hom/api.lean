module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_point_value_hom
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_point_value_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftCategory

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
/-- Pointwise evaluation on the curve is well defined on lift classes and
distinguishes them. -/
theorem squareZeroLiftClass_eq_iff_inducedPoints {S Y : Scheme.{u}} (y : Y ⟶ S)
    {moduli : StackOver S} {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (ho : stableMapUniversalOpenProperty y p q h F)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    (hp : (p.app ⟨op T⟩).toFunctor.Faithful)
    (h' : StackInGroupoids.Hom (schemeStack T') B)
    (v' : T' ⟶ S)
    (hv' : Cell(twoFibreProductStack q h', schemeStack S;
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h').vcomp (schemeStackMap v'),
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h').vcomp h))
    (R' : SpaceRep q h')
    (g : moduli.X.toSchPseudofunctor.obj ⟨op T⟩) :
    let t := (⟨op T'⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ)
    let b := (h'.app t).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T')))
    ∀ γ : (p.app ⟨op T⟩).toFunctor.obj g ≅ (B.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj b,
    let L := squareZeroLiftCategory i p g b γ
    let π := CategoricalPullback.π₂ (p.app ⟨op T⟩).toFunctor
      (B.toSchPseudofunctor.map i.op.toLoc).toFunctor
    ∀ a₁ a₂ : L.α,
      Quotient.mk (isIsomorphicSetoid L.α) a₁ = Quotient.mk (isIsomorphicSetoid L.α) a₂ ↔
      ∀ (W : Scheme.{u}) (w : W ⟶ T') (z : R'.space.obj (op W))
        (hz : ((R'.equiv (op W)).obj (ULift.up (Discrete.mk z))).snd =
          (ULift.up (Discrete.mk (w ≫ 𝟙 T')) :
            (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩)),
        stableMapInducedYPoint p q F h' T' (𝟙 T') a₁.fst (π.mapIso a₁.iso) R' W w z hz =
          stableMapInducedYPoint p q F h' T' (𝟙 T') a₂.fst (π.mapIso a₂.iso) R' W w z hz := by
  intro t b γ L π a₁ a₂
  refine Iff.trans (squareZeroLiftClass_eq_iff i p g b γ hp a₁ a₂) ?_
  constructor
  · rintro ⟨e, he⟩ W w z hz
    have invariant {x₁ x₂ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p q).obj ⟨op W⟩} (m : x₁ ⟶ x₂) :
        (F.app ⟨op W⟩).toFunctor.obj x₁ = (F.app ⟨op W⟩).toFunctor.obj x₂ :=
      ULift.ext (Discrete.ext (Discrete.eq_of_hom ((F.app ⟨op W⟩).toFunctor.map m)))
    unfold stableMapInducedYPoint
    apply invariant
    let M := (moduli.X.toSchPseudofunctor.map w.op.toLoc).toFunctor
    let N := (B.toSchPseudofunctor.map w.op.toLoc).toFunctor
    let m := (Cat.Hom.toNatIso (p.naturality w.op.toLoc)).hom
    refine ⟨M.map e.hom, 𝟙 _, ?_⟩
    have nat : (p.app ⟨op W⟩).toFunctor.map (M.map e.hom) ≫ m.app a₂.fst =
        m.app a₁.fst ≫ N.map ((p.app t).toFunctor.map e.hom) :=
      m.naturality e.hom
    have hn : N.map ((p.app t).toFunctor.map e.hom) ≫ N.map a₂.iso.hom.snd =
        N.map a₁.iso.hom.snd := (N.map_comp _ _).symm.trans (congrArg N.map he)
    simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, CategoryTheory.Functor.map_id, Category.comp_id]
    erw [← Category.assoc, nat, Category.assoc, ← Category.assoc (N.map ((p.app t).toFunctor.map e.hom)), hn] <;> rfl
  · intro hval
    rw [stableMapUniversalOpenProperty_iff] at ho
    exact ((ho T' h' v' hv' R').1 T' (𝟙 T') a₁.fst a₂.fst
      (π.mapIso a₁.iso) (π.mapIso a₂.iso) hval).exists

end HodgeAtoms.Stack
