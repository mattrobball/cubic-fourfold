module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_pullback
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family»
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family».api
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.hom_ext
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.comp_left_hom
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.id_left_hom
public section
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back a scheme chart gives an isomorphism of marked families
whose first projection is the specified map of schemes followed by the chart. -/
@[blueprint "HodgeAtoms.Stack.insertion_chart_model"]
theorem insertion_chart_model {S T : Scheme.{u}} {n : ℕ}
    (D : PointedPrestableFamily S n) (C : MarkedCurveFamily S n)
    (e : yoneda.obj D.total ≅ C.space.left.obj)
    (hb : e.hom ≫ C.space.hom.hom = yoneda.map D.toBase)
    (hm : ∀ j, yoneda.map (D.marking j) ≫ e.hom = (C.marking j).hom)
    (g : T ⟶ S) (P : PointedPrestableFamily T n) (l : P.total ⟶ D.total)
    (hp : IsPullback l P.toBase D.toBase g) (hl : ∀ j, P.marking j ≫ l = g ≫ D.marking j) :
    ∃ i : MarkedCurveFamily.ofPointed P ≅ C.pullback g,
      i.hom.1.left.hom ≫ pullback.fst C.space.hom.hom (yoneda.map g) = yoneda.map l ≫ e.hom := by
  have h : IsPullback e.hom (yoneda.map D.toBase) C.space.hom.hom (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨hb.trans (Category.comp_id _).symm⟩
  have h' : IsPullback (yoneda.map l ≫ e.hom) (yoneda.map P.toBase)
      C.space.hom.hom (yoneda.map g) := by
    have ht := (hp.map yoneda).paste_horiz h
    rw [Category.comp_id] at ht
    exact ht
  let E : yoneda.obj P.total ≅ (C.pullback g).space.left.obj := h'.isoPullback
  have he : E.hom ≫ (C.pullback g).space.hom.hom = yoneda.map P.toBase :=
    h'.isoPullback_hom_snd
  have hem (j : Fin n) : yoneda.map (P.marking j) ≫ E.hom = ((C.pullback g).marking j).hom := by
    apply pullback.hom_ext
    · have hf : ((C.pullback g).marking j).hom ≫ pullback.fst C.space.hom.hom (yoneda.map g) =
          yoneda.map g ≫ (C.marking j).hom := pullback.lift_fst _ _ _
      have he' : E.hom ≫ pullback.fst C.space.hom.hom (yoneda.map g) = yoneda.map l ≫ e.hom :=
        h'.isoPullback_hom_fst
      change (yoneda.map (P.marking j) ≫ E.hom) ≫ pullback.fst C.space.hom.hom (yoneda.map g) =
        ((C.pullback g).marking j).hom ≫ pullback.fst C.space.hom.hom (yoneda.map g)
      rw [Category.assoc, he', ← Category.assoc, ← yoneda.map_comp, hl, yoneda.map_comp,
        Category.assoc, hm, hf]
    · change _ ≫ (C.pullback g).space.hom.hom = _ ≫ (C.pullback g).space.hom.hom
      rw [Category.assoc, he, ← yoneda.map_comp, P.marking_comp_toBase, yoneda.map_id]
      exact (congrArg InducedCategory.Hom.hom ((C.pullback g).marking_comp_hom j)).symm
  refine ⟨{ hom := MarkedCurveFamily.homMk E.hom he hem
            inv := MarkedCurveFamily.homMk E.inv ((Iso.inv_comp_eq E).2 he.symm)
              (fun j => (Iso.comp_inv_eq E).2 (hem j).symm)
            hom_inv_id := MarkedCurveFamily.hom_ext E.hom_inv_id
            inv_hom_id := MarkedCurveFamily.hom_ext E.inv_hom_id }, ?_⟩
  exact h'.isoPullback_hom_fst

end HodgeAtoms.Stack
