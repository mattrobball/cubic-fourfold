module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.hom_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_chart_pullback_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_marked_chart_data

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Restrict a scheme chart of a marked family to a further test scheme,
keeping track of its projection to the original total space. -/
theorem expansion_restrict_chart {S U T : Scheme.{u}} {n : ℕ}
    (A : MarkedCurveFamily S n) (f : U ⟶ S)
    (P : PointedPrestableFamily U n)
    (a : A.pullback f ≅ MarkedCurveFamily.ofPointed P)
    (g : T ⟶ U) (t : T ⟶ S) (ht : g ≫ f = t) :
    ∃ b : A.pullback t ≅ MarkedCurveFamily.ofPointed (P.pullback g),
      b.hom.1.left.hom ≫ yoneda.map (pullback.fst P.toBase g) ≫
        a.inv.1.left.hom ≫ pullback.fst A.space.hom.hom (yoneda.map f) =
          pullback.fst A.space.hom.hom (yoneda.map t) := by
  obtain ⟨hp, hm⟩ := expansion_marked_chart_data A f P a
  have h := expansion_chart_pullback_presheaf P.toBase f g t ht _ _ _ hp
  let e : yoneda.obj (P.pullback g).total ≅ (A.pullback t).space.left.obj := h.isoPullback
  have hb : e.hom ≫ (A.pullback t).space.hom.hom = yoneda.map (P.pullback g).toBase :=
    h.isoPullback_hom_snd
  have hs : ∀ j, yoneda.map ((P.pullback g).marking j) ≫ e.hom =
      ((A.pullback t).marking j).hom := by
    intro j
    change yoneda.map _ ≫ h.isoPullback.hom = pullback.lift _ _ _
    apply pullback.hom_ext
    · erw [Category.assoc, h.isoPullback_hom_fst, ← yoneda.map_comp_assoc,
        PointedPrestableFamily.pullback_marking_fst, yoneda.map_comp_assoc, hm j,
        ← yoneda.map_comp_assoc, ht, pullback.lift_fst]
      rfl
    · erw [Category.assoc, h.isoPullback_hom_snd, ← yoneda.map_comp,
        PointedPrestableFamily.pullback_marking_snd, yoneda.map_id, pullback.lift_snd]
      rfl
  let b : MarkedCurveFamily.ofPointed (P.pullback g) ≅ A.pullback t :=
    { hom := MarkedCurveFamily.homMk e.hom hb hs
      inv := MarkedCurveFamily.homMk e.inv ((Iso.inv_comp_eq e).2 hb.symm)
        (fun j => (Iso.comp_inv_eq e).2 (hs j).symm)
      hom_inv_id := MarkedCurveFamily.hom_ext e.hom_inv_id
      inv_hom_id := MarkedCurveFamily.hom_ext e.inv_hom_id }
  exact ⟨b.symm, h.isoPullback_inv_fst⟩

end HodgeAtoms.Stack
