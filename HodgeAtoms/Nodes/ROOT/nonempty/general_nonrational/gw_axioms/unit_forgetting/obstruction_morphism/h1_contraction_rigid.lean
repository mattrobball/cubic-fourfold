module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_marked_unique

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_faithful_rigidity
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- A marked model of the source of a contraction is rigid even over the
original old curve, provided the target curve is its base change. -/
theorem forgettingContraction_rigid {S T V Z : Scheme.{u}} {q : V ⟶ T} {n : ℕ}
    {F : PrestableMap q (n+1)} {G : PrestableMap q n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G 0 r hr)
    (hF : GenusZero F.curve.toBase) (hG : GenusZero G.curve.toBase)
    {A : MarkedCurveFamily T (n+1)} (a : A ≅ MarkedCurveFamily.ofPointed F.curve)
    {p : Z ⟶ S} {g : T ⟶ S} {v : yoneda.obj G.curve.total ⟶ yoneda.obj Z}
    (hv : IsPullback v (yoneda.map G.curve.toBase) (yoneda.map p) (yoneda.map g))
    (e : A ≅ A)
    (he : e.hom.1.left.hom ≫ a.hom.1.left.hom ≫ yoneda.map r ≫ v =
      a.hom.1.left.hom ≫ yoneda.map r ≫ v) : e = Iso.refl _ := by
  have hu : ∃! d : F.curve.total ≅ F.curve.total,
      d.hom ≫ r = r ∧ ∀ i, F.curve.marking i ≫ d.hom = F.curve.marking i := by
    refine ⟨Iso.refl _, ⟨Category.id_comp _, fun i => Category.comp_id _⟩, ?_⟩
    exact fun d hd => Iso.ext (hom_eq_id_of_isForgottenMarkFiberContraction hfib hF hG d hd.1 hd.2)
  have hm := forgettingMarkedUnique F.curve F.curve G.curve.toBase r hr r hr hu
  let d := a.symm ≪≫ e ≪≫ a
  have hd : d.hom.1.left.hom ≫ yoneda.map r = yoneda.map r := by
    apply hv.hom_ext
    · have ha : a.inv.1.left.hom ≫ a.hom.1.left.hom = 𝟙 _ :=
        congrArg (fun f : MarkedCurveFamily.ofPointed F.curve ⟶
          MarkedCurveFamily.ofPointed F.curve => f.1.left.hom) a.inv_hom_id
      change ((a.inv.1.left.hom ≫ e.hom.1.left.hom ≫ a.hom.1.left.hom) ≫ yoneda.map r) ≫ v = _
      erw [Category.assoc, Category.assoc, Category.assoc]
      erw [he, ← Category.assoc, ha, Category.id_comp]
    · erw [Category.assoc, ← yoneda.map_comp, hr]
      exact congrArg (·.hom) (Over.w d.hom.1)
  have heq : d = Iso.refl _ := hm.unique hd (Category.id_comp _)
  have h := congrArg Iso.hom heq
  change a.inv ≫ e.hom ≫ a.hom = 𝟙 _ at h
  apply Iso.ext
  apply (cancel_mono a.hom).mp
  apply (cancel_epi a.inv).mp
  rw [h]
  exact (by change 𝟙 _ = a.inv ≫ 𝟙 _ ≫ a.hom; rw [Category.id_comp, Iso.inv_hom_id])

end HodgeAtoms.Stack
