module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_marked_unique

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If a scheme target is the base change of a presheaf, the unique
comparison over the target is detected over that presheaf alone. -/
@[blueprint "HodgeAtoms.Stack.forgettingMarkedUnique_over"]
theorem forgettingMarkedUnique_over {S Z : Scheme.{u}} {n : ℕ}
    (F P : PointedPrestableFamily S n) (q : Z ⟶ S)
    (r : F.total ⟶ Z) (hr : r ≫ q = F.toBase)
    (c : P.total ⟶ Z) (hc : c ≫ q = P.toBase)
    (h : ∃! e : F.total ≅ P.total,
      e.hom ≫ c = r ∧ ∀ i, F.marking i ≫ e.hom = P.marking i) 
    {B W : Scheme.{u}ᵒᵖ ⥤ Type u}
    (p : yoneda.obj Z ⟶ W) (w : W ⟶ B) (b : yoneda.obj S ⟶ B)
    (hp : IsPullback p (yoneda.map q) w b) :
    ∃! a : MarkedCurveFamily.ofPointed F ≅ MarkedCurveFamily.ofPointed P,
      a.hom.1.left.hom ≫ yoneda.map c ≫ p = yoneda.map r ≫ p := by
  obtain ⟨a, ha, hu⟩ := forgettingMarkedUnique F P q r hr c hc h
  refine ⟨a, ?_, ?_⟩
  · exact (Category.assoc (show yoneda.obj F.total ⟶ yoneda.obj P.total from a.hom.1.left.hom)
      (yoneda.map c) p).symm.trans (congrArg (fun k => k ≫ p) ha)
  intro e he
  apply hu
  apply hp.hom_ext
  · erw [Category.assoc]; exact he
  · erw [Category.assoc, ← yoneda.map_comp, ← yoneda.map_comp, hr, hc]
    exact congrArg InducedCategory.Hom.hom e.hom.1.w

end HodgeAtoms.Stack
