module

public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cone_embedding_chart_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stack_lift

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Factorization through the scheme side of a cartesian chart is equivalent
to a lift of its image in the stack. -/
theorem scheme_chart_factor_iff {X Y : StackInGroupoids.{u}} {U A S : Scheme.{u}}
    {j : StackInGroupoids.Hom (schemeStack U) X} {p : U ⟶ A}
    {w : StackInGroupoids.Hom X Y} {a : StackInGroupoids.Hom (schemeStack A) Y}
    (h : IsTwoCartesian j (schemeStackMap p) w a) (v : S ⟶ A) :
    (∃ r : S ⟶ U, r ≫ p = v) ↔ ∃ x : X.toSchPseudofunctor.obj ⟨op S⟩,
      Nonempty ((w.app ⟨op S⟩).toFunctor.obj x ≅
        (a.app ⟨op S⟩).toFunctor.obj (schemePt v)) := by
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨e⟩ := h.twoCell
    refine ⟨(j.app _).toFunctor.obj (schemePt r), ⟨?_⟩⟩
    rw [← schemeStackMap_obj_schemePt p (op S) r]
    exact (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op S⟩)).app (schemePt r)
  · rintro ⟨x, ⟨e⟩⟩
    obtain ⟨⟨⟨r⟩⟩, -, he⟩ := exists_lift_of_isTwoCartesian h S x (schemePt v) e
    rw [← schemePt_eq_mk r, schemeStackMap_obj_schemePt, schemePt_eq_mk, schemePt_eq_mk] at he
    exact ⟨r, Discrete.eq_of_hom he.some.hom⟩

end HodgeAtoms.Stack
