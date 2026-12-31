module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.space_pullback.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.DmSquare
universe u
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
open TauCeti.AlgebraicGeometry.Spaces
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))

/-- A compatible comparison of two points of a Cartesian curve chart
comes from a unique identification of the scheme points. -/
theorem bigJFixed_ambient_point {B C : StackInGroupoids.{0}}
    {D X : Scheme.{0}} {p : St[B] ⟶ St[C]} {w : St[schemeStack X] ⟶ St[C]}
    {v : St[schemeStack D] ⟶ St[B]} {s : D ⟶ X}
    {χ : v ≫ p ≅ sm(s;D,X) ≫ w}
    (h : IsTwoCartesianWithCell p w v sm(s;D,X) χ)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (x y : St[schemeStack D].obj V) (z : St[schemeStack X].obj V)
    (i : ((schemeStackMap s).app V).toFunctor.obj x ⟶ z)
    (j : ((schemeStackMap s).app V).toFunctor.obj y ⟶ z)
    (a : (v.app V).toFunctor.obj x ⟶ (v.app V).toFunctor.obj y)
    (ha : (p.app V).toFunctor.map a ≫ cellAt χ.hom V y ≫ (w.app V).toFunctor.map j =
      cellAt χ.hom V x ≫ (w.app V).toFunctor.map i) :
    ∃ e : x = y, (v.app V).toFunctor.map (eqToHom e) = a := by
  have hj : IsIso j := ((schemeStack X).isGroupoid V.as.unop).all_isIso j
  obtain ⟨b,hb,_⟩ := (isTwoCartesianWithCell_iff_points.mp h).2.1 V x y a (i ≫ inv j) (by
    erw [Functor.map_comp,← Category.assoc (cellAt χ.hom V x),← ha,Category.assoc,
      Category.assoc,← Functor.map_comp,IsIso.hom_inv_id,CategoryTheory.Functor.map_id,
      Category.comp_id]; rfl)
  have e : x = y := by
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    exact congrArg (fun z => ULift.up (Discrete.mk z)) (Discrete.eq_of_hom b)
  exact ⟨e,(congrArg (v.app V).toFunctor.map (show eqToHom e = b from Discrete.hom_eq (X := _) (Y := _))).trans hb⟩
end HodgeAtoms.Stack
