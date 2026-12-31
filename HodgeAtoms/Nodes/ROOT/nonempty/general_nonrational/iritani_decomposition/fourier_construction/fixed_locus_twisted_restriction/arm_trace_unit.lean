module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_on_composite_scheme_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_trace_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_locally_perfect
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.etale_trace_unfold.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.trace_iso_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.traceDualityMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective.api
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api

public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
/-- A square of duality morphisms valued in chosen presentations of the unit
remains a square after identifying both presentations with the units. -/
theorem bigJFixed_arm_trace_unit {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
    (G : C ⥤ D) [G.Monoidal] {U : C} {V : D}
    (i : 𝟙_ C ≅ U) (j : 𝟙_ D ≅ V) (v : G.obj U ⟶ V)
    (hv : G.map i.hom ≫ v ≫ j.inv = Functor.OplaxMonoidal.η G)
    {A X : C} {B Y : D} (a : A ⟶ (ihom X).obj U) (b : B ⟶ (ihom Y).obj V)
    (p : G.obj X ⟶ Y) (q : G.obj A ⟶ B)
    (h : G.map a ≫ (G.ihomComparison X).app U ≫ (ihom (G.obj X)).map v =
      q ≫ b ≫ (pre p).app V) :
    G.map (a ≫ (ihom X).map i.inv) ≫ (G.ihomComparison X).app (𝟙_ C) ≫
      (ihom (G.obj X)).map (Functor.OplaxMonoidal.η G) =
    q ≫ (b ≫ (ihom Y).map j.inv) ≫ (pre p).app (𝟙_ D) := by
  have e : G.map i.inv ≫ Functor.OplaxMonoidal.η G = v ≫ j.inv := by
    rw [← hv, ← Category.assoc, ← Functor.map_comp, i.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have n := (G.ihomComparison X).naturality i.inv
  dsimp only [Functor.comp_map] at n
  rw [Functor.map_comp, Category.assoc, ← Category.assoc (G.map ((ihom X).map i.inv)), n,
    Category.assoc, ← Functor.map_comp, e, Functor.map_comp,
    ← Category.assoc ((G.ihomComparison X).app U), ← Category.assoc, h,
    Category.assoc, Category.assoc, ← (pre p).naturality, Category.assoc]
end HodgeAtoms.Stack
