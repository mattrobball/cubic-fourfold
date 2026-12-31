module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.projectionOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_slice_charts.curve_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_slice_charts.prestable_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.morphism_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.two_fibre_product_fst_space_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.space_rep_of_modification

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Scheme models of the pullbacks of `w` along `(t ≫ Φ) ≫ s` are scheme models of the pullbacks
of the first projection of the 2-fibre product of `Φ ≫ s` and `w` along `t`. -/
private theorem modelOfComp {X' S' F' : StackInGroupoids.{0}} {E : SchPseudofunctor.{0}}
    (Φ : X'.toSchPseudofunctor ⟶ E) (s : E ⟶ S'.toSchPseudofunctor)
    (w : F'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor) {T : Scheme.{0}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ X'.toSchPseudofunctor)
    (h : ∃ (R : SpaceRep w ((t ≫ Φ) ≫ s)) (C : Scheme.{0}) (f : C ⟶ T),
      TauCeti.AlgebraicGeometry.PrestableFamily f ∧
      ∃ e : R.space ≅ yoneda.obj C, e.hom ≫ yoneda.map f = R.toBase) :
    ∃ (R : SpaceRep (TauCeti.Stack.twoFiberProduct.fst.{1, 0} (Φ ≫ s) w) t) (C : Scheme.{0})
      (f : C ⟶ T), TauCeti.AlgebraicGeometry.PrestableFamily f ∧
      ∃ e : R.space ≅ yoneda.obj C, e.hom ≫ yoneda.map f = R.toBase := by
  obtain ⟨R₀, C, f, hf, e, he⟩ := h
  obtain ⟨R₁, e₁, he₁⟩ := spaceRep_of_modification S'.isGroupoid (α_ t Φ s).inv.as R₀
  obtain ⟨R₂, h₂, he₂⟩ := spaceRep_twoFiberProduct_fst (Φ ≫ s) w t R₁
  refine ⟨R₂, C, f, hf, eqToIso h₂ ≪≫ e₁ ≪≫ e, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, he, ← he₁]
  exact he₂.symm

/-- Let `y : Y ⟶ B` be a morphism of schemes and `Φ` a family of stable maps to `Y` over `B`
parametrized by a stack `M`. The pullback to `M` of the universal prestable curve over `B` has
affine nodal scheme charts over `M`. -/
theorem stableMapSlice_hasAffineNodalSchemeCharts {B Y : Scheme.{0}} (y : Y ⟶ B) (n : ℕ)
    (M : StackInGroupoids.{0})
    (Φ : M.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor y n))
    (p₀ : stableMapSlicePseudofunctor y n ⟶ prestableCurveStack n B)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅ forgetfulMorphism y n)
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B)) :
    let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
    let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
    let pp : StackInGroupoids.Hom M BB.X :=
      Pseudofunctor.StrongTrans.vcomp Φ (sliceExtensionMap p₀)
    let qq : StackInGroupoids.Hom CC.X BB.X :=
      sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
    hasAffineNodalSchemeCharts (X := twoFibreProductStack pp qq) (S := M)
      (TauCeti.Stack.twoFiberProduct.fst pp qq) := by
  intro BB CC pp qq
  refine hasAffineNodalSchemeCharts_of_prestableModels
    (X := twoFibreProductStack pp qq) (S := M) (TauCeti.Stack.twoFiberProduct.fst pp qq) ?_
  intro T t
  exact modelOfComp (X' := M) (S' := BB.X) (F' := CC.X) Φ (sliceExtensionMap p₀) qq t
    (stableMapSlice_curveModel y n p₀ mp T (t ≫ Φ))

end HodgeAtoms.Stack
