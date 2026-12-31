module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.faithful_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.faithful.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_slice_charts.geometry

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Let `y : Y ⟶ B` be a morphism of schemes and `Φ` a family of stable maps to `Y` over `B` on a
Deligne–Mumford stack `M`. If `Φ` is faithful on the groupoids over every scheme, then the map
from `M` to the stack of prestable curves over `B` is representable by algebraic spaces. -/
theorem stableMapSlice_toPrestableCurves_isRepresentable {B Y : Scheme.{0}} (y : Y ⟶ B) (n : ℕ)
    {M : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hF : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((stableMapSlicePseudofunctor y n).obj ⟨V⟩))
    (Φ : M.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor y n))
    (hΦ : ∀ T : Scheme.{0}, ((Φ.app ⟨op T⟩).toFunctor).Faithful)
    (p₀ : stableMapSlicePseudofunctor y n ⟶ prestableCurveStack n B)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅ forgetfulMorphism y n)
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B)) :
    let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
    let pp : StackInGroupoids.Hom M BB.X :=
      Pseudofunctor.StrongTrans.vcomp Φ (sliceExtensionMap p₀)
    IsRepresentableWith (fun _ _ _ => True) pp := by
  intro BB pp
  refine isRepresentableWith_of_faithful pp hM (prestableCurveSlice_isAlgebraicStack B n hBG hBS)
    fun b => ?_
  have h1 := hΦ b.unop
  have h2 := sliceExtensionMap_faithful p₀ hF
    (fun U => faithful_of_lift_forgetfulMorphism y n p₀ mp ⟨op U⟩) b.unop
  exact Functor.Faithful.comp (Φ.app ⟨b⟩).toFunctor ((sliceExtensionMap p₀).app ⟨b⟩).toFunctor

end HodgeAtoms.Stack
