module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_scheme_source_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_projection_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_scheme_pullback_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison.api
public import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.schemeNodalSquareCell
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_equivalent_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_scheme_qc_separated
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

attribute [local instance] _root_.Child1

set_option backward.isDefEq.respectTransparency false

local notation "DM[" X "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)

/-- Realize the source and the apex by schemes, carrying along the object,
the geometric hypotheses, and invertibility of the specified mate. -/
theorem dmSchemeBaseChange_exists_scheme_square
    {X : StackInGroupoids.{u}} {S W : Scheme.{u}}
    (f : StackInGroupoids.Hom X (schemeStack S))
    (k : StackInGroupoids.Hom (schemeStack W) (schemeStack S))
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford (schemeStack S))
    (hW : IsDeligneMumford (schemeStack W))
    (hV : IsDeligneMumford (twoFibreProductStack f k))
    (hf : IsRepresentableWith (fun _ _ q => IsQuasiCompactHom q ∧ IsSeparatedHom q) f)
    (hfScheme : IsRepresentableWith (fun Z _ _ => Functor.IsRepresentable Z) f)
    (b : W ⟶ S) (hb : schemeStackMap b = k)
    (E : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(X))))
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj E).IsQuasicoherent) :
    ∃ (T : Scheme.{u}) (a : T ⟶ S)
      (K : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(schemeStack T)))),
      (QuasiCompact a ∧ IsSeparated a) ∧
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj K).IsQuasicoherent) ∧
      (IsIso ((dmDerivedBaseChangeComparison f k hX hS hW hV).app E) ↔
        IsIso ((dmDerivedBaseChangeComparisonOfCell (schemeStackMap a) (schemeStackMap b)
          (schemeStackMap (pullback.fst a b)) (schemeStackMap (pullback.snd a b))
          (schemeNodalSquareCell (IsPullback.of_hasPullback a b)) DM[T] hS DM[pullback a b] hW
          (dmDerivedPullbackCompIso (schemeStackMap b) (schemeStackMap (pullback.snd a b))
            hS hW DM[pullback a b])
          (dmDerivedPullbackCompIso (schemeStackMap a) (schemeStackMap (pullback.fst a b))
            hS DM[T] DM[pullback a b])).app K)) := by
  subst k
  obtain ⟨T, e, he⟩ := exists_scheme_source_equiv f hfScheme
  obtain ⟨a, ha⟩ := exists_schemeStackMap_eq_vcomp f e
  obtain ⟨l, hl, ⟨hFst⟩, ⟨hSnd⟩⟩ :=
    exists_scheme_pullback_projection_equiv f (schemeStackMap b) e he a b ha rfl
  refine ⟨T, a, (dmStackDerivedPullback e hX DM[T]).obj E, ?_, ?_, ?_⟩
  · apply schemeStackMap_quasiCompact_isSeparated
    rw [ha]
    exact hf.comp_equivalence e.equivalenceOfIsEquivalence
  · rw [dmStackDerivedPullback_eq]
    exact stacksTag08F4DerivedPullbackQcoh e hX DM[T] E hE
  · obtain ⟨-, -, -, -, -, -, -, comp⟩ :=
      dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
    rw [dmDerivedBaseChangeComparison_eq, comp, comp]
    let : Category (Pseudofunctor.StrongTrans
        (schemeStack (pullback a b)).toSchPseudofunctor X.toSchPseudofunctor) :=
      Pseudofunctor.StrongTrans.homCategory
    exact dmDerivedBaseChangeComparisonOfCell_isIso_iff_of_equivalent_source
      hS hW hX hV DM[T] DM[pullback a b] f (schemeStackMap b)
      (TauCeti.Stack.twoFiberProduct.fst f (schemeStackMap b))
      (TauCeti.Stack.twoFiberProduct.snd f (schemeStackMap b))
      (schemeStackMap a) (schemeStackMap (pullback.fst a b)) (schemeStackMap (pullback.snd a b))
      e l he hl (twoFibreProductComm f (schemeStackMap b))
      (schemeNodalSquareCell (IsPullback.of_hasPullback a b)) (eqToIso ha.symm) hFst.symm hSnd E

end HodgeAtoms.Stack
