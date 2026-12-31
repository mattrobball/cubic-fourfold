module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.invertible_sheaf_projective_bundle_pi_is_iso
import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualQuasicoherent
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.Topology.Sheaves.Abelian
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.CategoryTheory.Sites.Limits
import TauCeti.CategoryTheory.Sites.Whiskering

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section ProjectiveCompletionData

attribute [local instance] CategoryTheory.uliftCategory

variable {S : Scheme.{u}} (X : StackOver S) (hX : IsDeligneMumford X.X)
  {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
  (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)

























/-- The projection `projectiveBundleπ` of the dual of the trivial rank-one bundle `𝒪_T^∨` is an
isomorphism. -/
theorem projectiveBundleπ_trivialDual_isIso (T : Scheme.{u}) :
    let ODual := dualQuasicoherent
      ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))
    IsIso (@Scheme.Modules.projectiveBundleπ T ODual.obj ODual.property) := by
  let L := TauCeti.AlgebraicGeometry.InvertibleSheaf.dual (InvertibleSheaf.trivial T)
  let Q := dualQuasicoherent
    ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))
  have hL : IsIso L.obj.projectiveBundleπ :=
    HodgeAtoms.invertibleSheaf_projectiveBundleπ_isIso L
  have hObj : L.obj = Q.obj := by
    simp only [L, dualQuasicoherent, TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj,
      FiniteLocallyFreeSheaf.dual_obj, SheafOfModules.dual]
    rfl
  let LQ : QuasicoherentSheaf T := ⟨L.obj, by infer_instance⟩
  have hLQ : LQ = Q := by
    apply ObjectProperty.FullSubcategory.ext
    exact hObj
  change IsIso (@Scheme.Modules.projectiveBundleπ T Q.obj Q.property)
  have hL' : IsIso (@Scheme.Modules.projectiveBundleπ T LQ.obj LQ.property) := hL
  exact hLQ ▸ hL'


























end ProjectiveCompletionData

end HodgeAtoms.Stack
