module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf

/-! # Restriction to a slice of the small étale site inverts quasi-isomorphisms -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Restriction of sheaves of modules on the small étale site `X_et` to the slice over an object
`U` is exact, and therefore sends quasi-isomorphisms of cochain complexes to isomorphisms in the
derived category of the slice. -/
@[blueprint "def.stack_layer.users.concepts.slice_restriction_inverts_quasi_iso"]
theorem sliceRestriction_inverts_quasiIso
    (X : SchPseudofunctor.{u}) (U : AlgebraicSpaceEtaleObject X) :
    (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (structureSheaf X))
      (ComplexShape.up ℤ)).IsInvertedBy
      (((SheafOfModules.overFunctor.{u + 1} (structureSheaf X) U).mapHomologicalComplex
        (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q) := by
  let F := SheafOfModules.overFunctor.{u + 1} (structureSheaf X) U
  have hF : F.PreservesHomology := by
    have hExact := sliceModuleRestriction_exact (structureSheaf X) U
    let : PreservesFiniteLimits F := hExact.1.1
    let : PreservesFiniteColimits F := hExact.1.2
    exact Functor.preservesHomology_of_preservesEpis_and_kernels F
  have h : (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (structureSheaf X))
      (ComplexShape.up ℤ)).IsInvertedBy
      (((SheafOfModules.overFunctor.{u + 1} (structureSheaf X) U).mapHomologicalComplex
        (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q) := by
    intro K L f hf
    rw [Functor.comp_map, DerivedCategory.isIso_Q_map_iff_quasiIso]
    let : QuasiIso f := (HomologicalComplex.mem_quasiIso_iff f).mp hf
    let : F.PreservesHomology := hF
    exact inferInstance
  exact h

end HodgeAtoms.Stack
