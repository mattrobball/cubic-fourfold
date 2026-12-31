module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_qcoh_cover_family
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_qcoh_finite_refine
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_qcoh_disjoint_assemble
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_descent_from_single_affine_cover

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- On the slice of `X_et` over an affine étale object `U`, every quasi-coherent module has a
global presentation. -/
@[blueprint "def.stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_qcoh_presentation"]
theorem affineEtaleQcohPresentation (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X)
    (A : Scheme.{u}) (_hA : IsAffine A)
    (_e : U.V ≅ AlgSpace.ofScheme.obj A)
    (F : SheafOfModules.{u + 1} ((structureSheaf X).over U))
    (_hF : F.IsQuasicoherent) : Nonempty F.Presentation := by
  obtain ⟨I, W, j, hcov, haff, hpres⟩ := affineEtaleQcohCoverFamily X U F _hF
  obtain ⟨n, W', j', hcov', haff', hpres'⟩ :=
    affineEtaleQcohFiniteRefine X U A _hA _e F I W j hcov haff hpres
  obtain ⟨V, hVaff, hVcov, hFV⟩ :=
    affineEtaleQcohDisjointAssemble X U A _hA _e F n W' j' hcov' haff' hpres'
  obtain ⟨M, φ, hφ⟩ :=
    affineEtaleDescentFromSingleAffineCover X U A _hA _e V hVaff hVcov F hFV
  obtain ⟨g⟩ :=
    sheafOfModules_iso_of_cover_compatible_iso Over.mkIdTerminal.{u + 1, u + 1} hVcov φ hφ
  obtain ⟨P⟩ := nonempty_presentation_associatedSheaf
    ((structureSheaf X).over U) Over.mkIdTerminal M
  exact ⟨P.ofIsIso g.hom⟩

end HodgeAtoms.Stack
