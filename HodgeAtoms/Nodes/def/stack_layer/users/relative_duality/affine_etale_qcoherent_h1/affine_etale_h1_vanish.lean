module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_slice_h1
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_slice_cech_qc_acyclic

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

attribute [local instance] HasExt.standard

namespace HodgeAtoms.Stack

universe u

/-- For every positive degree `n`, the degree-`n` sheaf cohomology of a quasi-coherent module
on a slice over an affine étale object is a subsingleton. -/
@[blueprint "def.stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_h1_vanish"]
theorem affineEtaleH1Vanish (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X)
    (M : SheafOfModules.{u + 1} (structureSheaf X))
    (A : Scheme.{u}) (hA : IsAffine A)
    (e : U.V ≅ AlgSpace.ofScheme.obj A)
    (hM : (M.over U).IsQuasicoherent) (n : ℕ) (hn : 0 < n) :
    Subsingleton (Sheaf.H ((SheafOfModules.toSheaf _).obj (M.over U)) n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  match m with
  | 0 =>
    exact affineEtaleSliceH1 X U M A hA e hM
  | k + 1 =>
    exact affineEtaleSliceCechQCAcyclic X U M A hA e hM (k + 2)
      (Nat.succ_lt_succ (Nat.succ_pos k))

end HodgeAtoms.Stack
