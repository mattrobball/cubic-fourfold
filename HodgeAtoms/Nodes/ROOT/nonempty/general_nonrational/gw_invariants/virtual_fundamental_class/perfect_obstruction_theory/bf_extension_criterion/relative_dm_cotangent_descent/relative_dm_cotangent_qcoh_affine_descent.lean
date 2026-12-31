module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- Quasi-coherence on a Deligne–Mumford stack follows from quasi-coherence on every affine
object of its small étale site. -/
@[blueprint "relative_dm_cotangent_qcoh_affine_descent"]
theorem relativeDmCotangent_qcoherent_of_affineEtaleRestrictions
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hM : ∀ U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      IsAffineEtaleObject U → (M.over U).IsQuasicoherent) :
    M.IsQuasicoherent := by
  obtain ⟨I, U, hCover, hAffine⟩ := dmAffineEtale_coversTop X hX
  letI : ∀ i, (M.over (U i)).IsQuasicoherent := fun i => hM (U i) (hAffine i)
  exact SheafOfModules.IsQuasicoherent.of_coversTop M U hCover

end HodgeAtoms.Stack
