module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import StacksFrontier.Topology.Sheaves.Cohomology.KFlat.Defs
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.scheme_tensor_obj_tensor_complex_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions.tensor_quasi_iso.tensor_acyclic_symm
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.BifunctorReductionMachinery.TotalComplexDescent
import StacksFrontier.CategoryTheory.Sites.Modules.ConstantModuleNakayama

public noncomputable section

open CategoryTheory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

/-- Project K-flatness (left tensor preserves acyclicity) implies Stacks K-flatness
(Tag 06YN: right tensor against an acyclic complex is acyclic). The two total
complexes agree up to the Koszul braiding and `schemeTensorObjTensorComplexIso`. -/
@[blueprint "stacks_kflat_of_isKFlat"]
theorem stacksIsKFlat_of_isKFlat
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    (hK : CochainComplex.IsKFlat K) :
    Stacks.SheafOfModules.IsKFlat R K := by
  intro F hF
  have hRight := (tensor_acyclic_symm R K F).mp (hK.acyclic_tensor F hF)
  let : MonoidalCategory (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf R)) :=
    Stacks.Root.SheafOfModules.monoidalCategory R
  obtain ⟨e⟩ := schemeTensorObjTensorComplexIso R F K
  exact Stacks.HomologicalComplex.acyclic_of_iso' e.symm hRight

end HodgeAtoms
