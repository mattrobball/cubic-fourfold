module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.Monoidal.Braiding
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

/-- Acyclicity of the direct-sum total tensor is invariant under exchanging its factors. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions.tensor_quasi_iso.tensor_acyclic_symm"]
theorem tensor_acyclic_symm
    (P G : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) :
    haveI : HasTensor P G := HomologicalComplex.instHasTensorOfHasTensorX P G
    haveI : HasTensor G P := HomologicalComplex.instHasTensorOfHasTensorX G P
    (tensorObj P G).Acyclic ↔ (tensorObj G P).Acyclic := by
  let e : tensorObj P G ≅ tensorObj G P :=
    -- the Koszul (signed) braiding from TauCeti
    HomologicalComplex.tensorBraiding P G
  simp only [HomologicalComplex.acyclic_iff]
  exact ⟨fun h i => (h i).of_iso e, fun h i => (h i).of_iso e.symm⟩

end
