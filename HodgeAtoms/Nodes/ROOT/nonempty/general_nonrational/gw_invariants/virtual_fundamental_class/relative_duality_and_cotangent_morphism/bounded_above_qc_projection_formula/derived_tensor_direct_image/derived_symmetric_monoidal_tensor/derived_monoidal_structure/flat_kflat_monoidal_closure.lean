module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.tensor_kflat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.tensor_flat_terms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.unit_flat_terms
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

/-- The existing flat-term K-flat object property is monoidal for the native cochain tensor. -/
@[blueprint "change.cbc22f1baff4648ec58d5bea"]
theorem flat_kflat_monoidal_closure :
    ObjectProperty.IsMonoidal (fun K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ =>
      CochainComplex.IsKFlat K ∧ ∀ n, Flat R (K.X n)) where
  prop_unit := by
    refine ⟨⟨?_⟩, unit_flat_terms R⟩
    intro Q hQ n
    exact (hQ n).of_iso (HomologicalComplex.leftUnitor Q).symm
  prop_tensor K G hK hG :=
    ⟨tensor_kflat R K G hK.1 hG.1, tensor_flat_terms R K G hK.2 hG.2⟩
