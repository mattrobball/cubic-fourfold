module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.tensor_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.flat_tensor_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists
import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTensor

public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u w

/-- Tensoring with any complex on a ringed site preserves distinguished
triangles for the localized monoidal structure used in the obstruction map. -/
theorem derivedSheafTensorRight_triangulated {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (H : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :
    letI := derived_monoidal_structure R
    ∃ _ : (tensorRight H).CommShift ℤ, (tensorRight H).IsTriangulated := by
  let A := SheafOfModules.{u} (ringCatSheaf R)
  letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  letI := derived_monoidal_structure R
  letI := derived_symmetric_monoidal_tensor R
  let Q := DerivedCategory.Q (C := A)
  have : Q.EssSurj := Localization.essSurj Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
  obtain ⟨P⟩ := (FlatKResolution.exists R).1 (Q.objPreimage H)
  have : IsIso (Q.map P.toK) := (DerivedCategory.isIso_Q_map_iff_quasiIso A _).mpr P.quasi_iso
  let e : Q.obj P.P ≅ H := asIso (Q.map P.toK) ≪≫ Q.objObjPreimageIso H
  obtain ⟨t, _⟩ := flatTensorLeftLocalizationIso R P.P ⟨P.kFlat, P.flat_terms⟩
  obtain ⟨s, hs⟩ := derivedTensorLeft_triangulated_of_complex (curriedTensor A) P.P
    (tensorLeft (Q.obj P.P)) t
  let i : tensorLeft (Q.obj P.P) ≅ tensorRight H :=
    (curriedTensor (DerivedCategory A)).mapIso e ≪≫ BraidedCategory.tensorLeftIsoTensorRight H
  letI := Functor.CommShift.ofIso i ℤ
  have : NatTrans.CommShift i.hom ℤ := Functor.CommShift.ofIso_compatibility i ℤ
  exact ⟨inferInstance, Functor.isTriangulated_of_iso i⟩

end HodgeAtoms.Stack
