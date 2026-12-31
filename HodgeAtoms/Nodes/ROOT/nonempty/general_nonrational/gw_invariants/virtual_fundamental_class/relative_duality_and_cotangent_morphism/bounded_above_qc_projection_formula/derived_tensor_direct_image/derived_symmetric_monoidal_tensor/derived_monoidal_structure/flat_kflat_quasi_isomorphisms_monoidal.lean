module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure.flat_kflat_monoidal_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.total_tensor_symmetry_axioms
public import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.tensor_quasi_iso

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

attribute [local instance] flat_kflat_monoidal_closure

/-- Quasi-isomorphisms restricted to the full flat-term K-flat cochain subcategory
are a monoidal morphism property for its inherited native tensor. -/
@[blueprint "change.3fd3b054be50f7194c28a72f"]
theorem flat_kflat_quasi_isomorphisms_monoidal :
    MorphismProperty.IsMonoidal
      ((HomologicalComplex.quasiIso (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)).inverseImage
        (ObjectProperty.ι (fun K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ =>
          CochainComplex.IsKFlat K ∧ ∀ n, Flat R (K.X n)))) := by
  refine {
    toIsMultiplicative := inferInstance
    whiskerRight := ?_
    whiskerLeft := ?_
  }
  · intro X Y₁ Y₂ g hg
    rw [MorphismProperty.inverseImage_iff, HomologicalComplex.mem_quasiIso_iff] at hg ⊢
    have hg0 : QuasiIso g.hom := by simpa [ObjectProperty.ι_map] using hg
    have hright : QuasiIso (HomologicalComplex.tensorHom g.hom (𝟙 X.obj)) :=
      FlatKResolution.tensor_quasi_iso R g.hom Y₁.property.1 Y₂.property.1 X.obj
    have hwhisk : g.hom ▷ X.obj = HomologicalComplex.tensorHom g.hom (𝟙 X.obj) := by
      with_unfolding_all rfl
    have hsub : (ObjectProperty.ι _).map (X ◁ g) = X.obj ◁ g.hom := by
      with_unfolding_all rfl
    have hright' : QuasiIso (g.hom ▷ X.obj) := by
      rw [hwhisk]
      exact hright
    have hsym₁ : QuasiIso (β_ X.obj Y₁.obj).hom := inferInstance
    have hsym₂ : QuasiIso (β_ X.obj Y₂.obj).hom := inferInstance
    have hnat := (sheafTotalTensorSymmetry_axioms R).1 X.obj g.hom
    have hcomp : QuasiIso ((β_ X.obj Y₁.obj).hom ≫ g.hom ▷ X.obj) :=
      quasiIso_comp _ _
    have hcomp' : QuasiIso (X.obj ◁ g.hom ≫ (β_ X.obj Y₂.obj).hom) := by
      rw [hnat]
      exact hcomp
    rw [hsub]
    exact quasiIso_of_comp_right (X.obj ◁ g.hom) (β_ X.obj Y₂.obj).hom
  · intro X₁ X₂ f hf Y
    rw [MorphismProperty.inverseImage_iff, HomologicalComplex.mem_quasiIso_iff] at hf ⊢
    have hf0 : QuasiIso f.hom := by simpa [ObjectProperty.ι_map] using hf
    have hq : QuasiIso (HomologicalComplex.tensorHom f.hom (𝟙 Y.obj)) :=
      FlatKResolution.tensor_quasi_iso R f.hom X₁.property.1 X₂.property.1 Y.obj
    have hsub : (ObjectProperty.ι _).map (f ▷ Y) =
        HomologicalComplex.tensorHom f.hom (𝟙 Y.obj) := by
      with_unfolding_all rfl
    rw [hsub]
    exact hq
