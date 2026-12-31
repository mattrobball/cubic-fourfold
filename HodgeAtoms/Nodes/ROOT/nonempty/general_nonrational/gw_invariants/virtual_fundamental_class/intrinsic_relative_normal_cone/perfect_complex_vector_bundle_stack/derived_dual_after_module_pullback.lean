module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_dual_after_module_pullback_degreewise_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_dual_after_module_pullback_total_derived_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

/-- Pulling back and taking the derived dual of a bounded finite locally free complex
is computed by ordinary pullback followed by the signed termwise dual, naturally in the complex. -/
@[blueprint "derived_dual_after_module_pullback"]
theorem finiteLocallyFree_pullbackDerivedDual
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (T : Sheaf K CommRingCat.{u})
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf T))]
    (v : Sheaf.RingedToposMorphism R T) (a b : ℤ) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    let B := SheafOfModules.{u} (ringCatSheaf T)
    let P : ObjectProperty (CochainComplex A ℤ) := fun L =>
      (∀ i, i < a ∨ b < i → IsZero (L.X i)) ∧
        ∀ i, a ≤ i → i ≤ b → SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (L.X i)
    letI := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R T v).choose
    letI := derived_monoidal_structure T
    letI := (derivedSheafMonoidalClosed T).some
    let L := Sheaf.ringedToposTotalLeftPullback R T v
    let RHom : (DerivedCategory B)ᵒᵖ ⥤ DerivedCategory B :=
      (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    Nonempty
      ((P.ι ⋙ DerivedCategory.Q ⋙ L).op ⋙ RHom ≅
        (P.ι ⋙ (Sheaf.modulePullback R T v).mapHomologicalComplex (ComplexShape.up ℤ)).op ⋙
          sheafCochainDual T ⋙ DerivedCategory.Q) := by
  obtain ⟨ePull, -⟩ := finiteLocallyFree_totalPullbackDerivedDualComparison R T v a b
  obtain ⟨eDual⟩ := finiteLocallyFree_degreewisePullbackDerivedDual R T v a b
  exact ⟨ePull ≪≫ eDual⟩

end HodgeAtoms
