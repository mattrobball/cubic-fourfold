module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_situations
import Mathlib.CategoryTheory.ObjectProperty.Kernels
import StacksFrontier.AlgebraicGeometry.Flatness.BlowUpSquare.GoodBlowupCohomologyRank

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

/-- `IsDmSmallQcoh` holds exactly when every homology sheaf of the object, computed for the
small-Hom derived-category instance, is quasi-coherent over the commutative structure sheaf. -/
theorem isDmSmallQcoh_iff {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (K : @DerivedCategory (DifferentialStackModules X) _ _
      (smallEtaleHasDerivedCategory X)) :
    IsDmSmallQcoh hX K ↔ ∀ i : ℤ,
      SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
        ((@DerivedCategory.homologyFunctor _ _ _
          (smallEtaleHasDerivedCategory X) i).obj K) := by
  letI := derivedSheafLocallySmall
    (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
  let W := HomologicalComplex.quasiIso (DifferentialStackModules X) (ComplexShape.up ℤ)
  let small : HasDerivedCategory.{u + 1} (DifferentialStackModules X) :=
    MorphismProperty.hasLocalizationOfLocallySmall W
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  let e := (structureSheafDerivedModuleEquivalence X hX).choose_spec.choose_spec.choose
  have heqc : ∀ E : @DerivedCategory
        (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) _ _
        (HasDerivedCategory.standard _),
      qcDerivedSubcategory X.toSchPseudofunctor E ↔
        ∀ i : ℤ, SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
          ((@DerivedCategory.homologyFunctor _ _ _
            (HasDerivedCategory.standard _) i).obj (e.functor.obj E)) :=
    (structureSheafDerivedModuleEquivalence X hX).choose_spec.choose_spec.choose_spec.2
  have hinv : (etaleDerivedModuleEquivalence X hX).inverse =
      (Localization.uniq (@DerivedCategory.Q _ _ _ small)
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)) W).functor ⋙
        e.inverse :=
    etaleDerivedModuleEquivalence_inverse X hX
  have hdef : IsDmSmallQcoh hX K =
      qcDerivedSubcategory X.toSchPseudofunctor
        (((Localization.uniq (@DerivedCategory.Q _ _ _ (smallEtaleHasDerivedCategory X))
            (@DerivedCategory.Q _ _ _ small) W).functor ⋙
          (etaleDerivedModuleEquivalence X hX).inverse).obj K) := by
    have h1 : IsDmSmallQcoh hX K = (dmStackQcohDerivedCategory X hX).1.D_qc
        (((Localization.uniq (@DerivedCategory.Q _ _ _ (smallEtaleHasDerivedCategory X))
            (@DerivedCategory.Q _ _ _ small) W).functor ⋙
          (etaleDerivedModuleEquivalence X hX).inverse).obj K) := rfl
    rw [h1, (dmStackQcohDerivedCategory X hX).2.1]
  rw [hdef, hinv]
  simp only [Functor.comp_obj]
  constructor
  · intro h i
    have h2 : ∀ j : ℤ, SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
        ((@DerivedCategory.homologyFunctor _ _ _
          (HasDerivedCategory.standard _) j).obj
          ((Localization.uniq (@DerivedCategory.Q _ _ _ small)
            (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)) W).functor.obj
            ((Localization.uniq (@DerivedCategory.Q _ _ _ (smallEtaleHasDerivedCategory X))
              (@DerivedCategory.Q _ _ _ small) W).functor.obj K))) := by
      intro j
      have hEA := (heqc _).mp h j
      exact (SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).prop_of_iso
        ((@DerivedCategory.homologyFunctor _ _ _
          (HasDerivedCategory.standard _) j).mapIso (e.counitIso.app _)) hEA
    have h3 := (Stacks.BlowUpComplexes.homologyUniqIso small (HasDerivedCategory.standard _)
      ((Localization.uniq (@DerivedCategory.Q _ _ _ (smallEtaleHasDerivedCategory X))
        (@DerivedCategory.Q _ _ _ small) W).functor.obj K) i).symm
    have h4 := (Stacks.BlowUpComplexes.homologyUniqIso (smallEtaleHasDerivedCategory X)
      small K i).symm
    exact (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).prop_of_iso h4
      ((SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).prop_of_iso h3 (h2 i))
  · intro h
    apply (heqc _).mpr
    intro i
    have h2 := Stacks.BlowUpComplexes.homologyUniqIso small (HasDerivedCategory.standard _)
      ((Localization.uniq (@DerivedCategory.Q _ _ _ (smallEtaleHasDerivedCategory X))
        (@DerivedCategory.Q _ _ _ small) W).functor.obj K) i
    have h3 := Stacks.BlowUpComplexes.homologyUniqIso (smallEtaleHasDerivedCategory X)
      small K i
    have h4 : SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
        ((@DerivedCategory.homologyFunctor _ _ _
          (HasDerivedCategory.standard _) i).obj
          ((Localization.uniq (@DerivedCategory.Q _ _ _ small)
            (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)) W).functor.obj
            ((Localization.uniq (@DerivedCategory.Q _ _ _ (smallEtaleHasDerivedCategory X))
              (@DerivedCategory.Q _ _ _ small) W).functor.obj K))) :=
      (SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).prop_of_iso h2
        ((SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).prop_of_iso h3
          (h i))
    exact (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).prop_of_iso
      ((@DerivedCategory.homologyFunctor _ _ _
        (HasDerivedCategory.standard _) i).mapIso (e.counitIso.app _)).symm h4

open CategoryTheory Limits MonoidalCategory Opposite in
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image in
open scoped Bicategory MonObj Pseudofunctor.StrongTrans in
set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1 in
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor in
/-- Naturality of the derived projection-formula isomorphism in the object. -/
theorem StackProjectionFormulaData.derivedProjectionIso_natural {U M : StackInGroupoids.{u}}
    {π : StackInGroupoids.Hom U M} {hM : IsDeligneMumford M} {hU : IsDeligneMumford U}
    {A : DifferentialStackModules M}
    (pf : StackProjectionFormulaData π hM hU A)
    {K₁ K₂ : DerivedCategory.{u + 1} (DifferentialStackModules M)}
    (hK₁ : IsDmSmallQcoh hM K₁) (hK₂ : IsDmSmallQcoh hM K₂) (f : K₁ ⟶ K₂) :
    (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).map
        ((dmStackDerivedPullback π hM hU).map f) ≫
        (pf.derivedProjectionIso K₂ hK₂).hom =
      (pf.derivedProjectionIso K₁ hK₁).hom ≫
        (f ⊗ₘ 𝟙 ((DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj A)) := by
  let φ := inducedEtaleRingedToposMorphism π hM hU
  let Rφ := unboundedTotalDirectImage φ
  let Lφ := Sheaf.ringedToposTotalLeftPullback
    (structureSheafCommRing M.toSchPseudofunctor)
    (structureSheafCommRing U.toSchPseudofunctor) φ
  let unitU := 𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules U))
  let A' : DerivedCategory.{u + 1} (DifferentialStackModules M) :=
    (DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj A
  let cpm := Sheaf.canonicalProjectionMorphism
    (structureSheafCommRing M.toSchPseudofunctor)
    (structureSheafCommRing U.toSchPseudofunctor) φ
  let e₁ := @asIso _ _ _ _ (cpm.1 unitU K₁) (pf.derivedProjection_isIso K₁ hK₁)
  let e₂ := @asIso _ _ _ _ (cpm.1 unitU K₂) (pf.derivedProjection_isIso K₂ hK₂)
  have hdef : ∀ (K : DerivedCategory.{u + 1} (DifferentialStackModules M))
      (hK : IsDmSmallQcoh hM K),
      (pf.derivedProjectionIso K hK).hom =
        Rφ.map (λ_ (Lφ.obj K)).inv ≫
          (@asIso _ _ _ _ (cpm.1 unitU K) (pf.derivedProjection_isIso K hK)).inv ≫
          (pf.derivedDirectImageUnitIso.hom ⊗ₘ 𝟙 K) ≫
          (β_ A' K).hom := by
    intro K hK
    rfl
  change Rφ.map (Lφ.map f) ≫ (pf.derivedProjectionIso K₂ hK₂).hom =
    (pf.derivedProjectionIso K₁ hK₁).hom ≫ (f ⊗ₘ 𝟙 A')
  rw [hdef K₂ hK₂, hdef K₁ hK₁]
  have hstep1 : Rφ.map (Lφ.map f) ≫ Rφ.map (λ_ (Lφ.obj K₂)).inv =
      Rφ.map (λ_ (Lφ.obj K₁)).inv ≫ Rφ.map (𝟙 unitU ⊗ₘ Lφ.map f) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    apply (cancel_epi (λ_ (Lφ.obj K₁)).hom).1
    rw [Iso.hom_inv_id_assoc]
    have h := MonoidalCategory.leftUnitor_naturality (Lφ.map f)
    rw [← MonoidalCategory.id_tensorHom] at h
    have h1 := congrArg (· ≫ (λ_ (Lφ.obj K₂)).inv) h
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h1
    exact h1.symm
  have hstep2 : Rφ.map (𝟙 unitU ⊗ₘ Lφ.map f) ≫ e₂.inv =
      e₁.inv ≫ (𝟙 (Rφ.obj unitU) ⊗ₘ f) := by
    have key : e₁.hom ≫ Rφ.map (𝟙 unitU ⊗ₘ Lφ.map f) =
        (𝟙 (Rφ.obj unitU) ⊗ₘ f) ≫ e₂.hom := by
      simpa only [e₁, e₂, asIso_hom] using cpm.2.2.2 (E := unitU) (g := f)
    apply (cancel_mono e₂.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, ← key, Iso.inv_hom_id_assoc]
  have hstep3 : (𝟙 (Rφ.obj unitU) ⊗ₘ f) ≫ (pf.derivedDirectImageUnitIso.hom ⊗ₘ 𝟙 K₂) =
      (pf.derivedDirectImageUnitIso.hom ⊗ₘ 𝟙 K₁) ≫ (𝟙 A' ⊗ₘ f) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp]
  have hstep4 : (𝟙 A' ⊗ₘ f) ≫ (β_ A' K₂).hom = (β_ A' K₁).hom ≫ (f ⊗ₘ 𝟙 A') :=
    BraidedCategory.braiding_naturality (𝟙 A') f
  calc Rφ.map (Lφ.map f) ≫ Rφ.map (λ_ (Lφ.obj K₂)).inv ≫ e₂.inv ≫
        (pf.derivedDirectImageUnitIso.hom ⊗ₘ 𝟙 K₂) ≫ (β_ A' K₂).hom
      = (Rφ.map (Lφ.map f) ≫ Rφ.map (λ_ (Lφ.obj K₂)).inv) ≫ e₂.inv ≫
        (pf.derivedDirectImageUnitIso.hom ⊗ₘ 𝟙 K₂) ≫ (β_ A' K₂).hom := by
          simp only [Category.assoc]
    _ = Rφ.map (λ_ (Lφ.obj K₁)).inv ≫ (Rφ.map (𝟙 unitU ⊗ₘ Lφ.map f) ≫ e₂.inv) ≫
        (pf.derivedDirectImageUnitIso.hom ⊗ₘ 𝟙 K₂) ≫ (β_ A' K₂).hom := by
          rw [hstep1]; simp only [Category.assoc]
    _ = Rφ.map (λ_ (Lφ.obj K₁)).inv ≫ e₁.inv ≫ ((𝟙 (Rφ.obj unitU) ⊗ₘ f) ≫
        (pf.derivedDirectImageUnitIso.hom ⊗ₘ 𝟙 K₂)) ≫ (β_ A' K₂).hom := by
          rw [hstep2]; simp only [Category.assoc]
    _ = Rφ.map (λ_ (Lφ.obj K₁)).inv ≫ e₁.inv ≫
        (pf.derivedDirectImageUnitIso.hom ⊗ₘ 𝟙 K₁) ≫ ((𝟙 A' ⊗ₘ f) ≫ (β_ A' K₂).hom) := by
          rw [hstep3]; simp only [Category.assoc]
    _ = (Rφ.map (λ_ (Lφ.obj K₁)).inv ≫ e₁.inv ≫
        (pf.derivedDirectImageUnitIso.hom ⊗ₘ 𝟙 K₁) ≫ (β_ A' K₁).hom) ≫ (f ⊗ₘ 𝟙 A') := by
          rw [hstep4]; simp only [Category.assoc]

/-- `IsDmSmallQcoh` is closed under retracts. -/
theorem isDmSmallQcoh_of_retract {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {M K : @DerivedCategory (DifferentialStackModules X) _ _
      (smallEtaleHasDerivedCategory X)}
    (hK : IsDmSmallQcoh hX K) (i : M ⟶ K) (r : K ⟶ M) (hir : i ≫ r = 𝟙 M) :
    IsDmSmallQcoh hX M := by
  rw [isDmSmallQcoh_iff] at hK ⊢
  have := (HodgeAtoms.Stack.isWeakSerreClass_isQuasicoherent_smallRing hX).toIsClosedUnderKernels
  intro n
  let F := @DerivedCategory.homologyFunctor _ _ _ (smallEtaleHasDerivedCategory X) n
  let i_n : F.obj M ⟶ F.obj K := F.map i
  let r_n : F.obj K ⟶ F.obj M := F.map r
  have hir_n : i_n ≫ r_n = 𝟙 (F.obj M) := by
    dsimp only [i_n, r_n]
    rw [← F.map_comp, hir, F.map_id]
  have h0 : i_n ≫ (𝟙 (F.obj K) - r_n ≫ i_n) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hir_n, Category.id_comp, sub_self]
  have hk : Limits.IsLimit (Limits.KernelFork.ofι i_n h0) :=
    Limits.KernelFork.IsLimit.ofι i_n h0
      (fun g _ => g ≫ r_n)
      (fun g hg => by
        rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hg
        rw [Category.assoc, ← hg])
      (fun g _ m hm => by
        rw [← hm, Category.assoc, hir_n, Category.comp_id])
  exact (SheafOfModules.isQuasicoherent
    (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).prop_of_isLimit_kernelFork
    hk (hK n) (hK n)

end HodgeAtoms
