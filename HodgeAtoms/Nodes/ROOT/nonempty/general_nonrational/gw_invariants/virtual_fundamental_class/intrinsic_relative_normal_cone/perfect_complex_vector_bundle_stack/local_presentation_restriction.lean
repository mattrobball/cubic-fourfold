module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction_pullback_isFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction_cochain_comparison_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree

@[expose] public section
namespace HodgeAtoms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans Bicategory

universe u

/-- The module pull-back functor is additive, so Mathlib's functorial
construction on homological complexes applies to it. -/
noncomputable instance chartPullback_additive {V V' : Scheme.{u}}
    (hV : IsDeligneMumford (schemeStack V)) (hV' : IsDeligneMumford (schemeStack V'))
    (φ : V' ⟶ V)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack V').toSchPseudofunctor)))] :
    (CategoryTheory.Sheaf.modulePullback
      (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack V').toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (schemeStackMap φ) hV hV')).Additive := by
  let R := structureSheafCommRing (schemeStack V).toSchPseudofunctor
  let S := structureSheafCommRing (schemeStack V').toSchPseudofunctor
  let ϕ := inducedEtaleRingedToposMorphism (schemeStackMap φ) hV hV'
  exact Classical.choose (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S ϕ)

/-- Restriction of a local presentation along a morphism of scheme charts: the pulled-back
pair `(φ^*P, ι|_{V'})` is a local presentation over the target chart. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction"]
theorem localPresentation_restriction
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    (E : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))))
    {V : Scheme.{u}} (v : StackInGroupoids.Hom (schemeStack V) X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hV : IsDeligneMumford (schemeStack V))
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)))]
    (P : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor))) ℤ)
    (hPz : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (P.X n))
    (hPf : ∀ n : ℤ, n = -1 ∨ n = 0 →
      SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)) (P.X n))
    (ι : DerivedCategory.Q.obj P ≅ (dmStackDerivedPullback v hX hV).obj E)
    {V' : Scheme.{u}} (v' : StackInGroupoids.Hom (schemeStack V') X)
    (hv' : IsRepresentableWith (HoldsViaSome @Etale) v')
    (hV' : IsDeligneMumford (schemeStack V'))
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack V').toSchPseudofunctor)))]
    (φ : V' ⟶ V)
    (α : @Iso ((schemeStack V').toSchPseudofunctor ⟶ X.toSchPseudofunctor) _
      v' ((schemeStackMap φ).vcomp v)) :
    let cα := Iso.app
      (dmEtaleDerivedTwoMorphism hX hV' α ≪≫
        dmDerivedPullbackCompIso v (schemeStackMap φ) hX hV hV') E
    let cP := (Sheaf.ringedToposPullbackCochainComparison
      (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack V').toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (schemeStackMap φ) hV hV')).app P
    (∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero ((((CategoryTheory.Sheaf.modulePullback
      (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack V').toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (schemeStackMap φ) hV hV')).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P).X n)) ∧
      (∀ n : ℤ, n = -1 ∨ n = 0 →
        SheafOfModules.isFiniteLocallyFree
          (ringCatSheaf (structureSheafCommRing (schemeStack V').toSchPseudofunctor))
          ((((CategoryTheory.Sheaf.modulePullback
      (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack V').toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (schemeStackMap φ) hV hV')).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P).X n)) ∧
      Nonempty { comparison : DerivedCategory.Q.obj (((CategoryTheory.Sheaf.modulePullback
      (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack V').toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (schemeStackMap φ) hV hV')).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P) ≅
          (dmStackDerivedPullback v' hX hV').obj E //
        cP ≫ comparison.hom =
          ((dmStackDerivedPullback (schemeStackMap φ) hV hV').mapIso ι ≪≫ cα.symm).hom } := by
  intro cα cP
  refine ⟨?_, ?_, ?_⟩
  · intro n hn₁ hn₀
    have hZ : IsZero (P.X n) := hPz n hn₁ hn₀
    have hobj : (((CategoryTheory.Sheaf.modulePullback
        (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
        (structureSheafCommRing (schemeStack V').toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (schemeStackMap φ) hV hV')).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P).X n =
        (CategoryTheory.Sheaf.modulePullback
          (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
          (structureSheafCommRing (schemeStack V').toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism (schemeStackMap φ) hV hV')).obj (P.X n) := rfl
    rw [hobj]
    exact CategoryTheory.Functor.map_isZero _ hZ
  · intro n hn
    exact localPresentation_restriction_pullback_isFiniteLocallyFree hV hV' (schemeStackMap φ)
      (P.X n) (hPf n hn)
  · have : IsIso cP := by
      exact localPresentation_restriction_cochain_comparison_iso
        (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
        (structureSheafCommRing (schemeStack V').toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (schemeStackMap φ) hV hV') P hPz hPf
    refine ⟨(asIso cP).symm ≪≫
      (dmStackDerivedPullback (schemeStackMap φ) hV hV').mapIso ι ≪≫ cα.symm, ?_⟩
    change (asIso cP).hom ≫ (asIso cP).inv ≫
      ((dmStackDerivedPullback (schemeStackMap φ) hV hV').mapIso ι ≪≫ cα.symm).hom = _
    exact (asIso cP).hom_inv_id_assoc _

end HodgeAtoms
