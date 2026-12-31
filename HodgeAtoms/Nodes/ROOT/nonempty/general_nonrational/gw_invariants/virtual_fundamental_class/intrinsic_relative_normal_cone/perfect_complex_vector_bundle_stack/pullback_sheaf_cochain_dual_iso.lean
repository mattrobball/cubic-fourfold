module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_dual_total_left_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_dual_after_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso

public section

open CategoryTheory Opposite MonoidalCategory
open CategoryTheory.Limits
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

/-- Pullback along a morphism of ringed topoi commutes with the signed termwise dual
of a bounded complex of finite locally free modules, in the derived category. -/
@[blueprint "pullback_sheaf_cochain_dual_iso"]
theorem pullback_sheafCochainDual_derived_iso
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (T : Sheaf K CommRingCat.{u})
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf T))]
    (v : Sheaf.RingedToposMorphism R T)
    [(Sheaf.modulePullback R T v).PreservesZeroMorphisms]
    [Limits.HasPullbacks C]
    (Kc : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (a b : ℤ)
    (hK : ∀ i, (i < a ∨ b < i) → Limits.IsZero (Kc.X i))
    (hKfree : ∀ i, a ≤ i → i ≤ b →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (Kc.X i)) :
    Nonempty (DerivedCategory.Q.obj
        (((Sheaf.modulePullback R T v).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((sheafCochainDual R).obj (op Kc))) ≅
      DerivedCategory.Q.obj ((sheafCochainDual T).obj
        (op (((Sheaf.modulePullback R T v).mapHomologicalComplex (ComplexShape.up ℤ)).obj Kc)))) := by
  letI := derived_monoidal_structure R
  letI : MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
    derivedSheafMonoidalClosedData R
  letI := derived_monoidal_structure T
  letI : MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf T))) :=
    derivedSheafMonoidalClosedData T
  let L := Sheaf.ringedToposTotalLeftPullback R T v
  have heD : ∀ i : ℤ, (((sheafCochainDual R).obj (op Kc)).X i) ≅
      (ihom (Kc.X (-i))).obj (𝟙_ _) :=
    fun i => CochainComplex.scaleDifferentialXIso _ (fun j => (j + 1).negOnePow) i
  have hihom : ∀ M : SheafOfModules.{u} (ringCatSheaf R), Limits.IsZero M →
      ∀ N : SheafOfModules.{u} (ringCatSheaf R), Limits.IsZero ((ihom M).obj N) := by
    intro M hM N
    rw [Limits.IsZero.iff_id_eq_zero]
    apply MonoidalClosed.uncurry_injective
    exact ((MonoidalCategory.tensorRight _).map_isZero hM).eq_of_src _ _
  have hzero : ∀ i : ℤ, i < -b ∨ -a < i →
      Limits.IsZero (((sheafCochainDual R).obj (op Kc)).X i) :=
    fun i hi => (hihom _ (hK (-i) (by omega)) _).of_iso (heD i)
  have hflf : ∀ i : ℤ, -b ≤ i → i ≤ -a →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf R)
        (((sheafCochainDual R).obj (op Kc)).X i) := by
    intro i hi0 hi1
    have hflfi : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R)
        ((ihom (Kc.X (-i))).obj (𝟙_ _)) := by
      haveI : (Kc.X (-i)).IsLocallyFree := (hKfree (-i) (by omega) (by omega)).1
      haveI : (Kc.X (-i)).IsFinitePresentation := (hKfree (-i) (by omega) (by omega)).2
      haveI : (Kc.X (-i)).IsFiniteType := inferInstance
      exact SheafOfModules.isFiniteLocallyFree_ihom_unit (Kc.X (-i))
    exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf R)).prop_of_iso
      (heD i).symm hflfi
  have h1 : DerivedCategory.Q.obj
        (((Sheaf.modulePullback R T v).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((sheafCochainDual R).obj (op Kc))) ≅
      L.obj (DerivedCategory.Q.obj ((sheafCochainDual R).obj (op Kc))) :=
    haveI := boundedFiniteLocallyFreeCochainComparisonIso R T v
      ((sheafCochainDual R).obj (op Kc)) (-b) (-a) hzero hflf
    (asIso ((Sheaf.ringedToposPullbackCochainComparison R T v).app
      ((sheafCochainDual R).obj (op Kc)))).symm
  have hC : ((MonoidalClosed.internalHom.flip).obj (𝟙_ _)).obj
        (op (DerivedCategory.Q.obj Kc)) ≅
      DerivedCategory.Q.obj ((sheafCochainDual R).obj (op Kc)) :=
    derivedSheafDual_of_bounded_finite_locally_free R Kc a b hK hKfree
  have h4 := totalLeftPullback_derivedDual_of_bounded_finite_locally_free
    R T v Kc a b hK hKfree
  have h5raw := (finiteLocallyFree_pullbackDerivedDual R T v a b).some.app
    (op ⟨Kc, ⟨hK, hKfree⟩⟩)
  have hbridge :
      letI := derived_monoidal_structure T
      letI : MonoidalClosed (DerivedCategory
          (SheafOfModules.{u} (ringCatSheaf T))) :=
        derivedSheafMonoidalClosedData T
      (((MonoidalClosed.internalHom.flip).obj (𝟙_ _)).obj
        (op (L.obj (DerivedCategory.Q.obj Kc))) ≅
        letI := (derivedSheafMonoidalClosed T).some
        ((MonoidalClosed.internalHom.flip).obj (𝟙_ _)).obj
          (op (L.obj (DerivedCategory.Q.obj Kc)))) := by
    let P := L.obj (DerivedCategory.Q.obj Kc)
    let adjData := letI := derived_monoidal_structure T
      letI : MonoidalClosed (DerivedCategory
          (SheafOfModules.{u} (ringCatSheaf T))) :=
        derivedSheafMonoidalClosedData T
      ihom.adjunction P
    let adjSome := letI := derived_monoidal_structure T
      letI := (derivedSheafMonoidalClosed T).some
      ihom.adjunction P
    exact (adjData.rightAdjointUniq adjSome).app (𝟙_ _)
  exact ⟨h1 ≪≫ L.mapIso hC.symm ≪≫ h4.some ≪≫ hbridge ≪≫ h5raw⟩

end HodgeAtoms
