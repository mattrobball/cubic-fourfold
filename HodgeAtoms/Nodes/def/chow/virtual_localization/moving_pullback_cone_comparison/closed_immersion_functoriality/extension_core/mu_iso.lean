module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.conormal_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.singlePullbackComparison_homology_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_pullback_exactness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.stage_cotangent
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.etale_cover_hom_ext
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
open DerivedCategory

/-- A comparison with a conormal truncation that is invertible in top
homology determines an isomorphism of the coefficient modules. -/
theorem coneSpecialization_singleIso {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    {X Y : DerivedCategory B} {M N : B} (a : X ⟶ Y) (ha : IsIso a)
    (e : (TStructure.t.truncGE (-1)).obj Y ≅ ((singleFunctor B 0).obj N)⟦(1 : ℤ)⟧)
    (b : X ⟶ (singleFunctor B (-1)).obj M) (hb : IsIso ((homologyFunctor B (-1)).map b))
    (μ : M ⟶ N) (h : a ≫ conormalTruncationMap e = b ≫ (singleFunctor B (-1)).map μ) :
    IsIso μ := by
  let H := homologyFunctor B (-1)
  have ht : IsIso (H.map (conormalTruncationMap e)) := by
    have hi : IsIso (H.map ((TStructure.t.truncGEπ (-1)).app Y)) :=
      isIso_homologyFunctor_map_truncGEπ_app _ le_rfl
    rw [conormalTruncationMap_def, Functor.map_comp, Functor.map_comp]
    infer_instance
  have hm : IsIso (H.map ((singleFunctor B (-1)).map μ)) := by
    apply (isIso_comp_left_iff (H.map b) _).mp
    rw [← H.map_comp, ← h, H.map_comp]
    infer_instance
  exact (NatIso.isIso_map_iff (singleFunctorCompHomologyFunctorIso B (-1)) μ).mp hm

seal structureSheafCommRing inducedEtaleRingedToposMorphism in
/-- The module comparison in the conormal chart equation is invertible
for an étale Cartesian chart. -/
theorem coneSpecialization_muIso {W M : StackInGroupoids.{0}}
    (hW : IsDeligneMumford W) (hM : IsDeligneMumford M)
    (w : StackInGroupoids.Hom W M) (I : RelativeDmCotangentPresentation w)
    {U T : Scheme.{0}} (i : U ⟶ T)
    (u : StackInGroupoids.Hom (schemeStack U) W) (t : StackInGroupoids.Hom (schemeStack T) M)
    (γ : (show (schemeStack U).toSchPseudofunctor ⟶ W.toSchPseudofunctor from u) ≫ w ≅
      (show (schemeStack U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor from schemeStackMap i) ≫ t)
    (I' : RelativeDmCotangentPresentation (schemeStackMap i))
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hc : IsTwoCartesianWithCell w t u (schemeStackMap i) γ)
    {N : DifferentialStackModules (schemeStack U)} :
    let hT := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let D := DifferentialStackModules W
    let D' := DifferentialStackModules (schemeStack U)
    let gu := inducedEtaleRingedToposMorphism u hW hU
    let S := DerivedCategory.singleFunctor D (-1)
    ∀ (b₀ : I.cotangentObject hW hM.isAlgebraicStack ⟶ S.obj (dmConormalModule w hM hW))
      (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (I'.cotangentObject hU hT.isAlgebraicStack) ≅ ((DerivedCategory.singleFunctor D' 0).obj N)⟦(1 : ℤ)⟧),
      IsIso ((homologyFunctor D (-1)).map b₀) →
      ∀ μ : (Sheaf.modulePullback.{1} _ _ gu).obj (dmConormalModule w hM hW) ⟶ N,
        (RelativeDmCotangentDescent hW hU hM.isAlgebraicStack hT.isAlgebraicStack w (schemeStackMap i)
            u t γ I I').val ≫ conormalTruncationMap closed =
          (dmStackDerivedPullback u hW hU).map b₀ ≫
            ringedToposSinglePullbackComparison gu (-1) (dmConormalModule w hM hW) ≫
            (singleFunctor D' (-1)).map μ → IsIso μ := by
  intro hT hU D D' gu S b₀ closed hb μ h
  have ha := cotangentDescent_isIso_of_flatCell hW hU hM.isAlgebraicStack hT.isAlgebraicStack
    (isRepresentableWith_flat_of_etale t ht) hc I I'
  rw [← Category.assoc] at h
  refine coneSpecialization_singleIso _ ha closed _ ?_ μ h
  have hp := etaleModulePullback_exact_and_kInjective u hW hU hu
  have := hp.1
  have := hp.2.1
  obtain ⟨j, _⟩ := exact_pullback_homology_comparison gu (-1)
  have h₁ : IsIso ((homologyFunctor D' (-1)).map ((dmStackDerivedPullback u hW hU).map b₀)) := by
    rw [dmStackDerivedPullback_eq]
    apply (NatIso.isIso_map_iff j b₀).mp
    change IsIso ((Sheaf.modulePullback _ _ gu).map ((homologyFunctor D (-1)).map b₀))
    infer_instance
  have h₂ := singlePullbackComparison_homology_isIso gu (-1) (dmConormalModule w hM hW)
  rw [Functor.map_comp]
  exact IsIso.comp_isIso' h₁ h₂

end HodgeAtoms
