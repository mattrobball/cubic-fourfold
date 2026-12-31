module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.face_cartesian_closure
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.obstruction_rank.face_zero
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.obstruction_rank.face_one
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.obstruction_rank.face_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_space_etale_qc_of_face_cartesian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.represented_smooth_cech_module_pullback_exact
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.obstruction_rank.face_quasi_iso
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.obstruction_rank.cech_cotangent_face_cartesian_helpers

public noncomputable section

open CategoryTheory.Limits
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

set_option linter.style.haveILetI false

attribute [local instance] smallEtaleHasDerivedCategory

/-- A face comparison with monic terms and invertible quotient differential on the canonical
truncation is invertible on the two retained cohomology objects of the original complex. -/
theorem smoothAtlasFaceTruncatedHomology
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    {P Q : C ⥤ D} [P.Additive] [Q.Additive]
    [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    (τ : P ⟶ Q) (K : CochainComplex C ℤ) (i : ℤ)
    (hi : i = 0 ∨ i = 1)
    (h₀ : Mono (τ.app (((K.truncLE 1).truncGE 0).X 0)))
    (h₁ : Mono (τ.app (((K.truncLE 1).truncGE 0).X 1)))
    (hd : IsIso ((cokernel ((τ.mapHomologicalComplex (ComplexShape.up ℤ)).app
      ((K.truncLE 1).truncGE 0))).d 0 1)) :
    IsIso (τ.app ((DerivedCategory.homologyFunctor C i).obj (DerivedCategory.Q.obj K))) := by
  let H := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i
  have hl := K.quasiIsoAt_ιTruncLE 1 i (by omega)
  have hg := (K.truncLE 1).quasiIsoAt_πTruncGE 0 i (by omega)
  have : IsIso (H.map (K.ιTruncLE 1)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp hl
  have : IsIso (H.map ((K.truncLE 1).πTruncGE 0)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp hg
  let L := (K.truncLE 1).truncGE 0
  let e := (DerivedCategory.homologyFunctorFactors _ i).app K ≪≫
    (asIso (H.map (K.ιTruncLE 1))).symm ≪≫ asIso (H.map ((K.truncLE 1).πTruncGE 0)) ≪≫
    ((DerivedCategory.homologyFunctorFactors _ i).app L).symm
  exact (τ.isIso_app_iff_of_iso e).mpr (smoothAtlasFaceHomology τ L i
    (smoothAtlasFaceTruncatedQuasiIso τ K h₀ h₁ hd))

/-- The canonical comparison for a smooth atlas detects cartesian cohomology in
degrees zero and one from the terms of the truncation and its face quotient. -/
theorem smoothAtlasFaceTruncatedCartesian
    {B : StackInGroupoids.{u}} (hB : IsAlgebraicStack B)
    (aB : SmoothAtlas B.toSchPseudofunctor)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech B hB aB))))]
    (K : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech B hB aB)))) ℤ)
    (m n : SemiSimplexCategoryᵒᵖ) (φ : m ⟶ n) (i : ℤ) (hi : i = 0 ∨ i = 1) :
    let U := representedSmoothCech B hB aB
    let τ := (faceMap_isIso_iff_simplicialFaceCartesian (D := U) φ).choose
    Mono (τ.app (((K.truncLE 1).truncGE 0).X 0)) →
    Mono (τ.app (((K.truncLE 1).truncGE 0).X 1)) →
    letI := SimplicialSpaceEtaleSite.degreeModuleRestriction_additive U m
    letI := SimplicialSpaceEtaleSite.degreeModuleRestriction_additive U n
    letI := (representedSmoothCech_modulePullback_exact B hB aB m n φ).1
    letI := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (U.obj m)).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (HodgeAtoms.Stack.ofPresheafHom (U.map φ).hom)
          (algebraicSpace_isDeligneMumford (U.obj n))
          (algebraicSpace_isDeligneMumford (U.obj m)))).choose
    IsIso ((cokernel ((τ.mapHomologicalComplex (ComplexShape.up ℤ)).app
      ((K.truncLE 1).truncGE 0))).d 0 1) →
    simplicialFaceCartesian φ
      ((DerivedCategory.homologyFunctor _ i).obj (DerivedCategory.Q.obj K)) := by
  intro U τ h₀ h₁ hd
  letI := SimplicialSpaceEtaleSite.degreeModuleRestriction_additive U m
  letI := SimplicialSpaceEtaleSite.degreeModuleRestriction_additive U n
  letI := (representedSmoothCech_modulePullback_exact B hB aB m n φ).1
  letI := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (U.obj m)).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (HodgeAtoms.Stack.ofPresheafHom (U.map φ).hom)
          (algebraicSpace_isDeligneMumford (U.obj n))
          (algebraicSpace_isDeligneMumford (U.obj m)))).choose
  apply ((faceMap_isIso_iff_simplicialFaceCartesian (D := U) φ).choose_spec.2 _).mpr
  letI := (SimplicialSpaceEtaleSite.degreeModuleRestriction_exactFunctor U m).preservesFiniteLimits
  letI := (SimplicialSpaceEtaleSite.degreeModuleRestriction_exactFunctor U m).preservesFiniteColimits
  letI := (SimplicialSpaceEtaleSite.degreeModuleRestriction_exactFunctor U n).preservesFiniteLimits
  letI := (SimplicialSpaceEtaleSite.degreeModuleRestriction_exactFunctor U n).preservesFiniteColimits
  letI := (representedSmoothCech_modulePullback_exact B hB aB m n φ).2
  exact smoothAtlasFaceTruncatedHomology τ K i hi h₀ h₁ hd

/-- The corrected Čech cotangent model of a smooth stack map over a scheme has
quasi-coherent cohomology on the total small étale site of the atlas nerve of its
source. -/
theorem smoothRelativeCotangentOnCech_cohomology_isQuasicoherent
    {B : StackInGroupoids.{u}} {S₀ : Scheme.{u}}
    (h : StackInGroupoids.Hom B (schemeStack S₀))
    (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack (schemeStack S₀))
    (hSm : IsSmoothOver ⟨B, h⟩)
    (aS : SmoothAtlas (schemeStack S₀).toSchPseudofunctor)
    (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U)
    (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (hlift : IsSmoothAtlasLift h aS aB k comm)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech B hB aB))))] :
    ∀ i : ℤ, SheafOfModules.isQuasicoherent
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech B hB aB)))
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
        (DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS aS aB k comm))) := by
  intro i
  let U := representedSmoothCech B hB aB
  let K := smoothRelativeCotangentOnCech h hB hS aS aB k comm
  refine simplicialSpaceEtale_isQuasicoherent_of_faceCartesian (D := U) _
    (smoothRelativeCotangentOnCech_homology_degreeRestriction_isQuasicoherent
      h hB hS hSm aS aB k comm hlift i) ?_
  intro m n φ
  by_cases hi : i = 0 ∨ i = 1
  · exact smoothAtlasFaceTruncatedCartesian hB aB K m n φ i hi
      (smoothAtlasFaceMonoZero h hB hS hSm aS aB k comm hlift m n φ)
      (smoothAtlasFaceMonoOne h hB hS hSm aS aB k comm hlift m n φ)
      (smoothAtlasFaceQuotient h hB hS hSm aS aB k comm hlift m n φ)
  exact smoothRelativeCotangentOnCech_homology_faceCartesian_of_not_mem
    h hB hS hSm aS aB k comm hlift i φ (fun h => hi (.inl h)) (fun h => hi (.inr h))

end HodgeAtoms.Stack
