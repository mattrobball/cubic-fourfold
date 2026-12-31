module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.face_cartesian_closure
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.represented_smooth_cech_module_pullback_exact

import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_factor
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.relation_cartesian
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_split_differential
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_quotient_bc
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_quotient_arrow
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_split_quotient
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_split_complex
public noncomputable section

open CategoryTheory.Limits
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

/-- The differential between the two cokernels of the canonical face comparison is invertible. -/
theorem smoothAtlasFaceQuotient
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
        (representedSmoothCech B hB aB))))]
    (m n : SemiSimplexCategoryᵒᵖ) (φ : m ⟶ n) :
    let U := representedSmoothCech B hB aB
    let τ := (faceMap_isIso_iff_simplicialFaceCartesian (D := U) φ).choose
    let K := smoothRelativeCotangentOnCech h hB hS aS aB k comm
    letI := SimplicialSpaceEtaleSite.degreeModuleRestriction_additive U m
    letI := SimplicialSpaceEtaleSite.degreeModuleRestriction_additive U n
    letI := (representedSmoothCech_modulePullback_exact B hB aB m n φ).1
    letI := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (U.obj m)).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (HodgeAtoms.Stack.ofPresheafHom (U.map φ).hom)
          (algebraicSpace_isDeligneMumford (U.obj n))
          (algebraicSpace_isDeligneMumford (U.obj m)))).choose
    IsIso ((cokernel ((τ.mapHomologicalComplex (ComplexShape.up ℤ)).app
      ((K.truncLE 1).truncGE 0))).d 0 1) := by
  intro U τ K
  let hmadd := SimplicialSpaceEtaleSite.degreeModuleRestriction_additive U m
  let hnadd := SimplicialSpaceEtaleSite.degreeModuleRestriction_additive U n
  let hpadd := (representedSmoothCech_modulePullback_exact B hB aB m n φ).1
  let hetadd := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor)
      (structureSheafCommRing (ofAlgSpace (U.obj m)).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (HodgeAtoms.Stack.ofPresheafHom (U.map φ).hom)
        (algebraicSpace_isDeligneMumford (U.obj n))
        (algebraicSpace_isDeligneMumford (U.obj m)))).choose
  let l := smoothAtlasCechMap h hB hS aS aB k comm
  let D := smoothAtlasSplitPair h hB hS aS aB k comm
  obtain ⟨P, r, j, s, hj, hs, hr, hc⟩ :=
    smoothAtlasFaceSmoothFactor h hB hS aS aB k comm hlift m n φ
  obtain ⟨Q, a, b, c, v, hb, hc', _, hQ, hv⟩ :=
    smoothAtlasFaceRelationCartesian h hB hS aS aB k comm m n φ P r j s ⟨hj, hs, hr, hc⟩
  exact simplicialFace_split_quotient_complex l D.p₁ D.p₂ D.d D.hd₁ D.hd₂ D.ht φ
    r j s hj hs hc a b c hb hc' hQ v hv K (smoothRelativeCotangentOnCech_eq h hB hS aS aB k comm)

end HodgeAtoms.Stack
