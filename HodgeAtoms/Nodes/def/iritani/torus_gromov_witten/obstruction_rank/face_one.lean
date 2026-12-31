module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.face_cartesian_closure
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_factor
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_relation_row
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.relation_cartesian
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_pullback_mono
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.two_term.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech.api

public noncomputable section

open CategoryTheory.Limits
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

/-- The canonical face comparison on term 1 of the truncated corrected complex is monic. -/
theorem smoothAtlasFaceMonoOne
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
    Mono (τ.app (((K.truncLE 1).truncGE 0).X 1)) := by
  intro U τ K
  obtain ⟨P, r, j, s, hj, hs, hr, hc⟩ :=
    smoothAtlasFaceSmoothFactor h hB hS aS aB k comm hlift m n φ
  let l := smoothAtlasCechMap h hB hS aS aB k comm
  let D := smoothAtlasSplitPair h hB hS aS aB k comm
  obtain ⟨Q, a, b, c, v, hb, hc', ha, hQ, _⟩ :=
    smoothAtlasFaceRelationCartesian h hB hS aS aB k comm m n φ P r j s ⟨hj, hs, hr, hc⟩
  have hp := smoothAtlasSplitPair_p1_smooth h hB hS aS aB k comm hlift m
  have hrow := simplicialFace_mono_pullback_of_factor D.p₁ φ hp (D.d.app m) a b c hb hc' ha hQ
  have hm := simplicialFace_mono_pullback D.d φ
    (sheafDifferentialPair (SimplicialSpaceEtaleSite.ringedToposMorphism D.p₁
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism D.p₁)).structureMap).1 hrow
  have e := (cechCotangentCochainSplit_truncated_terms l D.p₁ D.p₂ D.d D.hd₁ D.hd₂ D.ht).2.some
  have transport {C A : Type (u + 2)} [Category.{u + 1} C] [Category.{u + 1} A] {F G : C ⥤ A} (t : F ⟶ G)
      {X Y : C} (i : X ≅ Y) (hy : Mono (t.app Y)) : Mono (t.app X) := by
    have : Mono (t.app X ≫ G.map i.hom) := by
      rw [← t.naturality]
      infer_instance
    exact mono_of_mono (t.app X) (G.map i.hom)
  unfold K
  rw [smoothRelativeCotangentOnCech_eq]
  exact transport τ e hm

end HodgeAtoms.Stack
