module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentSheafScheme
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_data
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.amplitude.smooth_cotangent_local_model
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.arrow.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.homology_neg_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.relative_ranks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_pullback_reflects_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Pt₀" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)

/-- At a stable map along which the pullback of the tangent bundle has no first cohomology, the
absolute obstruction complex has no homology in degree minus one. -/
@[blueprint "HodgeAtoms.stableMap_point_negOne_isZero"]
theorem stableMap_point_negOne_isZero (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (hS : IsAlgebraicStack (schemeStack S))
    (E : RelativePerfectObstructionTheory (stableMapDMRealization Y n β).toBase hM hS)
    (hE : IsStableMapAbsoluteObstructionArrow Y n β hM hS E)
    (p : StackOver.Hom Pt₀ (stableMapDMRealization Y n β))
    (h : ∀ x : letI := degreeStableMapProperty_isClosed Y n β
        (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk (𝟙 S))⟩,
      Nonempty ((p.left.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅
        (inclFibre (F := letI := degreeStableMapProperty_isClosed Y n β
          (degreeStableMapProperty Y n β).fullsubcategory) S (𝟙 S)).obj x) →
      ∀ Tan : FiniteLocallyFreeSheaf Y.scheme,
      Nonempty (Tan.dual.obj ≅ Stacks.Smooth.cotangentSheaf Y.structureMap) →
      Subsingleton (Scheme.Modules.Cohomology ((Scheme.Modules.pullback
        (x.obj.of.obj.map ≫ Limits.pullback.fst Y.structureMap (𝟙 S))).obj Tan.obj) 1)) :
    Limits.IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj
      ((dmStackDerivedPullback p.left hM (schemeStack_isDeligneMumford S)).obj
        (DerivedCategory.Q.obj E.resolution))) := by
  refine hE.elim_homotopyFiber (fun Z hZ E => ∀ (p : StackOver.Hom Pt₀ Z)
    (e : Z = stableMapDMRealization Y n β),
    (∀ x : letI := degreeStableMapProperty_isClosed Y n β
        (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk (𝟙 S))⟩,
      Nonempty (((e ▸ p : StackOver.Hom Pt₀ (stableMapDMRealization Y n β)).left.app
          ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅
        (inclFibre (F := letI := degreeStableMapProperty_isClosed Y n β
          (degreeStableMapProperty Y n β).fullsubcategory) S (𝟙 S)).obj x) →
      ∀ Tan : FiniteLocallyFreeSheaf Y.scheme,
      Nonempty (Tan.dual.obj ≅ Stacks.Smooth.cotangentSheaf Y.structureMap) →
      Subsingleton (Scheme.Modules.Cohomology ((Scheme.Modules.pullback
        (x.obj.of.obj.map ≫ Limits.pullback.fst Y.structureMap (𝟙 S))).obj Tan.obj) 1)) →
    Limits.IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj
      ((dmStackDerivedPullback p.left hZ (schemeStack_isDeligneMumford S)).obj
        (DerivedCategory.Q.obj E.resolution)))) ?_ p rfl h
  rintro hZ E' B C g q D hf trans abs ⟨j⟩ p e hp
  cases e
  obtain ⟨hShift, hTri⟩ := (Sheaf.ringedToposTotalLeftPullback_structures _ _
    (inducedEtaleRingedToposMorphism p.left hZ (schemeStack_isDeligneMumford S))).1
  letI : (dmStackDerivedPullback p.left hZ (schemeStack_isDeligneMumford S)).CommShift ℤ := hShift
  letI : (dmStackDerivedPullback p.left hZ (schemeStack_isDeligneMumford S)).IsTriangulated := hTri
  have h2b : Limits.IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj
      ((dmStackDerivedPullback p.left hZ (schemeStack_isDeligneMumford S)).obj
        (DerivedCategory.Q.obj D.pot.resolution))) := by
    exact stableMap_point_relativeObstruction_negOne_isZero Y n β g q D p hp
  -- the cotangent complex of the smooth base contributes in degrees zero and one only
  have hL : PerfectAmplitudeComplex (stableMapDMRealization Y n β).X hZ
      (trans.pullback⟦(1 : ℤ)⟧) := by
    rw [trans.pullback_eq]
    exact perfectAmplitudeComplex_smoothRelativeCotangentPullback_shiftOne g D.b D.hM D.hB hS
      D.hB_dim.2.1 D.pot.presentation _ trans.chartComparison.baseMap
      trans.chartComparison.baseComm trans.atlasLift
  have hLp := perfectAmplitudeComplex_dmPullback p.left hZ (schemeStack_isDeligneMumford S) hL
  have hz2 := (perfectAmplitudeComplex_qc_bounded _ _ hLp).2 (-2) (by decide) (by decide)
  set T := (dmStackDerivedPullback p.left hZ (schemeStack_isDeligneMumford S)).mapTriangle.obj
    (CategoryTheory.Pretriangulated.Triangle.mk abs.homotopyFiber.inclusion
      (D.pot.morphism ≫ trans.transitivity) abs.homotopyFiber.out) with hTdef
  have hT : T ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
    (dmStackDerivedPullback p.left hZ (schemeStack_isDeligneMumford S)).map_distinguished _
      abs.homotopyFiber.distinguished
  have hex1 := (DerivedCategory.homologyFunctor _ 0).homologySequence_exact₁ T hT (-2) (-1)
    (by norm_num)
  simp only [DerivedCategory.shift_homologyFunctor] at hex1
  have hz3 : Limits.IsZero ((DerivedCategory.homologyFunctor _ (-2)).obj T.obj₃) := hz2
  have hδ0 : (DerivedCategory.homologyFunctor _ 0).homologySequenceδ T (-2) (-1)
      (by norm_num) = 0 :=
    Limits.IsZero.eq_zero_of_src hz3 _
  have hmono : Mono ((DerivedCategory.homologyFunctor _ (-1)).map T.mor₁) :=
    hex1.mono_g hδ0
  have hfib : Limits.IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj T.obj₁) :=
    Limits.IsZero.of_mono ((DerivedCategory.homologyFunctor _ (-1)).map T.mor₁) h2b
  exact hfib.of_iso ((DerivedCategory.homologyFunctor _ (-1)).mapIso
    ((dmStackDerivedPullback p.left hZ (schemeStack_isDeligneMumford S)).mapIso j))

end HodgeAtoms
