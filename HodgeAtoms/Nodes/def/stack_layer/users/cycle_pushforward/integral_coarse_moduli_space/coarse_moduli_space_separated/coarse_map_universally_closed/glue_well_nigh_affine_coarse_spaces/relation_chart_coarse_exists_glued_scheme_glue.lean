module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.points_lift_of_jointly_surjective
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Glueing schemes along prescribed overlaps: given schemes `U i` and, for each pair `i, j`,
a scheme `V i j` with open immersions `f i j : V i j ⟶ U i` and `g i j : V i j ⟶ U j`,
transition maps `t i j : V i j ⟶ V j i` exchanging `f` and `g`, diagonal isomorphisms,
and triple-overlap cocycle maps `t'` with `t' i j k ≫ t' j k i ≫ t' k i j = 𝟙 _` (the data of
`AlgebraicGeometry.Scheme.GlueData`), there is a scheme `M` with open immersions
`jj k : U k ⟶ M`, etale as morphisms of algebraic spaces, jointly surjective on points, such
that two morphisms `T ⟶ U i` and `T ⟶ U j` have the same image in `M` exactly when they come
from a common morphism `T ⟶ V i j`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_glued_scheme_glue"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeGlue
    {K : Type u} {U : K → Scheme.{u}} {V : K → K → Scheme.{u}}
    {f : ∀ i j, V i j ⟶ U i} {g : ∀ i j, V i j ⟶ U j}
    (hopen : ∀ i j, IsOpenImmersion (f i j) ∧ IsOpenImmersion (g i j))
    (t : ∀ i j, V i j ⟶ V j i)
    (htf : ∀ i j, t i j ≫ f j i = g i j)
    (htg : ∀ i j, t i j ≫ g j i = f i j)
    (hdiag : ∀ i, IsIso (f i i))
    (htid : ∀ i, t i i = 𝟙 _)
    (t' : ∀ i j k, pullback (f i j) (f i k) ⟶ pullback (f j k) (f j i))
    (htfac : ∀ i j k, t' i j k ≫ pullback.snd _ _ = pullback.fst _ _ ≫ t i j)
    (hcoc : ∀ i j k, t' i j k ≫ t' j k i ≫ t' k i j = 𝟙 _) :
    ∃ (M : Scheme.{u}) (jj : ∀ k, U k ⟶ M),
      (∀ k, IsOpenImmersion (jj k)) ∧
      (∀ k, MorphismProperty.presheaf @Etale (AlgSpace.ofScheme.map (jj k)).hom) ∧
      (∀ m : Points (AlgSpace.ofScheme.obj M).obj,
        ∃ k, m ∈ Set.range (Points.map (AlgSpace.ofScheme.map (jj k)).hom)) ∧
      (∀ (i j : K) (T : Scheme.{u}) (xᵢ : T ⟶ U i) (uⱼ : T ⟶ U j),
        (AlgSpace.ofScheme.map (jj i)).hom.app (op T) xᵢ =
          (AlgSpace.ofScheme.map (jj j)).hom.app (op T) uⱼ ↔
        ∃ v : T ⟶ V i j, v ≫ f i j = xᵢ ∧ v ≫ g i j = uⱼ) := by
  let D : Scheme.GlueData.{u} :=
    { J := K
      U := U
      V := fun p => V p.1 p.2
      f := fun i j => f i j
      f_mono := fun i j => by
        haveI := (hopen i j).1
        infer_instance
      f_id := hdiag
      t := fun i j => t i j
      t_id := htid
      t' := t'
      t_fac := htfac
      cocycle := hcoc
      f_open := fun i j => (hopen i j).1 }
  refine ⟨D.glued, D.ι, ?_, ?_, ?_, ?_⟩
  · intro k
    exact Scheme.GlueData.ι_isOpenImmersion (D := D) k
  · intro k
    haveI : IsOpenImmersion (D.ι k) := Scheme.GlueData.ι_isOpenImmersion (D := D) k
    have hEt : Etale (D.ι k) := inferInstance
    rw [AlgSpace.ofScheme_map_hom]
    refine MorphismProperty.relative.of_exists fun T g => ?_
    let g' : T ⟶ D.glued := Yoneda.fullyFaithful.preimage g
    have hg' : yoneda.map g' = g := Yoneda.fullyFaithful.map_preimage g
    refine ⟨pullback (D.ι k) g', yoneda.map (pullback.fst (D.ι k) g'),
      pullback.snd (D.ι k) g', ?_,
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback (D.ι k) g') hEt⟩
    rw [← hg']
    exact (IsPullback.of_hasPullback (D.ι k) g').map yoneda
  · intro m
    have hf : ∀ s : D.glued, ∃ k, ∃ y : U k, D.ι k y = s :=
      fun s => D.ι_jointly_surjective s
    obtain ⟨k, y, hy⟩ :=
      exists_points_lift_of_jointly_surjective (fun k => D.ι k) hf m
    refine ⟨k, y, ?_⟩
    exact hy
  · intro i j T xᵢ uⱼ
    show (xᵢ ≫ D.ι i = uⱼ ≫ D.ι j) ↔ _
    constructor
    · intro h
      let v : T ⟶ V i j :=
        PullbackCone.IsLimit.lift (D.vPullbackConeIsLimit i j) xᵢ uⱼ h
      refine ⟨v, ?_, ?_⟩
      · have hv := PullbackCone.IsLimit.lift_fst (D.vPullbackConeIsLimit i j) xᵢ uⱼ h
        exact hv
      · have hv := PullbackCone.IsLimit.lift_snd (D.vPullbackConeIsLimit i j) xᵢ uⱼ h
        have hv' : v ≫ g i j = uⱼ := by
          rw [← htf i j]
          exact hv
        exact hv'
    · rintro ⟨v, hv1, hv2⟩
      have hglue : f i j ≫ D.ι i = (t i j ≫ f j i) ≫ D.ι j :=
        (D.glue_condition i j).symm
      calc xᵢ ≫ D.ι i = v ≫ (f i j ≫ D.ι i) := by
            rw [← hv1]
            simp only [Category.assoc]
        _ = v ≫ ((t i j ≫ f j i) ≫ D.ι j) := by rw [hglue]
        _ = (v ≫ g i j) ≫ D.ι j := by simp [Category.assoc, htf i j]
        _ = uⱼ ≫ D.ι j := by rw [hv2]

end HodgeAtoms.Stack
