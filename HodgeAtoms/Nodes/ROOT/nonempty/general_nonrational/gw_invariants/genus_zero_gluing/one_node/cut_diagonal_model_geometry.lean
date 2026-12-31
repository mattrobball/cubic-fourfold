module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.power_projection
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.ambient
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_first_chern
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.total_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.smooth_scheme_stack_has_dimension_at
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.scheme_stack_smooth_over
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.section_divisor_descent
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api.smooth_relative_dimension
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import StacksFrontier.AlgebraicGeometry.FunctionField.ProductFunctionField
import Hironaka.Resolution.Algebraic.Kol07.Thm36.RelativeDimensionConstancy

import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.refined_gysin_base_change
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.centre
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "dimY(" Y ")" => TopologicalSpace.dim (SmoothProjectiveComplexVariety.over Y).left
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "sq(" Y ")" => Over.mk (pullback.fst (Over.hom Y) (Over.hom Y) ≫ Over.hom Y)
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))
local notation "matched(" test "," ι "," x "," X ")" =>
  ((show (StackOver.twoFibreProduct test ι).toOver ⟶ StackOver.toOver X from
    StackOver.twoFibreProductFst test ι ≫ x) : StackOver.Hom (StackOver.twoFibreProduct test ι) X)
local notation "coord(" Y "," n "," r ")" => (Over.homMk (WidePullback.π (fun _ : Fin n =>
  (SmoothProjectiveComplexVariety.over Y).hom) r) (WidePullback.π_arrow (fun _ : Fin n =>
  (SmoothProjectiveComplexVariety.over Y).hom) r) :
    schemePower (SmoothProjectiveComplexVariety.over Y) n ⟶ SmoothProjectiveComplexVariety.over Y)
local notation "values(" Y "," n₁ "," n₂ ")" =>
  Over.mk (pullback.fst (schemePower (SmoothProjectiveComplexVariety.over Y) n₁).hom
    (schemePower (SmoothProjectiveComplexVariety.over Y) n₂).hom ≫
      (schemePower (SmoothProjectiveComplexVariety.over Y) n₁).hom)
local notation "matching(" Y "," n₁ "," n₂ "," i₁ "," i₂ ")" =>
  Over.mk (pullback.fst (coord(Y,n₁,i₁)).left (coord(Y,n₂,i₂)).left ≫
    ((coord(Y,n₁,i₁)).left ≫ (SmoothProjectiveComplexVariety.over Y).hom))
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β
local notation "phiSch(" Y "," n₁ "," n₂ "," i₁ "," i₂ ")" =>
  pullback.map (schemePower (SmoothProjectiveComplexVariety.over Y) n₁).hom
    (schemePower (SmoothProjectiveComplexVariety.over Y) n₂).hom
    (SmoothProjectiveComplexVariety.over Y).hom (SmoothProjectiveComplexVariety.over Y).hom
    (coord(Y,n₁,i₁)).left (coord(Y,n₂,i₂)).left (𝟙 (Spec (.of ℂ)))
    (by rw [CategoryTheory.Category.comp_id]; exact (Over.w (coord(Y,n₁,i₁))).symm)
    (by rw [CategoryTheory.Category.comp_id]; exact (Over.w (coord(Y,n₂,i₂))).symm)
local notation "incSch(" Y "," n₁ "," n₂ "," i₁ "," i₂ ")" =>
  pullback.lift (pullback.fst (coord(Y,n₁,i₁)).left (coord(Y,n₂,i₂)).left)
    (pullback.snd (coord(Y,n₁,i₁)).left (coord(Y,n₂,i₂)).left) (by
      rw [← Over.w (coord(Y,n₁,i₁)), ← Over.w (coord(Y,n₂,i₂)), ← Category.assoc,
        pullback.condition, Category.assoc])

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
  {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
  (C : OneNodeCut Y β₁ β₂ β i₁ i₂ e)

/-- Each coordinate projection of a power of the smooth target is smooth. -/
theorem oneNodeCutCoordSmooth (n : ℕ) (r : Fin n) :
    Smooth (WidePullback.π (fun _ : Fin n => Y.over.hom) r) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have h := r.2; omega⟩
  let o : {j : Fin (m + 1) // j ≠ r} → (Y.over.left ⟶ Spec (.of ℂ)) := fun _ => Y.over.hom
  let p : widePullback (Spec (.of ℂ)) (fun _ : Fin (m + 1) => Y.over.left)
        (fun _ : Fin (m + 1) => Y.over.hom) ⟶
      widePullback (Spec (.of ℂ)) (fun _ : {j : Fin (m + 1) // j ≠ r} => Y.over.left) o :=
    WidePullback.lift (WidePullback.base _) (fun j => WidePullback.π (fun _ : Fin (m + 1) => Y.over.hom) j.1)
      (fun j => WidePullback.π_arrow _ _)
  have hp (j) : p ≫ WidePullback.π o j = WidePullback.π (fun _ : Fin (m + 1) => Y.over.hom) j.1 :=
    WidePullback.lift_π _ _ _ _ _
  have sq : IsPullback p (WidePullback.π (fun _ : Fin (m + 1) => Y.over.hom) r)
      (WidePullback.base o) Y.over.hom := by
    refine ⟨⟨(WidePullback.lift_base _ _ _ _).trans (WidePullback.π_arrow _ r).symm⟩,
      ⟨PullbackCone.IsLimit.mk _ (fun s => WidePullback.lift (s.snd ≫ Y.over.hom)
        (fun j => if h : j = r then s.snd else s.fst ≫ WidePullback.π o ⟨j, h⟩) ?_) ?_ ?_ ?_⟩⟩
    · intro j
      by_cases h : j = r
      · rw [dite_eq_left h]
      · rw [dite_eq_right h, Category.assoc]
        exact (congrArg (s.fst ≫ ·) (WidePullback.π_arrow o ⟨j, h⟩)).trans s.condition
    · intro s
      apply WidePullback.hom_ext
      · intro j
        rw [Category.assoc, hp, WidePullback.lift_π, dite_eq_right j.2]
      · rw [Category.assoc, WidePullback.lift_base, WidePullback.lift_base]
        exact s.condition.symm
    · intro s
      rw [WidePullback.lift_π, dite_eq_left rfl]
    · intro s m h₁ h₂
      apply WidePullback.hom_ext
      · intro j
        rw [WidePullback.lift_π]
        by_cases h : j = r
        · subst h
          rw [dite_eq_left rfl, h₂]
        · rw [dite_eq_right h, ← h₁, Category.assoc, hp]
      · rw [WidePullback.lift_base, ← h₂, Category.assoc, WidePullback.π_arrow]
  have hsmoothbase : Smooth (WidePullback.base o) := by
    let e1 : widePullback (Spec (.of ℂ)) (fun _ : {j : Fin (m + 1) // j ≠ r} => Y.over.left) o ⟶
        (schemePower Y.over m).left :=
      WidePullback.lift (WidePullback.base o)
        (fun j => WidePullback.π o (finSuccAboveEquiv r j)) (fun j => WidePullback.π_arrow o _)
    let e2 : (schemePower Y.over m).left ⟶
        widePullback (Spec (.of ℂ)) (fun _ : {j : Fin (m + 1) // j ≠ r} => Y.over.left) o :=
      WidePullback.lift (WidePullback.base (fun _ : Fin m => Y.over.hom))
        (fun j => WidePullback.π (fun _ : Fin m => Y.over.hom) ((finSuccAboveEquiv r).symm j))
        (fun j => WidePullback.π_arrow _ _)
    have h1 : e1 ≫ e2 = 𝟙 _ := by
      apply WidePullback.hom_ext
      · intro j
        rw [CategoryTheory.Category.assoc, WidePullback.lift_π, WidePullback.lift_π,
          Equiv.apply_symm_apply, CategoryTheory.Category.id_comp]
      · rw [CategoryTheory.Category.assoc, WidePullback.lift_base, WidePullback.lift_base,
          CategoryTheory.Category.id_comp]
    have h2 : e2 ≫ e1 = 𝟙 _ := by
      apply WidePullback.hom_ext
      · intro j
        rw [CategoryTheory.Category.assoc, WidePullback.lift_π, WidePullback.lift_π,
          Equiv.symm_apply_apply, CategoryTheory.Category.id_comp]
      · rw [CategoryTheory.Category.assoc, WidePullback.lift_base, WidePullback.lift_base,
          CategoryTheory.Category.id_comp]
    haveI : IsIso e1 := ⟨⟨e2, h1, h2⟩⟩
    haveI : SmoothOfRelativeDimension dimY(Y) Y.over.hom :=
      SmoothOfRelativeDimension.of_isIntegral _
    have he1base : e1 ≫ WidePullback.base (fun _ : Fin m => Y.over.hom) = WidePullback.base o :=
      WidePullback.lift_base (fun _ : Fin m => Y.over.hom) _ _ _
    haveI : SmoothOfRelativeDimension (m * dimY(Y))
        (WidePullback.base (fun _ : Fin m => Y.over.hom)) :=
      schemePower_smoothOfRelativeDimension Y.over dimY(Y) m
    haveI : Smooth (WidePullback.base (fun _ : Fin m => Y.over.hom)) :=
      SmoothOfRelativeDimension.smooth (m * dimY(Y)) (WidePullback.base (fun _ : Fin m => Y.over.hom))
    rw [← he1base]
    infer_instance
  exact MorphismProperty.of_isPullback sq hsmoothbase

/-- Projection to the two chosen values is smooth. -/
theorem oneNodeCutPhiSmooth : Smooth phiSch(Y,n₁,n₂,i₁,i₂) := by
  haveI : Smooth (coord(Y,n₁,i₁)).left := oneNodeCutCoordSmooth n₁ i₁
  haveI : Smooth (coord(Y,n₂,i₂)).left := oneNodeCutCoordSmooth n₂ i₂
  have hm1sq : IsPullback
      (pullback.lift (pullback.fst (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom ≫
          (coord(Y,n₁,i₁)).left) (pullback.snd (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom)
        (by rw [CategoryTheory.Category.assoc, Over.w (coord(Y,n₁,i₁)), pullback.condition]))
      (pullback.fst (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom)
      (pullback.fst Y.over.hom (schemePower Y.over n₂).hom) (coord(Y,n₁,i₁)).left := by
    refine IsPullback.of_isLimit' ⟨pullback.lift_fst _ _ _⟩ (PullbackCone.IsLimit.mk
      (pullback.lift_fst _ _ _) ?_ ?_ ?_ ?_)
    · intro s
      refine pullback.lift s.snd (s.fst ≫ pullback.snd Y.over.hom (schemePower Y.over n₂).hom) ?_
      rw [CategoryTheory.Category.assoc, ← pullback.condition,
        ← CategoryTheory.Category.assoc, s.condition, CategoryTheory.Category.assoc,
        Over.w (coord(Y,n₁,i₁))]
    · intro s
      apply pullback.hom_ext
      · rw [CategoryTheory.Category.assoc, pullback.lift_fst,
          ← CategoryTheory.Category.assoc, pullback.lift_fst, ← s.condition]
      · rw [CategoryTheory.Category.assoc, pullback.lift_snd, pullback.lift_snd]
    · intro s
      exact pullback.lift_fst _ _ _
    · intro s m hm1 hm2
      apply pullback.hom_ext <;>
        simp only [CategoryTheory.Category.assoc, pullback.lift_fst, pullback.lift_snd, hm1, hm2]
      rw [← hm1, CategoryTheory.Category.assoc, pullback.lift_snd]
  have hm2sq : IsPullback
      (pullback.lift (pullback.fst Y.over.hom (schemePower Y.over n₂).hom)
        (pullback.snd Y.over.hom (schemePower Y.over n₂).hom ≫ (coord(Y,n₂,i₂)).left)
        (by rw [CategoryTheory.Category.assoc, Over.w (coord(Y,n₂,i₂)),
          pullback.condition]))
      (pullback.snd Y.over.hom (schemePower Y.over n₂).hom) (pullback.snd Y.over.hom Y.over.hom)
      (coord(Y,n₂,i₂)).left := by
    refine IsPullback.of_isLimit' ⟨pullback.lift_snd _ _ _⟩ (PullbackCone.IsLimit.mk
      (pullback.lift_snd _ _ _) ?_ ?_ ?_ ?_)
    · intro s
      refine pullback.lift (s.fst ≫ pullback.fst Y.over.hom Y.over.hom) s.snd ?_
      rw [CategoryTheory.Category.assoc, pullback.condition,
        ← CategoryTheory.Category.assoc, s.condition, CategoryTheory.Category.assoc,
        Over.w (coord(Y,n₂,i₂))]
    · intro s
      apply pullback.hom_ext
      · rw [CategoryTheory.Category.assoc, pullback.lift_fst, pullback.lift_fst]
      · rw [CategoryTheory.Category.assoc, pullback.lift_snd,
          ← CategoryTheory.Category.assoc, pullback.lift_snd, ← s.condition]
    · intro s
      exact pullback.lift_snd _ _ _
    · intro s m hm1 hm2
      apply pullback.hom_ext
      · rw [pullback.lift_fst, ← hm1, CategoryTheory.Category.assoc, pullback.lift_fst]
      · rw [pullback.lift_snd]; exact hm2
  have hφeq : phiSch(Y,n₁,n₂,i₁,i₂) =
      pullback.lift (pullback.fst (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom ≫
          (coord(Y,n₁,i₁)).left) (pullback.snd (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom)
        (by rw [CategoryTheory.Category.assoc, Over.w (coord(Y,n₁,i₁)), pullback.condition]) ≫
      pullback.lift (pullback.fst Y.over.hom (schemePower Y.over n₂).hom)
        (pullback.snd Y.over.hom (schemePower Y.over n₂).hom ≫ (coord(Y,n₂,i₂)).left)
        (by rw [CategoryTheory.Category.assoc, Over.w (coord(Y,n₂,i₂)), pullback.condition]) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, CategoryTheory.Category.assoc, pullback.lift_fst, pullback.lift_fst]
    · rw [pullback.lift_snd, CategoryTheory.Category.assoc, pullback.lift_snd,
        ← CategoryTheory.Category.assoc, pullback.lift_snd]
  rw [hφeq]
  haveI : Smooth (pullback.lift (pullback.fst (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom ≫
          (coord(Y,n₁,i₁)).left) (pullback.snd (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom)
        (by rw [CategoryTheory.Category.assoc, Over.w (coord(Y,n₁,i₁)), pullback.condition])) :=
    MorphismProperty.of_isPullback hm1sq.flip inferInstance
  haveI : Smooth (pullback.lift (pullback.fst Y.over.hom (schemePower Y.over n₂).hom)
        (pullback.snd Y.over.hom (schemePower Y.over n₂).hom ≫ (coord(Y,n₂,i₂)).left)
        (by rw [CategoryTheory.Category.assoc, Over.w (coord(Y,n₂,i₂)), pullback.condition])) :=
    MorphismProperty.of_isPullback hm2sq.flip inferInstance
  infer_instance

/-- The projection to the chosen pair of values has pure relative dimension. -/
theorem oneNodeCutProjectionDim : ∃ l : ℕ, TauCeti.AlgebraicGeometry.PureRelativeDimension l phiSch(Y,n₁,n₂,i₁,i₂) := by
  haveI : Smooth phiSch(Y,n₁,n₂,i₁,i₂) := oneNodeCutPhiSmooth
  haveI : IsIntegral (schemePower Y.over n₁).left := (schemePower_projective_integral Y n₁).1
  haveI : IsIntegral (schemePower Y.over n₂).left := (schemePower_projective_integral Y n₂).1
  haveI : IsIntegral (pullback (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom) :=
    inferInstance
  let φ : pullback (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom ⟶
      pullback Y.over.hom Y.over.hom := phiSch(Y,n₁,n₂,i₁,i₂)
  have hex : ∃ l, SmoothOfRelativeDimension l φ :=
    Hironaka.Resolution.exists_smoothOfRelativeDimension_of_irreducibleSpace φ
  obtain ⟨l, hl⟩ := hex
  exact ⟨l, ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension
    phiSch(Y,n₁,n₂,i₁,i₂)).mp hl).2⟩

/-- The diagonal of the target stack is regular of codimension the target dimension. -/
theorem oneNodeCutDiagonalRegular : IsStackRegularClosedImmersionOfCodimension dimY(Y)
    (schemeStackMap (pullback.diagonal Y.over.hom)) := by
  obtain ⟨A, hU, hmap, -⟩ := Stack.schemeStackSmoothAtlas_spec (pullback Y.over.hom Y.over.hom)
  obtain ⟨U₀, map₀, hsm, hsurj⟩ := A
  simp only [] at hU
  subst hU
  have hmapeq : map₀ = Pseudofunctor.StrongTrans.id _ := eq_of_heq hmap
  haveI : IsSeparated (sq(Y.over)).hom := by
    show IsSeparated (pullback.fst Y.over.hom Y.over.hom ≫ Y.over.hom)
    infer_instance
  haveI : LocallyOfFiniteType (sq(Y.over)).hom := by
    show LocallyOfFiniteType (pullback.fst Y.over.hom Y.over.hom ≫ Y.over.hom)
    infer_instance
  haveI : QuasiCompact (sq(Y.over)).hom := by
    show QuasiCompact (pullback.fst Y.over.hom Y.over.hom ≫ Y.over.hom)
    infer_instance
  have hT : IsSeparatedDMFiniteType (schemeOverStack sq(Y.over)) :=
    Stack.schemeStackOver_dm_ft sq(Y.over)
  refine @Stack.isStackRegularClosedImmersionOfCodimension_of_smoothAtlas_square _ _ _ _
    ⟨_, map₀, hsm, hsurj⟩ Y.over.left (pullback.diagonal Y.over.hom) _
    (𝟙 (schemeStack Y.over.left)) ?_ ?_ ?_
  · show Stack.IsTwoCartesian (𝟙 (schemeStack Y.over.left))
      (schemeStackMap (pullback.diagonal Y.over.hom))
      (schemeStackMap (pullback.diagonal Y.over.hom)) map₀
    rw [hmapeq]
    exact isTwoCartesian_identity_schemeStack _
  · exact diagKer_isLocallyRegular Y
  · exact fun a' => isLocallyNoetherian_smoothAtlas_of_isSeparatedDMFiniteType hT a'

/-- The pair of chosen coordinates defines a morphism of scheme stacks over the base. -/
theorem oneNodeCutProjectionHom : ∃ v : StackOver.Hom (schemeOverStack values(Y,n₁,n₂)) (schemeOverStack sq(Y.over)),
    v.left = schemeStackMap phiSch(Y,n₁,n₂,i₁,i₂) := by
  have hφ : phiSch(Y,n₁,n₂,i₁,i₂) ≫ sq(Y.over).hom = values(Y,n₁,n₂).hom := by
    have h1 : phiSch(Y,n₁,n₂,i₁,i₂) ≫ pullback.fst Y.over.hom Y.over.hom =
        pullback.fst (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom ≫
          (coord(Y,n₁,i₁)).left := pullback.lift_fst _ _ _
    calc phiSch(Y,n₁,n₂,i₁,i₂) ≫ sq(Y.over).hom
        = (phiSch(Y,n₁,n₂,i₁,i₂) ≫ pullback.fst Y.over.hom Y.over.hom) ≫ Y.over.hom :=
          (Category.assoc _ _ _).symm
      _ = pullback.fst (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom ≫
            ((coord(Y,n₁,i₁)).left ≫ Y.over.hom) := by rw [h1, Category.assoc]
      _ = values(Y,n₁,n₂).hom :=
          congrArg (pullback.fst (schemePower Y.over n₁).hom (schemePower Y.over n₂).hom ≫ ·)
            (Over.w (coord(Y,n₁,i₁)))
  let v : StackOver.Hom (schemeOverStack values(Y,n₁,n₂)) (schemeOverStack sq(Y.over)) :=
    StackOver.ofAlgSpaceMap
      (Over.homMk (AlgSpace.ofScheme.map phiSch(Y,n₁,n₂,i₁,i₂)) (by
        show AlgSpace.ofScheme.map phiSch(Y,n₁,n₂,i₁,i₂) ≫
            AlgSpace.ofScheme.map sq(Y.over).hom =
          AlgSpace.ofScheme.map values(Y,n₁,n₂).hom
        rw [← CategoryTheory.Functor.map_comp]
        exact congrArg AlgSpace.ofScheme.map hφ))
  refine ⟨v, ?_⟩
  rw [StackOver.ofAlgSpaceMap_left]
  show HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map phiSch(Y,n₁,n₂,i₁,i₂)).hom =
    schemeStackMap phiSch(Y,n₁,n₂,i₁,i₂)
  rw [schemeStackMap_def, AlgSpace.ofScheme_map_hom]

/-- The two coordinates after projection are precisely the two evaluation maps. -/
theorem oneNodeCutProjectionCells (v : StackOver.Hom (schemeOverStack values(Y,n₁,n₂)) (schemeOverStack sq(Y.over)))
    (hv : v.left = schemeStackMap phiSch(Y,n₁,n₂,i₁,i₂)) :
    Nonempty (Cell(C.P.X, schemeStack Y.over.left;
      ((show C.P.toOver ⟶ (schemeOverStack sq(Y.over)).toOver from C.test ≫ v).left.vcomp
        (schemeStackMap (pullback.fst Y.over.hom Y.over.hom))),
      C.x.left.vcomp value(Y,n₁,β₁,i₁))) ∧
    Nonempty (Cell(C.P.X, schemeStack Y.over.left;
      ((show C.P.toOver ⟶ (schemeOverStack sq(Y.over)).toOver from C.test ≫ v).left.vcomp
        (schemeStackMap (pullback.snd Y.over.hom Y.over.hom))),
      C.y.left.vcomp value(Y,n₂,β₂,i₂))) := by
  constructor
  · have eq_all : ((show C.P.toOver ⟶ (schemeOverStack sq(Y.over)).toOver from C.test ≫ v).left).vcomp
          (schemeStackMap (pullback.fst Y.over.hom Y.over.hom)) =
        (C.test.left.vcomp (schemeStackMap (pullback.fst (schemePower Y.over n₁).hom
            (schemePower Y.over n₂).hom))).vcomp
          (schemeStackMap (WidePullback.π (fun _ : Fin n₁ => Y.over.hom) i₁)) := by
      rw [show ((show C.P.toOver ⟶ (schemeOverStack sq(Y.over)).toOver from C.test ≫ v).left) =
          C.test.left.vcomp v.left from rfl, hv, ← vcomp_assoc_schemeStack,
        ← schemeStackMap_comp_eq, pullback.lift_fst,
        schemeStackMap_comp_eq, vcomp_assoc_schemeStack]
      rfl
    exact ⟨eqToIso eq_all ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) C.value_left _ ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) C.x.left (evaluationProductMorphism Y n₁ β₁).left _⟩
  · have eq_all : ((show C.P.toOver ⟶ (schemeOverStack sq(Y.over)).toOver from C.test ≫ v).left).vcomp
          (schemeStackMap (pullback.snd Y.over.hom Y.over.hom)) =
        (C.test.left.vcomp (schemeStackMap (pullback.snd (schemePower Y.over n₁).hom
            (schemePower Y.over n₂).hom))).vcomp
          (schemeStackMap (WidePullback.π (fun _ : Fin n₂ => Y.over.hom) i₂)) := by
      rw [show ((show C.P.toOver ⟶ (schemeOverStack sq(Y.over)).toOver from C.test ≫ v).left) =
          C.test.left.vcomp v.left from rfl, hv, ← vcomp_assoc_schemeStack,
        ← schemeStackMap_comp_eq, pullback.lift_snd,
        schemeStackMap_comp_eq, vcomp_assoc_schemeStack]
      rfl
    exact ⟨eqToIso eq_all ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) C.value_right _ ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) C.y.left (evaluationProductMorphism Y n₂ β₂).left _⟩
/-- Composing the transported gluing morphism with the forward equivalence recovers the original. -/
theorem cutInverseGluingCell {Qold Qnew M1 : StackOver (Spec (.of ℂ))}
    (q : StackOver.Hom Qold Qnew) (qinv : StackOver.Hom Qnew Qold)
    (_hqinv : Nonempty ((show Qnew.X.toSchPseudofunctor ⟶ Qold.X.toSchPseudofunctor from qinv.left) ≫
      (show Qold.X.toSchPseudofunctor ⟶ Qnew.X.toSchPseudofunctor from q.left) ≅ 𝟙 _))
    (hq : Nonempty ((show Qold.X.toSchPseudofunctor ⟶ Qnew.X.toSchPseudofunctor from q.left) ≫
      (show Qnew.X.toSchPseudofunctor ⟶ Qold.X.toSchPseudofunctor from qinv.left) ≅ 𝟙 _))
    (p : StackOver.Hom Qold M1) :
    Nonempty (Cell(Qold.X, M1.X;
      q.left.vcomp ((show Qnew.toOver ⟶ M1.toOver from qinv ≫ p).left), p.left)) := by
  obtain ⟨h2⟩ := hq
  exact ⟨(Bicategory.associator (B := SchPseudofunctor.{0}) q.left qinv.left p.left).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) h2 p.left ≪≫
    Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p.left⟩

/-- The inverse equivalence commutes with the projections to both factors. -/
theorem cutInverseProjectionCell {Qold Qnew P M1 : StackOver (Spec (.of ℂ))}
    (q : StackOver.Hom Qold Qnew) (qinv : StackOver.Hom Qnew Qold)
    (hqinv : Nonempty ((show Qnew.X.toSchPseudofunctor ⟶ Qold.X.toSchPseudofunctor from qinv.left) ≫
      (show Qold.X.toSchPseudofunctor ⟶ Qnew.X.toSchPseudofunctor from q.left) ≅ 𝟙 _))
    (fstold : StackOver.Hom Qold P) (fstnew : StackOver.Hom Qnew P)
    (x : StackOver.Hom P M1)
    (hcell : Nonempty (Cell(Qold.X, P.X; q.left.vcomp fstnew.left, fstold.left))) :
    Nonempty (Cell(Qnew.X, M1.X;
      qinv.left.vcomp ((show Qold.toOver ⟶ M1.toOver from fstold ≫ x).left),
      ((show Qnew.toOver ⟶ M1.toOver from fstnew ≫ x).left))) := by
  obtain ⟨h1⟩ := hqinv
  obtain ⟨hc⟩ := hcell
  have cell_qinvfst : Cell(Qnew.X, P.X; qinv.left.vcomp fstold.left, fstnew.left) :=
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) qinv.left hc).symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) qinv.left q.left fstnew.left).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) h1 fstnew.left ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) fstnew.left
  exact ⟨(Bicategory.associator (B := SchPseudofunctor.{0}) qinv.left fstold.left x.left).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) cell_qinvfst x.left⟩


/-- A flat change of ambient stack identifies the centres by one equivalence in every Chow degree. -/
theorem oneNodeCutGysinComparison
    {Y' Y Z Y₁' Y₁ : StackOver (Spec (.of ℂ))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hY₁' : IsSeparatedDMFiniteType Y₁') (hY₁ : IsSeparatedDMFiniteType Y₁)
    (hZ : IsSeparatedDMFiniteType Z)
    (i : StackOver.Hom Y' Y) (i₁ : StackOver.Hom Y₁' Y₁)
    (g : StackOver.Hom Z Y) (g₁ : StackOver.Hom Z Y₁) (d : ℕ)
    (v : StackOver.Hom Y₁ Y) (v' : StackOver.Hom Y₁' Y')
    (hv : IsFlatMorphismDMStacks v.left) (l : ℕ)
    (hl : IsPureRelativeDimensionDMStacks v.left l)
    (hbase : IsTwoCartesian v'.left i₁.left i.left v.left)
    (hg : Nonempty (Cell(Z.X,Y.X;g₁.left.vcomp v.left,g.left)))
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hi₁ : IsStackRegularClosedImmersionOfCodimension d i₁.left) :
    ∃ (q : StackOver.Hom (StackOver.twoFibreProduct g₁ i₁) (StackOver.twoFibreProduct g i))
      (_ : q.left.IsFiberwiseEquiv) (hq : IsFlatMorphismDMStacks q.left)
      (hqn : IsPureRelativeDimensionDMStacks q.left 0),
      Nonempty (Cell((StackOver.twoFibreProduct g₁ i₁).X,Z.X;
        q.left.vcomp (StackOver.twoFibreProductFst g i).left,(StackOver.twoFibreProductFst g₁ i₁).left)) ∧
      ∀ (a : ℤ) (z : rationalChowGroup Z.X a),
        refinedGysin hY₁' hY₁ hZ i₁ g₁ d hi₁ a z =
          rationalChowReindex (Int.add_zero _) (rationalChowFlatPullback
            (twoFibreProduct_dmFiniteType hY₁' hY₁ hZ i₁ g₁)
            (twoFibreProduct_dmFiniteType hY' hY hZ i g) q hq 0 hqn (a - (d : ℤ))
            (refinedGysin hY' hY hZ i g d hi a z)) := by
  let p : StackOver.Hom Z Z := 𝟙 Z.toOver
  have hg' : Nonempty (Cell(Z.X,Y.X;g₁.left.vcomp v.left,p.left.vcomp g.left)) :=
    hg.map fun c => c ≪≫ (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g.left).symm
  obtain ⟨q, hsq, hsnd⟩ := exists_cartesian_change_of_centre i i₁ g g₁ p v v' hbase hg'
  have he := isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom hsq
    (StackInGroupoids.Hom.isFiberwiseEquiv_id Z.X)
  obtain ⟨hp, hn, hid⟩ := rationalChowFlatPullback_id Z hZ
  obtain ⟨hq, hqn⟩ := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hsq) hp hn
  refine ⟨q, he, hq, hqn, ?_, fun a z => ?_⟩
  · obtain ⟨cell, _⟩ := hsq.exists_lift_isEquivalence
    exact ⟨cell ≪≫ Bicategory.rightUnitor (B := SchPseudofunctor.{0}) _⟩
  · have h := LinearMap.congr_fun (refinedGysin_flat_ambient hY' hY hY₁' hY₁ hZ hZ i i₁ g g₁ d
      p q v v' hv l hl hbase hg' hsq hsnd hi hi₁ hp 0 hn hq hqn a) z
    simp only [LinearMap.comp_apply] at h
    refine (congrArg (refinedGysin hY₁' hY₁ hZ i₁ g₁ d hi₁ a) (hid a z).symm).trans ?_
    rw [refinedGysin_reindex _ _ _ _ _ _ _ _ (congrArg (fun k => k - (d : ℤ)) (Int.add_zero a))]
    exact (congrArg (rationalChowReindex (X := (StackOver.twoFibreProduct g₁ i₁).X)
      (congrArg (fun k => k - (d : ℤ)) (Int.add_zero a))) h).trans (rationalChowReindex_trans _ _ _)

end HodgeAtoms
