module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_cycles_scheme
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped TensorProduct Classical Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Rep(" U ")" => (⟨schemeStack (Over.left U), schemeStackMap (Over.hom U)⟩ : StackOver S)
set_option quotPrecheck false in
local notation3 "PointCycle(" U ", " d ", " x ", " β ")" =>
  (∃ hx : x ∈ Chow.pointsOfDimension (Over.left U) ((d : ℕ) : ℤ),
    LinearMap.lTensor ℚ (exists_addEquiv_cyclesOfDimension_schemeStack (Over.left U)
          ((d : ℕ) : ℤ)).choose.toAddMonoidHom.toIntLinearMap
        ((rationalCycleBasisComparison Rep(U) (schemeStackOver_dm_ft U) ((d : ℕ) : ℤ)).choose β) =
      (1 : ℚ) ⊗ₜ[ℤ] ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩)

/-- Every point of dimension `d` of a scheme has a point cycle. -/
theorem existsPointCycle (U : Over S) [AlgebraicGeometry.IsIntegral U.left]
    [IsLocallyNoetherian U.left] [IsProjective U.hom] (d : ℕ) (x : U.left)
    (hx : x ∈ Chow.pointsOfDimension U.left (d : ℤ)) :
    ∃ β : rationalCycleGroupDMStack Rep(U) (schemeStackOver_dm_ft U).1
      (schemeStackOver_dm_ft U).2.1 (schemeStackOver_dm_ft U).2.2 (d : ℤ),
      PointCycle(U, d, x, β) := by
  let c := (exists_addEquiv_cyclesOfDimension_schemeStack U.left (d : ℤ)).choose
  let b := (rationalCycleBasisComparison Rep(U) (schemeStackOver_dm_ft U) (d : ℤ)).choose
  refine ⟨b.symm (LinearMap.lTensor ℚ c.symm.toAddMonoidHom.toIntLinearMap
    ((1 : ℚ) ⊗ₜ[ℤ] ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
      HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩)), hx, ?_⟩
  have hcomp : c.toAddMonoidHom.toIntLinearMap.comp c.symm.toAddMonoidHom.toIntLinearMap =
      LinearMap.id := by
    ext y
    simp
  change LinearMap.lTensor ℚ c.toAddMonoidHom.toIntLinearMap (b (b.symm _)) = _
  rw [b.apply_symm_apply, ← LinearMap.lTensor_comp_apply, hcomp]
  simp

variable {G : StackOver S}

/-- The fundamental cycle of a projective variety is the class of one integral closed substack,
whose points are the closure of the generic point. -/
theorem existsSubstackSingle (U : Over S)
    [AlgebraicGeometry.IsIntegral U.left] [IsLocallyNoetherian U.left] [IsProjective U.hom]
    (d : ℕ) (β : rationalCycleGroupDMStack Rep(U) (schemeStackOver_dm_ft U).1
      (schemeStackOver_dm_ft U).2.1 (schemeStackOver_dm_ft U).2.2 (d : ℤ))
    (hβ : PointCycle(U, d, genericPoint U.left, β)) :
    ∃ w : {W : IntegralClosedSubstack (Rep(U)) //
        W.dimension = WithBot.some (Int.toNat (d : ℤ) : ℕ∞) ∧ 0 ≤ (d : ℤ)},
      β = Finsupp.single w 1 ∧
      closure ({(StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack U.left).toSchPseudofunctor)
          (genericPoint U.left))} : Set (StackPoints (schemeStack U.left))) =
        (Set.range w.1.W.pointsMap : Set (StackPoints (schemeStack U.left))) := by
  obtain ⟨hx, hβe⟩ := hβ
  have hspec := (rationalCycleBasisComparison (Rep(U)) (schemeStackOver_dm_ft U) (d : ℤ)).choose_spec
  set e := (rationalCycleBasisComparison (Rep(U)) (schemeStackOver_dm_ft U) (d : ℤ)).choose with he
  have hAspec := (exists_addEquiv_cyclesOfDimension_schemeStack U.left (d : ℤ)).choose_spec
  set A := (exists_addEquiv_cyclesOfDimension_schemeStack U.left (d : ℤ)).choose with hA
  have hφ := isHomeomorph_stackPointsOfScheme_id U.left
  set φ := StackPoints.ofScheme
    (Pseudofunctor.StrongTrans.id (schemeStack U.left).toSchPseudofunctor) with hφdef
  set p := φ (genericPoint U.left) with hp
  let α₀ := A.symm ⟨Function.locallyFinsuppWithin.single (genericPoint U.left) (1 : ℤ),
    HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩
  have hα₀ : e β = (1 : ℚ) ⊗ₜ[ℤ] α₀ := by
    apply (LinearEquiv.lTensor ℚ A.toIntLinearEquiv).injective
    change LinearMap.lTensor ℚ A.toAddMonoidHom.toIntLinearMap (e β) =
      (1 : ℚ) ⊗ₜ[ℤ] A α₀
    rw [hβe, AddEquiv.apply_symm_apply]
  have hα₀val : ∀ q : StackPoints (schemeStack U.left),
      (α₀ : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints (schemeStack U.left))) ℤ) q =
        if q = p then 1 else 0 := by
    intro q
    obtain ⟨y, rfl⟩ := hφ.bijective.surjective q
    rw [← hAspec α₀ y, AddEquiv.apply_symm_apply, Function.locallyFinsuppWithin.single_apply]
    exact if_congr hφ.bijective.injective.eq_iff.symm rfl rfl
  let f : cyclesOfDimension (schemeStack U.left) (d : ℤ) →+ ℤ :=
    { toFun := fun α => (α : Function.locallyFinsuppWithin
        (Set.univ : Set (StackPoints (schemeStack U.left))) ℤ) p
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let F := (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).toLinearMap ∘ₗ
    LinearMap.baseChange ℚ f.toIntLinearMap
  have hF : ∀ α : cyclesOfDimension (schemeStack U.left) (d : ℤ),
      F ((1 : ℚ) ⊗ₜ[ℤ] α) = ((α : Function.locallyFinsuppWithin
        (Set.univ : Set (StackPoints (schemeStack U.left))) ℤ) p : ℚ) := by
    intro α
    change (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ)
      (LinearMap.baseChange ℚ f.toIntLinearMap ((1 : ℚ) ⊗ₜ[ℤ] α)) = _
    rw [LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, zsmul_one]
    rfl
  have hFβ : F (e β) = 1 := by
    rw [hα₀, hF, hα₀val, ite_eq_left rfl, Int.cast_one]
  have hsum : β = ∑ w ∈ β.support, β w • Finsupp.single w 1 := by
    conv_lhs => rw [← Finsupp.sum_single β]
    exact Finset.sum_congr rfl fun w _ => (Finsupp.smul_single_one w (β w)).symm
  have hne : ∃ w, F (e (Finsupp.single w 1)) ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : F (e β) = 0 := by
      rw [hsum, map_sum, map_sum]
      exact Finset.sum_eq_zero fun w _ => by rw [map_smul, map_smul, h w, smul_zero]
    rw [hFβ] at h0
    exact one_ne_zero h0
  obtain ⟨w, hw⟩ := hne
  obtain ⟨U', t, ht, hts⟩ := w.1.etaleAtlas_exists
  obtain ⟨ξ, α, hcl, -, hαξ, hew⟩ := hspec w U' t ht hts
  have hpξ : p = ξ := by
    by_contra hne
    apply hw
    rw [hew, hF, hαξ, Function.locallyFinsuppWithin.single_apply, ite_eq_right hne, Int.cast_zero]
  have hαα₀ : α = α₀ := by
    refine Subtype.ext (Function.locallyFinsuppWithin.ext fun q => ?_)
    rw [hα₀val q, hαξ, Function.locallyFinsuppWithin.single_apply, hpξ]
  refine ⟨w, e.injective (by rw [hα₀, hew, hαα₀]), ?_⟩
  rw [hpξ]
  refine hcl.trans ?_
  have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) t := by
    refine ⟨ht.1, ht.2.1, fun T s => ?_⟩
    obtain ⟨R, π, hπ⟩ := ht.2.2 T s
    exact ⟨R, π, by have := hπ; infer_instance⟩
  have hsurj : Function.Surjective (StackPoints.ofScheme t) :=
    smoothAtlas_pointOfScheme_surjective w.1.W.toStack ⟨U', t, hsmooth, hts⟩
  have hcomp : ∀ y : U', StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver (Rep(U)) w.1.W).left) y =
        w.1.W.pointsMap (StackPoints.ofScheme t y) := fun y => rfl
  ext q
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (hcomp y).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨y, rfl⟩ := hsurj z
    exact ⟨y, hcomp y⟩

end HodgeAtoms.Stack
