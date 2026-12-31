module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.evaluation_perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_reorder
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.cohomology_koszul
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.evaluation_perm_public.schemePowerPerm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.evaluation_perm_public.schemePowerPerm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Topology.Order.WithTop

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open Bicategory
open AlgebraicTopology AlgebraicTopology.Singular
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped TensorProduct DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- Permuting both the maps and the homogeneous classes in an external cup product multiplies it
by the Koszul sign of the permutation for the degrees of the classes. -/
theorem externalCupProduct_perm_koszul (K : Type) [CommRing K] {X Z : TopCat.{0}} (n : ℕ)
    (f : Fin n → (Z ⟶ X)) (d : Fin n → ℕ)
    (γ : ∀ i : Fin n, ↥(X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (d i)))
    (σ : Equiv.Perm (Fin n)) :
    externalCupProduct K n (fun i => f (σ i))
        (fun i => DirectSum.of
          (fun r : ℕ => ↥(X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r))
          (d (σ i)) (γ (σ i))) =
      bulkKoszulSign (fun i => (d i : ℤ)) σ •
        externalCupProduct K n f
          (fun i => DirectSum.of
            (fun r : ℕ => ↥(X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r))
            (d i) (γ i)) := by
  let H : ℕ → Type := fun r => ↥(Z.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r)
  let c : Fin n → ⨁ r, H r := fun j =>
    DirectSum.of H (d j) (TopCat.singularCohomologyMap (f j) (d j) (γ j))
  have hpull : ∀ j : Fin n,
      (ordinaryCohomologyPullback K (f j).hom).toLinearMap
        (DirectSum.of
          (fun r : ℕ => ↥(X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r))
          (d j) (γ j)) = c j := by
    intro j
    rw [ordinaryCohomologyPullback_toLinearMap]
    exact DirectSum.lmap_lof (fun r => (TopCat.singularCohomologyMap (R := ModuleCat.of K K)
      (k := K) (M := ModuleCat.of K K) (f j) r).hom) (d j) (γ j)
  have hc : ∀ x y, c x * c y =
      (if Odd ((d x : ℕ) : ℤ) ∧ Odd ((d y : ℕ) : ℤ) then (-1 : ℤ) else 1) • (c y * c x) :=
    fun x y => singularCohomology_of_mul_of_koszul Z K _ _
  simp only [externalCupProduct, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, hpull]
  exact list_prod_ofFn_perm_koszul (fun i => (d i : ℤ)) c hc σ

end HodgeAtoms

namespace HodgeAtoms.Stack

/-- If a proper self-map `r` of `M_{0,n}(Y, β)` fixes the virtual class and covers the coordinate
permutation of `Yⁿ` under joint evaluation, and pulling back `∏ pr_i^* a_i` along that permutation
gives `s` times `∏ pr_i^* b_i`, then the correlator of `a` is `s` times the correlator of `b`. -/
theorem primaryCorrelator_eq_of_perm_invariant
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) (σ : Equiv.Perm (Fin n)) :
    let M := stableMapDMRealization Y n β
    let Yn := schemePower Y.over n
    let P : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
    let ev : StackOver.Hom M P := evaluationProductMorphism Y n β
    let pTop : TopCat.of (ComplexPoint Yn) ⟶ TopCat.of (ComplexPoint Yn) :=
      complexAnalytification.map (schemePowerPerm Y.over n σ)
    let f : Fin n → (TopCat.of (ComplexPoint Yn) ⟶ TopCat.of (ComplexPoint Y.over)) := fun i =>
      complexAnalytification.map
        (Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
          (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i))
    ∀ (hM : IsSeparatedDMFiniteType M) (hP : IsSeparatedDMFiniteType P)
      (_ : IsProperMorphismDMStacks hM hP ev)
      (r : StackOver.Hom M M) (rProper : IsProperMorphismDMStacks hM hM r)
      (perm : StackOver.Hom P P)
      (_ : perm.left = schemeStackMap (schemePowerPerm Y.over n σ).left)
      (_ : IsProperMorphismDMStacks hP hP perm)
      (_ : (show M.toOver ⟶ P.toOver from r ≫ ev) = (show M.toOver ⟶ P.toOver from ev ≫ perm))
      (_ : ∀ k : ℤ, chowProperPushforward ℂ k hM hM r rProper (virtualFundamentalClass Y n β k) =
        virtualFundamentalClass Y n β k)
      (a b : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (s : ℂ)
      (_ : ordinaryCohomologyPullback ℂ pTop.hom (externalCupProduct ℂ n f a) =
        s • externalCupProduct ℂ n f b),
      primaryCorrelator Y n β a = s * primaryCorrelator Y n β b := by
  intro M Yn P ev pTop f hM hP evProper r rProper perm perm_eq permProper hComm hVirt a b s hab
  have props := schemePower_projective_integral Y n
  let _ : AlgebraicGeometry.IsIntegral Yn.left := props.1
  let _ : IsLocallyNoetherian Yn.left := props.2.1
  let _ : IsProjective Yn.hom := props.2.2.1
  let _ : LocallyOfFiniteType Yn.hom := props.2.2.2.1
  let _ : Yn.left.Over (Spec (.of ℂ)) := ⟨Yn.hom⟩
  let _ : LocallyOfFiniteType (Yn.left ↘ Spec (.of ℂ)) := props.2.2.2.1
  let p := schemePowerPerm Y.over n σ
  let _ : IsSeparated Yn.hom := props.2.2.2.2.1
  let _ : IsProper (p.left ≫ Yn.hom) := by
    rw [Over.w p]
    infer_instance
  let _ : IsProper p.left := IsProper.of_comp p.left Yn.hom
  let _ : p.left.IsOver (Spec (.of ℂ)) := ⟨Over.w p⟩
  let L := TopCat.of (ComplexPoint Yn)
  let pushed (k : ℤ) :=
    chowProperPushforward ℂ k hM hP ev evProper (virtualFundamentalClass Y n β k)
  let evCycle (k : ℤ) :=
    LinearMap.lTensor ℚ
      (exists_addEquiv_chowGroup_schemeStack ℂ Yn.left k).choose.toAddMonoidHom.toIntLinearMap
      (pushed k)
  have hPush (k : ℤ) : chowProperPushforward ℂ k hP hP perm permProper (pushed k) = pushed k := by
    have hcongr : ∀ (g h : StackOver.Hom M P) (_ : g = h)
        (hg : IsProperMorphismDMStacks hM hP g) (hh : IsProperMorphismDMStacks hM hP h),
        chowProperPushforward ℂ k hM hP g hg = chowProperPushforward ℂ k hM hP h hh := by
      intro g h hgh hg hh
      subst hgh
      rfl
    have h₁ := congrArg (fun m => m (virtualFundamentalClass Y n β k))
      (chowProperPushforward_comp ℂ k hM hP hP ev perm evProper permProper).2
    have h₂ := congrArg (fun m => m (virtualFundamentalClass Y n β k))
      (chowProperPushforward_comp ℂ k hM hM hP r ev rProper evProper).2
    have h₃ := congrArg (fun m => m (virtualFundamentalClass Y n β k))
      (hcongr _ _ hComm (dmStackProperComposition hM hM hP r ev rProper evProper)
        (dmStackProperComposition hM hP hP ev perm evProper permProper))
    calc chowProperPushforward ℂ k hP hP perm permProper (pushed k)
        = _ := h₁.symm
      _ = _ := h₃.symm
      _ = chowProperPushforward ℂ k hM hP ev evProper
            (chowProperPushforward ℂ k hM hM r rProper (virtualFundamentalClass Y n β k)) := h₂
      _ = pushed k := congrArg (chowProperPushforward ℂ k hM hP ev evProper) (hVirt k)
  have hInvariant (d : ℕ) :
      homologyMap ℚ (2 * d) pTop (projectiveCycleClass Yn (d : ℤ) (evCycle (d : ℤ))) =
        projectiveCycleClass Yn (d : ℤ) (evCycle (d : ℤ)) := by
    have hAgreement := schemeStack_chowProperPushforward ℂ Yn Yn p (d : ℤ)
      hP hP perm perm_eq permProper (pushed (d : ℤ))
    rw [hPush (d : ℤ)] at hAgreement
    refine (projectiveCycleClass_proper_pushforward Yn Yn p d (evCycle (d : ℤ))).symm.trans ?_
    exact congrArg (projectiveCycleClass Yn (d : ℤ)) hAgreement.symm
  unfold primaryCorrelator
  dsimp only
  split
  · simp
  · rename_i d hd
    let Bc := projectiveCycleClass Yn (d : ℤ) (evCycle (d : ℤ))
    let pairB : ↥(L.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d)) →ₗ[ℂ] ℂ :=
      { toFun := fun α => mixedKroneckerPairing ℂ L (2 * d) α Bc
        map_add' := fun α₁ α₂ => by simp
        map_smul' := fun c α => by simp }
    let comp2d :
        (⨁ r : ℕ, ↥(L.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) →ₗ[ℂ]
          ↥(L.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d)) :=
      DirectSum.component ℂ ℕ
        (fun r => ↥(L.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (2 * d)
    let φ := pairB.comp comp2d
    have hφ : ∀ x, φ (ordinaryCohomologyPullback ℂ pTop.hom x) = φ x := by
      intro x
      have hDegree :
          (ordinaryCohomologyPullback ℂ pTop.hom x) (2 * d) =
            TopCat.singularCohomologyMap pTop (2 * d) (x (2 * d)) := by
        change ((ordinaryCohomologyPullback ℂ pTop.hom).toLinearMap x) (2 * d) = _
        rw [ordinaryCohomologyPullback_toLinearMap]
        rfl
      change mixedKroneckerPairing ℂ L (2 * d) ((ordinaryCohomologyPullback ℂ pTop.hom x) (2 * d))
          Bc = mixedKroneckerPairing ℂ L (2 * d) (x (2 * d)) Bc
      rw [hDegree, mixedKroneckerPairing_naturality, hInvariant d]
    change φ (externalCupProduct ℂ n f a) = s * φ (externalCupProduct ℂ n f b)
    rw [← hφ, hab, map_smul, smul_eq_mul]

/-- The relabelling data of a permutation `σ` gives the Koszul sign rule for the primary correlator
on homogeneous insertions. -/
theorem primaryCorrelator_homogeneous_perm
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) (σ : Equiv.Perm (Fin n)) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ (hReindexClosed : ∀ (S : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
        (η : (markedMapSlicePseudofunctor Y.structureMap n).obj S),
        (degreeStableMapProperty Y n β).prop S η →
          (degreeStableMapProperty Y n β).prop S
            ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
      (rSlice : (degreeStableMapProperty Y n β).fullsubcategory ⟶
        (degreeStableMapProperty Y n β).fullsubcategory)
      (_ : ∀ S : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ,
        (rSlice.app S).toFunctor =
          markedMapReindexSliceApp Y.structureMap n (degreeStableMapProperty Y n β)
            σ hReindexClosed S)
      (r : StackOver.Hom (stableMapDMRealization Y n β) (stableMapDMRealization Y n β))
      (_ : IsCoherentSliceComparison
        (degreeForgetfulMorphism_realization Y n β)
        (degreeForgetfulMorphism_realization Y n β) rSlice r.left)
      (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β))
      (hrProper : IsProperMorphismDMStacks hM hM r)
      (_ : ∀ k : ℤ,
        chowProperPushforward ℂ k hM hM r hrProper (virtualFundamentalClass Y n β k) =
          virtualFundamentalClass Y n β k)
      (d : Fin n → ℕ)
      (γ : ∀ i : Fin n,
        ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (d i))),
      primaryCorrelator Y n β
        (fun i => DirectSum.of
          (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
          (d (σ i)) (γ (σ i))) =
      (bulkKoszulSign (fun i => (d i : ℤ)) σ : ℂ) *
        primaryCorrelator Y n β
          (fun i => DirectSum.of
            (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
            (d i) (γ i)) := by
  intro hReindexClosed rSlice hApp r hCoh hM hrProper hVirt d γ
  let Yn := schemePower Y.over n
  let P : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
  have props := schemePower_projective_integral Y n
  let _ : AlgebraicGeometry.IsIntegral Yn.left := props.1
  let _ : IsLocallyNoetherian Yn.left := props.2.1
  let _ : IsProjective Yn.hom := props.2.2.1
  let _ : LocallyOfFiniteType Yn.hom := props.2.2.2.1
  obtain ⟨perm, perm_eq, hComm⟩ :=
    markingRelabel_evaluationProduct Y n β σ hReindexClosed rSlice hApp r hCoh
  have hP : IsSeparatedDMFiniteType P := schemeStackOver_dm_ft Yn
  have hMProper := (stableMapDMRealization_properties.{0} Y n β).2.2.2.2.2
  have evProper := properDMStack_hom_isProper hM hP hMProper (evaluationProductMorphism Y n β)
  have permProper := properDMStack_hom_isProper hP hP (schemeStackOver_isProper Yn) perm
  let pTop : TopCat.of (ComplexPoint Yn) ⟶ TopCat.of (ComplexPoint Yn) :=
    complexAnalytification.map (schemePowerPerm Y.over n σ)
  let f : Fin n → (TopCat.of (ComplexPoint Yn) ⟶ TopCat.of (ComplexPoint Y.over)) := fun i =>
    complexAnalytification.map
      (Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
        (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i))
  have hproj : (fun i => pTop ≫ f i) = fun i => f (σ i) := by
    funext i
    exact (complexAnalytification.map_comp _ _).symm.trans
      (congrArg complexAnalytification.map (schemePowerPerm_proj Y.over n σ i))
  refine primaryCorrelator_eq_of_perm_invariant Y n β σ hM hP evProper r hrProper perm perm_eq
    permProper hComm hVirt _ _ _ ?_
  rw [← externalCupProduct_precomp ℂ pTop n f, hproj]
  have h := externalCupProduct_perm_koszul ℂ n f d γ σ
  rw [h, Int.cast_smul_eq_zsmul]

end HodgeAtoms.Stack
