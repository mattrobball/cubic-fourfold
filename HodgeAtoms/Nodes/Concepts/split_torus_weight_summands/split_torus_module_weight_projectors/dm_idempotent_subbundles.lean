module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import Mathlib.Algebra.Homology.ShortComplex.Linear

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_local_cover_lifting.etale_comp_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

private lemma exists_away_matrix_split_of_idempotent {A : Type u} [CommRing A] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) A) (hP : P * P = P) (𝔭 : PrimeSpectrum A) :
    ∃ (f : A) (_ : f ∉ 𝔭.asIdeal) (r : ℕ)
      (B : Matrix (Fin n) (Fin r) (Localization.Away f))
      (C : Matrix (Fin r) (Fin n) (Localization.Away f)),
      C * B = 1 ∧ B * C = P.map (algebraMap A (Localization.Away f)) := by
  classical
  let S := Localization.AtPrime 𝔭.asIdeal
  let M : Submonoid A := 𝔭.asIdeal.primeCompl
  have hcoe_prod : ∀ {α : Type} (s : Finset α) (g : α → M),
      ((∏ b ∈ s, g b : M) : A) = ∏ b ∈ s, (g b : A) :=
    fun s g => map_prod M.subtype g s
  let P_S : Matrix (Fin n) (Fin n) S := P.map (algebraMap A S)
  have hP_S : P_S * P_S = P_S := by
    ext i j
    simp only [P_S, Matrix.mul_apply, Matrix.map_apply, ← map_mul, ← map_sum]
    exact congrArg (algebraMap A S) (congrFun (congrFun hP i) j)
  let fP : (Fin n → S) →ₗ[S] (Fin n → S) := Matrix.mulVecLin P_S
  have hfP : fP.comp fP = fP := by
    rw [← Matrix.mulVecLin_mul, hP_S]
  let N := LinearMap.range fP
  let incl : N →ₗ[S] (Fin n → S) := N.subtype
  let retr : (Fin n → S) →ₗ[S] N := fP.codRestrict N (fun v => ⟨v, rfl⟩)
  have hri : retr.comp incl = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨_, ⟨w, rfl⟩⟩
    apply Subtype.ext
    exact LinearMap.congr_fun hfP w
  have hir : incl.comp retr = fP := rfl
  have _ : Module.Flat S N := Module.Flat.of_retract incl retr hri
  have hsurj : Function.Surjective retr := fun y => ⟨incl y, LinearMap.congr_fun hri y⟩
  have _ : Module.Finite S N := Module.Finite.of_surjective retr hsurj
  have _ : Module.Free S N := Module.free_of_flat_of_isLocalRing
  let r : ℕ := Module.finrank S N
  let e : N ≃ₗ[S] (Fin r → S) := (Module.finBasis S N).equivFun
  let B_S : Matrix (Fin n) (Fin r) S := LinearMap.toMatrix' (incl.comp e.symm.toLinearMap)
  let C_S : Matrix (Fin r) (Fin n) S := LinearMap.toMatrix' (e.toLinearMap.comp retr)
  have hCB_S : C_S * B_S = 1 := by
    have hcomp : (e.toLinearMap.comp retr).comp (incl.comp e.symm.toLinearMap) = LinearMap.id := by
      apply LinearMap.ext; intro v
      change e (retr (incl (e.symm v))) = v
      have h1 : retr (incl (e.symm v)) = e.symm v := LinearMap.congr_fun hri (e.symm v)
      rw [h1, LinearEquiv.apply_symm_apply]
    change LinearMap.toMatrix' (e.toLinearMap.comp retr) *
        LinearMap.toMatrix' (incl.comp e.symm.toLinearMap) = 1
    rw [← LinearMap.toMatrix'_comp, hcomp, LinearMap.toMatrix'_id]
  have hBC_S : B_S * C_S = P_S := by
    have hcomp : (incl.comp e.symm.toLinearMap).comp (e.toLinearMap.comp retr) =
        P_S.mulVecLin := by
      apply LinearMap.ext; intro v
      change incl (e.symm (e (retr v))) = fP v
      rw [LinearEquiv.symm_apply_apply]
      rfl
    change LinearMap.toMatrix' (incl.comp e.symm.toLinearMap) *
        LinearMap.toMatrix' (e.toLinearMap.comp retr) = P_S
    rw [← LinearMap.toMatrix'_comp, hcomp, Matrix.toMatrix'_mulVecLin]
  -- Lift B_S and C_S over a common denominator s₀ ∈ M.
  have hB_lift : ∀ p : Fin n × Fin r, ∃ a : A, ∃ s : M, IsLocalization.mk' S a s = B_S p.1 p.2 :=
    fun p => by
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective M (B_S p.1 p.2)
      exact ⟨a, s, hs⟩
  have hC_lift : ∀ q : Fin r × Fin n, ∃ a : A, ∃ s : M, IsLocalization.mk' S a s = C_S q.1 q.2 :=
    fun q => by
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective M (C_S q.1 q.2)
      exact ⟨a, s, hs⟩
  choose numB denB hnumB using hB_lift
  choose numC denC hnumC using hC_lift
  let s₀ : M :=
    (∏ p : Fin n × Fin r, denB p) * (∏ q : Fin r × Fin n, denC q)
  let restB (p : Fin n × Fin r) : A :=
    (∏ p' ∈ Finset.univ.erase p, (denB p' : A)) * (∏ q : Fin r × Fin n, (denC q : A))
  let restC (q : Fin r × Fin n) : A :=
    (∏ p : Fin n × Fin r, (denB p : A)) * (∏ q' ∈ Finset.univ.erase q, (denC q' : A))
  have hrestB (p : Fin n × Fin r) : (denB p : A) * restB p = (s₀ : A) := by
    simp only [restB, s₀, Submonoid.coe_mul]
    rw [hcoe_prod, hcoe_prod, ← mul_assoc,
      Finset.mul_prod_erase Finset.univ (fun p' => (denB p' : A)) (Finset.mem_univ p)]
  have hrestC (q : Fin r × Fin n) : (denC q : A) * restC q = (s₀ : A) := by
    simp only [restC, s₀, Submonoid.coe_mul]
    rw [hcoe_prod, hcoe_prod, mul_left_comm,
      Finset.mul_prod_erase Finset.univ (fun q' => (denC q' : A)) (Finset.mem_univ q)]
  let B_num : Matrix (Fin n) (Fin r) A := Matrix.of fun i k => numB (i, k) * restB (i, k)
  let C_num : Matrix (Fin r) (Fin n) A := Matrix.of fun k i => numC (k, i) * restC (k, i)
  have hB_spec (i : Fin n) (k : Fin r) :
      algebraMap A S (s₀ : A) * B_S i k = algebraMap A S (B_num i k) := by
    rw [← hnumB (i, k), ← hrestB (i, k), map_mul, mul_comm (algebraMap A S (denB (i, k) : A)),
      mul_assoc, IsLocalization.mk'_spec', ← map_mul]
    exact congrArg (algebraMap A S) (mul_comm _ _)
  have hC_spec (k : Fin r) (i : Fin n) :
      algebraMap A S (s₀ : A) * C_S k i = algebraMap A S (C_num k i) := by
    rw [← hnumC (k, i), ← hrestC (k, i), map_mul, mul_comm (algebraMap A S (denC (k, i) : A)),
      mul_assoc, IsLocalization.mk'_spec', ← map_mul]
    exact congrArg (algebraMap A S) (mul_comm _ _)
  have hCB_ann : ∀ p : Fin r × Fin r, ∃ t : M,
      (t : A) * (C_num * B_num) p.1 p.2 =
        (t : A) * ((s₀ : A) * (s₀ : A) * (1 : Matrix (Fin r) (Fin r) A) p.1 p.2) := by
    intro ⟨k₁, k₂⟩
    have heq : algebraMap A S ((C_num * B_num) k₁ k₂) =
        algebraMap A S ((s₀ : A) * (s₀ : A) * (1 : Matrix (Fin r) (Fin r) A) k₁ k₂) := by
      simp only [Matrix.mul_apply, map_sum, map_mul]
      calc ∑ i : Fin n, algebraMap A S (C_num k₁ i) * algebraMap A S (B_num i k₂)
          = ∑ i : Fin n, (algebraMap A S (s₀ : A) * C_S k₁ i) *
              (algebraMap A S (s₀ : A) * B_S i k₂) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hC_spec, hB_spec]
        _ = algebraMap A S (s₀ : A) * algebraMap A S (s₀ : A) *
              ∑ i : Fin n, C_S k₁ i * B_S i k₂ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = algebraMap A S (s₀ : A) * algebraMap A S (s₀ : A) * (C_S * B_S) k₁ k₂ := rfl
        _ = algebraMap A S (s₀ : A) * algebraMap A S (s₀ : A) *
              (1 : Matrix (Fin r) (Fin r) S) k₁ k₂ := by rw [hCB_S]
        _ = algebraMap A S (s₀ : A) * algebraMap A S (s₀ : A) *
              algebraMap A S ((1 : Matrix (Fin r) (Fin r) A) k₁ k₂) := by
            by_cases h : k₁ = k₂ <;> simp [Matrix.one_apply, h]
    exact (IsLocalization.eq_iff_exists M S).mp heq
  have hBC_ann : ∀ q : Fin n × Fin n, ∃ t : M,
      (t : A) * (B_num * C_num) q.1 q.2 =
        (t : A) * ((s₀ : A) * (s₀ : A) * P q.1 q.2) := by
    intro ⟨i₁, i₂⟩
    have heq : algebraMap A S ((B_num * C_num) i₁ i₂) =
        algebraMap A S ((s₀ : A) * (s₀ : A) * P i₁ i₂) := by
      simp only [Matrix.mul_apply, map_sum, map_mul]
      calc ∑ k : Fin r, algebraMap A S (B_num i₁ k) * algebraMap A S (C_num k i₂)
          = ∑ k : Fin r, (algebraMap A S (s₀ : A) * B_S i₁ k) *
              (algebraMap A S (s₀ : A) * C_S k i₂) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hB_spec, hC_spec]
        _ = algebraMap A S (s₀ : A) * algebraMap A S (s₀ : A) *
              ∑ k : Fin r, B_S i₁ k * C_S k i₂ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = algebraMap A S (s₀ : A) * algebraMap A S (s₀ : A) * (B_S * C_S) i₁ i₂ := rfl
        _ = algebraMap A S (s₀ : A) * algebraMap A S (s₀ : A) * P_S i₁ i₂ := by rw [hBC_S]
        _ = algebraMap A S (s₀ : A) * algebraMap A S (s₀ : A) * algebraMap A S (P i₁ i₂) := rfl
    exact (IsLocalization.eq_iff_exists M S).mp heq
  choose t₁ ht₁ using hCB_ann
  choose t₂ ht₂ using hBC_ann
  let f_sub : M := s₀ * (∏ p : Fin r × Fin r, t₁ p) * (∏ q : Fin n × Fin n, t₂ q)
  let f : A := f_sub.1
  let Af := Localization.Away f
  have hf_unit : IsUnit (algebraMap A Af f) := IsLocalization.Away.algebraMap_isUnit f
  have hs₀_unit : IsUnit (algebraMap A Af (s₀ : A)) := by
    have hdvd : (s₀ : A) ∣ f := by
      refine ⟨((∏ p : Fin r × Fin r, t₁ p : M) : A) * ((∏ q : Fin n × Fin n, t₂ q : M) : A), ?_⟩
      simp only [f, f_sub, Submonoid.coe_mul, mul_assoc]
    exact isUnit_of_dvd_unit (map_dvd (algebraMap A Af) hdvd) hf_unit
  have ht₁_unit (p : Fin r × Fin r) : IsUnit (algebraMap A Af (t₁ p : A)) := by
    have hdvd : (t₁ p : A) ∣ f := by
      have h1 : (t₁ p : A) ∣ (∏ p' : Fin r × Fin r, (t₁ p' : A)) :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
      have h2 : (∏ p' : Fin r × Fin r, (t₁ p' : A)) ∣ f := by
        refine ⟨(s₀ : A) * (∏ q : Fin n × Fin n, (t₂ q : A)), ?_⟩
        simp only [f, f_sub, Submonoid.coe_mul]
        rw [hcoe_prod, hcoe_prod]
        ring
      exact h1.trans h2
    exact isUnit_of_dvd_unit (map_dvd (algebraMap A Af) hdvd) hf_unit
  have ht₂_unit (q : Fin n × Fin n) : IsUnit (algebraMap A Af (t₂ q : A)) := by
    have hdvd : (t₂ q : A) ∣ f := by
      have h1 : (t₂ q : A) ∣ (∏ q' : Fin n × Fin n, (t₂ q' : A)) :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ q)
      have h2 : (∏ q' : Fin n × Fin n, (t₂ q' : A)) ∣ f := by
        refine ⟨(s₀ : A) * (∏ p : Fin r × Fin r, (t₁ p : A)), ?_⟩
        simp only [f, f_sub, Submonoid.coe_mul]
        rw [hcoe_prod, hcoe_prod]
        ring
      exact h1.trans h2
    exact isUnit_of_dvd_unit (map_dvd (algebraMap A Af) hdvd) hf_unit
  let u_s₀ : Afˣ := hs₀_unit.unit
  have hu_s₀ : (u_s₀ : Af) = algebraMap A Af (s₀ : A) := hs₀_unit.unit_spec
  let inv_s₀ : Af := ↑u_s₀⁻¹
  have hinv_s₀ : (u_s₀ : Af) * inv_s₀ = 1 := u_s₀.mul_inv
  let B : Matrix (Fin n) (Fin r) Af := Matrix.of fun i k => inv_s₀ * algebraMap A Af (B_num i k)
  let C : Matrix (Fin r) (Fin n) Af := Matrix.of fun k i => inv_s₀ * algebraMap A Af (C_num k i)
  refine ⟨f, f_sub.2, r, B, C, ?_, ?_⟩
  · ext k₁ k₂
    apply (ht₁_unit (k₁, k₂)).mul_left_cancel
    apply (hs₀_unit.mul hs₀_unit).mul_left_cancel
    have hmul : (algebraMap A Af (s₀ : A) * algebraMap A Af (s₀ : A)) * (C * B) k₁ k₂ =
        algebraMap A Af ((C_num * B_num) k₁ k₂) := by
      simp only [Matrix.mul_apply, C, B, Matrix.of_apply, map_sum, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hu_s₀]
      calc (u_s₀ : Af) * (u_s₀ : Af) *
              ((inv_s₀ * algebraMap A Af (C_num k₁ i)) *
                (inv_s₀ * algebraMap A Af (B_num i k₂)))
          = ((u_s₀ : Af) * inv_s₀) * ((u_s₀ : Af) * inv_s₀) *
              (algebraMap A Af (C_num k₁ i) * algebraMap A Af (B_num i k₂)) := by ring
        _ = algebraMap A Af (C_num k₁ i) * algebraMap A Af (B_num i k₂) := by
            rw [hinv_s₀, one_mul, one_mul]
    calc algebraMap A Af (s₀ : A) * algebraMap A Af (s₀ : A) *
            (algebraMap A Af (t₁ (k₁, k₂) : A) * (C * B) k₁ k₂)
        = algebraMap A Af (t₁ (k₁, k₂) : A) *
            ((algebraMap A Af (s₀ : A) * algebraMap A Af (s₀ : A)) * (C * B) k₁ k₂) := by ring
      _ = algebraMap A Af (t₁ (k₁, k₂) : A) * algebraMap A Af ((C_num * B_num) k₁ k₂) := by
          rw [hmul]
      _ = algebraMap A Af ((t₁ (k₁, k₂) : A) * (C_num * B_num) k₁ k₂) := (map_mul _ _ _).symm
      _ = algebraMap A Af ((t₁ (k₁, k₂) : A) *
            ((s₀ : A) * (s₀ : A) * (1 : Matrix (Fin r) (Fin r) A) k₁ k₂)) := by
          rw [ht₁ (k₁, k₂)]
      _ = algebraMap A Af (s₀ : A) * algebraMap A Af (s₀ : A) *
            (algebraMap A Af (t₁ (k₁, k₂) : A) * (1 : Matrix (Fin r) (Fin r) Af) k₁ k₂) := by
          simp only [map_mul]
          by_cases h : k₁ = k₂
          · simp [Matrix.one_apply, h]; ring
          · simp [h]
  · ext i₁ i₂
    apply (ht₂_unit (i₁, i₂)).mul_left_cancel
    apply (hs₀_unit.mul hs₀_unit).mul_left_cancel
    have hmul : (algebraMap A Af (s₀ : A) * algebraMap A Af (s₀ : A)) * (B * C) i₁ i₂ =
        algebraMap A Af ((B_num * C_num) i₁ i₂) := by
      simp only [Matrix.mul_apply, B, C, Matrix.of_apply, map_sum, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hu_s₀]
      calc (u_s₀ : Af) * (u_s₀ : Af) *
              ((inv_s₀ * algebraMap A Af (B_num i₁ k)) *
                (inv_s₀ * algebraMap A Af (C_num k i₂)))
          = ((u_s₀ : Af) * inv_s₀) * ((u_s₀ : Af) * inv_s₀) *
              (algebraMap A Af (B_num i₁ k) * algebraMap A Af (C_num k i₂)) := by ring
        _ = algebraMap A Af (B_num i₁ k) * algebraMap A Af (C_num k i₂) := by
            rw [hinv_s₀, one_mul, one_mul]
    calc algebraMap A Af (s₀ : A) * algebraMap A Af (s₀ : A) *
            (algebraMap A Af (t₂ (i₁, i₂) : A) * (B * C) i₁ i₂)
        = algebraMap A Af (t₂ (i₁, i₂) : A) *
            ((algebraMap A Af (s₀ : A) * algebraMap A Af (s₀ : A)) * (B * C) i₁ i₂) := by ring
      _ = algebraMap A Af (t₂ (i₁, i₂) : A) * algebraMap A Af ((B_num * C_num) i₁ i₂) := by
          rw [hmul]
      _ = algebraMap A Af ((t₂ (i₁, i₂) : A) * (B_num * C_num) i₁ i₂) := (map_mul _ _ _).symm
      _ = algebraMap A Af ((t₂ (i₁, i₂) : A) * ((s₀ : A) * (s₀ : A) * P i₁ i₂)) := by
          rw [ht₂ (i₁, i₂)]
      _ = algebraMap A Af (s₀ : A) * algebraMap A Af (s₀ : A) *
            (algebraMap A Af (t₂ (i₁, i₂) : A) *
              (P.map (algebraMap A Af)) i₁ i₂) := by
          simp only [Matrix.map_apply, map_mul]
          ring

private lemma exists_idempotent_matrix_split_witness {X : StackInGroupoids.{u}}
    (F : DifferentialStackModules X)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (n : ℕ)
    (hret : Retract (F.over W)
      (SheafOfModules.free
        (R := (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over W)
        (ULift.{u + 1} (Fin n)))) :
    let S := structureSheafCommRing X.toSchPseudofunctor
    let R := ringCatSheaf S
    ∃ P : Matrix (Fin n) (Fin n) (S.obj.obj (op W)),
      P * P = P ∧
      ∀ (W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (g : W' ⟶ W) (r : ℕ)
        (B : Matrix (Fin n) (Fin r) (S.obj.obj (op W')))
        (C : Matrix (Fin r) (Fin n) (S.obj.obj (op W'))),
        C * B = 1 → B * C = P.map (S.obj.map g.op).hom →
        Nonempty (SheafOfModules.free (R := R.over W') (ULift.{u + 1} (Fin r)) ≅ F.over W') := by
  classical
  have : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  intro S R
  -- Coordinate injections and projections for finite free sheaves over any object V.
  let inj (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) {m : ℕ} (k : Fin m) :
      SheafOfModules.unit (R.over V) ⟶
        SheafOfModules.free (R := R.over V) (ULift.{u + 1} (Fin m)) :=
    SheafOfModules.ιFree (R := R.over V) (ULift.up k)
  let proj (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) {m : ℕ} (j : Fin m) :
      SheafOfModules.free (R := R.over V) (ULift.{u + 1} (Fin m)) ⟶
        SheafOfModules.unit (R.over V) :=
    Cofan.IsColimit.desc
      (SheafOfModules.isColimitFreeCofan (R := R.over V) (ULift.{u + 1} (Fin m)))
      (fun k => if k = ULift.up j then 𝟙 _ else 0)
  have hιπ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) {m : ℕ} (k j : Fin m) :
      inj V k ≫ proj V j = if k = j then 𝟙 _ else 0 := by
    have h := Cofan.IsColimit.fac
      (SheafOfModules.isColimitFreeCofan (R := R.over V) (ULift.{u + 1} (Fin m)))
      (fun l => if l = ULift.up j then 𝟙 _ else 0)
      (ULift.up k)
    change inj V k ≫ proj V j = if ULift.up k = ULift.up j then 𝟙 _ else 0 at h
    simpa [ULift.up.injEq] using h
  have hsum_πι (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) {m : ℕ} :
      ∑ k : Fin m, proj V k ≫ inj V k =
        𝟙 (SheafOfModules.free (R := R.over V) (ULift.{u + 1} (Fin m))) := by
    refine Cofan.IsColimit.hom_ext
      (SheafOfModules.isColimitFreeCofan (R := R.over V) (ULift.{u + 1} (Fin m))) _ _ fun j => ?_
    rcases j with ⟨j⟩
    change inj V j ≫ (∑ k : Fin m, proj V k ≫ inj V k) = inj V j ≫ 𝟙 _
    rw [Preadditive.comp_sum, Category.comp_id, Finset.sum_eq_single j]
    · rw [← Category.assoc, hιπ]; simp
    · intro k _ hk
      rw [← Category.assoc, hιπ]; simp [Ne.symm hk]
    · simp
  -- Scalar endomorphisms of the unit sheaf on Over V.
  let topV (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) : Over V := Over.mk (𝟙 V)
  let toTop (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (Z : Over V) : Z ⟶ topV V :=
    Over.homMk Z.hom (Category.comp_id _)
  let smulEnd (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (a : S.obj.obj (op V)) :
      SheafOfModules.unit (R.over V) ⟶ SheafOfModules.unit (R.over V) :=
    (SheafOfModules.unit (R.over V)).unitHomEquiv.symm
      ⟨fun Z => (R.over V).obj.map (toTop V Z.unop).op (a : (R.over V).obj.obj (op (topV V))),
        by
          intro Z₁ Z₂ f
          change ((R.over V).obj.map (toTop V Z₁.unop).op ≫ (R.over V).obj.map f)
              (a : (R.over V).obj.obj (op (topV V))) =
            (R.over V).obj.map (toTop V Z₂.unop).op (a : (R.over V).obj.obj (op (topV V)))
          rw [← CategoryTheory.Functor.map_comp]
          congr 2
          ext
          simp [toTop]⟩
  have hsmulEnd_app (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (a : S.obj.obj (op V))
      (Z : Over V) (x : (R.over V).obj.obj (op Z)) :
      (smulEnd V a).val.app (op Z) x =
        x * (R.over V).obj.map (toTop V Z).op (a : (R.over V).obj.obj (op (topV V))) := rfl
  have hsmulEnd_eq (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (φ : SheafOfModules.unit (R.over V) ⟶ SheafOfModules.unit (R.over V)) :
      φ = smulEnd V (φ.val.app (op (topV V)) (1 : S.obj.obj (op V))) := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro Z
    induction Z with | op Z =>
    apply ConcreteCategory.hom_ext
    intro x
    let xR : (R.over V).obj.obj (op Z) := x
    change φ.val.app (op Z) xR = (smulEnd V _).val.app (op Z) xR
    rw [hsmulEnd_app]
    have h1 : φ.val.app (op Z) (1 : (R.over V).obj.obj (op Z)) =
        (R.over V).obj.map (toTop V Z).op
          (φ.val.app (op (topV V)) (1 : (R.over V).obj.obj (op (topV V)))) := by
      have hnat := ConcreteCategory.congr_hom (φ.val.naturality (toTop V Z).op)
        (1 : (R.over V).obj.obj (op (topV V)))
      change φ.val.app (op Z)
          ((R.over V).obj.map (toTop V Z).op (1 : (R.over V).obj.obj (op (topV V)))) =
        (R.over V).obj.map (toTop V Z).op
          (φ.val.app (op (topV V)) (1 : (R.over V).obj.obj (op (topV V)))) at hnat
      rw [map_one] at hnat
      exact hnat
    have hsm := (φ.val.app (op Z)).hom.map_smul xR (1 : (R.over V).obj.obj (op Z))
    have hx1 : xR • (1 : (R.over V).obj.obj (op Z)) = xR := mul_one xR
    rw [hx1, h1] at hsm
    exact hsm
  have hsmulEnd_zero (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
      smulEnd V (0 : S.obj.obj (op V)) = 0 := by
    apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro Z; induction Z with | op Z =>
    apply ConcreteCategory.hom_ext; intro x
    rw [hsmulEnd_app]; simp [map_zero]; rfl
  have hsmulEnd_one (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
      smulEnd V (1 : S.obj.obj (op V)) = 𝟙 _ := by
    apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro Z; induction Z with | op Z =>
    apply ConcreteCategory.hom_ext; intro x
    rw [hsmulEnd_app]; simp [map_one]
  have hsmulEnd_add (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (a b : S.obj.obj (op V)) :
      smulEnd V (a + b) = smulEnd V a + smulEnd V b := by
    apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro Z; induction Z with | op Z =>
    apply ConcreteCategory.hom_ext; intro x
    change (smulEnd V (a + b)).val.app (op Z) x =
      (smulEnd V a).val.app (op Z) x + (smulEnd V b).val.app (op Z) x
    rw [hsmulEnd_app, hsmulEnd_app, hsmulEnd_app, map_add, mul_add]
  have hsmulEnd_mul (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (a b : S.obj.obj (op V)) :
      smulEnd V a ≫ smulEnd V b = smulEnd V (a * b) := by
    apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro Z; induction Z with | op Z =>
    apply ConcreteCategory.hom_ext; intro x
    change (smulEnd V b).val.app (op Z) ((smulEnd V a).val.app (op Z) x) = _
    rw [hsmulEnd_app, hsmulEnd_app, hsmulEnd_app, map_mul, mul_assoc]
  have hsmulEnd_sum (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) {α : Type}
      (s : Finset α) (a : α → S.obj.obj (op V)) :
      smulEnd V (∑ i ∈ s, a i) = ∑ i ∈ s, smulEnd V (a i) := by
    induction s using Finset.induction_on with
    | empty => simp [hsmulEnd_zero]
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hsmulEnd_add, ih]
  -- Matrix ↔ morphism correspondence for finite free sheaves over V.
  let ofMat (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) {m₁ m₂ : ℕ}
      (M : Matrix (Fin m₂) (Fin m₁) (S.obj.obj (op V))) :
      SheafOfModules.free (R := R.over V) (ULift.{u + 1} (Fin m₁)) ⟶
        SheafOfModules.free (R := R.over V) (ULift.{u + 1} (Fin m₂)) :=
    ∑ j : Fin m₂, ∑ k : Fin m₁, proj V k ≫ smulEnd V (M j k) ≫ inj V j
  let toMat (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) {m₁ m₂ : ℕ}
      (φ : SheafOfModules.free (R := R.over V) (ULift.{u + 1} (Fin m₁)) ⟶
        SheafOfModules.free (R := R.over V) (ULift.{u + 1} (Fin m₂))) :
      Matrix (Fin m₂) (Fin m₁) (S.obj.obj (op V)) :=
    Matrix.of fun j k => (inj V k ≫ φ ≫ proj V j).val.app (op (topV V)) (1 : S.obj.obj (op V))
  have hofMat_toMat (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) {m₁ m₂ : ℕ}
      (φ : SheafOfModules.free (R := R.over V) (ULift.{u + 1} (Fin m₁)) ⟶
        SheafOfModules.free (R := R.over V) (ULift.{u + 1} (Fin m₂))) :
      ofMat V (toMat V φ) = φ := by
    calc ofMat V (toMat V φ)
        = ∑ j : Fin m₂, ∑ k : Fin m₁, proj V k ≫ (inj V k ≫ φ ≫ proj V j) ≫ inj V j := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          dsimp only [toMat, Matrix.of_apply]
          rw [← hsmulEnd_eq V (inj V k ≫ φ ≫ proj V j)]
      _ = (∑ k : Fin m₁, proj V k ≫ inj V k) ≫ φ ≫ (∑ j : Fin m₂, proj V j ≫ inj V j) := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun j _ => by simp only [Category.assoc]
      _ = φ := by rw [hsum_πι, hsum_πι, Category.id_comp, Category.comp_id]
  have hinj_ofMat (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) {m₁ m₂ : ℕ}
      (M : Matrix (Fin m₂) (Fin m₁) (S.obj.obj (op V))) (k : Fin m₁) :
      inj V k ≫ ofMat V M = ∑ j : Fin m₂, smulEnd V (M j k) ≫ inj V j := by
    dsimp only [ofMat]
    rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single k]
    · rw [← Category.assoc, hιπ]; simp
    · intro k' _ hk'
      rw [← Category.assoc, hιπ]; simp [Ne.symm hk']
    · simp
  have hofMat_proj (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) {m₁ m₂ : ℕ}
      (M : Matrix (Fin m₂) (Fin m₁) (S.obj.obj (op V))) (j : Fin m₂) :
      ofMat V M ≫ proj V j = ∑ k : Fin m₁, proj V k ≫ smulEnd V (M j k) := by
    dsimp only [ofMat]
    rw [Preadditive.sum_comp, Finset.sum_eq_single j]
    · rw [Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Category.assoc, Category.assoc, hιπ]; simp
    · intro j' _ hj'
      rw [Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Category.assoc, Category.assoc, hιπ]; simp [hj']
    · simp
  have htoMat_ofMat (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) {m₁ m₂ : ℕ}
      (M : Matrix (Fin m₂) (Fin m₁) (S.obj.obj (op V))) :
      toMat V (ofMat V M) = M := by
    ext j k
    have hcomp : inj V k ≫ ofMat V M ≫ proj V j = smulEnd V (M j k) := by
      rw [hofMat_proj, Preadditive.comp_sum, Finset.sum_eq_single k]
      · rw [← Category.assoc, hιπ]; simp
      · intro k' _ hk'
        rw [← Category.assoc, hιπ]; simp [Ne.symm hk']
      · simp
    change (inj V k ≫ ofMat V M ≫ proj V j).val.app (op (topV V)) (1 : S.obj.obj (op V)) = M j k
    rw [hcomp, hsmulEnd_app]
    simp [topV, toTop, R.obj.map_id]
    rfl
  have hofMat_one (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) {m : ℕ} :
      ofMat V (1 : Matrix (Fin m) (Fin m) (S.obj.obj (op V))) = 𝟙 _ := by
    simp only [ofMat]
    calc ∑ j : Fin m, ∑ k : Fin m, proj V k ≫ smulEnd V ((1 : Matrix _ _ _) j k) ≫ inj V j
        = ∑ j : Fin m, proj V j ≫ inj V j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · simp [hsmulEnd_one]
          · intro k _ hk
            simp [Ne.symm hk, hsmulEnd_zero]
          · simp
      _ = 𝟙 _ := hsum_πι V
  have hofMat_comp (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) {m₁ m₂ m₃ : ℕ}
      (M₁ : Matrix (Fin m₂) (Fin m₁) (S.obj.obj (op V)))
      (M₂ : Matrix (Fin m₃) (Fin m₂) (S.obj.obj (op V))) :
      ofMat V M₁ ≫ ofMat V M₂ = ofMat V (M₂ * M₁) := by
    rw [← hofMat_toMat V (ofMat V M₁ ≫ ofMat V M₂)]
    congr 1
    ext l k
    have hcomp : inj V k ≫ (ofMat V M₁ ≫ ofMat V M₂) ≫ proj V l = smulEnd V ((M₂ * M₁) l k) := by
      calc inj V k ≫ (ofMat V M₁ ≫ ofMat V M₂) ≫ proj V l
          = (inj V k ≫ ofMat V M₁) ≫ (ofMat V M₂ ≫ proj V l) := by simp only [Category.assoc]
        _ = (∑ j : Fin m₂, smulEnd V (M₁ j k) ≫ inj V j) ≫
              (∑ j' : Fin m₂, proj V j' ≫ smulEnd V (M₂ l j')) := by
            rw [hinj_ofMat, hofMat_proj]
        _ = ∑ j : Fin m₂, smulEnd V (M₁ j k) ≫ smulEnd V (M₂ l j) := by
            rw [Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Preadditive.comp_sum, Finset.sum_eq_single j]
            · rw [Category.assoc, ← Category.assoc (inj V j) (proj V j), hιπ]; simp
            · intro j' _ hj'
              rw [Category.assoc, ← Category.assoc (inj V j) (proj V j'), hιπ]; simp [Ne.symm hj']
            · simp
        _ = smulEnd V ((M₂ * M₁) l k) := by
            simp only [Matrix.mul_apply, hsmulEnd_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hsmulEnd_mul, mul_comm (M₁ j k) (M₂ l j)]
    change (inj V k ≫ (ofMat V M₁ ≫ ofMat V M₂) ≫ proj V l).val.app (op (topV V))
        (1 : S.obj.obj (op V)) = (M₂ * M₁) l k
    rw [hcomp, hsmulEnd_app]
    simp [topV, toTop, R.obj.map_id]
    rfl
  -- Extract the idempotent matrix P for pW = hret.r ≫ hret.i.
  let pW := hret.r ≫ hret.i
  have hpW : pW ≫ pW = pW := by
    dsimp only [pW]
    rw [Category.assoc, ← Category.assoc hret.i hret.r, hret.retract, Category.id_comp]
  let P : Matrix (Fin n) (Fin n) (S.obj.obj (op W)) := toMat W pW
  have hP : P * P = P := by
    have h1 : ofMat W (P * P) = ofMat W P := by
      rw [← hofMat_comp, hofMat_toMat, hpW]
    rw [← htoMat_ofMat W (P * P), h1, htoMat_ofMat]
  refine ⟨P, hP, ?_⟩
  intro W' g r B C hCB hBC
  -- Pull back the retraction along g : W' ⟶ W using overMap R g.
  have : (SheafOfModules.overMap R g).Additive := ⟨rfl⟩
  let eFree : SheafOfModules.free (R := R.over W') (ULift.{u + 1} (Fin n)) ≅
      (SheafOfModules.overMap R g).obj
        (SheafOfModules.free (R := R.over W) (ULift.{u + 1} (Fin n))) :=
    SheafOfModules.mapFreeIso (SheafOfModules.overMap R g) (ULift.{u + 1} (Fin n))
      (SheafOfModules.overMapUnitIso g).symm
  let eF : (SheafOfModules.overMap R g).obj (F.over W) ≅ F.over W' :=
    (SheafOfModules.overFunctorMap R g).app F
  let iW' : F.over W' ⟶ SheafOfModules.free (R := R.over W') (ULift.{u + 1} (Fin n)) :=
    eF.inv ≫ (SheafOfModules.overMap R g).map hret.i ≫ eFree.inv
  let rW' : SheafOfModules.free (R := R.over W') (ULift.{u + 1} (Fin n)) ⟶ F.over W' :=
    eFree.hom ≫ (SheafOfModules.overMap R g).map hret.r ≫ eF.hom
  have hir' : iW' ≫ rW' = 𝟙 (F.over W') := by
    dsimp only [iW', rW']
    rw [Category.assoc, Category.assoc, ← Category.assoc eFree.inv eFree.hom, Iso.inv_hom_id,
      Category.id_comp, ← Category.assoc ((SheafOfModules.overMap R g).map hret.i),
      ← CategoryTheory.Functor.map_comp, hret.retract, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.inv_hom_id]
  have hpW'_eq : rW' ≫ iW' = ofMat W' (P.map (S.obj.map g.op).hom) := by
    have hri' : rW' ≫ iW' = eFree.hom ≫ (SheafOfModules.overMap R g).map pW ≫ eFree.inv := by
      dsimp only [rW', iW', pW]
      rw [Category.assoc, Category.assoc, ← Category.assoc eF.hom eF.inv, Iso.hom_inv_id,
        Category.id_comp, ← Category.assoc ((SheafOfModules.overMap R g).map hret.r),
        ← CategoryTheory.Functor.map_comp]
    rw [hri', ← hofMat_toMat W pW]
    change eFree.hom ≫ (SheafOfModules.overMap R g).map (ofMat W P) ≫ eFree.inv =
      ofMat W' (P.map (S.obj.map g.op).hom)
    -- Verify each compatibility of eFree with inj, proj, and smulEnd.
    have hι_map (k : Fin n) :
        inj W' k ≫ eFree.hom =
          (SheafOfModules.overMapUnitIso g).inv ≫ (SheafOfModules.overMap R g).map (inj W k) :=
      SheafOfModules.ιFree_mapFreeIso_hom (SheafOfModules.overMap R g) (ULift.{u + 1} (Fin n))
        (SheafOfModules.overMapUnitIso g).symm (ULift.up k)
    have hπ_map (j : Fin n) :
        eFree.hom ≫ (SheafOfModules.overMap R g).map (proj W j) ≫
            (SheafOfModules.overMapUnitIso g).hom = proj W' j := by
      refine Cofan.IsColimit.hom_ext
        (SheafOfModules.isColimitFreeCofan (R := R.over W') (ULift.{u + 1} (Fin n))) _ _ fun k => ?_
      rcases k with ⟨k⟩
      change inj W' k ≫ (eFree.hom ≫ (SheafOfModules.overMap R g).map (proj W j) ≫
          (SheafOfModules.overMapUnitIso g).hom) = inj W' k ≫ proj W' j
      rw [← Category.assoc, hι_map, Category.assoc,
        ← Category.assoc ((SheafOfModules.overMap R g).map _),
        ← CategoryTheory.Functor.map_comp, hιπ, hιπ]
      split_ifs with hkj
      · rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
      · rw [CategoryTheory.Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
    have hsmul_map (a : S.obj.obj (op W)) :
        (SheafOfModules.overMapUnitIso g).inv ≫ (SheafOfModules.overMap R g).map (smulEnd W a) ≫
            (SheafOfModules.overMapUnitIso g).hom = smulEnd W' (S.obj.map g.op a) := by
      rw [hsmulEnd_eq W' ((SheafOfModules.overMapUnitIso g).inv ≫
        (SheafOfModules.overMap R g).map (smulEnd W a) ≫ (SheafOfModules.overMapUnitIso g).hom)]
      congr 1
      change ((SheafOfModules.overMapUnitIso g).hom.val.app (op (topV W'))).hom
        (((SheafOfModules.overMap R g).map (smulEnd W a)).val.app (op (topV W'))
          (((SheafOfModules.overMapUnitIso g).inv.val.app (op (topV W'))).hom
            (1 : (R.over W').obj.obj (op (topV W'))))) = S.obj.map g.op a
      erw [SheafOfModules.overMapUnitIso_inv_val_app_hom_apply,
        SheafOfModules.overMapUnitIso_hom_val_app_hom_apply]
      change (smulEnd W a).val.app (op ((Over.map g).obj (topV W')))
        (1 : (R.over W).obj.obj (op ((Over.map g).obj (topV W')))) = _
      rw [hsmulEnd_app]
      simp [topV, toTop, Over.map]
      rfl
    dsimp only [ofMat]
    rw [CategoryTheory.Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [CategoryTheory.Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    have hι_inv : (SheafOfModules.overMap R g).map (inj W j) ≫ eFree.inv =
        (SheafOfModules.overMapUnitIso g).hom ≫ inj W' j :=
      SheafOfModules.map_ιFree_mapFreeIso_inv (SheafOfModules.overMap R g) (ULift.{u + 1} (Fin n))
        (SheafOfModules.overMapUnitIso g).symm (ULift.up j)
    calc eFree.hom ≫
            ((SheafOfModules.overMap R g).map (proj W k) ≫
              (SheafOfModules.overMap R g).map (smulEnd W (P j k)) ≫
                (SheafOfModules.overMap R g).map (inj W j)) ≫ eFree.inv
        = (eFree.hom ≫ (SheafOfModules.overMap R g).map (proj W k) ≫
            (SheafOfModules.overMapUnitIso g).hom) ≫
          ((SheafOfModules.overMapUnitIso g).inv ≫
            (SheafOfModules.overMap R g).map (smulEnd W (P j k)) ≫
            (SheafOfModules.overMapUnitIso g).hom) ≫ inj W' j := by
          simp only [Category.assoc, hι_inv, Iso.hom_inv_id_assoc]
      _ = proj W' k ≫ smulEnd W' ((P.map (S.obj.map g.op).hom) j k) ≫ inj W' j := by
          rw [hπ_map, hsmul_map]; rfl
  -- Assemble the isomorphism free (ULift (Fin r)) ≅ F.over W'.
  let matB := ofMat W' B
  let matC := ofMat W' C
  have hBC_id : matB ≫ matC = 𝟙 _ := by
    rw [hofMat_comp, hCB, hofMat_one]
  have hCB_p : matC ≫ matB = rW' ≫ iW' := by
    rw [hofMat_comp, hBC, ← hpW'_eq]
  refine ⟨{ hom := matB ≫ rW', inv := iW' ≫ matC, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · calc (matB ≫ rW') ≫ (iW' ≫ matC)
        = matB ≫ (rW' ≫ iW') ≫ matC := by simp only [Category.assoc]
      _ = matB ≫ (matC ≫ matB) ≫ matC := by rw [hCB_p]
      _ = (matB ≫ matC) ≫ (matB ≫ matC) := by simp only [Category.assoc]
      _ = 𝟙 _ := by rw [hBC_id, Category.id_comp]
  · calc (iW' ≫ matC) ≫ (matB ≫ rW')
        = iW' ≫ (matC ≫ matB) ≫ rW' := by simp only [Category.assoc]
      _ = iW' ≫ (rW' ≫ iW') ≫ rW' := by rw [hCB_p]
      _ = (iW' ≫ rW') ≫ (iW' ≫ rW') := by simp only [Category.assoc]
      _ = 𝟙 _ := by rw [hir', Category.id_comp]

private lemma openCover_mem_etalePrecoverage {X : StackInGroupoids.{u}}
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (S : Scheme.{u}) (a : yoneda.obj S ⟶ V.V.obj) (ha : EtaleAtlas a)
    {κ : Type*} (T : κ → Scheme.{u}) (openMap : ∀ i, T i ⟶ S) [∀ i, IsOpenImmersion (openMap i)]
    (hcov : ∀ s : S, ∃ i, s ∈ Set.range (openMap i).base) :
    let φ : ∀ i, AlgSpace.ofScheme.obj (T i) ⟶ V.V := fun i =>
      ObjectProperty.homMk (yoneda.map (openMap i) ≫ a)
    have hφ : ∀ i, IsEtaleSpaceHom (φ i) := fun i => by
      refine isEtaleSpaceHom_comp_etaleAtlas (S := AlgSpace.ofScheme.obj (T i))
        (yoneda.map (openMap i)) ?_ a ha
      refine ⟨⟨T i, 𝟙 _, .of_isIso _⟩, ?_⟩
      change Etale (yoneda.preimage (𝟙 _ ≫ yoneda.map (openMap i)))
      rw [Category.id_comp, Functor.preimage_map]
      infer_instance
    let W : κ → AlgebraicSpaceEtaleObject X.toSchPseudofunctor := fun i =>
      { V := AlgSpace.ofScheme.obj (T i)
        v := (HodgeAtoms.Stack.ofPresheafHom (φ i).hom).vcomp V.v
        isEtale := compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 (hφ i)) V.isEtale }
    let g : ∀ i, W i ⟶ V := fun i => (⟨φ i, Iso.refl _⟩ : EtaleSiteHom (W i) V)
    Presieve.ofArrows W g ∈ etalePrecoverage X.toSchPseudofunctor V := by
  intro φ hφ W g
  rw [etalePrecoverage_mem_iff]
  refine ⟨?_, ?_⟩
  · rintro U u ⟨i⟩
    exact hφ i
  · intro x
    obtain ⟨q, hq⟩ := exists_points_lift_of_isPullback
      (IsPullback.of_id_fst (f := 𝟙 V.V.obj)) ha x x (by simp)
    obtain ⟨t, rfl⟩ := Points.exists_rep q
    obtain ⟨L, hL, ⟨eL⟩⟩ := t.isSpecOfField
    have hone_ne_zero : (1 : L) ≠ 0 := by
      intro h10
      obtain ⟨y₁, y₂, hy⟩ := hL.exists_pair_ne
      exact hy (by rw [← mul_one y₁, ← mul_one y₂, h10, mul_zero, mul_zero])
    have hbot : (⊥ : Ideal L).IsPrime := by
      refine ⟨by rw [ne_eq, Ideal.eq_top_iff_one, Ideal.mem_bot]; exact hone_ne_zero, ?_⟩
      intro c d hcd
      by_cases hc : c = 0
      · exact Or.inl (Ideal.mem_bot.mpr hc)
      · by_cases hd : d = 0
        · exact Or.inr (Ideal.mem_bot.mpr hd)
        · exfalso
          obtain ⟨c', hc'⟩ := hL.mul_inv_cancel hc
          obtain ⟨d', hd'⟩ := hL.mul_inv_cancel hd
          apply hone_ne_zero
          calc (1 : L) = (c * c') * (d * d') := by rw [hc', hd', mul_one]
            _ = (c * d) * (c' * d') := by ring
            _ = 0 := by rw [Ideal.mem_bot.mp hcd, zero_mul]
    have hspec_sub : ∀ z₁ z₂ : Spec L, z₁ = z₂ := fun z₁ z₂ => by
      apply PrimeSpectrum.ext
      ext c
      have hmem : ∀ z : PrimeSpectrum L, c ∈ z.asIdeal ↔ c = 0 := fun z =>
        ⟨fun hc => by
          by_contra hc0
          obtain ⟨d, hd⟩ := hL.mul_inv_cancel hc0
          exact z.isPrime.ne_top
            (Ideal.eq_top_of_isUnit_mem _ hc (isUnit_iff_exists_inv.mpr ⟨d, hd⟩)),
        by rintro rfl; exact z.asIdeal.zero_mem⟩
      exact (hmem z₁).trans (hmem z₂).symm
    let p : t.S := eL.inv.base (⟨⊥, hbot⟩ : PrimeSpectrum L)
    obtain ⟨i, hi⟩ := hcov (t.x.base p)
    have hsub : Set.range t.x.base ⊆ Set.range (openMap i).base := by
      rintro _ ⟨y, rfl⟩
      have hy : y = p := by
        have h1 : eL.hom.base y = eL.hom.base p := hspec_sub _ _
        have h2 := congrArg eL.inv.base h1
        have h3 : ∀ z : t.S, eL.inv.base (eL.hom.base z) = z := fun z => by
          change (eL.hom ≫ eL.inv).base z = z
          rw [eL.hom_inv_id]; rfl
        simpa only [h3] using h2
      subst hy
      exact hi
    let lift_t : t.S ⟶ T i := IsOpenImmersion.lift (openMap i) t.x hsub
    refine ⟨W i, g i, ⟨i⟩, Points.mk ⟨t.S, t.isSpecOfField, lift_t⟩, ?_⟩
    change Points.map (yoneda.map (openMap i) ≫ a) (Points.mk ⟨t.S, t.isSpecOfField, lift_t⟩) = x
    rw [Points.map_mk]
    have hfac : (yoneda.map (openMap i) ≫ a).app (op t.S) lift_t = a.app (op t.S) t.x := by
      change a.app (op t.S) (lift_t ≫ openMap i) = a.app (op t.S) t.x
      rw [IsOpenImmersion.lift_fac]
    have hmk : Points.mk ⟨t.S, t.isSpecOfField, (yoneda.map (openMap i) ≫ a).app (op t.S) lift_t⟩ =
        Points.map (a ≫ 𝟙 V.V.obj) (Points.mk t) := by
      rw [Category.comp_id, Points.map_mk]
      congr 2
    exact hmk.trans hq

private lemma isFiniteLocallyFree_of_retract_dm {X : StackInGroupoids.{u}}
    (F H : DifferentialStackModules X) (hF : Retract F H)
    (hH : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) H) :
    SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) F := by
  classical
  have : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  let S := structureSheafCommRing X.toSchPseudofunctor
  let R := ringCatSheaf S
  -- The structure presheaf is already a sheaf, identifying S.obj with structurePresheaf.
  have hsh : Presheaf.IsSheaf (C := AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor) := by
    have h1 := (Presheaf.isSheaf_iff_isSheaf_forget (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
      (forget RingCat)).1 (structurePresheaf_isSheaf X)
    exact (Presheaf.isSheaf_iff_isSheaf_forget (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor) (forget CommRingCat)).2 h1
  let sheafIso : structurePresheaf X.toSchPseudofunctor ≅ S.obj :=
    @asIso _ _ _ _
      (toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor))
      (isIso_toSheafify (etaleTopology X.toSchPseudofunctor) hsh)
  -- Helper: refine a CoversTop family by precoverage families at each member.
  have h_covers_refine : ∀ {α : Type (u + 1)} {Y : α → AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (hY : (etaleTopology X.toSchPseudofunctor).CoversTop Y)
      {κ : α → Type u}
      (Z : ∀ i, κ i → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (g : ∀ i k, Z i k ⟶ Y i)
      (hg : ∀ i, Presieve.ofArrows (Z i) (g i) ∈ etalePrecoverage X.toSchPseudofunctor (Y i)),
      (etaleTopology X.toSchPseudofunctor).CoversTop (fun p : (i : α) × κ i => Z p.1 p.2) := by
    intro α Y hY κ Z g hg V
    refine (etaleTopology X.toSchPseudofunctor).transitive (hY V) _ ?_
    rintro U u ⟨i, ⟨a⟩⟩
    have hS : Sieve.generate (Presieve.ofArrows (Z i) (g i)) ∈
        etaleTopology X.toSchPseudofunctor (Y i) :=
      Precoverage.generate_mem_toGrothendieck (hg i)
    have hpull := (etaleTopology X.toSchPseudofunctor).pullback_stable a hS
    refine (etaleTopology X.toSchPseudofunctor).superset_covering ?_ hpull
    rintro T t ⟨_, b, c, ⟨k⟩, _⟩
    exact ⟨⟨i, k⟩, ⟨b⟩⟩
  -- Helper: isomorphism between free sheaves along a bijection of index types.
  have hfree_equiv : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      {I₁ I₂ : Type (u + 1)} (eI : I₁ ≃ I₂),
      SheafOfModules.free (R := R.over V) I₁ ≅ SheafOfModules.free (R := R.over V) I₂ :=
    fun V {_ _} eI =>
      { hom := SheafOfModules.freeMap eI
        inv := SheafOfModules.freeMap eI.symm
        hom_inv_id := by
          apply (SheafOfModules.freeHomEquiv _).injective
          funext i
          rw [SheafOfModules.freeHomEquiv_comp_apply, SheafOfModules.freeHomEquiv_freeMap,
            Function.comp_apply, SheafOfModules.freeMap,
            SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection, Equiv.symm_apply_apply]
        inv_hom_id := by
          apply (SheafOfModules.freeHomEquiv _).injective
          funext i
          rw [SheafOfModules.freeHomEquiv_comp_apply, SheafOfModules.freeHomEquiv_freeMap,
            Function.comp_apply, SheafOfModules.freeMap,
            SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection, Equiv.apply_symm_apply] }
  -- Step 1: Finite locally free data for H.
  obtain ⟨q, hqFree, hqFin⟩ :=
    (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType H).1 hH
  let _ : q.IsLocallyFreeData := hqFree
  let _ : q.IsFiniteType := hqFin
  -- Step 2: Cover each q.X j by affine étale objects W₂ j k.
  let atlas (j : q.I) := (q.X j).V.property.exists_etaleAtlas
  let S₂ (j : q.I) : Scheme.{u} := (atlas j).choose
  let a₂ (j : q.I) : yoneda.obj (S₂ j) ⟶ (q.X j).V.obj := (atlas j).choose_spec.choose
  have ha₂ (j : q.I) : EtaleAtlas (a₂ j) := (atlas j).choose_spec.choose_spec
  let cov₂ (j : q.I) := (S₂ j).affineCover
  let φ₂ (j : q.I) (k : (cov₂ j).I₀) : AlgSpace.ofScheme.obj ((cov₂ j).X k) ⟶ (q.X j).V :=
    ObjectProperty.homMk (yoneda.map ((cov₂ j).f k) ≫ a₂ j)
  have hφ₂ (j : q.I) (k : (cov₂ j).I₀) : IsEtaleSpaceHom (φ₂ j k) := by
    refine isEtaleSpaceHom_comp_etaleAtlas (S := AlgSpace.ofScheme.obj ((cov₂ j).X k))
      (yoneda.map ((cov₂ j).f k)) ?_ (a₂ j) (ha₂ j)
    refine ⟨⟨(cov₂ j).X k, 𝟙 _, .of_isIso _⟩, ?_⟩
    change Etale (yoneda.preimage (𝟙 _ ≫ yoneda.map ((cov₂ j).f k)))
    rw [Category.id_comp, Functor.preimage_map]
    infer_instance
  let W₂ (j : q.I) (k : (cov₂ j).I₀) : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    { V := AlgSpace.ofScheme.obj ((cov₂ j).X k)
      v := (HodgeAtoms.Stack.ofPresheafHom (φ₂ j k).hom).vcomp (q.X j).v
      isEtale := compositionRepresentableEtale _ _
        ((isEtaleSpaceHom_iff _).1 (hφ₂ j k)) (q.X j).isEtale }
  let g₂ (j : q.I) (k : (cov₂ j).I₀) : W₂ j k ⟶ q.X j :=
    (⟨φ₂ j k, Iso.refl _⟩ : EtaleSiteHom (W₂ j k) (q.X j))
  have hcov₂_mem (j : q.I) :
      Presieve.ofArrows (W₂ j) (g₂ j) ∈ etalePrecoverage X.toSchPseudofunctor (q.X j) :=
    openCover_mem_etalePrecoverage (q.X j) (S₂ j) (a₂ j) (ha₂ j)
      (cov₂ j).X (cov₂ j).f (fun s => ⟨(cov₂ j).idx s, (cov₂ j).covers s⟩)
  have hW₂_top : (etaleTopology X.toSchPseudofunctor).CoversTop
      (fun p : (j : q.I) × (cov₂ j).I₀ => W₂ p.1 p.2) :=
    h_covers_refine q.coversTop W₂ g₂ hcov₂_mem
  -- Step 3: On each affine étale chart W₂ p.1 p.2 (scheme U = (cov₂ p.1).X p.2),
  -- refine by basic opens U.basicOpen f_x on which F is finite free.
  have hlevel3 : ∀ p : (j : q.I) × (cov₂ j).I₀,
      ∃ (κ : Type u) (Z : κ → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (g : ∀ i, Z i ⟶ W₂ p.1 p.2)
        (_ : Presieve.ofArrows Z g ∈ etalePrecoverage X.toSchPseudofunctor (W₂ p.1 p.2))
        (r : κ → ℕ),
        ∀ i, Nonempty
          (SheafOfModules.free (R := R.over (Z i)) (ULift.{u + 1} (Fin (r i))) ≅ F.over (Z i)) := by
    intro ⟨j, k⟩
    let W := W₂ j k
    let U : Scheme.{u} := (cov₂ j).X k
    have : IsAffine U := inferInstance
    -- Restrict the finite basis of H from q.X j to W.
    have : IsIso (q.generators j).π := hqFree.isIso j
    have : (q.generators j).IsFiniteType := hqFin.isFiniteType j
    let genW := (q.generators j).restrict (g₂ j k)
    have : IsIso genW.π := inferInstance
    have : Finite genW.I := (inferInstance : genW.IsFiniteType).finite
    let _ := Fintype.ofFinite genW.I
    let n := Fintype.card genW.I
    let eI : ULift.{u + 1} (Fin n) ≃ genW.I :=
      Equiv.ulift.trans (Fintype.equivFin genW.I).symm
    let eH : SheafOfModules.free (R := R.over W) (ULift.{u + 1} (Fin n)) ≅ H.over W :=
      hfree_equiv W eI ≪≫ asIso genW.π
    let hret_W : Retract (F.over W)
        (SheafOfModules.free (R := R.over W) (ULift.{u + 1} (Fin n))) :=
      { i := (SheafOfModules.overFunctor R W).map hF.i ≫ eH.inv
        r := eH.hom ≫ (SheafOfModules.overFunctor R W).map hF.r
        retract := by
          rw [Category.assoc, ← Category.assoc eH.inv eH.hom, Iso.inv_hom_id, Category.id_comp,
            ← CategoryTheory.Functor.map_comp, hF.retract, CategoryTheory.Functor.map_id] }
    obtain ⟨P, hP, hsplit⟩ := exists_idempotent_matrix_split_witness F W n hret_W
    -- Identify S(W) ≃+* Γ(U, ⊤).
    let eW_ring : S.obj.obj (op W) ≃+* Γ(U, ⊤) :=
      (sheafIso.symm.app (op W)).commRingCatIsoToRingEquiv.trans
        (globalFunctionsEquivOfIso (Iso.refl (yoneda.obj U)))
    let P_U : Matrix (Fin n) (Fin n) Γ(U, ⊤) := P.map eW_ring.toRingHom
    have hP_U : P_U * P_U = P_U := by
      ext i₁ i₂
      simp only [P_U, Matrix.mul_apply, Matrix.map_apply, ← map_mul, ← map_sum]
      exact congrArg eW_ring (congrFun (congrFun hP i₁) i₂)
    -- At every point x : U, find a basic open U.basicOpen (f x) splitting P_U.
    have hpt (x : U) : ∃ (f : Γ(U, ⊤)) (_ : x ∈ U.basicOpen f) (r : ℕ)
        (B : Matrix (Fin n) (Fin r) (Localization.Away f))
        (C : Matrix (Fin r) (Fin n) (Localization.Away f)),
        C * B = 1 ∧ B * C = P_U.map (algebraMap Γ(U, ⊤) (Localization.Away f)) := by
      let 𝔭 := (isAffineOpen_top U).primeIdealOf ⟨x, trivial⟩
      obtain ⟨f, hf, r, B, C, hCB, hBC⟩ := exists_away_matrix_split_of_idempotent P_U hP_U 𝔭
      have hx : x ∈ U.basicOpen f :=
        ((isAffineOpen_top U).mem_basicOpen_iff_notMem_primeIdealOf ⟨x, trivial⟩ f).2 hf
      exact ⟨f, hx, r, B, C, hCB, hBC⟩
    choose f_pt hx_pt r_pt B_pt C_pt hCB_pt hBC_pt using hpt
    -- Build the basic open covering of W in X_et.
    let T₃ (x : U) : Scheme.{u} := U.basicOpen (f_pt x)
    let openMap₃ (x : U) : T₃ x ⟶ U := (U.basicOpen (f_pt x)).ι
    have hcov₃ : ∀ u : U, ∃ x : U, u ∈ Set.range (openMap₃ x).base := fun u =>
      ⟨u, ⟨⟨u, hx_pt u⟩, rfl⟩⟩
    let a₃ : yoneda.obj U ⟶ W.V.obj := 𝟙 (yoneda.obj U)
    have ha₃ : EtaleAtlas a₃ := .of_isIso _
    let φ₃ (x : U) : AlgSpace.ofScheme.obj (T₃ x) ⟶ W.V :=
      ObjectProperty.homMk (yoneda.map (openMap₃ x) ≫ a₃)
    have hφ₃ (x : U) : IsEtaleSpaceHom (φ₃ x) := by
      refine isEtaleSpaceHom_comp_etaleAtlas (S := AlgSpace.ofScheme.obj (T₃ x))
        (yoneda.map (openMap₃ x)) ?_ a₃ ha₃
      refine ⟨⟨T₃ x, 𝟙 _, .of_isIso _⟩, ?_⟩
      change Etale (yoneda.preimage (𝟙 _ ≫ yoneda.map (openMap₃ x)))
      rw [Category.id_comp, Functor.preimage_map]
      infer_instance
    let Z₃ (x : U) : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      { V := AlgSpace.ofScheme.obj (T₃ x)
        v := (HodgeAtoms.Stack.ofPresheafHom (φ₃ x).hom).vcomp W.v
        isEtale := compositionRepresentableEtale _ _
          ((isEtaleSpaceHom_iff _).1 (hφ₃ x)) W.isEtale }
    let g₃ (x : U) : Z₃ x ⟶ W := (⟨φ₃ x, Iso.refl _⟩ : EtaleSiteHom (Z₃ x) W)
    have hcov₃_mem : Presieve.ofArrows Z₃ g₃ ∈ etalePrecoverage X.toSchPseudofunctor W :=
      openCover_mem_etalePrecoverage W U a₃ ha₃ T₃ openMap₃ hcov₃
    refine ⟨U, Z₃, g₃, hcov₃_mem, r_pt, fun x => ?_⟩
    -- Check that f_pt x maps to a unit in S(Z₃ x).
    let resHom : Γ(U, ⊤) →+* S.obj.obj (op (Z₃ x)) :=
      (S.obj.map (g₃ x).op).hom.comp eW_ring.symm.toRingHom
    let eZ_ring : S.obj.obj (op (Z₃ x)) ≃+* Γ(T₃ x, ⊤) :=
      (sheafIso.symm.app (op (Z₃ x))).commRingCatIsoToRingEquiv.trans
        (globalFunctionsEquivOfIso (Iso.refl (yoneda.obj (T₃ x))))
    have hres_compat (s : Γ(U, ⊤)) : eZ_ring (resHom s) = (openMap₃ x).appTop.hom s := by
      let t : (structurePresheaf X.toSchPseudofunctor).obj (op W) :=
        (globalFunctionsEquivOfIso (Iso.refl (yoneda.obj U))).symm s
      have hη_nat : (sheafIso.inv.app (op (Z₃ x))).hom
            ((S.obj.map (g₃ x).op).hom ((sheafIso.hom.app (op W)).hom t)) =
          ((structurePresheaf X.toSchPseudofunctor).map (g₃ x).op).hom t := by
        have h1 := ConcreteCategory.congr_hom (sheafIso.inv.naturality (g₃ x).op)
          ((sheafIso.hom.app (op W)).hom t)
        have h2 : (sheafIso.inv.app (op W)).hom ((sheafIso.hom.app (op W)).hom t) = t :=
          ConcreteCategory.congr_hom (Iso.hom_inv_id_app sheafIso (op W)) t
        change (S.obj.map (g₃ x).op ≫ sheafIso.inv.app (op (Z₃ x)))
            ((sheafIso.hom.app (op W)).hom t) = _
        rw [h1]
        change ((structurePresheaf X.toSchPseudofunctor).map (g₃ x).op).hom
            ((sheafIso.inv.app (op W)).hom ((sheafIso.hom.app (op W)).hom t)) = _
        rw [h2]
      have heq1 : eZ_ring (resHom s) =
          globalFunctionsEquivOfIso (Iso.refl (yoneda.obj (T₃ x)))
            (((structurePresheaf X.toSchPseudofunctor).map (g₃ x).op).hom t) := by
        change globalFunctionsEquivOfIso (Iso.refl (yoneda.obj (T₃ x)))
          ((sheafIso.inv.app (op (Z₃ x))).hom
            ((S.obj.map (g₃ x).op).hom ((sheafIso.hom.app (op W)).hom t))) = _
        rw [hη_nat]
      rw [heq1]
      have hs_t : globalFunctionsEquivOfIso (Iso.refl (yoneda.obj U)) t = s :=
        (globalFunctionsEquivOfIso (Iso.refl (yoneda.obj U))).apply_symm_apply s
      rw [← hs_t]
      -- Naturality of globalFunctions evaluation along yoneda.map (openMap₃ x).
      have hnat_t := t.2
        (j := Functor.elementsMk (yoneda.obj U) (op U) (𝟙 U))
        (j' := Functor.elementsMk (yoneda.obj U) (op (T₃ x)) (openMap₃ x))
        { hom := (openMap₃ x).op, map_val := Category.comp_id (openMap₃ x) }
      rw [globalFunctionsEquivOfIso_apply, globalFunctionsEquivOfIso_apply]
      change (globalFunctionsMap (𝟙 (yoneda.obj (T₃ x)))
          (globalFunctionsMap (yoneda.map (openMap₃ x) ≫ 𝟙 (yoneda.obj U)) t)).1
          (Functor.elementsMk (yoneda.obj (T₃ x)) (op (T₃ x)) (𝟙 (T₃ x))) =
        (openMap₃ x).appTop.hom ((globalFunctionsMap (𝟙 (yoneda.obj U)) t).1
          (Functor.elementsMk (yoneda.obj U) (op U) (𝟙 U)))
      erw [globalFunctionsMap_apply_val, globalFunctionsMap_apply_val, globalFunctionsMap_apply_val]
      change t.1 (Functor.elementsMk (yoneda.obj U) (op (T₃ x)) (openMap₃ x)) =
        (openMap₃ x).appTop.hom (t.1 (Functor.elementsMk (yoneda.obj U) (op U) (𝟙 U)))
      rw [← hnat_t]
      simp
    have hunit_f : IsUnit (resHom (f_pt x)) := by
      have hu : IsUnit ((openMap₃ x).appTop.hom (f_pt x)) := by
        have hle : (U.basicOpen (f_pt x)).ι ''ᵁ ⊤ ≤ U.basicOpen (f_pt x) := by
          simp
        have hu0 : IsUnit (U.presheaf.map (homOfLE hle).op
            (U.presheaf.map (homOfLE (U.basicOpen_le (f_pt x))).op (f_pt x))) :=
          (U.toRingedSpace.isUnit_res_basicOpen (f_pt x)).map (U.presheaf.map (homOfLE hle).op).hom
        have hu1 : IsUnit (U.presheaf.map
            (homOfLE (x := (U.basicOpen (f_pt x)).ι ''ᵁ ⊤) le_top).op (f_pt x)) := by
          simpa only [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp,
            ← op_comp, homOfLE_comp] using hu0
        exact hu1
      rw [← hres_compat (f_pt x)] at hu
      have hu' : IsUnit (eZ_ring.symm (eZ_ring (resHom (f_pt x)))) :=
        hu.map eZ_ring.symm.toRingHom
      simpa using hu'
    let ψ : Localization.Away (f_pt x) →+* S.obj.obj (op (Z₃ x)) :=
      IsLocalization.Away.lift (f_pt x) hunit_f
    have hψ_comp (a : Γ(U, ⊤)) : ψ (algebraMap Γ(U, ⊤) (Localization.Away (f_pt x)) a) = resHom a :=
      IsLocalization.Away.lift_eq (f_pt x) hunit_f a
    let B' : Matrix (Fin n) (Fin (r_pt x)) (S.obj.obj (op (Z₃ x))) := (B_pt x).map ψ
    let C' : Matrix (Fin (r_pt x)) (Fin n) (S.obj.obj (op (Z₃ x))) := (C_pt x).map ψ
    have hCB' : C' * B' = 1 := by
      ext k₁ k₂
      have h1 : (C' * B') k₁ k₂ = ψ ((C_pt x * B_pt x) k₁ k₂) := by
        simp only [C', B', Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
      rw [h1, hCB_pt x]
      by_cases h : k₁ = k₂ <;> simp [Matrix.one_apply, h]
    have hBC' : B' * C' = P.map (S.obj.map (g₃ x).op).hom := by
      ext i₁ i₂
      have h1 : (B' * C') i₁ i₂ = ψ ((B_pt x * C_pt x) i₁ i₂) := by
        simp only [B', C', Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
      rw [h1, hBC_pt x, Matrix.map_apply, hψ_comp]
      change (S.obj.map (g₃ x).op).hom (eW_ring.symm (eW_ring (P i₁ i₂))) = _
      simp [Matrix.map_apply]
    exact hsplit (Z₃ x) (g₃ x) (r_pt x) B' C' hCB' hBC'
  -- Step 4: Combine all level-3 covers into one finite locally free atlas for F.
  choose κ₃ Z₃ g₃ hcov₃ r₃ he₃ using hlevel3
  have hZ_top : (etaleTopology X.toSchPseudofunctor).CoversTop
      (fun p : (a : (j : q.I) × (cov₂ j).I₀) × κ₃ a => Z₃ p.1 p.2) :=
    h_covers_refine hW₂_top Z₃ g₃ hcov₃
  let qF : F.LocalGeneratorsData :=
    { I := (a : (j : q.I) × (cov₂ j).I₀) × κ₃ a
      X := fun p => Z₃ p.1 p.2
      coversTop := hZ_top
      generators := fun p =>
        (SheafOfModules.free.generatingSections
          (R := R.over (Z₃ p.1 p.2)) (ULift.{u + 1} (Fin (r₃ p.1 p.2)))).ofEpi
          (he₃ p.1 p.2).some.hom }
  have hqF_lf : qF.IsLocallyFreeData := by
    constructor
    intro p
    dsimp only [qF]
    rw [SheafOfModules.GeneratingSections.ofEpi_π]
    infer_instance
  have hqF_ft : qF.IsFiniteType := by
    constructor
    intro p
    dsimp only [qF]
    constructor
    change Finite (ULift.{u + 1} (Fin (r₃ p.1 p.2)))
    infer_instance
  exact ⟨qF.isLocallyFree, qF.isFinitePresentation⟩

@[blueprint "dm_idempotent_subbundles"]
theorem dmIdempotent_subbundles {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (H : DifferentialStackModules X)
    (hH : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) H)
    (e : H ⟶ H) (he : e ≫ e = e) :
    let R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
    SheafOfModules.isFiniteLocallyFree R (Limits.image e) ∧
      SheafOfModules.isFiniteLocallyFree R (Limits.image (𝟙 H - e)) := by
  intro R
  have hgen : ∀ (f : H ⟶ H), f ≫ f = f → SheafOfModules.isFiniteLocallyFree R (Limits.image f) := by
    intro f hf
    have hret : Retract (Limits.image f) H :=
      { i := Limits.image.ι f
        r := Limits.factorThruImage f
        retract := by
          rw [← cancel_mono (Limits.image.ι f), ← cancel_epi (Limits.factorThruImage f)]
          simp only [Category.assoc, Limits.image.fac, Category.id_comp, Limits.image.fac_assoc, hf] }
    exact isFiniteLocallyFree_of_retract_dm (Limits.image f) H hret hH
  have _ := hX
  refine ⟨hgen e he, hgen (𝟙 H - e) ?_⟩
  rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Category.comp_id, he,
    sub_self, sub_zero]

end HodgeAtoms
