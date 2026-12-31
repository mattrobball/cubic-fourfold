module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_affine_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api

public section

open CategoryTheory Manifold Bundle
open scoped Manifold ContDiff Topology

namespace HodgeAtoms

set_option quotPrecheck false

local notation "affineSection" => fun (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) (i : Fin (s + 1)) (p : (Fin s → ℂ) × Y) =>
  let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
  (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
    ⟨v, by
      change v ≠ 0
      intro h
      have hz := congrFun h i
      simp [v] at hz⟩ p.2 : borelApproximation Y s)

/-- Zero-padding commutes with inserting the normalized coordinate: extending by zero the
vector obtained by inserting `1` at `i` from an `s`-tuple equals inserting `1` at the
cast of `i` into the zero-extended `t`-tuple. -/
theorem extendByZero_insertNth_castLE {s t : ℕ} (hst : s ≤ t) (w : Fin s → ℂ)
    (i : Fin (s + 1)) :
    Function.ExtendByZero.continuousLinearMap ℂ ℂ
        (Fin.castLE (Nat.add_le_add_right hst 1)) (i.insertNth 1 w) =
      (Fin.castLE (Nat.add_le_add_right hst 1) i).insertNth 1
        (Function.ExtendByZero.continuousLinearMap ℂ ℂ (Fin.castLE hst) w) := by
  funext k
  refine Fin.succAboveCases (Fin.castLE (Nat.add_le_add_right hst 1) i) ?x ?p k
  ·
    simp only [Function.ExtendByZero.continuousLinearMap_apply]
    rw [Function.Injective.extend_apply (Fin.castLE_injective _), Fin.insertNth_apply_same,
      Fin.insertNth_apply_same]
  · intro j'
    rw [Fin.insertNth_apply_succAbove]
    by_cases hj' : ∃ j : Fin s, Fin.castLE hst j = j'
    · obtain ⟨j, rfl⟩ := hj'
      have hcast : (Fin.castLE (Nat.add_le_add_right hst 1) i).succAbove (Fin.castLE hst j) =
          Fin.castLE (Nat.add_le_add_right hst 1) (i.succAbove j) := by
        ext
        by_cases h : (j : ℕ) < i <;> simp [Fin.succAbove, Fin.lt_iff_val_lt_val, h]
      rw [hcast]
      simp only [Function.ExtendByZero.continuousLinearMap_apply]
      rw [Function.Injective.extend_apply (Fin.castLE_injective _),
        Fin.insertNth_apply_succAbove,
        Function.Injective.extend_apply (Fin.castLE_injective _)]
    · have hnot : ∀ i' : Fin (s + 1), Fin.castLE (Nat.add_le_add_right hst 1) i' ≠
          (Fin.castLE (Nat.add_le_add_right hst 1) i).succAbove j' := by
        intro i' hi'
        apply hj'
        have hval := congrArg Fin.val hi'
        simp only [Fin.val_castLE] at hval
        have hsuc : ((Fin.castLE (Nat.add_le_add_right hst 1) i).succAbove j').val =
            if j'.val < i.val then j'.val else j'.val + 1 := by
          by_cases h : j'.val < i.val <;> simp [Fin.succAbove, Fin.lt_iff_val_lt_val, h]
        rw [hsuc] at hval
        have hi' := i'.isLt
        have hi := i.isLt
        have hjlt : j'.val < s := by
          split_ifs at hval with h
          · omega
          · omega
        exact ⟨⟨j'.val, hjlt⟩, by ext; simp⟩
      simp only [Function.ExtendByZero.continuousLinearMap_apply]
      rw [Function.extend_apply' _ _ _ (by push Not; exact hnot),
        Function.extend_apply' _ _ _ (by push Not at hj' ⊢; exact hj')]
      simp only [Pi.zero_apply]

/-- Finite model inclusions are holomorphic for the chart structures chosen in a finite
Borel stage complex manifold structure at the two stages. -/
theorem contMDiff_finiteModelInclusion_stage
    {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    {e : ℕ} [ChartedSpace (Fin e → ℂ) F] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω F]
    (hF : BorelStageComplexManifolds F e) {s t : ℕ} (hst : s ≤ t) :
    letI := (hF s).choose_spec.choose_spec.choose
    letI := (hF t).choose_spec.choose_spec.choose
    letI := (hF s).choose_spec.choose_spec.choose_spec.1
    letI := (hF t).choose_spec.choose_spec.choose_spec.1
    ContMDiff 𝓘(ℂ, Fin (e + s) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ) ω
      (finiteModelInclusion F s t hst) := by
  letI := (hF s).choose_spec.choose_spec.choose
  letI := (hF t).choose_spec.choose_spec.choose
  letI := (hF s).choose_spec.choose_spec.choose_spec.1
  letI := (hF t).choose_spec.choose_spec.choose_spec.1
  have htriv_s := (hF s).choose_spec.choose_spec.choose_spec.2
  have htriv_t := (hF t).choose_spec.choose_spec.choose_spec.2
  intro x
  obtain ⟨i, p, hp⟩ := exists_borelAffineSection_eq F s x
  obtain ⟨w, y⟩ := p
  let sy : (Fin s → ℂ) × F → borelApproximation F s := affineSection F s i
  let sz : (Fin t → ℂ) × F → borelApproximation F t :=
    affineSection F t (Fin.castLE (Nat.add_le_add_right hst 1) i)
  have hp' : sy (w, y) = x := hp
  have hfun : (finiteModelInclusion F s t hst) ∘ sy =
      sz ∘ Prod.map (Function.ExtendByZero.continuousLinearMap ℂ ℂ (Fin.castLE hst)) id := by
    funext ⟨w, y⟩
    show finiteModelInclusion F s t hst (affineSection F s i (w, y)) =
      affineSection F t (Fin.castLE (Nat.add_le_add_right hst 1) i)
        (Function.ExtendByZero.continuousLinearMap ℂ ℂ (Fin.castLE hst) w, y)
    exact (finiteModelInclusion_mk F s t hst _ y).trans (by
      dsimp only
      congr 1
      exact Subtype.ext (extendByZero_insertNth_castLE hst w i))
  have hy_at := htriv_s i (w, y)
  have hinv_cont : ContMDiffAt 𝓘(ℂ, Fin (e + s) → ℂ)
      (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) ω hy_at.localInverse x := by
    rw [← hp']
    exact hy_at.contMDiffAt_localInverse
  have hcomp : ContMDiffAt 𝓘(ℂ, Fin (e + s) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ) ω
      (((finiteModelInclusion F s t hst) ∘ sy) ∘ hy_at.localInverse) x := by
    have hsecAt : ContMDiffAt (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        𝓘(ℂ, Fin (e + t) → ℂ) ω
        ((finiteModelInclusion F s t hst) ∘ sy) (hy_at.localInverse x) := by
      have h1 : ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
          (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) ω
          (Prod.map (Function.ExtendByZero.continuousLinearMap ℂ ℂ (Fin.castLE hst))
            (id : F → F)) :=
        ContMDiff.prodMap
          (Function.ExtendByZero.continuousLinearMap ℂ ℂ (Fin.castLE hst)).contMDiff
          contMDiff_id
      have h2 : ContMDiff (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
          𝓘(ℂ, Fin (e + t) → ℂ) ω sz := (htriv_t (Fin.castLE (Nat.add_le_add_right hst 1) i)).contMDiff
      have h3 : (finiteModelInclusion F s t hst) ∘ sy =
          sz ∘ Prod.map (Function.ExtendByZero.continuousLinearMap ℂ ℂ (Fin.castLE hst))
            (id : F → F) := hfun
      rw [h3]
      exact (h2.comp h1).contMDiffAt
    exact ContMDiffAt.comp x hsecAt hinv_cont
  have heq : (((finiteModelInclusion F s t hst) ∘ sy) ∘ hy_at.localInverse) =ᶠ[𝓝 x]
      (finiteModelInclusion F s t hst) := by
    rw [← hp']
    filter_upwards [hy_at.localInverse_eventuallyEq_right] with z hz
    exact congrArg (finiteModelInclusion F s t hst) hz
  exact hcomp.congr_of_eventuallyEq heq.symm

end HodgeAtoms
