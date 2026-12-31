module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Algebra.MvPolynomial.Basic
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.LocalizedBorelLoopCohomology
public import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
public import HodgeAtoms.Nodes.«def».iritani.homogeneous_parameter_translation
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.homogeneity
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv.api

public noncomputable section

open MvPolynomial

namespace HodgeAtoms

/-- The parameter translation `λ ↦ λ - b z` preserves the homogeneous degree of a
multivariate polynomial. -/
theorem homogeneousParameterTranslationAlgEquiv_smul_mem_degree (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (b : ℤ)
    (f : MvPolynomial Bool ℂ) (mf : ℕ) (hf : f.IsHomogeneous mf)
    (s : ↥(Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ m : ℕ, p.IsHomogeneous m}))
    (ms : ℕ) (hs : s.val.IsHomogeneous ms) (w : ℤ) (v : LocalizedBorelLoopCohomology Y ℂ)
    (hv : v ∈ localizedBorelLoopDegree Y ℂ w) :
    homogeneousParameterTranslationAlgEquiv ℂ b (Localization.mk f s) • v ∈
      localizedBorelLoopDegree Y ℂ (w + 2 * (mf : ℤ) - 2 * (ms : ℤ)) := by
  classical
  let e : MvPolynomial Bool ℂ →ₐ[ℂ] MvPolynomial Bool ℂ :=
    MvPolynomial.aeval (fun i : Bool =>
      if i then MvPolynomial.X true - MvPolynomial.C (b : ℂ) * MvPolynomial.X false
      else MvPolynomial.X false)
  let eInv : MvPolynomial Bool ℂ →ₐ[ℂ] MvPolynomial Bool ℂ :=
    MvPolynomial.aeval (fun i : Bool =>
      if i then MvPolynomial.X true + MvPolynomial.C (b : ℂ) * MvPolynomial.X false
      else MvPolynomial.X false)
  have hvar : ∀ i : Bool, (if i then
      MvPolynomial.X true - MvPolynomial.C (b : ℂ) * MvPolynomial.X false
      else MvPolynomial.X false).IsHomogeneous 1 := by
    intro i
    cases i
    · exact isHomogeneous_X ℂ false
    · simpa [sub_eq_add_neg, mul_assoc] using
        (isHomogeneous_X ℂ true).sub (isHomogeneous_C_mul_X (b : ℂ) false)
  have hpres : ∀ p n, p.IsHomogeneous n → (e p).IsHomogeneous n := by
    intro p n hp
    change (MvPolynomial.aeval (fun i : Bool =>
      if i then MvPolynomial.X true - MvPolynomial.C (b : ℂ) * MvPolynomial.X false
      else MvPolynomial.X false) p).IsHomogeneous n
    simpa only [MvPolynomial.aeval_eq_eval₂Hom, coe_eval₂Hom, one_mul,
      MvPolynomial.C_eq_algebraMap] using
      hp.eval₂ MvPolynomial.C (fun i : Bool =>
        if i then MvPolynomial.X true - MvPolynomial.C (b : ℂ) * MvPolynomial.X false
        else MvPolynomial.X false) (isHomogeneous_C Bool) hvar
  have heInv_e : ∀ p, eInv (e p) = p := by
    have hcomp : eInv.comp e = AlgHom.id ℂ (MvPolynomial Bool ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i
      cases i
      · simp [e, eInv]
      · simp [e, eInv, sub_eq_add_neg, mul_add, mul_sub, add_assoc, add_left_comm, add_comm]
    intro p
    exact AlgHom.congr_fun hcomp p
  have he_ne : ∀ p, e p = 0 → p = 0 := by
    intro p hp
    rw [← heInv_e p, hp, map_zero]
  have htrans_algMap : ∀ p : MvPolynomial Bool ℂ,
      homogeneousParameterTranslationAlgEquiv ℂ b
          (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p) =
        algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (e p) := by
    intro p
    have hX : ∀ i : Bool,
        homogeneousParameterTranslationAlgEquiv ℂ b
            (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (X i)) =
          algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (e (X i)) := by
      intro i
      cases i
      · have h := (homogeneousParameterTranslationAlgEquiv_apply ℂ b).2.2.1
        simpa [e] using h
      · have h := (homogeneousParameterTranslationAlgEquiv_apply ℂ b).2.1
        simpa [e] using h
    let algMap : MvPolynomial Bool ℂ →ₐ[ℂ] HomogeneousParameterLocalization ℂ :=
      IsScalarTower.toAlgHom ℂ (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
    have hcomp : (homogeneousParameterTranslationAlgEquiv ℂ b).toAlgHom.comp algMap =
        algMap.comp e := by
      apply MvPolynomial.algHom_ext
      intro i
      simpa [algMap] using hX i
    exact AlgHom.congr_fun hcomp p
  have hne_mem : ∀ t : MvPolynomial Bool ℂ,
      t ∈ Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} →
        t ≠ 0 := by
    intro t ht
    induction ht using Submonoid.closure_induction with
    | mem x hx => exact hx.1
    | one => exact one_ne_zero
    | mul x y _ _ hx hy => exact mul_ne_zero hx hy
  have hs_ne : s.val ≠ 0 := hne_mem s.val s.property
  have hes_ne : e s.val ≠ 0 := fun h => hs_ne (he_ne s.val h)
  let s' : ↥(Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ m : ℕ, p.IsHomogeneous m}) :=
    ⟨e s.val, Submonoid.subset_closure ⟨hes_ne, ms, hpres s.val ms hs⟩⟩
  have hfactor : homogeneousParameterTranslationAlgEquiv ℂ b (Localization.mk f s) =
      algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (e f) *
        Localization.mk 1 s' := by
    let L := HomogeneousParameterLocalization ℂ
    have hA : homogeneousParameterTranslationAlgEquiv ℂ b (Localization.mk f s) *
          algebraMap (MvPolynomial Bool ℂ) L (e s.val) =
        algebraMap (MvPolynomial Bool ℂ) L (e f) := by
      rw [Localization.mk_eq_mk'_apply]
      have h1 := congrArg (fun x => homogeneousParameterTranslationAlgEquiv ℂ b x)
        (IsLocalization.mk'_spec L f s)
      rw [map_mul, htrans_algMap f, htrans_algMap s.val] at h1
      exact h1
    have hB : (algebraMap (MvPolynomial Bool ℂ) L (e f) * Localization.mk 1 s') *
          algebraMap (MvPolynomial Bool ℂ) L (e s.val) =
        algebraMap (MvPolynomial Bool ℂ) L (e f) := by
      have h1 : Localization.mk (1 : MvPolynomial Bool ℂ) s' *
            algebraMap (MvPolynomial Bool ℂ) L s'.val = 1 := by
        rw [Localization.mk_eq_mk'_apply]
        rw [IsLocalization.mk'_spec L (1 : MvPolynomial Bool ℂ) s', map_one]
      have h2 : s'.val = e s.val := rfl
      rw [h2] at h1
      rw [mul_assoc, h1, mul_one]
    have hEqMul : (homogeneousParameterTranslationAlgEquiv ℂ b (Localization.mk f s)) *
          algebraMap (MvPolynomial Bool ℂ) L (e s.val) =
        (algebraMap (MvPolynomial Bool ℂ) L (e f) * Localization.mk 1 s') *
          algebraMap (MvPolynomial Bool ℂ) L (e s.val) := by
      rw [hA, hB]
    have hunit : IsUnit (algebraMap (MvPolynomial Bool ℂ) L (e s.val)) :=
      IsLocalization.map_units L s'
    exact hunit.mul_right_cancel hEqMul
  have hmem1 : (Localization.mk 1 s') • v ∈
      localizedBorelLoopDegree Y ℂ (w - 2 * (ms : ℤ)) :=
    localizedBorelLoopDegree_mk_smul Y s' ms (hpres s.val ms hs) w v hv
  have hmem2 : (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (e f)) •
      ((Localization.mk 1 s') • v) ∈
      localizedBorelLoopDegree Y ℂ ((w - 2 * (ms : ℤ)) + 2 * (mf : ℤ)) :=
    localizedBorelLoopDegree_algebraMap_smul Y (e f) mf (hpres f mf hf) _ _ hmem1
  rw [hfactor, mul_smul]
  have hdeg : (w - 2 * (ms : ℤ)) + 2 * (mf : ℤ) = w + 2 * (mf : ℤ) - 2 * (ms : ℤ) := by ring
  rwa [hdeg] at hmem2

end HodgeAtoms
