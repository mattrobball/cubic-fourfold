module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsProjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_fan_support_simplicial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_boundary_structure
import Mathlib.Geometry.Convex.Cone.Face.Basic
import TauCeti.Geometry.Convex.Cone.Face.Finite
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Toric.Algebraic.Ray.Basic
import TauCeti.Geometry.Toric.Algebraic.Ray.Primitive
import TauCeti.Geometry.Toric.Algebraic.Ray.Generation
import TauCeti.Geometry.Toric.Algebraic.Fan.Basic

/-!
# Star subdivision of a cobordism: projectivity preserved

Clause (4) of star_preserves_cobordism: a projective cobordism subdivided at a rational
vector in the relative interior of a cone (in its minimal supporting cell, over all
cofaces) is again projective, by perturbing the integral support function.
-/

public section

namespace HodgeAtoms

universe u

open Filter Topology PointedCone

/-- Rational extension: prescribed rational values on finitely many linearly independent
lattice points extend to a real-linear form taking rational values on all lattice points,
with a common denominator. -/
private theorem rext_aux {K : ConeComplex.{u}} (c : K.Cell) {ι : Type u} [Finite ι]
    (u : ι → ((K.rays c → ℝ) × ℝ)) (n : ι → ((K.rays c → ℤ) × ℤ))
    (hu : ∀ j, u j = K.heightLattice c (n j)) (hindep : LinearIndependent ℝ u)
    (q : ι → ℚ) :
    ∃ ℓ : ((K.rays c → ℝ) × ℝ) →ₗ[ℝ] ℝ, (∀ j, ℓ (u j) = (q j : ℝ)) ∧
      ∃ D : ℕ, 0 < D ∧ ∀ m, ∃ k : ℤ, (D : ℝ) * ℓ (K.heightLattice c m) = (k : ℝ) := by
  classical
  haveI : Fintype ι := Fintype.ofFinite ι
  haveI : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
  haveI : Finite K.Cell := (PreConeComplex.isRegular_iff.1 K.isRegular).1
  haveI : Fintype (K.rays c) := (Set.toFinite (K.rays c)).fintype
  set uℚ : ι → (K.rays c → ℚ) × ℚ :=
    fun j => ((fun r => ((n j).1 r : ℚ)), ((n j).2 : ℚ)) with huℚdef
  have hcastall : ∀ a : ((K.rays c → ℤ) × ℤ),
      ((fun r => (((a.1 r : ℚ)) : ℝ)), (((a.2 : ℚ)) : ℝ)) = K.heightLattice c a := by
    intro a
    ext <;> simp [ConeComplex.heightLattice, ConeComplex.cellLattice]
  have hcast : ∀ j, ((fun r => (((uℚ j).1 r : ℚ) : ℝ)), ((((uℚ j).2 : ℚ)) : ℝ)) = u j := by
    intro j
    rw [hu j]
    exact hcastall (n j)
  have hindepℚ : LinearIndependent ℚ uℚ := by
    rw [Fintype.linearIndependent_iff] at hindep ⊢
    intro g hg j
    have hcastsum : (∑ i, (g i : ℝ) • u i) =
        ((fun v : (K.rays c → ℚ) × ℚ => ((fun r => (((v.1 r : ℚ)) : ℝ)), (((v.2 : ℚ)) : ℝ)))
          (∑ i, g i • uℚ i)) := by
      refine Prod.ext (funext fun r => ?_) ?_
      · simp only [Finset.sum_apply, Prod.fst_sum, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
        push_cast
        apply Finset.sum_congr rfl
        intro i _
        rw [show (((uℚ i).1 r : ℚ) : ℝ) = (u i).1 r from
          congrArg (fun v : ((K.rays c → ℝ) × ℝ) => v.1 r) (hcast i)]
      · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
        push_cast
        apply Finset.sum_congr rfl
        intro i _
        rw [show (((uℚ i).2 : ℚ) : ℝ) = (u i).2 from congrArg Prod.snd (hcast i)]
    have h0 : (∑ i, (g i : ℝ) • u i) = 0 := by
      rw [hcastsum, hg]
      ext <;> simp
    exact_mod_cast hindep (fun i => (g i : ℝ)) h0 j
  set b := Module.Basis.extend hindepℚ.linearIndepOn_id with hbdef
  set φ : ι → ((K.rays c → ℚ) × ℚ) →ₗ[ℚ] ℚ :=
    fun j => b.coord ⟨uℚ j, Module.Basis.subset_extend hindepℚ.linearIndepOn_id (Set.mem_range_self j)⟩
    with hφdef
  have hbapply : ∀ j, b ⟨uℚ j,
      Module.Basis.subset_extend hindepℚ.linearIndepOn_id (Set.mem_range_self j)⟩ = uℚ j :=
    fun j => Module.Basis.extend_apply_self _ _
  have hφ : ∀ j k, φ j (uℚ k) = if j = k then 1 else 0 := by
    intro j k
    rw [hφdef]
    simp only [Module.Basis.coord_apply]
    rw [← hbapply k, Module.Basis.repr_self]
    by_cases hjk : j = k
    · subst hjk
      simp
    · rw [Finsupp.single_apply,
        if_neg (fun h => hjk (hindepℚ.injective (Subtype.ext_iff.mp h)).symm), if_neg hjk]
  set ℓℚ : ((K.rays c → ℚ) × ℚ) →ₗ[ℚ] ℚ :=
    ∑ j, (q j) • φ j with hℓℚdef
  have hℓℚu : ∀ k, ℓℚ (uℚ k) = q k := by
    intro k
    rw [hℓℚdef, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul, hφ]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjne
      rw [if_neg hjne, mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  set cr : K.rays c → ℚ := fun r => ℓℚ (Pi.single r 1, 0) with hcrdef
  set cstar : ℚ := ℓℚ (0, 1) with hcstardef
  set ℓℝ : ((K.rays c → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    (∑ r, ((LinearMap.proj r).comp (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)).smulRight
      ((cr r : ℚ) : ℝ)) +
      (LinearMap.snd ℝ (K.rays c → ℝ) ℝ).smulRight ((cstar : ℚ) : ℝ) with hℓℝdef
  have hℓℚdecomp : ∀ v : (K.rays c → ℚ) × ℚ,
      ℓℚ v = (∑ r, (v.1 r) * cr r) + (v.2) * cstar := by
    intro v
    have hvdecomp : v = (v.1, 0) + (0, v.2) := by
      ext <;> simp
    have h1 : ℓℚ (v.1, (0 : ℚ)) = ∑ r, (v.1 r) * cr r := by
      have hveq : (v.1, (0 : ℚ)) = ∑ r, (v.1 r) • (Pi.single r (1 : ℚ), (0 : ℚ)) := by
        refine Prod.ext (funext fun s => ?_) ?_
        · simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply]
          rw [Finset.sum_eq_single s]
          · simp
          · intro r _ hrs
            rw [if_neg (fun h => hrs h.symm), mul_zero]
          · intro hs
            exact absurd (Finset.mem_univ s) hs
        · simp [Prod.snd_sum]
      rw [hveq, map_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [map_smul, smul_eq_mul]
    have h2 : ℓℚ (0, v.2) = (v.2) * cstar := by
      have : (0, v.2) = (v.2 : ℚ) • ((0 : K.rays c → ℚ), 1) := by
        ext <;> simp
      rw [this, map_smul, smul_eq_mul]
    conv_lhs => rw [hvdecomp]
    rw [map_add, h1, h2]
  have hcastℓ : ∀ v : (K.rays c → ℚ) × ℚ,
      ℓℝ ((fun r => (((v.1 r : ℚ)) : ℝ)), (((v.2 : ℚ)) : ℝ)) = ((ℓℚ v : ℚ) : ℝ) := by
    intro v
    rw [hℓℚdecomp v]
    simp only [hℓℝdef, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.proj_apply, LinearMap.snd_apply,
      smul_eq_mul]
    push_cast
    try congr 1
    try (apply Finset.sum_congr rfl; intro r _; rw [mul_comm])
    try rw [mul_comm]
  refine ⟨ℓℝ, ?_, ?_⟩
  · intro j
    rw [← hcast j, hcastℓ (uℚ j), hℓℚu j]
  · set D : ℕ := (∏ r, (cr r).den) * cstar.den with hDdef
    have hDpos : 0 < D := by
      rw [hDdef]
      exact Nat.mul_pos (Finset.prod_pos (fun r _ => Nat.pos_of_ne_zero (Rat.den_nz _)))
        (Nat.pos_of_ne_zero (Rat.den_nz _))
    have hkcr : ∀ r, ∃ k : ℤ, (k : ℚ) = (D : ℚ) * cr r := by
      intro r
      refine ⟨((∏ r' ∈ Finset.univ.erase r, (cr r').den) * cstar.den : ℕ) * (cr r).num, ?_⟩
      have hDen : ((cr r).num : ℚ) = cr r * ((cr r).den : ℚ) :=
        (Rat.mul_den_eq_num (cr r)).symm
      have hprod : ((∏ r', (cr r').den : ℕ) : ℚ) =
          ((cr r).den : ℚ) * ((∏ r' ∈ Finset.univ.erase r, (cr r').den : ℕ) : ℚ) := by
        exact_mod_cast (Finset.mul_prod_erase Finset.univ (fun r' => (cr r').den)
          (Finset.mem_univ r)).symm
      calc ((((∏ r' ∈ Finset.univ.erase r, (cr r').den) * cstar.den : ℕ) * (cr r).num : ℤ) : ℚ)
          = ((∏ r' ∈ Finset.univ.erase r, (cr r').den : ℕ) : ℚ) * (cstar.den : ℚ) *
              (((cr r).num : ℤ) : ℚ) := by
            push_cast
            ring
        _ = ((∏ r' ∈ Finset.univ.erase r, (cr r').den : ℕ) : ℚ) * (cstar.den : ℚ) *
              (cr r * ((cr r).den : ℚ)) := by rw [hDen]; try ring
        _ = (((∏ r', (cr r').den : ℕ) : ℚ) * (cstar.den : ℚ)) * cr r := by
            rw [hprod]
            ring
        _ = (D : ℚ) * cr r := by
            rw [hDdef]
            push_cast
            ring
    have hkcstar : ∃ k : ℤ, (k : ℚ) = (D : ℚ) * cstar := by
      refine ⟨((∏ r, (cr r).den : ℕ) : ℤ) * cstar.num, ?_⟩
      rw [hDdef]
      push_cast
      rw [← Rat.mul_den_eq_num cstar]
      try ring
    choose kof hkof using hkcr
    obtain ⟨kstar, hkstar⟩ := hkcstar
    refine ⟨D, hDpos, fun m => ?_⟩
    refine ⟨(∑ r, (m.1 r) * kof r) + (m.2) * kstar, ?_⟩
    have hcastallm : ((fun r => (((m.1 r : ℚ)) : ℝ)), (((m.2 : ℚ)) : ℝ)) =
        K.heightLattice c m := hcastall m
    have hk_eq : (((∑ r, (m.1 r) * kof r) + (m.2) * kstar : ℤ) : ℚ) =
        (D : ℚ) * ℓℚ (((fun r => ((m.1 r : ℚ))), ((m.2 : ℚ)))) := by
      rw [hℓℚdecomp, mul_add, Finset.mul_sum]
      simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, hkof, hkstar]
      congr 1
      · apply Finset.sum_congr rfl
        intro r _
        ring
      · ring
    have hℓm : ℓℝ (K.heightLattice c m) =
        ((ℓℚ (((fun r => ((m.1 r : ℚ))), ((m.2 : ℚ)))) : ℚ) : ℝ) := by
      rw [← hcastallm]
      exact hcastℓ (((fun r => ((m.1 r : ℚ))), ((m.2 : ℚ))))
    calc (D : ℝ) * ℓℝ (K.heightLattice c m)
        = (((D : ℚ) * ℓℚ (((fun r => ((m.1 r : ℚ))), ((m.2 : ℚ)))) : ℚ) : ℝ) := by
          rw [hℓm]
          push_cast
          try ring
      _ = ((((∑ r, (m.1 r) * kof r) + (m.2) * kstar : ℤ)) : ℝ) := by
          exact_mod_cast hk_eq.symm

/-- The height lattice of a cell is an integral lattice. -/
private theorem heightLattice_integral_aux {K : ConeComplex.{u}} (c : K.Cell) :
    TauCeti.Toric.IsIntegralLattice (K.heightLattice c) := by
  haveI : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
  haveI : Fintype (K.rays c) := (Set.toFinite (K.rays c)).fintype
  haveI : Finite (K.rays c) := Finite.of_fintype _
  exact TauCeti.Toric.IsIntegralLattice.prod
    (TauCeti.Toric.isIntegralLattice_intCast_compLeft _) TauCeti.Toric.isIntegralLattice_castAddHom

/-- Every point of a fan support lies in a least cone of the fan. -/
private theorem carrier_aux {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} (Φ : TauCeti.Toric.Fan i) (x : V) (hx : x ∈ Φ.support) :
    ∃ τ ∈ Φ.cones, x ∈ τ ∧ ∀ σ ∈ Φ.cones, x ∈ σ → τ ≤ σ := by
  classical
  obtain ⟨σ0, hσ0, hx0⟩ := Φ.mem_support.mp hx
  have hmemS : ∀ σ, σ ∈ Φ.finite_cones.toFinset.filter (fun σ => x ∈ σ) ↔ σ ∈ Φ.cones ∧ x ∈ σ := by
    intro σ
    simp [Φ.finite_cones.mem_toFinset]
  have hSne : (Φ.finite_cones.toFinset.filter (fun σ => x ∈ σ)).Nonempty :=
    ⟨σ0, (hmemS σ0).mpr ⟨hσ0, hx0⟩⟩
  have hmem : ∀ (F : Finset (PointedCone ℝ V)), (∀ σ ∈ F, σ ∈ Φ.cones) →
      (∀ σ ∈ F, x ∈ σ) → ∀ (hne : F.Nonempty), F.inf' hne id ∈ Φ.cones ∧ x ∈ F.inf' hne id := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _ _ hne
      exact absurd hne (by simp)
    | insert a F haF ih =>
      intro hcones hxF hne
      by_cases hFe : F.Nonempty
      · obtain ⟨h1, h2⟩ := ih (fun σ hσ => hcones σ (Finset.mem_insert_of_mem hσ))
          (fun σ hσ => hxF σ (Finset.mem_insert_of_mem hσ)) hFe
        rw [Finset.inf'_insert hFe]
        exact ⟨Φ.inf_mem (hcones a (Finset.mem_insert_self a F)) h1,
          Submodule.mem_inf.mpr ⟨hxF a (Finset.mem_insert_self a F), h2⟩⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hFe
        subst hFe
        have h1 : (insert a (∅ : Finset (PointedCone ℝ V))).inf' hne id = a :=
          Finset.inf'_singleton (f := id) (b := a)
        rw [h1]
        exact ⟨hcones a (Finset.mem_insert_self a ∅), hxF a (Finset.mem_insert_self a ∅)⟩
  refine ⟨(Φ.finite_cones.toFinset.filter (fun σ => x ∈ σ)).inf' hSne id, ?_, ?_, ?_⟩
  · exact (hmem _ (fun σ hσ => ((hmemS σ).mp hσ).1) (fun σ hσ => ((hmemS σ).mp hσ).2)
      hSne).1
  · exact (hmem _ (fun σ hσ => ((hmemS σ).mp hσ).1) (fun σ hσ => ((hmemS σ).mp hσ).2)
      hSne).2
  · intro σ hσ hxσ
    exact Finset.inf'_le id ((hmemS σ).mpr ⟨hσ, hxσ⟩)

/-- The primitive generators of a simplicial toric cone are linearly independent. -/
private theorem prims_indep_aux {K : ConeComplex.{u}} (c : K.Cell)
    {σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} (hσsimp : σ.IsSimplicial)
    (hσtor : TauCeti.Toric.IsToricCone (K.heightLattice c) σ) :
    LinearIndependent ℝ (fun ρ : TauCeti.Toric.ToricRay σ =>
      K.heightLattice c (TauCeti.Toric.primitiveGenerator (heightLattice_integral_aux c)
        hσtor ρ)) := by
  classical
  set hi := heightLattice_integral_aux c with hhidef
  set p : TauCeti.Toric.ToricRay σ → ((K.rays c → ℝ) × ℝ) :=
    fun ρ => K.heightLattice c (TauCeti.Toric.primitiveGenerator hi hσtor ρ) with hpdef
  haveI : Finite (TauCeti.Toric.ToricRay σ) :=
    TauCeti.Toric.ToricRay.finite_of_fg hσtor.fg
  haveI : Fintype (TauCeti.Toric.ToricRay σ) := Fintype.ofFinite _
  obtain ⟨s, hsfin, hsindep, hshull⟩ := hσsimp
  have hsσ : ∀ t ∈ s, t ∈ σ := by
    intro t ht
    rw [← hshull]
    exact subset_hull ht
  have hp_mem : ∀ ρ, p ρ ∈ ρ.toPointedCone :=
    fun ρ => TauCeti.Toric.primitiveGenerator_mem hi hσtor ρ
  have hp_ne : ∀ ρ, p ρ ≠ 0 := by
    intro ρ
    have h := hi.injective.ne (TauCeti.Toric.primitiveGenerator_ne_zero hi hσtor ρ)
    rw [map_zero] at h
    exact h
  have hrep : ∀ ρ, ∃ η : ((K.rays c → ℝ) × ℝ) →₀ ℝ, (∀ g, η g ≠ 0 → g ∈ s) ∧
      (∀ g, 0 ≤ η g) ∧ η.sum (fun m r => r • m) = p ρ := by
    intro ρ
    exact coord_spec_aux c σ s hshull.symm (p ρ) (ρ.val.isFaceOf.le (hp_mem ρ))
  choose η hηsupp hηpos hηsum using hrep
  have hA : ∀ ρ t, η ρ t ≠ 0 → t ∈ ρ.toPointedCone := by
    intro ρ t ht
    have hsum : ∑ u : (η ρ).support, (η ρ u) • (u : ((K.rays c → ℝ) × ℝ)) = p ρ := by
      rw [← hηsum ρ]
      exact Finset.sum_coe_sort (η ρ).support (fun g => (η ρ g) • g)
    exact ρ.val.isFaceOf.mem_of_sum_smul_mem
      (f := fun u : (η ρ).support => (u : ((K.rays c → ℝ) × ℝ)))
      (c := fun u : (η ρ).support => η ρ u)
      (fun u => hsσ u (hηsupp ρ u (Finsupp.mem_support_iff.mp u.property)))
      (fun u => hηpos ρ u) (by rw [hsum]; exact hp_mem ρ)
      ⟨t, Finsupp.mem_support_iff.mpr ht⟩ ((hηpos ρ t).lt_of_ne' ht)
  have htindep : LinearIndependent ℝ
      (fun t : hsfin.toFinset => (t : ((K.rays c → ℝ) × ℝ))) := by
    rw [linearIndepOn_iff] at hsindep
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    set l : ((K.rays c → ℝ) × ℝ) →₀ ℝ :=
      ∑ t' : hsfin.toFinset, Finsupp.single (t' : ((K.rays c → ℝ) × ℝ)) (g t') with hldef
    have hl_t : l t = g t := by
      rw [hldef, Finsupp.finsetSum_apply, Finset.sum_eq_single t]
      · simp
      · intro t' _ htt'
        rw [Finsupp.single_apply, if_neg (fun hcon => htt' (Subtype.ext hcon))]
      · intro hcon
        exact absurd (Finset.mem_univ t) hcon
    have hl0 : l = 0 := by
      apply hsindep l
      · rw [Finsupp.mem_supported]
        intro y hy
        by_contra hy_s
        have hly : l y = 0 := by
          rw [hldef, Finsupp.finsetSum_apply]
          apply Finset.sum_eq_zero
          intro t' _
          rw [Finsupp.single_apply,
            if_neg (fun hcon : (↑t' : ((K.rays c → ℝ) × ℝ)) = y =>
              hy_s (hcon ▸ hsfin.mem_toFinset.mp t'.property))]
        exact (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hy)) hly
      · rw [hldef, map_sum]
        simp only [Finsupp.linearCombination_single, id_eq]
        exact hg
    have hlt : l t = 0 := by simp [hl0]
    rw [hl_t] at hlt
    exact hlt
  have hpρ : ∀ ρ, p ρ = ∑ t : hsfin.toFinset, (η ρ t) • (t : ((K.rays c → ℝ) × ℝ)) := by
    intro ρ
    rw [← hηsum ρ]
    have hfinset : (η ρ).sum (fun m r => r • m) =
        ∑ g ∈ hsfin.toFinset, (η ρ g) • g :=
      Finset.sum_subset (fun g hg => hsfin.mem_toFinset.mpr
        (hηsupp ρ g (Finsupp.mem_support_iff.mp hg)))
        (fun g _ hg => by rw [Finsupp.notMem_support_iff.mp hg]; exact zero_smul ℝ g)
    rw [hfinset]
    exact (Finset.sum_coe_sort hsfin.toFinset (fun g => (η ρ g) • g)).symm
  rw [Fintype.linearIndependent_iff]
  intro g hg ρ0
  have hzero : ∀ t : hsfin.toFinset, ∑ ρ, g ρ * η ρ t = 0 := by
    have hexp : (∑ t : hsfin.toFinset, (∑ ρ, g ρ * η ρ t) •
        (t : ((K.rays c → ℝ) × ℝ))) = 0 := by
      calc (∑ t : hsfin.toFinset, (∑ ρ, g ρ * η ρ t) • (t : ((K.rays c → ℝ) × ℝ)))
          = ∑ t : hsfin.toFinset, ∑ ρ, (g ρ * η ρ t) • (t : ((K.rays c → ℝ) × ℝ)) :=
            Finset.sum_congr rfl (fun t _ => Finset.sum_smul)
        _ = ∑ ρ, ∑ t : hsfin.toFinset, (g ρ * η ρ t) • (t : ((K.rays c → ℝ) × ℝ)) :=
            Finset.sum_comm
        _ = ∑ ρ, g ρ • p ρ := by
            apply Finset.sum_congr rfl
            intro ρ _
            simp only [← smul_smul]
            rw [← Finset.smul_sum, ← hpρ ρ]
        _ = 0 := hg
    exact fun t => Fintype.linearIndependent_iff.mp htindep _ hexp t
  obtain ⟨t0, ht0⟩ : ∃ t, η ρ0 t ≠ 0 := by
    by_contra h
    push_neg at h
    have hη0 : η ρ0 = 0 := Finsupp.ext h
    have hsum0 := hηsum ρ0
    rw [hη0] at hsum0
    simp only [Finsupp.sum, Finsupp.support_zero, Finset.sum_empty] at hsum0
    exact hp_ne ρ0 hsum0.symm
  have ht0s : t0 ∈ s := hηsupp ρ0 t0 ht0
  have ht0ne : t0 ≠ 0 :=
    htindep.ne_zero ⟨t0, hsfin.mem_toFinset.mpr ht0s⟩
  have hC : ∀ ρ, η ρ t0 ≠ 0 → ρ = ρ0 := by
    intro ρ hρt
    have htρ : t0 ∈ ρ.toPointedCone := hA ρ t0 hρt
    have htρ0 : t0 ∈ ρ0.toPointedCone := hA ρ0 t0 ht0
    have eρ : ρ.toPointedCone = PointedCone.hull ℝ {p ρ} :=
      ρ.eq_hull_singleton (hσtor.salient.anti ρ.val.isFaceOf.le) (hp_mem ρ) (hp_ne ρ)
    have eρ0 : ρ0.toPointedCone = PointedCone.hull ℝ {p ρ0} :=
      ρ0.eq_hull_singleton (hσtor.salient.anti ρ0.val.isFaceOf.le) (hp_mem ρ0) (hp_ne ρ0)
    have htρ' : t0 ∈ PointedCone.hull ℝ {p ρ} := by
      rw [← eρ]
      exact htρ
    have htρ0' : t0 ∈ PointedCone.hull ℝ {p ρ0} := by
      rw [← eρ0]
      exact htρ0
    obtain ⟨a, ha0, ha⟩ := PointedCone.mem_hull_singleton.mp htρ'
    obtain ⟨a0, ha00, ha0eq⟩ := PointedCone.mem_hull_singleton.mp htρ0'
    have ha0' : 0 < a := ha0.lt_of_ne' (fun h => ht0ne (by rw [← ha, h]; simp))
    have ha00' : 0 < a0 := ha00.lt_of_ne' (fun h => ht0ne (by rw [← ha0eq, h]; simp))
    have hpeq : p ρ = a⁻¹ • t0 := by
      rw [← ha, smul_smul, inv_mul_cancel₀ ha0'.ne', one_smul]
    have hp0eq : p ρ0 = a0⁻¹ • t0 := by
      rw [← ha0eq, smul_smul, inv_mul_cancel₀ ha00'.ne', one_smul]
    have hhull : ∀ {c : ℝ}, 0 < c →
        PointedCone.hull ℝ {c • t0} = PointedCone.hull ℝ {t0} := by
      intro c hc
      apply le_antisymm
      · intro y hy
        obtain ⟨a, ha0, ha⟩ := PointedCone.mem_hull_singleton.mp hy
        have h1 : (a * c) • t0 = a • (c • t0) := (smul_smul a c t0).symm
        exact PointedCone.mem_hull_singleton.mpr ⟨a * c, mul_nonneg ha0 hc.le, by
          rw [h1, ha]⟩
      · intro y hy
        obtain ⟨a, ha0, ha⟩ := PointedCone.mem_hull_singleton.mp hy
        have h1 : (a * c⁻¹) • (c • t0) = a • t0 := by
          rw [← smul_smul]
          congr 1
          rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
        exact PointedCone.mem_hull_singleton.mpr ⟨a * c⁻¹,
          mul_nonneg ha0 (inv_nonneg.mpr hc.le), by rw [h1, ha]⟩
    apply TauCeti.Toric.ToricRay.toPointedCone_injective
    rw [eρ, eρ0, hpeq, hp0eq, hhull (inv_pos.mpr ha0'), hhull (inv_pos.mpr ha00')]
  have hz := hzero ⟨t0, hsfin.mem_toFinset.mpr ht0s⟩
  rw [Finset.sum_eq_single ρ0] at hz
  · exact (mul_eq_zero.mp hz).resolve_right ht0
  · intro ρ _ hρne
    by_cases hηz : η ρ t0 = 0
    · have hηz' : η ρ (⟨t0, hsfin.mem_toFinset.mpr ht0s⟩ : hsfin.toFinset) = 0 := hηz
      rw [hηz', mul_zero]
    · exact absurd (hC ρ hηz) hρne
  · intro hcon
    exact absurd (Finset.mem_univ ρ0) hcon

/-- The primitive generator value of a ray of a toric cone, in the ambient space. -/
private noncomputable def primsval_aux {K : ConeComplex.{u}} (c : K.Cell)
    {σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
    (hσ : TauCeti.Toric.IsToricCone (K.heightLattice c) σ) (ρ : TauCeti.Toric.ToricRay σ) :
    ((K.rays c → ℝ) × ℝ) :=
  K.heightLattice c (TauCeti.Toric.primitiveGenerator (heightLattice_integral_aux c) hσ ρ)

/-- Primitive generator values depend only on the underlying ray cone. -/
private theorem prims_value_eq_aux {K : ConeComplex.{u}} (c : K.Cell)
    {σ1 σ2 : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
    (h1 : TauCeti.Toric.IsToricCone (K.heightLattice c) σ1)
    (h2 : TauCeti.Toric.IsToricCone (K.heightLattice c) σ2)
    (ρ1 : TauCeti.Toric.ToricRay σ1) (ρ2 : TauCeti.Toric.ToricRay σ2)
    (h : ρ1.toPointedCone = ρ2.toPointedCone) :
    primsval_aux c h1 ρ1 = primsval_aux c h2 ρ2 := by
  have hmem : primsval_aux c h1 ρ1 ∈ ρ2.toPointedCone := by
    rw [← h]
    exact TauCeti.Toric.primitiveGenerator_mem _ h1 ρ1
  show K.heightLattice c (TauCeti.Toric.primitiveGenerator (heightLattice_integral_aux c)
      h1 ρ1) =
    K.heightLattice c (TauCeti.Toric.primitiveGenerator (heightLattice_integral_aux c)
      h2 ρ2)
  congr 1
  exact (TauCeti.Toric.isPrimitiveGenerator_iff.mpr
    ⟨hmem, TauCeti.Toric.primitiveGenerator_isPrimitive _ h1 ρ1⟩).eq_primitiveGenerator _ h2

/-- A finitely supported combination over the primitive generators of a simplicial toric
cone, rewritten as a sum over its rays. -/
private theorem sum_prims_aux {K : ConeComplex.{u}} (c : K.Cell)
    {σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} (hσsimp : σ.IsSimplicial)
    (hσtor : TauCeti.Toric.IsToricCone (K.heightLattice c) σ)
    [Fintype (TauCeti.Toric.ToricRay σ)]
    (θ : ((K.rays c → ℝ) × ℝ) →₀ ℝ)
    (hθsupp : ∀ g, θ g ≠ 0 → g ∈ Set.range (primsval_aux c hσtor)) :
    θ.sum (fun m r => r • m) =
      ∑ ρ : TauCeti.Toric.ToricRay σ, (θ (primsval_aux c hσtor ρ)) •
        (primsval_aux c hσtor ρ) := by
  classical
  have hinj : Function.Injective (primsval_aux c hσtor) :=
    (prims_indep_aux c hσsimp hσtor).injective
  have himage : Finset.image (primsval_aux c hσtor)
      (Finset.univ.filter (fun ρ => θ (primsval_aux c hσtor ρ) ≠ 0)) = θ.support := by
    ext g
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finsupp.mem_support_iff]
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      exact hρ
    · intro hg
      obtain ⟨ρ, hρ⟩ := hθsupp g hg
      exact ⟨ρ, by rw [hρ]; exact hg, hρ⟩
  calc θ.sum (fun m r => r • m) = ∑ g ∈ θ.support, (θ g) • g := rfl
    _ = ∑ g ∈ Finset.image (primsval_aux c hσtor)
        (Finset.univ.filter (fun ρ => θ (primsval_aux c hσtor ρ) ≠ 0)), (θ g) • g := by
        rw [himage]
    _ = ∑ ρ ∈ Finset.univ.filter (fun ρ => θ (primsval_aux c hσtor ρ) ≠ 0),
        (θ (primsval_aux c hσtor ρ)) • (primsval_aux c hσtor ρ) :=
        Finset.sum_image (fun ρ _ ρ' _ h => hinj h)
    _ = ∑ ρ, (θ (primsval_aux c hσtor ρ)) • (primsval_aux c hσtor ρ) :=
        Finset.sum_subset (Finset.filter_subset _ _) (fun ρ _ hρ => by
          have h0 : θ (primsval_aux c hσtor ρ) = 0 := by
            by_contra hh
            exact hρ (Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, hh⟩)
          rw [h0, zero_smul])

/-- Supporting form for one subdivided cone: a rational linear form below the perturbation
function on an old cone, agreeing with it on the subdivided cone. -/
private theorem ell_exists_aux {K : ConeComplex.{u}} (c : K.Cell)
    {Φ Φ' : TauCeti.Toric.Fan (K.heightLattice c)}
    {δc : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} {vc : ((K.rays c → ℝ) × ℝ)}
    {gfun : ((K.rays c → ℝ) × ℝ) → ℝ}
    (hδmem : δc ∈ Φ.cones) (hvmem : vc ∈ δc)
    (hvrel : ∀ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), τ.IsFaceOf δc → τ ≠ δc → vc ∉ τ)
    (hvc_rat : ∃ n : (K.rays c → ℤ) × ℤ, ∃ k : ℕ, k ≠ 0 ∧
      K.heightLattice c n = (k : ℝ) • vc)
    (hcones : Φ'.cones =
      {C | C ∈ Φ.cones ∧ ¬ δc ≤ C} ∪
        {C | ∃ τ ∈ Φ.cones, δc ≤ τ ∧ ∃ γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
          γ.IsFaceOf τ ∧ ¬ δc ≤ γ ∧ C = γ ⊔ PointedCone.hull ℝ {vc}})
    (hg_old : ∀ τ ∈ Φ.cones, ¬ δc ≤ τ → ∀ x ∈ τ, gfun x = 0)
    (hg_new : ∀ τ ∈ Φ.cones, δc ≤ τ → ∀ γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
      γ.IsFaceOf τ → ¬ δc ≤ γ → ∀ y ∈ γ, ∀ s : ℝ, 0 ≤ s → gfun (y + s • vc) = -s)
    (hΦsimp : ∀ τ ∈ Φ.cones, τ.IsSimplicial)
    (hΦ'simp : ∀ κ ∈ Φ'.cones, κ.IsSimplicial)
    (hsupp' : Φ'.support = Φ.support) :
    ∀ σ' ∈ Φ'.cones, ∃ τ0 ∈ Φ.cones, σ' ≤ τ0 ∧
      ∃ ℓ : ((K.rays c → ℝ) × ℝ) →ₗ[ℝ] ℝ, ∃ D : ℕ, 0 < D ∧
        (∀ n, ∃ k : ℤ, (D : ℝ) * ℓ (K.heightLattice c n) = (k : ℝ)) ∧
        (∀ x ∈ σ', gfun x = ℓ x) ∧
        ∀ x ∈ τ0, ℓ x ≤ gfun x ∧ (ℓ x = gfun x → x ∈ σ') := by
  classical
  intro σ' hσ'
  have hprimsval_mem : ∀ {σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
      (hσ : TauCeti.Toric.IsToricCone (K.heightLattice c) σ)
      (ρ : TauCeti.Toric.ToricRay σ), primsval_aux c hσ ρ ∈ σ :=
    fun hσ ρ => ρ.val.isFaceOf.le (TauCeti.Toric.primitiveGenerator_mem _ hσ ρ)
  have hprimshull : ∀ {σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
      (hσ : TauCeti.Toric.IsToricCone (K.heightLattice c) σ),
      PointedCone.hull ℝ (Set.range (primsval_aux c hσ)) = σ := by
    intro σ hσ
    have h := TauCeti.Toric.IsToricCone.hull_primitiveGenerator
      (heightLattice_integral_aux c) hσ
    show PointedCone.hull ℝ (Set.range (K.heightLattice c ∘
      TauCeti.Toric.primitiveGenerator (heightLattice_integral_aux c) hσ)) = σ
    rw [Set.range_comp]
    exact h
  have hprimsindepOn : ∀ {σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
      (hsimp : σ.IsSimplicial) (htor : TauCeti.Toric.IsToricCone (K.heightLattice c) σ),
      LinearIndepOn ℝ id (Set.range (primsval_aux c htor)) :=
    fun hsimp htor => (linearIndepOn_id_range_iff
      (prims_indep_aux c hsimp htor).injective).mpr (prims_indep_aux c hsimp htor)
  have hsum_eq : ∀ θ : ((K.rays c → ℝ) × ℝ) →₀ ℝ,
      θ.sum (fun m r => r • m) = Finsupp.linearCombination ℝ id θ :=
    fun θ => (Finsupp.linearCombination_apply (R := ℝ) (v := id) θ).symm
  choose carC hcarC_mem hcarC_memx hcarC_le using (fun x hx => carrier_aux Φ' x hx)
  choose carB hcarB_mem hcarB_memx hcarB_le using (fun x hx => carrier_aux Φ x hx)
  have hα_gen : ∀ (τ0 : PointedCone ℝ ((K.rays c → ℝ) × ℝ))
      (htor : TauCeti.Toric.IsToricCone (K.heightLattice c) τ0), τ0 ∈ Φ.cones → δc ≤ τ0 →
      ∃ α : ((K.rays c → ℝ) × ℝ) →₀ ℝ,
        (∀ g, α g ≠ 0 → g ∈ Set.range (primsval_aux c htor) ∩ (δc : Set _)) ∧
        (∀ g ∈ Set.range (primsval_aux c htor) ∩ (δc : Set _), 0 < α g) ∧
        α.sum (fun m r => r • m) = vc := by
    intro τ0 htor hτ0mem hδτ0
    obtain ⟨α, hαsupp, hαpos, hαsum⟩ := coord_spec_aux c τ0
      (Set.range (primsval_aux c htor)) (hprimshull htor).symm vc (hδτ0 hvmem)
    have hδceq : δc = PointedCone.hull ℝ (Set.range (primsval_aux c htor) ∩ (δc : Set _)) :=
      (Φ.isFaceOf_of_le hτ0mem hδmem hδτ0).eq_hull_inter_of_eq_hull (hprimshull htor).symm
    have hαsuppδ : ∀ g, α g ≠ 0 → g ∈ Set.range (primsval_aux c htor) ∩ (δc : Set _) := by
      intro g hg
      exact coord_supp_aux c (Set.range (primsval_aux c htor))
        (Set.range (primsval_aux c htor) ∩ (δc : Set _))
        (hprimsindepOn (hΦsimp τ0 hτ0mem) htor) Set.inter_subset_left vc α
        hαsupp hαpos hαsum (by rw [← hδceq]; exact hvmem) g hg
    refine ⟨α, hαsuppδ, ?_, hαsum⟩
    intro g hg
    exact (ri_iff_aux c δc (Set.range (primsval_aux c htor) ∩ (δc : Set _))
      ((hprimsindepOn (hΦsimp τ0 hτ0mem) htor).mono Set.inter_subset_left) hδceq vc α
      hαsuppδ hαpos hαsum).mp hvrel g hg
  rw [hcones] at hσ'
  rcases hσ' with ⟨hσ'Φ, hσ'not⟩ | ⟨τ0, hτ0Φ, hδτ0, γ, hγface, hδγ, hσ'eq⟩
  · refine ⟨σ', hσ'Φ, le_rfl, 0, 1, one_pos, fun n => ⟨0, by simp⟩, fun x hx => ?_,
      fun x hx => ⟨?_, fun _ => hx⟩⟩
    · rw [hg_old σ' hσ'Φ hσ'not x hx]; simp
    · rw [hg_old σ' hσ'Φ hσ'not x hx]; simp
  · subst hσ'eq
    have hτ0tor : TauCeti.Toric.IsToricCone (K.heightLattice c) τ0 := Φ.isToricCone hτ0Φ
    have hγΦ : γ ∈ Φ.cones := Φ.mem_of_isFaceOf hτ0Φ hγface
    have hγtor : TauCeti.Toric.IsToricCone (K.heightLattice c) γ := Φ.isToricCone hγΦ
    have hτ0simp : τ0.IsSimplicial := hΦsimp τ0 hτ0Φ
    have hγsimp : γ.IsSimplicial := hΦsimp γ hγΦ
    haveI : Finite (TauCeti.Toric.ToricRay τ0) :=
      TauCeti.Toric.ToricRay.finite_of_fg hτ0tor.fg
    haveI : Fintype (TauCeti.Toric.ToricRay τ0) := Fintype.ofFinite _
    obtain ⟨ℓ0, hℓ0prims, D0, hD0pos, hD0int⟩ := rext_aux c
      (fun ρ : TauCeti.Toric.ToricRay τ0 => primsval_aux c hτ0tor ρ)
      (fun ρ => TauCeti.Toric.primitiveGenerator (heightLattice_integral_aux c) hτ0tor ρ)
      (fun ρ => rfl) (prims_indep_aux c hτ0simp hτ0tor)
      (fun ρ => if primsval_aux c hτ0tor ρ ∈ γ then 0 else -1)
    obtain ⟨α, hαsuppδ, hαposδ, hαsum⟩ := hα_gen τ0 hτ0tor hτ0Φ hδτ0
    have hτ0hull : PointedCone.hull ℝ (Set.range (primsval_aux c hτ0tor)) = τ0 :=
      hprimshull hτ0tor
    have hγeq : γ = PointedCone.hull ℝ (Set.range (primsval_aux c hτ0tor) ∩ (γ : Set _)) :=
      hγface.eq_hull_inter_of_eq_hull hτ0hull.symm
    obtain ⟨p0, hp0mem, hp0γ⟩ : ∃ p ∈ Set.range (primsval_aux c hτ0tor) ∩ (δc : Set _),
        p ∉ γ := by
      by_contra hcon
      push_neg at hcon
      apply hδγ
      have hδceq : δc = PointedCone.hull ℝ (Set.range (primsval_aux c hτ0tor) ∩ (δc : Set _)) :=
        (Φ.isFaceOf_of_le hτ0Φ hδmem hδτ0).eq_hull_inter_of_eq_hull hτ0hull.symm
      rw [hδceq]
      exact Submodule.span_le.mpr (fun p hp => hcon p hp)
    have hp0mem' := hp0mem
    obtain ⟨hp0range, hp0δc⟩ := hp0mem
    obtain ⟨ρ0τ, hρ0τ⟩ := hp0range
    have hαsupp : ∀ g, α g ≠ 0 → g ∈ Set.range (primsval_aux c hτ0tor) :=
      fun g hg => (hαsuppδ g hg).1
    have hℓ0vc_neg : ℓ0 vc < 0 := by
      have hℓ0vc : ℓ0 vc = ∑ g ∈ α.support, (α g) * ℓ0 g := by
        rw [← hαsum]
        show ℓ0 (∑ g ∈ α.support, (α g) • g) = _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro g _
        rw [map_smul, smul_eq_mul]
      have hterm_nonpos : ∀ g ∈ α.support, (α g) * ℓ0 g ≤ 0 := by
        intro g hg
        have hgα : α g ≠ 0 := Finsupp.mem_support_iff.mp hg
        obtain ⟨ρ, hρ⟩ := hαsupp g hgα
        have hℓ0g : ℓ0 g = (((if primsval_aux c hτ0tor ρ ∈ γ then (0 : ℚ) else -1) : ℚ) : ℝ) := by
          rw [← hρ]
          exact hℓ0prims ρ
        rw [hℓ0g]
        by_cases hgγ : primsval_aux c hτ0tor ρ ∈ γ
        · rw [if_pos hgγ]; simp
        · rw [if_neg hgγ]
          exact mul_nonpos_of_nonneg_of_nonpos (hαposδ g (hαsuppδ g hgα)).le (by norm_num)
      have hp0supp : p0 ∈ α.support :=
        Finsupp.mem_support_iff.mpr (hαposδ p0 hp0mem').ne'
      have hℓ0p0 : ℓ0 p0 = -1 := by
        have hnotγ : primsval_aux c hτ0tor ρ0τ ∉ γ :=
          fun hmem => hp0γ (hρ0τ ▸ hmem)
        rw [← hρ0τ, hℓ0prims ρ0τ, if_neg hnotγ]
        norm_num
      have hle : ℓ0 vc ≤ (α p0) * ℓ0 p0 := by
        rw [hℓ0vc, ← Finset.add_sum_erase α.support (fun g => (α g) * ℓ0 g) hp0supp]
        have hrest : ∑ g ∈ α.support.erase p0, (α g) * ℓ0 g ≤ 0 :=
          Finset.sum_nonpos (fun g hg => hterm_nonpos g (Finset.mem_erase.mp hg).2)
        linarith
      rw [hℓ0p0] at hle
      have hαp0 : 0 < α p0 := hαposδ p0 hp0mem'
      linarith
    obtain ⟨nv, k, hk0, hnv⟩ := hvc_rat
    obtain ⟨j0, hj0⟩ := hD0int nv
    have hD0ne : (D0 : ℝ) ≠ 0 := by exact_mod_cast hD0pos.ne'
    have hℓ0nv : ℓ0 (K.heightLattice c nv) = (j0 : ℝ) / (D0 : ℝ) :=
      (eq_div_iff hD0ne).mpr (by rw [mul_comm]; exact hj0)
    have hℓ0vc_eq : ℓ0 vc = (j0 : ℝ) / ((D0 : ℝ) * (k : ℝ)) := by
      have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
      have hvc_eq : vc = ((k : ℝ)⁻¹) • K.heightLattice c nv := by
        rw [hnv]
        exact (inv_smul_smul₀ hkne vc).symm
      rw [hvc_eq, map_smul, smul_eq_mul, hℓ0nv]
      field_simp
    have hj0_neg : j0 < 0 := by
      by_contra hj
      push_neg at hj
      have hquot : (0 : ℝ) ≤ (j0 : ℝ) / ((D0 : ℝ) * (k : ℝ)) :=
        div_nonneg (by exact_mod_cast hj) (by positivity)
      rw [← hℓ0vc_eq] at hquot
      linarith
    set s0 : ℝ := -ℓ0 vc with hs0def
    have hs0pos : 0 < s0 := by rw [hs0def]; linarith
    set ℓ : ((K.rays c → ℝ) × ℝ) →ₗ[ℝ] ℝ := (s0⁻¹) • ℓ0 with hℓdef
    have hℓvc : ℓ vc = -1 := by
      rw [hℓdef, LinearMap.smul_apply, smul_eq_mul, hs0def, inv_neg, neg_mul,
        inv_mul_cancel₀ hℓ0vc_neg.ne]
    have hℓprims : ∀ ρ, ℓ (primsval_aux c hτ0tor ρ) =
        if primsval_aux c hτ0tor ρ ∈ γ then 0 else -(s0⁻¹) := by
      intro ρ
      rw [hℓdef, LinearMap.smul_apply, smul_eq_mul, hℓ0prims ρ]
      by_cases hγρ : primsval_aux c hτ0tor ρ ∈ γ
      · rw [if_pos hγρ, if_pos hγρ]; simp
      · rw [if_neg hγρ, if_neg hγρ]; push_cast; ring
    have hℓprims_nonpos : ∀ ρ, ℓ (primsval_aux c hτ0tor ρ) ≤ 0 := by
      intro ρ
      rw [hℓprims ρ]
      by_cases hγρ : primsval_aux c hτ0tor ρ ∈ γ
      · rw [if_pos hγρ]
      · rw [if_neg hγρ]; exact neg_nonpos.mpr (inv_nonneg.mpr hs0pos.le)
    have hℓprims_eq_zero : ∀ ρ, ℓ (primsval_aux c hτ0tor ρ) = 0 →
        primsval_aux c hτ0tor ρ ∈ γ := by
      intro ρ hρ
      rw [hℓprims ρ] at hρ
      by_contra hγρ
      rw [if_neg hγρ] at hρ
      exact (inv_ne_zero hs0pos.ne') (neg_eq_zero.mp hρ)
    set D : ℕ := j0.natAbs * D0 with hDdef
    have hDpos : 0 < D :=
      Nat.mul_pos (Int.natAbs_pos.mpr hj0_neg.ne) hD0pos
    have hDcast : (D : ℝ) = (-(j0 : ℝ)) * (D0 : ℝ) := by
      rw [hDdef]
      push_cast [Nat.cast_natAbs]
      rw [abs_of_neg (by exact_mod_cast hj0_neg : (j0 : ℝ) < 0)]
    have hℓint : ∀ n, ∃ k : ℤ, (D : ℝ) * ℓ (K.heightLattice c n) = (k : ℝ) := by
      intro n
      obtain ⟨m, hm⟩ := hD0int n
      have hℓ0n : ℓ0 (K.heightLattice c n) = (m : ℝ) / (D0 : ℝ) :=
        (eq_div_iff hD0ne).mpr (by rw [mul_comm]; exact hm)
      have hs0inv : s0⁻¹ = ((D0 : ℝ) * (k : ℝ)) / (-(j0 : ℝ)) := by
        rw [hs0def, hℓ0vc_eq, ← neg_div, inv_div]
      refine ⟨(D0 : ℤ) * (k : ℤ) * m, ?_⟩
      rw [hDcast, hℓdef, LinearMap.smul_apply, smul_eq_mul, hs0inv, hℓ0n]
      push_cast
      field_simp [show (j0 : ℝ) ≠ 0 by exact_mod_cast hj0_neg.ne]
    have hℓsum : ∀ (β : ((K.rays c → ℝ) × ℝ) →₀ ℝ) (z : ((K.rays c → ℝ) × ℝ)),
        β.sum (fun m r => r • m) = z → ℓ z = ∑ g ∈ β.support, (β g) * ℓ g := by
      intro β z hβsum
      rw [← hβsum]
      show ℓ (∑ g ∈ β.support, (β g) • g) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [map_smul, smul_eq_mul]
    have hℓτ0 : ∀ z ∈ τ0, ℓ z ≤ 0 ∧ (ℓ z = 0 → z ∈ γ) := by
      intro z hz
      obtain ⟨β, hβsupp, hβpos, hβsum⟩ := coord_spec_aux c τ0
        (Set.range (primsval_aux c hτ0tor)) hτ0hull.symm z hz
      have hterm : ∀ g ∈ β.support, (β g) * ℓ g ≤ 0 := by
        intro g hg
        obtain ⟨ρ, hρ⟩ := hβsupp g (Finsupp.mem_support_iff.mp hg)
        rw [← hρ]
        exact mul_nonpos_of_nonneg_of_nonpos (hβpos _) (hℓprims_nonpos ρ)
      refine ⟨by rw [hℓsum β z hβsum]; exact Finset.sum_nonpos hterm, fun hz0 => ?_⟩
      rw [hℓsum β z hβsum] at hz0
      have htg0 : ∀ g ∈ β.support, (β g) * ℓ g = 0 :=
        (Finset.sum_eq_zero_iff_of_nonpos hterm).mp hz0
      have hβγ : ∀ g, β g ≠ 0 → g ∈ γ := by
        intro g hg
        obtain ⟨ρ, hρ⟩ := hβsupp g hg
        have hℓg : ℓ g = 0 := by
          have h := htg0 g (Finsupp.mem_support_iff.mpr hg)
          exact (mul_eq_zero.mp h).resolve_left hg
        rw [← hρ] at hℓg ⊢
        exact hℓprims_eq_zero ρ hℓg
      rw [hγeq]
      exact mem_hull_set.mpr ⟨β, fun g hg => ⟨hβsupp g (Finsupp.mem_support_iff.mp
        (Finset.mem_coe.mp hg)), hβγ g (Finsupp.mem_support_iff.mp
        (Finset.mem_coe.mp hg))⟩, hβpos, hβsum⟩
    refine ⟨τ0, hτ0Φ, ?_, ℓ, D, hDpos, hℓint, ?_, ?_⟩
    · exact sup_le hγface.le (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr (hδτ0 hvmem)))
    · intro x hx
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hx
      obtain ⟨s, hs0, hs⟩ := PointedCone.mem_hull_singleton.mp hz
      have hxeq : x = y + s • vc := by rw [← hyz, ← hs]
      have hℓy : ℓ y = 0 := by
        obtain ⟨β, hβsupp, hβpos, hβsum⟩ := coord_spec_aux c τ0
          (Set.range (primsval_aux c hτ0tor)) hτ0hull.symm y (hγface.le hy)
        have hβγ : ∀ g, β g ≠ 0 → g ∈ γ := by
          intro g hg
          exact (coord_supp_aux c (Set.range (primsval_aux c hτ0tor))
            (Set.range (primsval_aux c hτ0tor) ∩ (γ : Set _))
            (hprimsindepOn hτ0simp hτ0tor) Set.inter_subset_left y β
            hβsupp hβpos hβsum (by rw [← hγeq]; exact hy) g hg).2
        rw [hℓsum β y hβsum]
        apply Finset.sum_eq_zero
        intro g hg
        have hgβ : β g ≠ 0 := Finsupp.mem_support_iff.mp hg
        obtain ⟨ρ, hρ⟩ := hβsupp g hgβ
        rw [← hρ, hℓprims ρ, if_pos (hρ ▸ hβγ g hgβ), mul_zero]
      rw [hxeq, hg_new τ0 hτ0Φ hδτ0 γ hγface hδγ y hy s hs0, map_add, map_smul,
        smul_eq_mul, hℓvc, hℓy]
      ring
    · intro x hxτ0
      have hxΦ : x ∈ Φ.support := Φ.mem_support.mpr ⟨τ0, hτ0Φ, hxτ0⟩
      have hxΦ' : x ∈ Φ'.support := by rw [hsupp']; exact hxΦ
      set σ'' := carC x hxΦ' with hσ''def
      have hσ''mem' : σ'' ∈ Φ'.cones := hcarC_mem x hxΦ'
      have hxσ'' : x ∈ σ'' := hcarC_memx x hxΦ'
      have hσ''simp : σ''.IsSimplicial := hΦ'simp σ'' hσ''mem'
      have hσ''tor : TauCeti.Toric.IsToricCone (K.heightLattice c) σ'' :=
        Φ'.isToricCone hσ''mem'
      have hxrel : ∀ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), τ.IsFaceOf σ'' → τ ≠ σ'' →
          x ∉ τ := by
        intro τ hτface hτne hxτ
        exact hτne (le_antisymm hτface.le
          (hcarC_le x hxΦ' τ (Φ'.mem_of_isFaceOf hσ''mem' hτface) hxτ))
      have hσ''mem := hσ''mem'
      rw [hcones] at hσ''mem
      rcases hσ''mem with ⟨hσ''Φ, hnot⟩ | ⟨τ'', hτ''Φ, hδτ'', γ'', hγ''face, hδγ'', hσ''eq⟩
      · constructor
        · rw [hg_old σ'' hσ''Φ hnot x hxσ'']
          exact (hℓτ0 x hxτ0).1
        · intro heq
          rw [hg_old σ'' hσ''Φ hnot x hxσ''] at heq
          exact Submodule.mem_sup.mpr ⟨x, (hℓτ0 x hxτ0).2 heq, 0, zero_mem _, add_zero x⟩
      · have hτ''tor : TauCeti.Toric.IsToricCone (K.heightLattice c) τ'' :=
          Φ.isToricCone hτ''Φ
        have hγ''Φ : γ'' ∈ Φ.cones := Φ.mem_of_isFaceOf hτ''Φ hγ''face
        have hγ''tor : TauCeti.Toric.IsToricCone (K.heightLattice c) γ'' :=
          Φ.isToricCone hγ''Φ
        have hτ''simp : τ''.IsSimplicial := hΦsimp τ'' hτ''Φ
        have hγ''simp : γ''.IsSimplicial := hΦsimp γ'' hγ''Φ
        have hσ''τ'' : σ'' ≤ τ'' := by
          rw [hσ''eq]
          exact sup_le hγ''face.le (Submodule.span_le.mpr
            (Set.singleton_subset_iff.mpr (hδτ'' hvmem)))
        have hγ''faceσ'' : γ''.IsFaceOf σ'' := by
          haveI : Finite (TauCeti.Toric.ToricRay σ'') :=
            TauCeti.Toric.ToricRay.finite_of_fg hσ''tor.fg
          haveI : Fintype (TauCeti.Toric.ToricRay σ'') := Fintype.ofFinite _
          haveI : Finite (TauCeti.Toric.ToricRay τ'') :=
            TauCeti.Toric.ToricRay.finite_of_fg hτ''tor.fg
          haveI : Fintype (TauCeti.Toric.ToricRay τ'') := Fintype.ofFinite _
          obtain ⟨ατ, hατsuppδ, hατposδ, hατsum⟩ := hα_gen τ'' hτ''tor hτ''Φ hδτ''
          have hYS : ∀ ρ : TauCeti.Toric.ToricRay σ'', ∃ y, y ∈ γ'' ∧
              ∃ s : ℝ, 0 ≤ s ∧ primsval_aux c hσ''tor ρ = y + s • vc := by
            intro ρ
            have hmem : primsval_aux c hσ''tor ρ ∈ γ'' ⊔ PointedCone.hull ℝ {vc} := by
              rw [← hσ''eq]
              exact hprimsval_mem hσ''tor ρ
            obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
            obtain ⟨s, hs0, hs⟩ := PointedCone.mem_hull_singleton.mp hz
            exact ⟨y, hy, s, hs0, by rw [← hyz, ← hs]⟩
          choose Y hYmem S hS0 hSdecomp using hYS
          have hΗ : ∀ ρ : TauCeti.Toric.ToricRay σ'', ∃ η : ((K.rays c → ℝ) × ℝ) →₀ ℝ,
              (∀ g, η g ≠ 0 → g ∈ Set.range (primsval_aux c hτ''tor) ∩ (γ'' : Set _)) ∧
              η.sum (fun m r => r • m) = Y ρ := by
            intro ρ
            obtain ⟨η, hηsupp, hηpos, hηsum⟩ := coord_spec_aux c τ''
              (Set.range (primsval_aux c hτ''tor)) (hprimshull hτ''tor).symm (Y ρ)
              (hγ''face.le (hYmem ρ))
            refine ⟨η, ?_, hηsum⟩
            intro g hg
            have hγ''eq : γ'' = PointedCone.hull ℝ
                (Set.range (primsval_aux c hτ''tor) ∩ (γ'' : Set _)) :=
              hγ''face.eq_hull_inter_of_eq_hull (hprimshull hτ''tor).symm
            exact coord_supp_aux c (Set.range (primsval_aux c hτ''tor))
              (Set.range (primsval_aux c hτ''tor) ∩ (γ'' : Set _))
              (hprimsindepOn hτ''simp hτ''tor) Set.inter_subset_left (Y ρ) η
              hηsupp hηpos hηsum (by rw [← hγ''eq]; exact hYmem ρ) g hg
          choose Η hΗsuppγ hΗsum using hΗ
          have hΒ : ∀ ρ : TauCeti.Toric.ToricRay σ'', ∃ β : ((K.rays c → ℝ) × ℝ) →₀ ℝ,
              (∀ g, β g ≠ 0 → g ∈ Set.range (primsval_aux c hτ''tor)) ∧
              (∀ g, 0 ≤ β g) ∧ β.sum (fun m r => r • m) = primsval_aux c hσ''tor ρ := by
            intro ρ
            exact coord_spec_aux c τ'' (Set.range (primsval_aux c hτ''tor))
              (hprimshull hτ''tor).symm _ (hσ''τ'' (hprimsval_mem hσ''tor ρ))
          choose Β hΒsupp hΒpos hΒsum using hΒ
          have hβρ_eq : ∀ ρ, Β ρ = Η ρ + (S ρ) • ατ := by
            intro ρ
            apply eq_of_sum_eq_of_linearIndepOn (hprimsindepOn hτ''simp hτ''tor)
            · intro g hg
              exact hΒsupp ρ g (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hg))
            · intro g hg
              have hg0 : (Η ρ + (S ρ) • ατ) g ≠ 0 :=
                Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hg)
              rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hg0
              by_cases h1 : Η ρ g = 0
              · rw [h1, zero_add] at hg0
                exact (hατsuppδ g (fun h => hg0 (by rw [h, mul_zero]))).1
              · exact (hΗsuppγ ρ g h1).1
            · calc (Β ρ).sum (fun m r => r • m) = primsval_aux c hσ''tor ρ := hΒsum ρ
                _ = (Η ρ + (S ρ) • ατ).sum (fun m r => r • m) := by
                    rw [hsum_eq, map_add, map_smul, ← hsum_eq, ← hsum_eq, hΗsum ρ,
                      hατsum, hSdecomp ρ]
          obtain ⟨p0', hp0'mem, hp0'γ''⟩ :
              ∃ p ∈ Set.range (primsval_aux c hτ''tor) ∩ (δc : Set _), p ∉ γ'' := by
            by_contra hcon
            push_neg at hcon
            apply hδγ''
            have hδceq : δc = PointedCone.hull ℝ
                (Set.range (primsval_aux c hτ''tor) ∩ (δc : Set _)) :=
              (Φ.isFaceOf_of_le hτ''Φ hδmem hδτ'').eq_hull_inter_of_eq_hull
                (hprimshull hτ''tor).symm
            rw [hδceq]
            exact Submodule.span_le.mpr (fun p hp => hcon p hp)
          have hατp0' : 0 < ατ p0' := hατposδ p0' hp0'mem
          have hΒp0' : ∀ ρ, Β ρ p0' = (S ρ) * (ατ p0') := by
            intro ρ
            have hΗ0 : Η ρ p0' = 0 := by
              by_contra hne
              exact hp0'γ'' (hΗsuppγ ρ p0' hne).2
            rw [hβρ_eq ρ, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hΗ0,
              zero_add]
          have hAeq : PointedCone.hull ℝ (primsval_aux c hσ''tor ''
              {ρ | primsval_aux c hσ''tor ρ ∈ γ''}) = γ'' := by
            apply le_antisymm
            · exact Submodule.span_le.mpr (fun y hy => by
                obtain ⟨ρ, hρ, rfl⟩ := hy
                exact hρ)
            · calc γ'' = PointedCone.hull ℝ (Set.range (primsval_aux c hγ''tor)) :=
                    (hprimshull hγ''tor).symm
                _ ≤ PointedCone.hull ℝ (primsval_aux c hσ''tor ''
                    {ρ | primsval_aux c hσ''tor ρ ∈ γ''}) := by
                    apply Submodule.span_le.mpr
                    intro q hq
                    obtain ⟨ρq, hρq⟩ := hq
                    obtain ⟨θq, hθqsupp, hθqpos, hθqsum⟩ := coord_spec_aux c σ''
                      (Set.range (primsval_aux c hσ''tor)) (hprimshull hσ''tor).symm q
                      (by rw [← hρq, hσ''eq]; exact Submodule.mem_sup.mpr ⟨_, hprimsval_mem hγ''tor ρq, 0, zero_mem _, add_zero _⟩)
                    obtain ⟨βq, hβqsupp, hβqpos, hβqsum⟩ := coord_spec_aux c τ''
                      (Set.range (primsval_aux c hτ''tor)) (hprimshull hτ''tor).symm q
                      (by rw [← hρq]; exact hγ''face.le (hprimsval_mem hγ''tor ρq))
                    have hγ''eqτ : γ'' = PointedCone.hull ℝ
                        (Set.range (primsval_aux c hτ''tor) ∩ (γ'' : Set _)) :=
                      hγ''face.eq_hull_inter_of_eq_hull (hprimshull hτ''tor).symm
                    have hβqsuppγ : ∀ g, βq g ≠ 0 →
                        g ∈ Set.range (primsval_aux c hτ''tor) ∩ (γ'' : Set _) := by
                      intro g hg
                      exact coord_supp_aux c (Set.range (primsval_aux c hτ''tor))
                        (Set.range (primsval_aux c hτ''tor) ∩ (γ'' : Set _))
                        (hprimsindepOn hτ''simp hτ''tor) Set.inter_subset_left q βq
                        hβqsupp hβqpos hβqsum (by rw [← hγ''eqτ, ← hρq]; exact hprimsval_mem hγ''tor ρq) g hg
                    set Θq : ((K.rays c → ℝ) × ℝ) →₀ ℝ :=
                      ∑ ρ : TauCeti.Toric.ToricRay σ'',
                        (θq (primsval_aux c hσ''tor ρ)) • Β ρ with hΘqdef
                    have hΘqeq : Θq = βq := by
                      apply eq_of_sum_eq_of_linearIndepOn (hprimsindepOn hτ''simp hτ''tor)
                      · intro g hg
                        have hg0 : Θq g ≠ 0 :=
                          Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hg)
                        rw [hΘqdef, Finsupp.finsetSum_apply] at hg0
                        by_contra hnot
                        apply hg0
                        apply Finset.sum_eq_zero
                        intro ρ _
                        rw [Finsupp.smul_apply, smul_eq_mul]
                        by_cases hβ0 : Β ρ g = 0
                        · rw [hβ0, mul_zero]
                        · exact absurd (hΒsupp ρ g hβ0) hnot
                      · intro g hg
                        exact (hβqsuppγ g (Finsupp.mem_support_iff.mp
                          (Finset.mem_coe.mp hg))).1
                      · calc Θq.sum (fun m r => r • m)
                            = ∑ ρ : TauCeti.Toric.ToricRay σ'',
                              (θq (primsval_aux c hσ''tor ρ)) •
                                primsval_aux c hσ''tor ρ := by
                              rw [hΘqdef, hsum_eq, map_sum]
                              apply Finset.sum_congr rfl
                              intro ρ _
                              rw [map_smul, ← hsum_eq, hΒsum ρ]
                          _ = q := by
                              rw [← sum_prims_aux c hσ''simp hσ''tor θq hθqsupp]
                              exact hθqsum
                          _ = βq.sum (fun m r => r • m) := hβqsum.symm
                    have hβqp0' : βq p0' = 0 := by
                      by_contra hne
                      exact hp0'γ'' (hβqsuppγ p0' hne).2
                    have hΘqp0' : Θq p0' = ∑ ρ : TauCeti.Toric.ToricRay σ'',
                        (θq (primsval_aux c hσ''tor ρ)) * ((S ρ) * (ατ p0')) := by
                      rw [hΘqdef, Finsupp.finsetSum_apply]
                      apply Finset.sum_congr rfl
                      intro ρ _
                      rw [Finsupp.smul_apply, smul_eq_mul, hΒp0' ρ]
                    have hsumzero : ∑ ρ : TauCeti.Toric.ToricRay σ'',
                        (θq (primsval_aux c hσ''tor ρ)) * (S ρ) = 0 := by
                      have h2 : (∑ ρ : TauCeti.Toric.ToricRay σ'',
                          (θq (primsval_aux c hσ''tor ρ) * (S ρ)) * (ατ p0')) = 0 := by
                        have h3 : (∑ ρ : TauCeti.Toric.ToricRay σ'',
                            (θq (primsval_aux c hσ''tor ρ) * (S ρ)) * (ατ p0')) =
                            Θq p0' := by
                          rw [hΘqp0']
                          apply Finset.sum_congr rfl
                          intro ρ _
                          ring
                        rw [h3, hΘqeq, hβqp0']
                      have h1 : (∑ ρ : TauCeti.Toric.ToricRay σ'',
                          (θq (primsval_aux c hσ''tor ρ)) * (S ρ)) * (ατ p0') = 0 := by
                        rw [Finset.sum_mul]
                        exact h2
                      exact (mul_eq_zero.mp h1).resolve_right hατp0'.ne'
                    have hSzero : ∀ ρ, θq (primsval_aux c hσ''tor ρ) ≠ 0 → S ρ = 0 := by
                      intro ρ hρ
                      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
                        (fun ρ _ => mul_nonneg (hθqpos _) (hS0 ρ))).mp hsumzero ρ
                        (Finset.mem_univ ρ)
                      exact (mul_eq_zero.mp hterm).resolve_left hρ
                    rw [← hρq]
                    apply PointedCone.mem_hull_image_iff_sum.mpr
                    refine ⟨fun ρ => θq (primsval_aux c hσ''tor ρ), ?_, fun ρ => hθqpos _, ?_⟩
                    · intro ρ hρA
                      by_contra hcρ
                      have hSρ : S ρ = 0 := hSzero ρ hcρ
                      apply hρA
                      show primsval_aux c hσ''tor ρ ∈ γ''
                      rw [hSdecomp ρ, hSρ]
                      simp [hYmem ρ]
                    · rw [← sum_prims_aux c hσ''simp hσ''tor θq hθqsupp, hρq]
                      exact hθqsum
          rw [← hAeq]
          exact PointedCone.isFaceOf_hull_image (prims_indep_aux c hσ''simp hσ''tor)
            (hprimshull hσ''tor).symm _
        have hτxτ'' : carB x hxΦ ≤ τ'' :=
          hcarB_le x hxΦ τ'' hτ''Φ (hσ''τ'' hxσ'')
        have hprimsσ''τx : ∀ g ∈ Set.range (primsval_aux c hσ''tor), g ∈ carB x hxΦ := by
          intro g hg
          obtain ⟨θ, hθsupp, hθpos, hθsum⟩ := coord_spec_aux c σ''
            (Set.range (primsval_aux c hσ''tor)) (hprimshull hσ''tor).symm x hxσ''
          have hθposrange : ∀ g ∈ Set.range (primsval_aux c hσ''tor), 0 < θ g :=
            (ri_iff_aux c σ'' (Set.range (primsval_aux c hσ''tor))
              (hprimsindepOn hσ''simp hσ''tor) (hprimshull hσ''tor).symm x θ
              hθsupp hθpos hθsum).mp hxrel
          have hgθ : g ∈ θ.support :=
            Finsupp.mem_support_iff.mpr (hθposrange g hg).ne'
          have hθsum' : ∑ u : θ.support, (θ u) • (u : ((K.rays c → ℝ) × ℝ)) = x := by
            rw [← hθsum]
            exact Finset.sum_coe_sort θ.support (fun g => θ g • g)
          have hmem := (Φ.isFaceOf_of_le hτ''Φ (hcarB_mem x hxΦ) hτxτ'').mem_of_sum_smul_mem
            (f := fun u : θ.support => (u : ((K.rays c → ℝ) × ℝ)))
            (c := fun u : θ.support => θ u)
            (fun u => hσ''τ'' (by
              obtain ⟨ρ, hρ⟩ := hθsupp u (Finsupp.mem_support_iff.mp u.property)
              rw [← hρ]
              exact hprimsval_mem hσ''tor ρ))
            (fun u => hθpos u) (by rw [hθsum']; exact hcarB_memx x hxΦ)
            ⟨g, hgθ⟩ ((hθpos g).lt_of_ne' (Finsupp.mem_support_iff.mp hgθ))
          exact hmem
        have hγ''τx : γ'' ≤ carB x hxΦ := by
          rw [← hprimshull hγ''tor]
          apply Submodule.span_le.mpr
          intro q hq
          obtain ⟨ρq, hρq⟩ := hq
          rw [← hρq]
          have heq := prims_value_eq_aux c hγ''tor hσ''tor ρq
            (TauCeti.Toric.ToricRay.faceEmbedding hγ''faceσ'' ρq)
            (TauCeti.Toric.ToricRay.toPointedCone_faceEmbedding hγ''faceσ'' ρq).symm
          rw [heq]
          exact hprimsσ''τx _ ⟨_, rfl⟩
        have hτxτ0 : carB x hxΦ ≤ τ0 := hcarB_le x hxΦ τ0 hτ0Φ hxτ0
        have hxσ''2 : x ∈ γ'' ⊔ PointedCone.hull ℝ {vc} := by
          rw [← hσ''eq]
          exact hxσ''
        obtain ⟨y'', hy'', z'', hz'', hyz''⟩ := Submodule.mem_sup.mp hxσ''2
        obtain ⟨s'', hs''0, hs''⟩ := PointedCone.mem_hull_singleton.mp hz''
        have hxeq : x = y'' + s'' • vc := by rw [← hyz'', ← hs'']
        have hy''τ0 : y'' ∈ τ0 := hτxτ0 (hγ''τx hy'')
        have hgx : gfun x = -s'' := by
          rw [hxeq]
          exact hg_new τ'' hτ''Φ hδτ'' γ'' hγ''face hδγ'' y'' hy'' s'' hs''0
        constructor
        · rw [hgx, hxeq, map_add, map_smul, smul_eq_mul, hℓvc]
          have h1 := (hℓτ0 y'' hy''τ0).1
          linarith
        · intro heq
          rw [hgx, hxeq, map_add, map_smul, smul_eq_mul, hℓvc] at heq
          have hℓy'' : ℓ y'' = 0 := by linarith
          have hy''γ : y'' ∈ γ := (hℓτ0 y'' hy''τ0).2 hℓy''
          exact Submodule.mem_sup.mpr ⟨y'', hy''γ, s'' • vc,
            PointedCone.mem_hull_singleton.mpr ⟨s'', hs''0, rfl⟩, hxeq.symm⟩

/-- Projectivity is preserved by the rational star subdivision of a cobordism: if `C`
is a cobordism with fan family `B'` and `B` is projective, then `C` is projective. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_preserves_projective"]
theorem ConeComplex.Cobordism.star_preserves_projective {K : ConeComplex.{u}} {B : K.Cobordism}
    {B' : ∀ c : K.Cell, TauCeti.Toric.Fan (K.heightLattice c)}
    {c₀ : K.Cell} {δ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)}
    {v : (K.rays c₀ → ℝ) × ℝ}
    (hsub : B.IsRationalStarSubdivisionAt B' c₀ δ v)
    (hδ : δ ∈ (B.fan c₀).cones)
    (hv_mem : v ∈ δ)
    (hv_rel : ∀ τ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ), τ.IsFaceOf δ → τ ≠ δ → v ∉ τ)
    (hv_ne : v ≠ 0)
    (C : K.Cobordism) (hC : ∀ c, C.fan c = B' c)
    (hproj : B.IsProjective) :
    C.IsProjective := by
  classical
  obtain ⟨hmin, hcof, hunch⟩ := ConeComplex.Cobordism.isRationalStarSubdivisionAt_iff.mp hsub
  obtain ⟨ψ, hψcompat, hψsupp⟩ := ConeComplex.Cobordism.isProjective_iff.mp hproj
  choose mf hmf_int hmf_spec using (fun c σ hσ => hψsupp c σ hσ)
  have hsubset : ∀ {c : K.Cell}, K.faceLE c₀ c → K.rays c₀ ⊆ K.rays c :=
    fun hc => (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.2.2.1 _ _ hc
  set vc : ∀ (c : K.Cell), K.rays c₀ ⊆ K.rays c → ((K.rays c → ℝ) × ℝ) :=
    fun c h => ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
      LinearMap.id) v with hvcdef
  set δc : ∀ (c : K.Cell), K.rays c₀ ⊆ K.rays c → PointedCone ℝ ((K.rays c → ℝ) × ℝ) :=
    fun c h => δ.map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
      LinearMap.id) with hδcdef
  have hvc_ne : ∀ (c : K.Cell) (h : K.rays c₀ ⊆ K.rays c), vc c h ≠ 0 := by
    intro c h hv0
    apply hv_ne
    have hv0' : ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id) v = 0 := hv0
    have h1 : (Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)) v.1 = 0 := by
      simpa using congrArg Prod.fst hv0'
    have h2 : v.2 = 0 := by simpa using congrArg Prod.snd hv0'
    refine Prod.ext ?_ h2
    funext r
    have hr := congrFun h1 (Set.inclusion h r)
    simp only [Function.ExtendByZero.linearMap_apply] at hr
    rw [(Set.inclusion_injective h).extend_apply v.1 0 r] at hr
    simpa using hr
  have hFinj : ∀ (a b : K.Cell) (h : K.rays a ⊆ K.rays b),
      Function.Injective ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
        (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) := by
    intro a b h x y hxy
    refine Prod.ext (funext fun r => ?_) (by simpa using congrArg Prod.snd hxy)
    have hr := congrFun (congrArg Prod.fst hxy) (Set.inclusion h r)
    simp only [LinearMap.prodMap_apply, Function.ExtendByZero.linearMap_apply] at hr
    rw [(Set.inclusion_injective h).extend_apply x.1 0 r,
      (Set.inclusion_injective h).extend_apply y.1 0 r] at hr
    exact hr
  have hsupp_eq : ∀ c, (B' c).support = (B.fan c).support := by
    intro c
    by_cases hc : K.faceLE c₀ c
    · exact (starFan_support_simplicial (hcof c (hsubset hc) hc) (hvc_ne c (hsubset hc))
        (B.isSimplicial c)).1
    · rw [hunch c hc]
  have hΦ'simp_c : ∀ (c : K.Cell) (κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      κ ∈ (B' c).cones → κ.IsSimplicial := by
    intro c κ hκ
    by_cases hc : K.faceLE c₀ c
    · exact (starFan_support_simplicial (hcof c (hsubset hc) hc) (hvc_ne c (hsubset hc))
        (B.isSimplicial c)).2 κ hκ
    · rw [hunch c hc] at hκ
      exact B.isSimplicial c κ hκ
  have hδcmem : ∀ (c : K.Cell) (hc : K.faceLE c₀ c),
      δc c (hsubset hc) ∈ (B.fan c).cones :=
    fun c hc => (isFanRationalStarSubdivision_iff.mp (hcof c (hsubset hc) hc)).1
  have hvmem_c : ∀ (c : K.Cell) (hc : K.faceLE c₀ c),
      vc c (hsubset hc) ∈ δc c (hsubset hc) :=
    fun c hc => ⟨v, hv_mem, rfl⟩
  have hcones_c : ∀ (c : K.Cell) (hc : K.faceLE c₀ c), (B' c).cones =
      {C | C ∈ (B.fan c).cones ∧ ¬ δc c (hsubset hc) ≤ C} ∪
        {C | ∃ τ ∈ (B.fan c).cones, δc c (hsubset hc) ≤ τ ∧
          ∃ γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), γ.IsFaceOf τ ∧
            ¬ δc c (hsubset hc) ≤ γ ∧ C = γ ⊔ PointedCone.hull ℝ {vc c (hsubset hc)}} :=
    fun c hc => (isFanRationalStarSubdivision_iff.mp (hcof c (hsubset hc) hc)).2.2.2.2.2
      (hvc_ne c (hsubset hc))
  have hvc_rat_c : ∀ (c : K.Cell) (hc : K.faceLE c₀ c),
      ∃ n : (K.rays c → ℤ) × ℤ, ∃ k : ℕ, k ≠ 0 ∧
        K.heightLattice c n = (k : ℝ) • vc c (hsubset hc) :=
    fun c hc => (isFanRationalStarSubdivision_iff.mp (hcof c (hsubset hc) hc)).2.2.2.1
  have hvrel_c : ∀ (c : K.Cell) (hc : K.faceLE c₀ c)
      (τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      τ.IsFaceOf (δc c (hsubset hc)) → τ ≠ δc c (hsubset hc) →
        vc c (hsubset hc) ∉ τ := by
    intro c hc τ hτface hτne hvcτ
    have hcomapδ : (δc c (hsubset hc)).comap
        ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion (hsubset hc))).prodMap
          LinearMap.id) = δ := by
      apply le_antisymm
      · intro x hx
        rw [PointedCone.mem_comap] at hx
        obtain ⟨y, hy, hFy⟩ := hx
        have hyx : y = x := hFinj c₀ c _ hFy
        rw [← hyx]
        exact hy
      · intro x hx
        rw [PointedCone.mem_comap]
        exact ⟨x, hx, rfl⟩
    have hτ0face : (τ.comap ((Function.ExtendByZero.linearMap ℝ ℝ
        (Set.inclusion (hsubset hc))).prodMap LinearMap.id)).IsFaceOf δ := by
      have h := hτface.comap ((Function.ExtendByZero.linearMap ℝ ℝ
        (Set.inclusion (hsubset hc))).prodMap LinearMap.id)
      rwa [hcomapδ] at h
    have hτ0ne : τ.comap ((Function.ExtendByZero.linearMap ℝ ℝ
        (Set.inclusion (hsubset hc))).prodMap LinearMap.id) ≠ δ := by
      intro hτ0eq
      apply hτne
      apply le_antisymm hτface.le
      intro x hx
      obtain ⟨y, hy, hyFx⟩ := hx
      rw [← hyFx]
      exact PointedCone.mem_comap.mp (hτ0eq.symm ▸ hy)
    exact hv_rel _ hτ0face hτ0ne (PointedCone.mem_comap.mpr hvcτ)
  have hfst : ∀ (c : K.Cell) (x : ((K.rays c → ℝ) × ℝ)),
      x ∈ (B.fan c).support → ∀ r : K.rays c, 0 ≤ x.1 r := by
    intro c x hx r
    have hmem : x.1 ∈ (PointedCone.positive ℝ (K.rays c → ℝ) : Set _) := by
      rw [← B.image_support c]
      exact ⟨x, hx, rfl⟩
    exact hmem r
  have hvcτ : ∀ (c : K.Cell) (hc : K.faceLE c₀ c) (τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      τ ∈ (B.fan c).cones → vc c (hsubset hc) ∈ τ → δc c (hsubset hc) ≤ τ := by
    intro c hc τ hτ hvcτmem
    have hface : (τ ⊓ δc c (hsubset hc)).IsFaceOf (δc c (hsubset hc)) :=
      (B.fan c).inf_isFaceOf_right hτ (hδcmem c hc)
    have hEq : τ ⊓ δc c (hsubset hc) = δc c (hsubset hc) := by
      by_contra hne
      exact hvrel_c c hc _ hface hne (Submodule.mem_inf.mpr ⟨hvcτmem, hvmem_c c hc⟩)
    rw [← hEq]
    exact inf_le_left
  have hvcpos : ∀ (c : K.Cell) (hc : K.faceLE c₀ c) (r : K.rays c₀),
      0 < (vc c (hsubset hc)).1 (Set.inclusion (hsubset hc) r) := by
    intro c hc r
    have hge : 0 ≤ (vc c (hsubset hc)).1 (Set.inclusion (hsubset hc) r) :=
      hfst c _ ((B.fan c).mem_support.mpr ⟨δc c (hsubset hc), hδcmem c hc,
        hvmem_c c hc⟩) _
    rcases eq_or_lt_of_le hge with h0 | hpos
    · exfalso
      set φ : ((K.rays c → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
        (LinearMap.proj (Set.inclusion (hsubset hc) r)).comp
          (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) with hφdef
      have hφnn : ∀ x ∈ δc c (hsubset hc), 0 ≤ φ x := by
        intro x hx
        have hxsupp : x ∈ (B.fan c).support :=
          (B.fan c).mem_support.mpr ⟨_, hδcmem c hc, hx⟩
        exact hfst c x hxsupp _
      have hface := PointedCone.isFaceOf_inf_ker hφnn
      have hvcF : vc c (hsubset hc) ∈ δc c (hsubset hc) ⊓
          PointedCone.ofSubmodule (LinearMap.ker φ) :=
        ⟨hvmem_c c hc, LinearMap.mem_ker.mpr h0.symm⟩
      have hFne : δc c (hsubset hc) ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) ≠
          δc c (hsubset hc) := by
        intro heq
        obtain ⟨w, hwδ, hwpos⟩ := hmin r
        have hFwδc : ((Function.ExtendByZero.linearMap ℝ ℝ
            (Set.inclusion (hsubset hc))).prodMap LinearMap.id) w ∈
            δc c (hsubset hc) := ⟨w, hwδ, rfl⟩
        have hFwF : ((Function.ExtendByZero.linearMap ℝ ℝ
            (Set.inclusion (hsubset hc))).prodMap LinearMap.id) w ∈
            δc c (hsubset hc) ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) :=
          heq.symm ▸ hFwδc
        have hφFw : φ (((Function.ExtendByZero.linearMap ℝ ℝ
            (Set.inclusion (hsubset hc))).prodMap LinearMap.id) w) = w.1 r := by
          show (((Function.ExtendByZero.linearMap ℝ ℝ
            (Set.inclusion (hsubset hc))).prodMap LinearMap.id) w).1
            (Set.inclusion (hsubset hc) r) = w.1 r
          simp only [LinearMap.prodMap_apply, Function.ExtendByZero.linearMap_apply]
          exact (Set.inclusion_injective _).extend_apply w.1 0 r
        have hker := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hFwF).2
        rw [hφFw] at hker
        exact (ne_of_gt hwpos) hker
      exact hvrel_c c hc _ hface hFne hvcF
    · exact hpos
  have hprimsval_mem : ∀ (c : K.Cell) {σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
      (hσ : TauCeti.Toric.IsToricCone (K.heightLattice c) σ)
      (ρ : TauCeti.Toric.ToricRay σ), primsval_aux c hσ ρ ∈ σ := by
    intro c σ hσ ρ
    exact ρ.val.isFaceOf.le (TauCeti.Toric.primitiveGenerator_mem _ hσ ρ)
  have hprimshull : ∀ (c : K.Cell) {σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
      (hσ : TauCeti.Toric.IsToricCone (K.heightLattice c) σ),
      PointedCone.hull ℝ (Set.range (primsval_aux c hσ)) = σ := by
    intro c σ hσ
    have h := TauCeti.Toric.IsToricCone.hull_primitiveGenerator
      (heightLattice_integral_aux c) hσ
    show PointedCone.hull ℝ (Set.range (K.heightLattice c ∘
      TauCeti.Toric.primitiveGenerator (heightLattice_integral_aux c) hσ)) = σ
    rw [Set.range_comp]
    exact h
  have hprimsindepOn : ∀ (c : K.Cell) {σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
      (hsimp : σ.IsSimplicial) (htor : TauCeti.Toric.IsToricCone (K.heightLattice c) σ),
      LinearIndepOn ℝ id (Set.range (primsval_aux c htor)) := by
    intro c σ hsimp htor
    exact (linearIndepOn_id_range_iff
      (prims_indep_aux c hsimp htor).injective).mpr (prims_indep_aux c hsimp htor)
  have hsum_eq : ∀ (c : K.Cell) (θ : ((K.rays c → ℝ) × ℝ) →₀ ℝ),
      θ.sum (fun m r => r • m) = Finsupp.linearCombination ℝ id θ :=
    fun c θ => (Finsupp.linearCombination_apply (R := ℝ) (v := id) θ).symm
  choose carB hcarB_mem hcarB_memx hcarB_le using (fun c x hx => carrier_aux (B.fan c) x hx)
  choose carC hcarC_mem hcarC_memx hcarC_le using (fun c x hx => carrier_aux (B' c) x hx)
  have hcarC_rel : ∀ (c : K.Cell) (x : ((K.rays c → ℝ) × ℝ)) (hx : x ∈ (B' c).support)
      (τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)), τ.IsFaceOf (carC c x hx) →
        τ ≠ carC c x hx → x ∉ τ := by
    intro c x hx τ hτface hτne hxτ
    exact hτne (le_antisymm hτface.le
      (hcarC_le c x hx τ ((B' c).mem_of_isFaceOf (hcarC_mem c x hx) hτface) hxτ))
  have hα_gen_c : ∀ (c : K.Cell) (hc : K.faceLE c₀ c)
      (τ0 : PointedCone ℝ ((K.rays c → ℝ) × ℝ))
      (htor : TauCeti.Toric.IsToricCone (K.heightLattice c) τ0),
      τ0 ∈ (B.fan c).cones → δc c (hsubset hc) ≤ τ0 →
      ∃ α : ((K.rays c → ℝ) × ℝ) →₀ ℝ,
        (∀ g, α g ≠ 0 → g ∈ Set.range (primsval_aux c htor) ∩ (δc c (hsubset hc) : Set _)) ∧
        (∀ g ∈ Set.range (primsval_aux c htor) ∩ (δc c (hsubset hc) : Set _), 0 < α g) ∧
        α.sum (fun m r => r • m) = vc c (hsubset hc) := by
    intro c hc τ0 htor hτ0mem hδτ0
    obtain ⟨α, hαsupp, hαpos, hαsum⟩ := coord_spec_aux c τ0
      (Set.range (primsval_aux c htor)) (hprimshull c htor).symm _
      (hδτ0 (hvmem_c c hc))
    have hδceq : δc c (hsubset hc) = PointedCone.hull ℝ
        (Set.range (primsval_aux c htor) ∩ (δc c (hsubset hc) : Set _)) :=
      ((B.fan c).isFaceOf_of_le hτ0mem (hδcmem c hc) hδτ0).eq_hull_inter_of_eq_hull
        (hprimshull c htor).symm
    have hαsuppδ : ∀ g, α g ≠ 0 →
        g ∈ Set.range (primsval_aux c htor) ∩ (δc c (hsubset hc) : Set _) := by
      intro g hg
      exact coord_supp_aux c (Set.range (primsval_aux c htor))
        (Set.range (primsval_aux c htor) ∩ (δc c (hsubset hc) : Set _))
        (hprimsindepOn c (B.isSimplicial c τ0 hτ0mem) htor) Set.inter_subset_left _ α
        hαsupp hαpos hαsum (by rw [← hδceq]; exact hvmem_c c hc) g hg
    refine ⟨α, hαsuppδ, ?_, hαsum⟩
    intro g hg
    exact (ri_iff_aux c (δc c (hsubset hc))
      (Set.range (primsval_aux c htor) ∩ (δc c (hsubset hc) : Set _))
      ((hprimsindepOn c (B.isSimplicial c τ0 hτ0mem) htor).mono Set.inter_subset_left)
      hδceq _ α hαsuppδ hαpos hαsum).mp (hvrel_c c hc) g hg
  have hex : ∀ (c : K.Cell) (x : ((K.rays c → ℝ) × ℝ)), ∃ y : ℝ,
      (∀ (hc : K.faceLE c₀ c) (hx : x ∈ (B.fan c).support),
        y = if vc c (hsubset hc) ∈ carC c x ((hsupp_eq c).symm ▸ hx) then
          -sSup {t : ℝ | 0 ≤ t ∧ x - t • vc c (hsubset hc) ∈
            carC c x ((hsupp_eq c).symm ▸ hx)} else 0) ∧
      (¬ K.faceLE c₀ c → y = 0) ∧ (x ∉ (B.fan c).support → y = 0) := by
    intro c x
    by_cases hc : K.faceLE c₀ c
    · by_cases hx : x ∈ (B.fan c).support
      · refine ⟨if vc c (hsubset hc) ∈ carC c x ((hsupp_eq c).symm ▸ hx) then
            -sSup {t : ℝ | 0 ≤ t ∧ x - t • vc c (hsubset hc) ∈
              carC c x ((hsupp_eq c).symm ▸ hx)} else 0, ?_, fun hnc => absurd hc hnc,
          fun hnx => absurd hx hnx⟩
        intro hc' hx'
        rfl
      · exact ⟨0, fun _ hx' => absurd hx' hx, fun _ => rfl, fun _ => rfl⟩
    · exact ⟨0, fun hc' => absurd hc' hc, fun _ => rfl, fun _ => rfl⟩
  choose gfun hg1 hg2 hg3 using hex
  have hg_old_c : ∀ (c : K.Cell) (hc : K.faceLE c₀ c)
      (τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)), τ ∈ (B.fan c).cones →
        ¬ δc c (hsubset hc) ≤ τ → ∀ x ∈ τ, gfun c x = 0 := by
    intro c hc τ hτ hδτ x hxτ
    have hxsupp : x ∈ (B.fan c).support := (B.fan c).mem_support.mpr ⟨τ, hτ, hxτ⟩
    have hxsupp' : x ∈ (B' c).support := by rw [hsupp_eq c]; exact hxsupp
    set σ'' := carC c x hxsupp' with hσ''def
    have hσ''mem' : σ'' ∈ (B' c).cones := hcarC_mem c x hxsupp'
    have hxσ'' : x ∈ σ'' := hcarC_memx c x hxsupp'
    have hσ''τ : σ'' ≤ τ := hcarC_le c x hxsupp' τ (by
      rw [hcones_c c hc]
      exact Or.inl ⟨hτ, hδτ⟩) hxτ
    have hvcσ'' : vc c (hsubset hc) ∉ σ'' := by
      intro hvc
      exact hδτ (hvcτ c hc τ hτ (hσ''τ hvc))
    rw [hg1 c x hc hxsupp]
    exact if_neg hvcσ''
  have hg_new_c : ∀ (c : K.Cell) (hc : K.faceLE c₀ c)
      (τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)), τ ∈ (B.fan c).cones →
        δc c (hsubset hc) ≤ τ →
      ∀ γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), γ.IsFaceOf τ →
        ¬ δc c (hsubset hc) ≤ γ → ∀ y ∈ γ, ∀ s : ℝ, 0 ≤ s →
        gfun c (y + s • vc c (hsubset hc)) = -s := by
    intro c hc τ hτ hδτ γ hγface hδγ y hy s hs
    set vc0 := vc c (hsubset hc) with hvc0def
    set δc0 := δc c (hsubset hc) with hδc0def
    have hτtor : TauCeti.Toric.IsToricCone (K.heightLattice c) τ := (B.fan c).isToricCone hτ
    have hγΦ : γ ∈ (B.fan c).cones := (B.fan c).mem_of_isFaceOf hτ hγface
    have hγtor : TauCeti.Toric.IsToricCone (K.heightLattice c) γ := (B.fan c).isToricCone hγΦ
    have hvmem' : vc0 ∈ δc0 := hvmem_c c hc
    have hxsupp : y + s • vc0 ∈ (B.fan c).support :=
      (B.fan c).mem_support.mpr ⟨τ, hτ, add_mem (hγface.le hy)
        (smul_mem _ hs (hδτ hvmem'))⟩
    have hxsupp' : y + s • vc0 ∈ (B' c).support := by rw [hsupp_eq c]; exact hxsupp
    set σ'' := carC c (y + s • vc0) hxsupp' with hσ''def
    have hσ''mem' : σ'' ∈ (B' c).cones := hcarC_mem c (y + s • vc0) hxsupp'
    have hxσ'' : y + s • vc0 ∈ σ'' := hcarC_memx c (y + s • vc0) hxsupp'
    have hσnewmem : γ ⊔ PointedCone.hull ℝ {vc0} ∈ (B' c).cones := by
      rw [hcones_c c hc]
      exact Or.inr ⟨τ, hτ, hδτ, γ, hγface, hδγ, rfl⟩
    have hxσnew : y + s • vc0 ∈ γ ⊔ PointedCone.hull ℝ {vc0} :=
      Submodule.mem_sup.mpr ⟨y, hy, s • vc0,
        PointedCone.mem_hull_singleton.mpr ⟨s, hs, rfl⟩, rfl⟩
    have hσ''σnew : σ'' ≤ γ ⊔ PointedCone.hull ℝ {vc0} :=
      hcarC_le c (y + s • vc0) hxsupp' _ hσnewmem hxσnew
    have hσ''simp : σ''.IsSimplicial := hΦ'simp_c c σ'' hσ''mem'
    have hσ''tor : TauCeti.Toric.IsToricCone (K.heightLattice c) σ'' :=
      (B' c).isToricCone hσ''mem'
    have hτsimp : τ.IsSimplicial := B.isSimplicial c τ hτ
    have hσnewτ : γ ⊔ PointedCone.hull ℝ {vc0} ≤ τ :=
      sup_le hγface.le (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr (hδτ hvmem')))
    have hvcγ : vc0 ∉ γ := fun hvc => hδγ (hvcτ c hc γ hγΦ hvc)
    rcases eq_or_lt_of_le hs with hs0 | hspos
    · have h0 : gfun c (y + s • vc0) = 0 := by
        rw [← hs0]
        simp only [zero_smul, add_zero]
        exact hg_old_c c hc γ hγΦ hδγ y hy
      rw [h0, ← hs0, neg_zero]
    · haveI : Finite (TauCeti.Toric.ToricRay σ'') :=
        TauCeti.Toric.ToricRay.finite_of_fg hσ''tor.fg
      haveI : Fintype (TauCeti.Toric.ToricRay σ'') := Fintype.ofFinite _
      haveI : Finite (TauCeti.Toric.ToricRay τ) :=
        TauCeti.Toric.ToricRay.finite_of_fg hτtor.fg
      haveI : Fintype (TauCeti.Toric.ToricRay τ) := Fintype.ofFinite _
      obtain ⟨α, hαsuppδ, hαposδ, hαsum⟩ := hα_gen_c c hc τ hτtor hτ hδτ
      have hαsupp : ∀ g, α g ≠ 0 → g ∈ Set.range (primsval_aux c hτtor) :=
        fun g hg => (hαsuppδ g hg).1
      obtain ⟨p0, hp0mem, hp0γ⟩ : ∃ p ∈ Set.range (primsval_aux c hτtor) ∩ (δc0 : Set _),
          p ∉ γ := by
        by_contra hcon
        push_neg at hcon
        apply hδγ
        have hδceq : δc0 = PointedCone.hull ℝ
            (Set.range (primsval_aux c hτtor) ∩ (δc0 : Set _)) :=
          ((B.fan c).isFaceOf_of_le hτ (hδcmem c hc) hδτ).eq_hull_inter_of_eq_hull
            (hprimshull c hτtor).symm
        rw [hδceq]
        exact Submodule.span_le.mpr (fun p hp => hcon p hp)
      have hαp0 : 0 < α p0 := hαposδ p0 hp0mem
      have hYS : ∀ ρ : TauCeti.Toric.ToricRay σ'', ∃ yy, yy ∈ γ ∧
          ∃ ss : ℝ, 0 ≤ ss ∧ primsval_aux c hσ''tor ρ = yy + ss • vc0 := by
        intro ρ
        have hmem : primsval_aux c hσ''tor ρ ∈ γ ⊔ PointedCone.hull ℝ {vc0} :=
          hσ''σnew (hprimsval_mem c hσ''tor ρ)
        obtain ⟨yy, hyy, zz, hzz, hyz⟩ := Submodule.mem_sup.mp hmem
        obtain ⟨ss, hs0, hss⟩ := PointedCone.mem_hull_singleton.mp hzz
        exact ⟨yy, hyy, ss, hs0, by rw [← hyz, ← hss]⟩
      choose Y hYmem S hS0 hSdecomp using hYS
      have hΗ : ∀ ρ : TauCeti.Toric.ToricRay σ'', ∃ η : ((K.rays c → ℝ) × ℝ) →₀ ℝ,
          (∀ g, η g ≠ 0 → g ∈ Set.range (primsval_aux c hτtor) ∩ (γ : Set _)) ∧
          η.sum (fun m r => r • m) = Y ρ := by
        intro ρ
        obtain ⟨η, hηsupp, hηpos, hηsum⟩ := coord_spec_aux c τ
          (Set.range (primsval_aux c hτtor)) (hprimshull c hτtor).symm (Y ρ)
          (hγface.le (hYmem ρ))
        refine ⟨η, ?_, hηsum⟩
        intro g hg
        have hγeq : γ = PointedCone.hull ℝ
            (Set.range (primsval_aux c hτtor) ∩ (γ : Set _)) :=
          hγface.eq_hull_inter_of_eq_hull (hprimshull c hτtor).symm
        exact coord_supp_aux c (Set.range (primsval_aux c hτtor))
          (Set.range (primsval_aux c hτtor) ∩ (γ : Set _))
          (hprimsindepOn c hτsimp hτtor) Set.inter_subset_left (Y ρ) η
          hηsupp hηpos hηsum (by rw [← hγeq]; exact hYmem ρ) g hg
      choose Η hΗsuppγ hΗsum using hΗ
      have hΒ : ∀ ρ : TauCeti.Toric.ToricRay σ'', ∃ β : ((K.rays c → ℝ) × ℝ) →₀ ℝ,
          (∀ g, β g ≠ 0 → g ∈ Set.range (primsval_aux c hτtor)) ∧
          (∀ g, 0 ≤ β g) ∧ β.sum (fun m r => r • m) = primsval_aux c hσ''tor ρ := by
        intro ρ
        exact coord_spec_aux c τ (Set.range (primsval_aux c hτtor))
          (hprimshull c hτtor).symm _ (hσnewτ (hσ''σnew (hprimsval_mem c hσ''tor ρ)))
      choose Β hΒsupp hΒpos hΒsum using hΒ
      have hβρ_eq : ∀ ρ, Β ρ = Η ρ + (S ρ) • α := by
        intro ρ
        apply eq_of_sum_eq_of_linearIndepOn (hprimsindepOn c hτsimp hτtor)
        · intro g hg
          exact hΒsupp ρ g (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hg))
        · intro g hg
          have hg0 : (Η ρ + (S ρ) • α) g ≠ 0 :=
            Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hg)
          rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hg0
          by_cases h1 : Η ρ g = 0
          · rw [h1, zero_add] at hg0
            exact (hαsuppδ g (fun h => hg0 (by rw [h, mul_zero]))).1
          · exact (hΗsuppγ ρ g h1).1
        · calc (Β ρ).sum (fun m r => r • m) = primsval_aux c hσ''tor ρ := hΒsum ρ
            _ = (Η ρ + (S ρ) • α).sum (fun m r => r • m) := by
                rw [hsum_eq c, map_add, map_smul, ← hsum_eq c, ← hsum_eq c, hΗsum ρ,
                  hαsum, hSdecomp ρ]
      have hΒp0 : ∀ ρ, Β ρ p0 = (S ρ) * (α p0) := by
        intro ρ
        have hΗ0 : Η ρ p0 = 0 := by
          by_contra hne
          exact hp0γ (hΗsuppγ ρ p0 hne).2
        rw [hβρ_eq ρ, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hΗ0, zero_add]
      obtain ⟨ηy, hηysupp, hηypos, hηysum⟩ := coord_spec_aux c τ
        (Set.range (primsval_aux c hτtor)) (hprimshull c hτtor).symm y (hγface.le hy)
      have hηyγ : ∀ g, ηy g ≠ 0 → g ∈ Set.range (primsval_aux c hτtor) ∩ (γ : Set _) := by
        intro g hg
        have hγeq : γ = PointedCone.hull ℝ
            (Set.range (primsval_aux c hτtor) ∩ (γ : Set _)) :=
          hγface.eq_hull_inter_of_eq_hull (hprimshull c hτtor).symm
        exact coord_supp_aux c (Set.range (primsval_aux c hτtor))
          (Set.range (primsval_aux c hτtor) ∩ (γ : Set _))
          (hprimsindepOn c hτsimp hτtor) Set.inter_subset_left y ηy
          hηysupp hηypos hηysum (by rw [← hγeq]; exact hy) g hg
      have hηyp0 : ηy p0 = 0 := by
        by_contra hne
        exact hp0γ (hηyγ p0 hne).2
      obtain ⟨θx, hθxsupp, hθxpos, hθxsum⟩ := coord_spec_aux c σ''
        (Set.range (primsval_aux c hσ''tor)) (hprimshull c hσ''tor).symm _ hxσ''
      have hθxposrange : ∀ g ∈ Set.range (primsval_aux c hσ''tor), 0 < θx g :=
        (ri_iff_aux c σ'' (Set.range (primsval_aux c hσ''tor))
          (hprimsindepOn c hσ''simp hσ''tor) (hprimshull c hσ''tor).symm _ θx
          hθxsupp hθxpos hθxsum).mp (hcarC_rel c (y + s • vc0) hxsupp')
      set Θx : ((K.rays c → ℝ) × ℝ) →₀ ℝ :=
        ∑ ρ : TauCeti.Toric.ToricRay σ'', (θx (primsval_aux c hσ''tor ρ)) • Β ρ with hΘxdef
      have hΘxeq : Θx = ηy + s • α := by
        apply eq_of_sum_eq_of_linearIndepOn (hprimsindepOn c hτsimp hτtor)
        · intro g hg
          have hg0 : Θx g ≠ 0 :=
            Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hg)
          rw [hΘxdef, Finsupp.finsetSum_apply] at hg0
          by_contra hnot
          apply hg0
          apply Finset.sum_eq_zero
          intro ρ _
          rw [Finsupp.smul_apply, smul_eq_mul]
          by_cases hβ0 : Β ρ g = 0
          · rw [hβ0, mul_zero]
          · exact absurd (hΒsupp ρ g hβ0) hnot
        · intro g hg
          have hg0 : (ηy + s • α) g ≠ 0 :=
            Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hg)
          rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hg0
          by_cases h1 : ηy g = 0
          · rw [h1, zero_add] at hg0
            exact (hαsuppδ g (fun h => hg0 (by rw [h, mul_zero]))).1
          · exact (hηyγ g h1).1
        · calc Θx.sum (fun m r => r • m)
              = ∑ ρ : TauCeti.Toric.ToricRay σ'',
                (θx (primsval_aux c hσ''tor ρ)) • primsval_aux c hσ''tor ρ := by
                rw [hΘxdef, hsum_eq c, map_sum]
                apply Finset.sum_congr rfl
                intro ρ _
                rw [map_smul, ← hsum_eq c, hΒsum ρ]
            _ = y + s • vc0 := by
                rw [← sum_prims_aux c hσ''simp hσ''tor θx hθxsupp]
                exact hθxsum
            _ = (ηy + s • α).sum (fun m r => r • m) := by
                rw [hsum_eq c, map_add, map_smul, ← hsum_eq c, ← hsum_eq c, hηysum,
                  hαsum]
      have hSumθxS : ∑ ρ : TauCeti.Toric.ToricRay σ'',
          (θx (primsval_aux c hσ''tor ρ)) * (S ρ) = s := by
        have hΘp0 : Θx p0 = s * (α p0) := by
          rw [hΘxeq, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hηyp0, zero_add]
        have hΘp0' : Θx p0 = (∑ ρ : TauCeti.Toric.ToricRay σ'',
            (θx (primsval_aux c hσ''tor ρ)) * (S ρ)) * (α p0) := by
          rw [hΘxdef, Finsupp.finsetSum_apply, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro ρ _
          rw [Finsupp.smul_apply, smul_eq_mul, hΒp0 ρ]
          ring
        have h1 : (∑ ρ : TauCeti.Toric.ToricRay σ'',
            (θx (primsval_aux c hσ''tor ρ)) * (S ρ)) * (α p0) = s * (α p0) := by
          rw [← hΘp0', hΘp0]
        exact mul_right_cancel₀ hαp0.ne' h1
      have hprimsval_ne : ∀ ρ : TauCeti.Toric.ToricRay σ'', primsval_aux c hσ''tor ρ ≠ 0 := by
        intro ρ
        have h := (heightLattice_integral_aux c).injective.ne
          (TauCeti.Toric.primitiveGenerator_ne_zero (heightLattice_integral_aux c) hσ''tor ρ)
        rwa [map_zero] at h
      have hhull : ∀ {a : ℝ}, 0 < a →
          PointedCone.hull ℝ {a • vc0} = PointedCone.hull ℝ {vc0} := by
        intro a ha
        apply le_antisymm
        · intro yy hyy
          obtain ⟨bb, hb0, hb⟩ := PointedCone.mem_hull_singleton.mp hyy
          exact PointedCone.mem_hull_singleton.mpr ⟨bb * a, mul_nonneg hb0 ha.le, by
            rw [← hb]
            exact (smul_smul bb a vc0).symm⟩
        · intro yy hyy
          obtain ⟨bb, hb0, hb⟩ := PointedCone.mem_hull_singleton.mp hyy
          exact PointedCone.mem_hull_singleton.mpr ⟨bb * a⁻¹,
            mul_nonneg hb0 (inv_nonneg.mpr ha.le), by
            rw [← hb, smul_smul, show bb * a⁻¹ * a = bb from by
              rw [mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]]⟩
      have hclass : ∀ ρ, Y ρ = 0 ∨ S ρ = 0 := by
        intro ρ
        by_contra hcon
        push_neg at hcon
        obtain ⟨hYne, hSne⟩ := hcon
        have hρcone : ρ.toPointedCone = PointedCone.hull ℝ {primsval_aux c hσ''tor ρ} :=
          ρ.eq_hull_singleton (hσ''tor.salient.anti ρ.val.isFaceOf.le)
            (TauCeti.Toric.primitiveGenerator_mem _ hσ''tor ρ) (hprimsval_ne ρ)
        have hface : (PointedCone.hull ℝ {primsval_aux c hσ''tor ρ}).IsFaceOf
            (γ ⊔ PointedCone.hull ℝ {vc0}) := by
          have h1 : (PointedCone.hull ℝ {primsval_aux c hσ''tor ρ}).IsFaceOf σ'' := by
            rw [← hρcone]
            exact ρ.val.isFaceOf
          exact h1.trans ((B' c).isFaceOf_of_le hσnewmem hσ''mem' hσ''σnew)
        have hYσnew : Y ρ ∈ γ ⊔ PointedCone.hull ℝ {vc0} :=
          Submodule.mem_sup.mpr ⟨Y ρ, hYmem ρ, 0, zero_mem _, add_zero _⟩
        have hSσnew : (S ρ) • vc0 ∈ γ ⊔ PointedCone.hull ℝ {vc0} :=
          Submodule.mem_sup.mpr ⟨0, zero_mem _, (S ρ) • vc0,
            PointedCone.mem_hull_singleton.mpr ⟨S ρ, hS0 ρ, rfl⟩, zero_add _⟩
        have hsum_mem : Y ρ + (S ρ) • vc0 ∈
            PointedCone.hull ℝ {primsval_aux c hσ''tor ρ} := by
          rw [← hSdecomp ρ]
          exact subset_hull (Set.mem_singleton_iff.mpr rfl)
        obtain ⟨hYhull, hShull⟩ := (hface.add_mem_iff_mem hYσnew hSσnew).mp hsum_mem
        obtain ⟨lam, hlam0, hlam⟩ := PointedCone.mem_hull_singleton.mp hYhull
        obtain ⟨mu, hmu0, hmu⟩ := PointedCone.mem_hull_singleton.mp hShull
        have hlampos : 0 < lam := hlam0.lt_of_ne' (fun h => hYne (by rw [← hlam, h]; simp))
        have hmupos : 0 < mu := hmu0.lt_of_ne' (fun h => hSne (by
          have hh1 : (S ρ) • vc0 = 0 := by rw [← hmu, h]; simp
          exact (smul_eq_zero.mp hh1).resolve_right (hvc_ne c (hsubset hc))))
        have hp_eq : primsval_aux c hσ''tor ρ = (lam⁻¹) • Y ρ := by
          rw [← hlam]
          exact (inv_smul_smul₀ hlampos.ne' _).symm
        have hvc_eq : vc0 = ((S ρ)⁻¹ * mu * lam⁻¹) • Y ρ := by
          have hh1 : vc0 = ((S ρ)⁻¹ * mu) • primsval_aux c hσ''tor ρ := by
            calc vc0 = (S ρ)⁻¹ • ((S ρ) • vc0) :=
                  (inv_smul_smul₀ hSne vc0).symm
              _ = ((S ρ)⁻¹ * mu) • primsval_aux c hσ''tor ρ := by
                  rw [← hmu]
                  exact smul_smul _ _ _
          rw [hh1, hp_eq, smul_smul]
        have hvcγ' : vc0 ∈ γ := by
          rw [hvc_eq]
          exact smul_mem γ (mul_nonneg (mul_nonneg (inv_nonneg.mpr (hS0 ρ)) hmu0)
            (inv_nonneg.mpr hlam0)) (hYmem ρ)
        exact hvcγ hvcγ'
      have hvcσ'' : vc0 ∈ σ'' := by
        have hσ''cases := hσ''mem'
        rw [hcones_c c hc] at hσ''cases
        rcases hσ''cases with ⟨hσ''Φ, hnot⟩ | ⟨τ'', hτ''Φ, hδτ'', γ'', hγ''face, hδγ'', hσ''eq⟩
        · obtain ⟨ρ, _, hρpos⟩ := (Finset.sum_pos_iff_of_nonneg (s := Finset.univ)
            (fun ρ _ => mul_nonneg (hθxpos _) (hS0 ρ))).mp (by rw [hSumθxS]; exact hspos)
          have hSρpos : 0 < S ρ :=
            (hS0 ρ).lt_of_ne' (fun h => by simp [h] at hρpos)
          have hYρ : Y ρ = 0 := by
            rcases hclass ρ with h | h
            · exact h
            · exact absurd h (ne_of_gt hSρpos)
          have hh1 : (S ρ)⁻¹ • (primsval_aux c hσ''tor ρ) ∈ σ'' :=
            smul_mem _ (inv_nonneg.mpr (hS0 ρ)) (hprimsval_mem c hσ''tor ρ)
          rw [hSdecomp ρ, hYρ, zero_add, inv_smul_smul₀ hSρpos.ne'] at hh1
          exact hh1
        · rw [hσ''eq]
          exact Submodule.mem_sup.mpr ⟨0, zero_mem _, (1 : ℝ) • vc0,
            PointedCone.mem_hull_singleton.mpr ⟨1, one_pos.le, rfl⟩, by simp⟩
      obtain ⟨θv, hθvsupp, hθvpos, hθvsum⟩ := coord_spec_aux c σ''
        (Set.range (primsval_aux c hσ''tor)) (hprimshull c hσ''tor).symm vc0 hvcσ''
      set Θv : ((K.rays c → ℝ) × ℝ) →₀ ℝ :=
        ∑ ρ : TauCeti.Toric.ToricRay σ'', (θv (primsval_aux c hσ''tor ρ)) • Β ρ with hΘvdef
      have hΘveq : Θv = α := by
        apply eq_of_sum_eq_of_linearIndepOn (hprimsindepOn c hτsimp hτtor)
        · intro g hg
          have hg0 : Θv g ≠ 0 :=
            Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hg)
          rw [hΘvdef, Finsupp.finsetSum_apply] at hg0
          by_contra hnot
          apply hg0
          apply Finset.sum_eq_zero
          intro ρ _
          rw [Finsupp.smul_apply, smul_eq_mul]
          by_cases hβ0 : Β ρ g = 0
          · rw [hβ0, mul_zero]
          · exact absurd (hΒsupp ρ g hβ0) hnot
        · intro g hg
          exact (hαsuppδ g (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hg))).1
        · calc Θv.sum (fun m r => r • m)
              = ∑ ρ : TauCeti.Toric.ToricRay σ'',
                (θv (primsval_aux c hσ''tor ρ)) • primsval_aux c hσ''tor ρ := by
                rw [hΘvdef, hsum_eq c, map_sum]
                apply Finset.sum_congr rfl
                intro ρ _
                rw [map_smul, ← hsum_eq c, hΒsum ρ]
            _ = vc0 := by
                rw [← sum_prims_aux c hσ''simp hσ''tor θv hθvsupp]
                exact hθvsum
            _ = α.sum (fun m r => r • m) := hαsum.symm
      have hSumθvS : ∑ ρ : TauCeti.Toric.ToricRay σ'',
          (θv (primsval_aux c hσ''tor ρ)) * (S ρ) = 1 := by
        have hΘp0 : Θv p0 = α p0 := by rw [hΘveq]
        have hΘp0' : Θv p0 = (∑ ρ : TauCeti.Toric.ToricRay σ'',
            (θv (primsval_aux c hσ''tor ρ)) * (S ρ)) * (α p0) := by
          rw [hΘvdef, Finsupp.finsetSum_apply, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro ρ _
          rw [Finsupp.smul_apply, smul_eq_mul, hΒp0 ρ]
          ring
        have h1 : (∑ ρ : TauCeti.Toric.ToricRay σ'',
            (θv (primsval_aux c hσ''tor ρ)) * (S ρ)) * (α p0) = 1 * (α p0) := by
          rw [← hΘp0', hΘp0]
          ring
        exact mul_right_cancel₀ hαp0.ne' h1
      obtain ⟨ρ0, _, hρ0pos⟩ := (Finset.sum_pos_iff_of_nonneg (s := Finset.univ)
        (fun ρ _ => mul_nonneg (hθvpos _) (hS0 ρ))).mp (by rw [hSumθvS]; exact one_pos)
      have hθvρ0 : 0 < θv (primsval_aux c hσ''tor ρ0) :=
        (hθvpos _).lt_of_ne' (fun h => by simp [h] at hρ0pos)
      have hSρ0 : 0 < S ρ0 := (hS0 ρ0).lt_of_ne' (fun h => by simp [h] at hρ0pos)
      have hYρ0 : Y ρ0 = 0 := by
        rcases hclass ρ0 with h | h
        · exact h
        · exact absurd h (ne_of_gt hSρ0)
      have hpρ0 : primsval_aux c hσ''tor ρ0 = (S ρ0) • vc0 := by
        rw [hSdecomp ρ0, hYρ0, zero_add]
      have hθv_single : ∀ ρ, θv (primsval_aux c hσ''tor ρ) =
          if ρ = ρ0 then (S ρ0)⁻¹ else 0 := by
        have hindep : LinearIndependent ℝ
            (fun ρ : TauCeti.Toric.ToricRay σ'' => primsval_aux c hσ''tor ρ) :=
          prims_indep_aux c hσ''simp hσ''tor
        have hlc1 : Finsupp.linearCombination ℝ
            (fun ρ : TauCeti.Toric.ToricRay σ'' => primsval_aux c hσ''tor ρ)
            (Finsupp.ofSupportFinite (fun ρ => θv (primsval_aux c hσ''tor ρ))
              ((Set.finite_univ).subset (Set.subset_univ _))) = vc0 := by
          rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _
            (fun ρ => by simp)]
          show ∑ ρ : TauCeti.Toric.ToricRay σ'',
            (θv (primsval_aux c hσ''tor ρ)) • (primsval_aux c hσ''tor ρ) = vc0
          rw [← sum_prims_aux c hσ''simp hσ''tor θv hθvsupp]
          exact hθvsum
        have hlc2 : Finsupp.linearCombination ℝ
            (fun ρ : TauCeti.Toric.ToricRay σ'' => primsval_aux c hσ''tor ρ)
            (Finsupp.single ρ0 ((S ρ0)⁻¹)) = vc0 := by
          rw [Finsupp.linearCombination_single, hpρ0, inv_smul_smul₀ hSρ0.ne']
        have hll : Finsupp.ofSupportFinite (fun ρ => θv (primsval_aux c hσ''tor ρ))
            ((Set.finite_univ).subset (Set.subset_univ _)) =
            Finsupp.single ρ0 ((S ρ0)⁻¹) :=
          hindep.finsuppLinearCombination_injective (by rw [hlc1, hlc2])
        intro ρ
        have hρeq : θv (primsval_aux c hσ''tor ρ) =
            (Finsupp.ofSupportFinite (fun ρ => θv (primsval_aux c hσ''tor ρ))
              ((Set.finite_univ).subset (Set.subset_univ _))) ρ := rfl
        rw [hρeq, hll, Finsupp.single_apply]
        by_cases hρeq2 : ρ = ρ0
        · rw [if_pos hρeq2.symm, if_pos hρeq2]
        · rw [if_neg (fun h => hρeq2 h.symm), if_neg hρeq2]
      have hSothers : ∀ ρ, ρ ≠ ρ0 → S ρ = 0 := by
        intro ρ hρne
        by_contra hSne
        have hSρpos : 0 < S ρ := (hS0 ρ).lt_of_ne' hSne
        have hYρ : Y ρ = 0 := by
          rcases hclass ρ with h | h
          · exact h
          · exact absurd h (ne_of_gt hSρpos)
        have hpρ : primsval_aux c hσ''tor ρ = (S ρ) • vc0 := by
          rw [hSdecomp ρ, hYρ, zero_add]
        have hρcone : ρ.toPointedCone = PointedCone.hull ℝ {vc0} := by
          rw [ρ.eq_hull_singleton (hσ''tor.salient.anti ρ.val.isFaceOf.le)
            (TauCeti.Toric.primitiveGenerator_mem _ hσ''tor ρ) (hprimsval_ne ρ)]
          show PointedCone.hull ℝ {primsval_aux c hσ''tor ρ} =
            PointedCone.hull ℝ {vc0}
          rw [hpρ, hhull hSρpos]
        have hρ0cone : ρ0.toPointedCone = PointedCone.hull ℝ {vc0} := by
          rw [ρ0.eq_hull_singleton (hσ''tor.salient.anti ρ0.val.isFaceOf.le)
            (TauCeti.Toric.primitiveGenerator_mem _ hσ''tor ρ0) (hprimsval_ne ρ0)]
          show PointedCone.hull ℝ {primsval_aux c hσ''tor ρ0} =
            PointedCone.hull ℝ {vc0}
          rw [hpρ0, hhull hSρ0]
        exact hρne (TauCeti.Toric.ToricRay.toPointedCone_injective (by
          rw [hρcone, hρ0cone]))
      have hθxSρ0 : (θx (primsval_aux c hσ''tor ρ0)) * (S ρ0) = s := by
        rw [← hSumθxS]
        rw [Finset.sum_eq_single ρ0]
        · intro ρ _ hρne
          rw [hSothers ρ hρne, mul_zero]
        · intro hcon
          exact absurd (Finset.mem_univ ρ0) hcon
      have hseteq : {t : ℝ | 0 ≤ t ∧ (y + s • vc0) - t • vc0 ∈ σ''} = Set.Icc 0 s := by
        ext t
        simp only [Set.mem_setOf_eq, Set.mem_Icc]
        constructor
        · intro ht
          refine ⟨ht.1, ?_⟩
          by_contra hts
          push_neg at hts
          have h1 : (y + s • vc0) - t • vc0 = y - (t - s) • vc0 := by
            rw [sub_smul]
            abel
          have ht2 : (y + s • vc0) - t • vc0 ∈ τ := by
            have hσ''τ : σ'' ≤ τ := le_trans hσ''σnew hσnewτ
            exact hσ''τ ht.2
          rw [h1] at ht2
          have h3 : (t - s) • vc0 ∈ τ := smul_mem _ (sub_nonneg.mpr hts.le) (hδτ hvmem')
          have h4 : (y - (t - s) • vc0) + (t - s) • vc0 ∈ γ := by
            rw [sub_add_cancel]
            exact hy
          obtain ⟨h5, h6⟩ := (hγface.add_mem_iff_mem ht2 h3).mp h4
          have hvcγ' : vc0 ∈ γ := by
            have h7 : ((t - s)⁻¹) • ((t - s) • vc0) ∈ γ :=
              smul_mem _ (inv_nonneg.mpr (sub_nonneg.mpr hts.le)) h6
            rwa [inv_smul_smul₀ (sub_ne_zero.mpr (ne_of_gt hts))] at h7
          exact hvcγ hvcγ'
        · intro ht
          refine ⟨ht.1, ?_⟩
          have hrepr_mem : (y + s • vc0) - t • vc0 ∈
              PointedCone.hull ℝ (Set.range (primsval_aux c hσ''tor)) := by
            apply PointedCone.mem_hull_set.mpr
            refine ⟨θx - t • θv, ?_, ?_, ?_⟩
            · intro g hg
              have hg0 : (θx - t • θv) g ≠ 0 :=
                Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hg)
              by_contra hgnot
              apply hg0
              have hθxg : θx g = 0 := by
                by_contra hne
                exact hgnot (hθxsupp g hne)
              have hθvg : θv g = 0 := by
                by_contra hne
                exact hgnot (hθvsupp g hne)
              rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hθxg, hθvg]
              simp
            · intro g
              rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
              by_cases hg : g ∈ Set.range (primsval_aux c hσ''tor)
              · obtain ⟨ρ, hρ⟩ := hg
                rw [← hρ]
                by_cases hρ0eq : ρ = ρ0
                · subst hρ0eq
                  rw [hθv_single ρ, if_pos rfl]
                  exact sub_nonneg.mpr (by
                    rw [← div_eq_mul_inv, div_le_iff₀ hSρ0, hθxSρ0]
                    exact ht.2)
                · rw [hθv_single ρ, if_neg hρ0eq, mul_zero, sub_zero]
                  exact hθxpos _
              · have hθxg : θx g = 0 := by
                  by_contra hne
                  exact hg (hθxsupp g hne)
                have hθvg : θv g = 0 := by
                  by_contra hne
                  exact hg (hθvsupp g hne)
                rw [hθxg, hθvg]
                simp
            · calc (θx - t • θv).sum (fun m r => r • m)
                  = θx.sum (fun m r => r • m) - t • (θv.sum (fun m r => r • m)) := by
                    rw [hsum_eq c, map_sub, map_smul, ← hsum_eq c, ← hsum_eq c]
                _ = (y + s • vc0) - t • vc0 := by rw [hθxsum, hθvsum]
          rwa [hprimshull c hσ''tor] at hrepr_mem
      rw [hg1 c (y + s • vc0) hc hxsupp]
      show (if vc0 ∈ σ'' then
          -sSup {t : ℝ | 0 ≤ t ∧ (y + s • vc0) - t • vc0 ∈ σ''} else 0) = -s
      rw [if_pos hvcσ'', hseteq, csSup_Icc hs]
  have hex2 : ∀ (c : K.Cell) (σ' : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      σ' ∈ (B' c).cones → ∃ τ0 ∈ (B.fan c).cones, σ' ≤ τ0 ∧
        ∃ ℓ : ((K.rays c → ℝ) × ℝ) →ₗ[ℝ] ℝ, ∃ D : ℕ, 0 < D ∧
          (∀ n, ∃ k : ℤ, (D : ℝ) * ℓ (K.heightLattice c n) = (k : ℝ)) ∧
          (∀ x ∈ σ', gfun c x = ℓ x) ∧
          ∀ x ∈ τ0, ℓ x ≤ gfun c x ∧ (ℓ x = gfun c x → x ∈ σ') := by
    intro c σ' hσ'
    by_cases hc : K.faceLE c₀ c
    · exact ell_exists_aux c (hδcmem c hc) (hvmem_c c hc) (hvrel_c c hc) (hvc_rat_c c hc)
        (hcones_c c hc) (hg_old_c c hc) (hg_new_c c hc) (B.isSimplicial c)
        (hΦ'simp_c c) (hsupp_eq c) σ' hσ'
    · have hσ'Φ : σ' ∈ (B.fan c).cones := by
        rw [hunch c hc] at hσ'
        exact hσ'
      refine ⟨σ', hσ'Φ, le_rfl, 0, 1, one_pos, fun n => ⟨0, by simp⟩, fun x hx => ?_,
        fun x hx => ⟨?_, fun _ => hx⟩⟩
      · rw [hg2 c x hc]
        simp
      · rw [hg2 c x hc]
        simp
  choose τ0f hτ0f_mem hσ'le ℓf Df hDfpos hDfint hgf_eq hgf_package using hex2
  haveI : Finite K.Cell := (PreConeComplex.isRegular_iff.1 K.isRegular).1
  haveI : Fintype K.Cell := Fintype.ofFinite _
  set D : ℕ := ∏ c : K.Cell, ∏ σ' ∈ (B' c).finite_cones.toFinset.attach,
    Df c σ'.1 ((B' c).finite_cones.mem_toFinset.mp σ'.2) with hDdef
  have hDpos : 0 < D := by
    rw [hDdef]
    apply Nat.pos_of_ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro c _
    rw [Finset.prod_ne_zero_iff]
    intro σ' _
    exact (hDfpos c σ'.1 _).ne'
  have hDdvd : ∀ (c : K.Cell) (σ' : PointedCone ℝ ((K.rays c → ℝ) × ℝ))
      (hσ' : σ' ∈ (B' c).cones), ∃ m : ℕ, D = Df c σ' hσ' * m := by
    intro c σ' hσ'
    have hdvd : Df c σ' hσ' ∣ D := by
      rw [hDdef]
      exact (Finset.dvd_prod_of_mem _ (Finset.mem_attach _
        ⟨σ', (B' c).finite_cones.mem_toFinset.mpr hσ'⟩)).trans
        (Finset.dvd_prod_of_mem (fun c : K.Cell =>
          ∏ σ' ∈ (B' c).finite_cones.toFinset.attach,
            Df c σ'.1 ((B' c).finite_cones.mem_toFinset.mp σ'.2)) (Finset.mem_univ c))
    obtain ⟨m, hm⟩ := hdvd
    exact ⟨m, hm⟩
  have hDℓint : ∀ (c : K.Cell) (σ' : PointedCone ℝ ((K.rays c → ℝ) × ℝ))
      (hσ' : σ' ∈ (B' c).cones) (n : (K.rays c → ℤ) × ℤ),
      ∃ k : ℤ, (D : ℝ) * ℓf c σ' hσ' (K.heightLattice c n) = (k : ℝ) := by
    intro c σ' hσ' n
    obtain ⟨m, hm⟩ := hDdvd c σ' hσ'
    obtain ⟨k0, hk0⟩ := hDfint c σ' hσ' n
    refine ⟨(m : ℤ) * k0, ?_⟩
    calc (D : ℝ) * ℓf c σ' hσ' (K.heightLattice c n)
        = (m : ℝ) * ((Df c σ' hσ' : ℝ) * ℓf c σ' hσ' (K.heightLattice c n)) := by
          rw [hm]
          push_cast
          ring
      _ = (((m : ℤ) * k0 : ℤ) : ℝ) := by
          rw [hk0]
          push_cast
          ring
  set P : ∀ c : K.Cell, Finset ((K.rays c → ℝ) × ℝ) := fun c =>
    (B' c).finite_cones.toFinset.attach.biUnion (fun σ'' =>
      (@Set.finite_range _ _ (primsval_aux c ((B' c).isToricCone
        ((B' c).finite_cones.mem_toFinset.mp σ''.2)))
        (TauCeti.Toric.ToricRay.finite_of_fg
          ((B' c).isToricCone ((B' c).finite_cones.mem_toFinset.mp σ''.2)).fg)).toFinset) with hPdef
  set T : Finset ℝ := Finset.univ.biUnion (fun c =>
    (B' c).finite_cones.toFinset.attach.biUnion (fun σ' =>
      (P c).image (fun p => if 0 < ψ c p - mf c (τ0f c σ'.1
        ((B' c).finite_cones.mem_toFinset.mp σ'.2))
        (hτ0f_mem c σ'.1 ((B' c).finite_cones.mem_toFinset.mp σ'.2)) p then
        (D : ℝ) * (-(gfun c p - ℓf c σ'.1
          ((B' c).finite_cones.mem_toFinset.mp σ'.2) p)) /
          (ψ c p - mf c (τ0f c σ'.1
            ((B' c).finite_cones.mem_toFinset.mp σ'.2))
            (hτ0f_mem c σ'.1 ((B' c).finite_cones.mem_toFinset.mp σ'.2)) p) else 0))) with hTdef
  obtain ⟨N, hN⟩ := exists_nat_gt ((insert 0 T).max' ⟨0, Finset.mem_insert_self 0 T⟩)
  have hNspec : ∀ (c : K.Cell) (σ' : PointedCone ℝ ((K.rays c → ℝ) × ℝ))
      (hσ' : σ' ∈ (B' c).cones) (p : ((K.rays c → ℝ) × ℝ)), p ∈ P c →
        0 < ψ c p - mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') p →
        (0 : ℝ) < (N : ℝ) * (ψ c p - mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') p) +
          (D : ℝ) * (gfun c p - ℓf c σ' hσ' p) := by
    intro c σ' hσ' p hp hψdiff
    have hqT : (D : ℝ) * (-(gfun c p - ℓf c σ' hσ' p)) /
        (ψ c p - mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') p) ∈ T := by
      rw [hTdef]
      apply Finset.mem_biUnion.mpr
      refine ⟨c, Finset.mem_univ c, ?_⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨⟨σ', (B' c).finite_cones.mem_toFinset.mpr hσ'⟩, Finset.mem_attach _ _, ?_⟩
      rw [Finset.mem_image]
      refine ⟨p, hp, ?_⟩
      show (if 0 < ψ c p - mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') p then
          (D : ℝ) * (-(gfun c p - ℓf c σ' hσ' p)) /
            (ψ c p - mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') p) else 0) =
        (D : ℝ) * (-(gfun c p - ℓf c σ' hσ' p)) /
          (ψ c p - mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') p)
      rw [if_pos hψdiff]
    have hqle : (D : ℝ) * (-(gfun c p - ℓf c σ' hσ' p)) /
        (ψ c p - mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') p) ≤
        (insert 0 T).max' ⟨0, Finset.mem_insert_self 0 T⟩ :=
      Finset.le_max' _ _ (Finset.mem_insert_of_mem hqT)
    have hlt : (D : ℝ) * (-(gfun c p - ℓf c σ' hσ' p)) /
        (ψ c p - mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') p) < (N : ℝ) := lt_of_le_of_lt hqle hN
    rw [div_lt_iff₀ hψdiff] at hlt
    have hneg : (D : ℝ) * (-(gfun c p - ℓf c σ' hσ' p)) =
        -((D : ℝ) * (gfun c p - ℓf c σ' hσ' p)) := by ring
    rw [hneg] at hlt
    linarith
  have hprims_supp : ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c)
      (x : ((K.rays c → ℝ) × ℝ)) (hx : x ∈ (B' c).support),
      (∀ r : K.rays c, r.1 ∉ K.rays d → x.1 r = 0) →
      ∀ g ∈ Set.range (primsval_aux c ((B' c).isToricCone (hcarC_mem c x hx))),
        ∀ r : K.rays c, r.1 ∉ K.rays d → g.1 r = 0 := by
    intro c d h x hx hxs g hg r hr
    obtain ⟨θ, hθsupp, hθpos, hθsum⟩ := coord_spec_aux c (carC c x hx)
      (Set.range (primsval_aux c ((B' c).isToricCone (hcarC_mem c x hx))))
      (hprimshull c _).symm x (hcarC_memx c x hx)
    have hθposrange : ∀ g ∈ Set.range (primsval_aux c
        ((B' c).isToricCone (hcarC_mem c x hx))), 0 < θ g :=
      (ri_iff_aux c (carC c x hx)
        (Set.range (primsval_aux c ((B' c).isToricCone (hcarC_mem c x hx))))
        (hprimsindepOn c (hΦ'simp_c c _ (hcarC_mem c x hx)) _) (hprimshull c _).symm
        x θ hθsupp hθpos hθsum).mp (hcarC_rel c x hx)
    have hcoord : x.1 r = ∑ g ∈ θ.support, (θ g) * (g.1 r) := by
      rw [← hθsum]
      show ((∑ g ∈ θ.support, (θ g) • g).1) r = _
      simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    have hterm0 : ∀ g ∈ θ.support, (θ g) * (g.1 r) = 0 := by
      have hnonneg : ∀ g ∈ θ.support, 0 ≤ (θ g) * (g.1 r) := by
        intro g hg
        obtain ⟨ρ, hρ⟩ := hθsupp g (Finsupp.mem_support_iff.mp hg)
        have hgcarC : g ∈ carC c x hx := hρ ▸ hprimsval_mem c _ ρ
        have hgsupp : g ∈ (B.fan c).support := by
          rw [← hsupp_eq c]
          exact (B' c).mem_support.mpr ⟨carC c x hx, hcarC_mem c x hx, hgcarC⟩
        exact mul_nonneg (hθpos g) (hfst c g hgsupp r)
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (by
        rw [← hcoord]; exact hxs r hr)
    have hgθ : g ∈ θ.support :=
      Finsupp.mem_support_iff.mpr (hθposrange g hg).ne'
    exact (mul_eq_zero.mp (hterm0 g hgθ)).resolve_left (hθposrange g hg).ne'
  have hsupp_of_prims : ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c)
      (x : ((K.rays c → ℝ) × ℝ)) (hx : x ∈ (B' c).support),
      (∀ r : K.rays c, r.1 ∉ K.rays d → x.1 r = 0) →
      ∀ y ∈ carC c x hx, ∀ r : K.rays c, r.1 ∉ K.rays d → y.1 r = 0 := by
    intro c d h x hx hxs y hy r hr
    obtain ⟨θ, hθsupp, hθpos, hθsum⟩ := coord_spec_aux c (carC c x hx)
      (Set.range (primsval_aux c ((B' c).isToricCone (hcarC_mem c x hx))))
      (hprimshull c _).symm y hy
    have hcoord : y.1 r = ∑ g ∈ θ.support, (θ g) * (g.1 r) := by
      rw [← hθsum]
      show ((∑ g ∈ θ.support, (θ g) • g).1) r = _
      simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    rw [hcoord]
    apply Finset.sum_eq_zero
    intro g hg
    have hg' : g ∈ Set.range (primsval_aux c ((B' c).isToricCone (hcarC_mem c x hx))) :=
      hθsupp g (Finsupp.mem_support_iff.mp hg)
    rw [hprims_supp c d h x hx hxs g hg' r hr, mul_zero]
  have hfaceLE_of_rays : ∀ (c₀' d c : K.Cell), K.faceLE c₀' c → K.faceLE d c →
      K.rays c₀' ⊆ K.rays d → K.faceLE c₀' d := by
    intro c₀' d c hc0c hdc hrays
    obtain ⟨e', he', _⟩ := (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.2.2.2.1 d
      (K.rays c₀') hrays
    obtain ⟨e₀, -, huniq_c⟩ := (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.2.2.2.1 c
      (K.rays c₀') ((PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.2.2.1 c c₀' hc0c)
    have htrans : ∀ (a b c' : K.Cell), K.faceLE a b → K.faceLE b c' → K.faceLE a c' :=
      (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.1
    have h1 : e' = c₀' :=
      (huniq_c e' ⟨htrans e' d c he'.1 hdc, he'.2⟩).trans (huniq_c c₀' ⟨hc0c, rfl⟩).symm
    rw [← h1]
    exact he'.1
  have hRext : ∀ (d c : K.Cell) (h : K.rays d ⊆ K.rays c)
      (z : ((K.rays d → ℝ) × ℝ)),
      ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)
        (((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id) z) = z := by
    intro d c h z
    refine Prod.ext (funext fun i => ?_) rfl
    simp only [LinearMap.prodMap_apply, LinearMap.funLeft_apply,
      Function.ExtendByZero.linearMap_apply, (Set.inclusion_injective h).extend_apply]
  have gcompat : ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
      ∀ x ∈ (B.fan c).support, (∀ r : K.rays c, r.1 ∉ K.rays d → x.1 r = 0) →
        gfun c x = gfun d ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id x) := by
    intro c d h hface x hxΦ hxs
    set R : ((K.rays c → ℝ) × ℝ) →ₗ[ℝ] ((K.rays d → ℝ) × ℝ) :=
      (LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id with hRdef
    have hxsupp' : x ∈ (B' c).support := by rw [hsupp_eq c]; exact hxΦ
    have hcarCsupp : ∀ v ∈ carC c x hxsupp', ∀ r : K.rays c,
        r.1 ∉ K.rays d → v.1 r = 0 :=
      hsupp_of_prims c d h x hxsupp' hxs
    have hmem_d : (carC c x hxsupp').map R ∈ (B' d).cones := by
      have hfc := C.face_compat c d h hface
      rw [hC d, hC c] at hfc
      rw [hfc]
      exact ⟨carC c x hxsupp', ⟨hcarC_mem c x hxsupp', hcarCsupp⟩, rfl⟩
    have hRxmem : R x ∈ (carC c x hxsupp').map R := ⟨x, hcarC_memx c x hxsupp', rfl⟩
    have hRxsuppΦ : R x ∈ (B.fan d).support := by
      have hh1 : R x ∈ (B' d).support := (B' d).mem_support.mpr ⟨_, hmem_d, hRxmem⟩
      rwa [hsupp_eq d] at hh1
    have hextR : ∀ (σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
        (∀ v ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays d → v.1 r = 0) →
        ∀ y ∈ σ, ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id) (R y) = y := by
      intro σ hσsupp y hy
      refine Prod.ext (funext fun r => ?_) rfl
      show (Function.extend (Set.inclusion h) (R y).1 0) r = y.1 r
      by_cases hr : r.1 ∈ K.rays d
      · have e2 : (Set.inclusion h) ⟨r.1, hr⟩ = r := Subtype.ext rfl
        rw [← e2, (Set.inclusion_injective _).extend_apply]
        show (R y).1 ⟨r.1, hr⟩ = y.1 r
        simp only [hRdef, LinearMap.prodMap_apply, LinearMap.funLeft_apply]
      · rw [Function.extend_apply' (f := Set.inclusion h) (R y).1 0 r (fun ⟨a, ha⟩ => hr
          ((Subtype.ext_iff.mp ha) ▸ a.property)), hσsupp y hy r hr, Pi.zero_apply]
    have hmapeq : ∀ (κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
        (∀ v ∈ κ, ∀ r : K.rays c, r.1 ∉ K.rays d → v.1 r = 0) →
        (κ.map R).map ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id) = κ := by
      intro κ hκsupp
      rw [PointedCone.map_map]
      apply le_antisymm
      · intro y hy
        obtain ⟨z, hz, hzy⟩ := hy
        rw [← hzy]
        show ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
          LinearMap.id) (R z) ∈ κ
        rw [hextR κ hκsupp z hz]
        exact hz
      · intro y hy
        exact ⟨y, hy, hextR κ hκsupp y hy⟩
    by_cases hd0 : K.faceLE c₀ d
    · have hc0 : K.faceLE c₀ c :=
        (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.2.1 _ _ _ hd0 hface
      have hvc_eq : vc c (hsubset hc0) = ((Function.ExtendByZero.linearMap ℝ ℝ
          (Set.inclusion h)).prodMap LinearMap.id) (vc d (hsubset hd0)) := by
        refine Prod.ext (funext fun r => ?_) rfl
        show (Function.extend (Set.inclusion (hsubset hc0)) v.1 0) r =
          (Function.extend (Set.inclusion h)
            (Function.extend (Set.inclusion (hsubset hd0)) v.1 0) 0) r
        by_cases hr : r.1 ∈ K.rays d
        · rcases Classical.em (r.1 ∈ K.rays c₀) with hr0 | hr0
          · have e1 : (Set.inclusion (hsubset hc0)) ⟨r.1, hr0⟩ = r := Subtype.ext rfl
            have e2 : (Set.inclusion h) ⟨r.1, hr⟩ = r := Subtype.ext rfl
            have e3 : (Set.inclusion (hsubset hd0)) ⟨r.1, hr0⟩ = ⟨r.1, hr⟩ :=
              Subtype.ext rfl
            have hL : (Function.extend (Set.inclusion (hsubset hc0)) v.1 0) r =
                v.1 ⟨r.1, hr0⟩ := by
              conv_lhs => rw [← e1]
              exact (Set.inclusion_injective _).extend_apply v.1 0 ⟨r.1, hr0⟩
            have hR : (Function.extend (Set.inclusion h)
                (Function.extend (Set.inclusion (hsubset hd0)) v.1 0) 0) r =
                v.1 ⟨r.1, hr0⟩ := by
              conv_lhs => rw [← e2]
              rw [(Set.inclusion_injective _).extend_apply]
              conv_lhs => rw [← e3]
              exact (Set.inclusion_injective _).extend_apply v.1 0 ⟨r.1, hr0⟩
            rw [hL, hR]
          · have hh1 : (Function.extend (Set.inclusion (hsubset hc0)) v.1 0) r = 0 :=
              Function.extend_apply' (f := Set.inclusion (hsubset hc0)) v.1 0 r (fun ⟨a, ha⟩ => hr0
                ((Subtype.ext_iff.mp ha) ▸ a.property))
            have e2 : (Set.inclusion h) ⟨r.1, hr⟩ = r := Subtype.ext rfl
            have hh2 : (Function.extend (Set.inclusion h)
                (Function.extend (Set.inclusion (hsubset hd0)) v.1 0) 0) r = 0 := by
              rw [← e2, (Set.inclusion_injective _).extend_apply]
              exact Function.extend_apply' (f := Set.inclusion (hsubset hd0)) v.1 0 ⟨r.1, hr⟩ (fun ⟨a, ha⟩ => hr0
                ((Subtype.ext_iff.mp ha) ▸ a.property))
            rw [hh1, hh2]
        · rw [Function.extend_apply' (f := Set.inclusion (hsubset hc0)) v.1 0 r (fun ⟨a, ha⟩ => hr
              ((hsubset hd0) ((Subtype.ext_iff.mp ha) ▸ a.property))),
            Function.extend_apply' (f := Set.inclusion h)
              (Function.extend (Set.inclusion (hsubset hd0)) v.1 0) 0 r (fun ⟨a, ha⟩ => hr
              ((Subtype.ext_iff.mp ha) ▸ a.property))]
      have hRxsupp' : R x ∈ (B' d).support := by rw [hsupp_eq d]; exact hRxsuppΦ
      set σd := carC d (R x) hRxsupp' with hσddef
      have hσdmem : σd ∈ (B' d).cones := hcarC_mem d (R x) hRxsupp'
      have hRxσd : R x ∈ σd := hcarC_memx d (R x) hRxsupp'
      obtain ⟨σc, hσc, hσdeq⟩ : ∃ σc, (σc ∈ (B' c).cones ∧
          (∀ v ∈ σc, ∀ r : K.rays c, r.1 ∉ K.rays d → v.1 r = 0)) ∧ σd = σc.map R := by
        have hfc := C.face_compat c d h hface
        rw [hC d, hC c] at hfc
        have hmem : σd ∈ (fun σ => σ.map R) ''
            {σ | σ ∈ (B' c).cones ∧
              ∀ v ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays d → v.1 r = 0} := by
          rw [← hfc]
          exact hσdmem
        obtain ⟨σc, hσc, hσceq⟩ := hmem
        exact ⟨σc, hσc, hσceq.symm⟩
      have hσceq : σc = σd.map ((Function.ExtendByZero.linearMap ℝ ℝ
          (Set.inclusion h)).prodMap LinearMap.id) := by
        rw [hσdeq]
        exact (hmapeq σc hσc.2).symm
      have hcarCeq : carC c x hxsupp' = σd.map ((Function.ExtendByZero.linearMap ℝ ℝ
          (Set.inclusion h)).prodMap LinearMap.id) := by
        apply le_antisymm
        · have hxσc : x ∈ σc := by
            rw [hσceq]
            exact ⟨R x, hRxσd, hextR (carC c x hxsupp') hcarCsupp x
              (hcarC_memx c x hxsupp')⟩
          rw [← hσceq]
          exact hcarC_le c x hxsupp' σc hσc.1 hxσc
        · have hσdle : σd ≤ (carC c x hxsupp').map R :=
            hcarC_le d (R x) hRxsupp' _ hmem_d hRxmem
          have hmono : σd.map ((Function.ExtendByZero.linearMap ℝ ℝ
                (Set.inclusion h)).prodMap LinearMap.id) ≤
              ((carC c x hxsupp').map R).map ((Function.ExtendByZero.linearMap ℝ ℝ
                (Set.inclusion h)).prodMap LinearMap.id) := by
            intro y hy
            obtain ⟨z, hz, rfl⟩ := hy
            exact ⟨z, hσdle hz, rfl⟩
          rw [hmapeq (carC c x hxsupp') hcarCsupp] at hmono
          exact hmono
      have htest : (vc c (hsubset hc0) ∈ carC c x hxsupp') ↔
          (vc d (hsubset hd0) ∈ σd) := by
        rw [hcarCeq, hvc_eq]
        constructor
        · intro hv
          obtain ⟨y, hy, hyx⟩ := hv
          rw [← hFinj d c h hyx]
          exact hy
        · intro hv
          exact ⟨vc d (hsubset hd0), hv, rfl⟩
      by_cases ht : vc d (hsubset hd0) ∈ σd
      · have htc : vc c (hsubset hc0) ∈ carC c x hxsupp' := htest.mpr ht
        rw [hg1 c x hc0 hxΦ, hg1 d (R x) hd0 hRxsuppΦ]
        show (if vc c (hsubset hc0) ∈ carC c x hxsupp' then
            -sSup {t : ℝ | 0 ≤ t ∧ x - t • vc c (hsubset hc0) ∈ carC c x hxsupp'} else 0) =
          (if vc d (hsubset hd0) ∈ σd then
            -sSup {t : ℝ | 0 ≤ t ∧ R x - t • vc d (hsubset hd0) ∈ σd} else 0)
        rw [if_pos htc, if_pos ht]
        congr 2
        ext t
        simp only [Set.mem_setOf_eq]
        constructor
        · intro ht'
          refine ⟨ht'.1, ?_⟩
          rw [hcarCeq] at ht'
          obtain ⟨y, hy, hyx⟩ := ht'.2
          have hy1 : y = R x - t • vc d (hsubset hd0) := by
            calc y = R (x - t • vc c (hsubset hc0)) := by
                  rw [← hyx]
                  exact (hRext d c h y).symm
              _ = R x - t • vc d (hsubset hd0) := by
                  rw [map_sub, map_smul, hvc_eq, hRext d c h]
          rw [← hy1]
          exact hy
        · intro ht'
          refine ⟨ht'.1, ?_⟩
          have hh2 : x - t • vc c (hsubset hc0) =
              ((Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)).prodMap
                LinearMap.id) (R x - t • vc d (hsubset hd0)) := by
            rw [map_sub, map_smul, ← hvc_eq]
            congr 1
            exact (hextR (carC c x hxsupp') hcarCsupp x
              (hcarC_memx c x hxsupp')).symm
          rw [hcarCeq, hh2]
          exact ⟨R x - t • vc d (hsubset hd0), ht'.2, rfl⟩
      · have htc : vc c (hsubset hc0) ∉ carC c x hxsupp' :=
          fun hv => ht (htest.mp hv)
        rw [hg1 c x hc0 hxΦ, hg1 d (R x) hd0 hRxsuppΦ]
        show (if vc c (hsubset hc0) ∈ carC c x hxsupp' then
            -sSup {t : ℝ | 0 ≤ t ∧ x - t • vc c (hsubset hc0) ∈ carC c x hxsupp'} else 0) =
          (if vc d (hsubset hd0) ∈ σd then
            -sSup {t : ℝ | 0 ≤ t ∧ R x - t • vc d (hsubset hd0) ∈ σd} else 0)
        rw [if_neg htc, if_neg ht]
    · have hg_d0 : gfun d (R x) = 0 := hg2 d (R x) hd0
      rw [hg_d0]
      by_cases hc0 : K.faceLE c₀ c
      · have hvcσ'' : vc c (hsubset hc0) ∉ carC c x hxsupp' := by
          intro hvc
          have hvc_supp : ∀ r : K.rays c, r.1 ∉ K.rays d →
              (vc c (hsubset hc0)).1 r = 0 :=
            hsupp_of_prims c d h x hxsupp' hxs (vc c (hsubset hc0)) hvc
          have hrays : K.rays c₀ ⊆ K.rays d := by
            intro r hr
            by_contra hrd
            have hpos := hvcpos c hc0 ⟨r, hr⟩
            exact (ne_of_gt hpos) (hvc_supp (Set.inclusion (hsubset hc0) ⟨r, hr⟩) hrd)
          exact hd0 (hfaceLE_of_rays c₀ d c hc0 hface hrays)
        rw [hg1 c x hc0 hxΦ]
        show (if vc c (hsubset hc0) ∈ carC c x hxsupp' then
            -sSup {t : ℝ | 0 ≤ t ∧ x - t • vc c (hsubset hc0) ∈
              carC c x hxsupp'} else 0) = 0
        exact if_neg hvcσ''
      · exact hg2 c x hc0
  refine ConeComplex.Cobordism.isProjective_iff.mpr ⟨fun c x => (N : ℝ) * ψ c x + (D : ℝ) * gfun c x, ?_, ?_⟩
  · intro c d h hface x hxΦ hxs
    have hxΦ' : x ∈ (B.fan c).support := by
      rw [← hsupp_eq c, ← hC c]
      exact hxΦ
    show (N : ℝ) * ψ c x + (D : ℝ) * gfun c x =
      (N : ℝ) * ψ d (((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id) x) +
      (D : ℝ) * gfun d (((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
        LinearMap.id) x)
    rw [hψcompat c d h hface x hxΦ' hxs, gcompat c d h hface x hxΦ' hxs]
  · intro c σ' hσ'C
    have hσ' : σ' ∈ (B' c).cones := by
      rw [← hC c]
      exact hσ'C
    refine ⟨(N : ℝ) • mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') + (D : ℝ) • ℓf c σ' hσ', ?_, ?_⟩
    · intro n
      obtain ⟨k1, hk1⟩ := hmf_int c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') n
      obtain ⟨k2, hk2⟩ := hDℓint c σ' hσ' n
      refine ⟨(N : ℤ) * k1 + k2, ?_⟩
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hk1, hk2]
      push_cast
      ring
    · intro v hv
      have hv' : v ∈ (B' c).support := by
        rw [hC c] at hv
        exact hv
      have hvΦ : v ∈ (B.fan c).support := by
        rw [hsupp_eq c] at hv'
        exact hv'
      set σ'' := carC c v hv' with hσ''def
      have hσ''mem' : σ'' ∈ (B' c).cones := hcarC_mem c v hv'
      have hvσ'' : v ∈ σ'' := hcarC_memx c v hv'
      have hσ''simp : σ''.IsSimplicial := hΦ'simp_c c σ'' hσ''mem'
      have hσ''tor : TauCeti.Toric.IsToricCone (K.heightLattice c) σ'' :=
        (B' c).isToricCone hσ''mem'
      have hpiece : (N : ℝ) * ψ c v + (D : ℝ) * gfun c v =
          ((N : ℝ) • mf c (τ0f c σ'' hσ''mem') (hτ0f_mem c σ'' hσ''mem') + (D : ℝ) • ℓf c σ'' hσ''mem') v := by
        have h1 : mf c (τ0f c σ'' hσ''mem') (hτ0f_mem c σ'' hσ''mem') v = ψ c v :=
          (hmf_spec c (τ0f c σ'' hσ''mem') (hτ0f_mem c σ'' hσ''mem') v hvΦ).2.mpr
            (hσ'le c σ'' hσ''mem' hvσ'')
        rw [hgf_eq c σ'' hσ''mem' v hvσ'', ← h1]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      obtain ⟨θ, hθsupp, hθpos, hθsum⟩ := coord_spec_aux c σ''
        (Set.range (primsval_aux c hσ''tor)) (hprimshull c hσ''tor).symm v hvσ''
      have hθposrange : ∀ g ∈ Set.range (primsval_aux c hσ''tor), 0 < θ g :=
        (ri_iff_aux c σ'' (Set.range (primsval_aux c hσ''tor))
          (hprimsindepOn c hσ''simp hσ''tor) (hprimshull c hσ''tor).symm v θ
          hθsupp hθpos hθsum).mp (hcarC_rel c v hv')
      have hdiffg : ∀ g ∈ Set.range (primsval_aux c hσ''tor),
          ((N : ℝ) • mf c (τ0f c σ'' hσ''mem') (hτ0f_mem c σ'' hσ''mem') + (D : ℝ) • ℓf c σ'' hσ''mem') g -
            ((N : ℝ) • mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') + (D : ℝ) • ℓf c σ' hσ') g =
          (N : ℝ) * (ψ c g - mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') g) +
            (D : ℝ) * (gfun c g - ℓf c σ' hσ' g) := by
        intro g hg
        obtain ⟨ρ, hρ⟩ := hg
        have hgσ'' : g ∈ σ'' := hρ ▸ hprimsval_mem c hσ''tor ρ
        have hgsuppΦ : g ∈ (B.fan c).support := by
          rw [← hsupp_eq c]
          exact (B' c).mem_support.mpr ⟨σ'', hσ''mem', hgσ''⟩
        have h1 : mf c (τ0f c σ'' hσ''mem') (hτ0f_mem c σ'' hσ''mem') g = ψ c g :=
          (hmf_spec c (τ0f c σ'' hσ''mem') (hτ0f_mem c σ'' hσ''mem') g
            hgsuppΦ).2.mpr (hσ'le c σ'' hσ''mem' hgσ'')
        rw [hgf_eq c σ'' hσ''mem' g hgσ'', ← h1]
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul]
        ring
      have hterm_nonneg : ∀ g ∈ θ.support,
          0 ≤ (θ g) * (((N : ℝ) • mf c (τ0f c σ'' hσ''mem') (hτ0f_mem c σ'' hσ''mem') +
              (D : ℝ) • ℓf c σ'' hσ''mem') g -
            ((N : ℝ) • mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') + (D : ℝ) • ℓf c σ' hσ') g) := by
        intro g hg
        have hgα : θ g ≠ 0 := Finsupp.mem_support_iff.mp hg
        have hgrange : g ∈ Set.range (primsval_aux c hσ''tor) := hθsupp g hgα
        have hgrange2 := hgrange
        obtain ⟨ρ, hρ⟩ := hgrange
        have hgσ'' : g ∈ σ'' := hρ ▸ hprimsval_mem c hσ''tor ρ
        have hgsuppΦ : g ∈ (B.fan c).support := by
          rw [← hsupp_eq c]
          exact (B' c).mem_support.mpr ⟨σ'', hσ''mem', hgσ''⟩
        rw [hdiffg g hgrange2]
        by_cases hgτ0 : g ∈ τ0f c σ' hσ'
        · have hψeq : ψ c g - mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') g = 0 := by
            have h1 := (hmf_spec c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') g hgsuppΦ).2.mpr
              hgτ0
            rw [← h1]
            simp
          rw [hψeq, mul_zero, zero_add]
          exact mul_nonneg (hθpos g) (mul_nonneg (Nat.cast_nonneg D)
            (sub_nonneg.mpr (hgf_package c σ' hσ' g hgτ0).1))
        · have hψdiff : 0 < ψ c g - mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') g := by
            have hspec := hmf_spec c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') g hgsuppΦ
            have hlt : mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') g < ψ c g :=
              hspec.1.lt_of_ne' (fun heq => hgτ0 (hspec.2.mp heq.symm))
            exact sub_pos.mpr hlt
          have hgP : g ∈ P c := by
            rw [hPdef]
            apply Finset.mem_biUnion.mpr
            refine ⟨⟨σ'', (B' c).finite_cones.mem_toFinset.mpr hσ''mem'⟩,
              Finset.mem_attach _ _, ?_⟩
            rw [Set.Finite.mem_toFinset]
            exact ⟨ρ, hρ⟩
          have hNpos := hNspec c σ' hσ' g hgP hψdiff
          exact mul_nonneg (hθpos g) (le_of_lt hNpos)
      have hdiff : (N : ℝ) * ψ c v + (D : ℝ) * gfun c v -
            ((N : ℝ) • mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') + (D : ℝ) • ℓf c σ' hσ') v =
          ∑ g ∈ θ.support, (θ g) * (((N : ℝ) • mf c (τ0f c σ'' hσ''mem') (hτ0f_mem c σ'' hσ''mem') +
              (D : ℝ) • ℓf c σ'' hσ''mem') g -
            ((N : ℝ) • mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') + (D : ℝ) • ℓf c σ' hσ') g) := by
        rw [hpiece, ← hθsum]
        show (((N : ℝ) • mf c (τ0f c σ'' hσ''mem') (hτ0f_mem c σ'' hσ''mem') + (D : ℝ) • ℓf c σ'' hσ''mem') -
            ((N : ℝ) • mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') + (D : ℝ) • ℓf c σ' hσ'))
            (∑ g ∈ θ.support, (θ g) • g) = _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro g _
        rw [map_smul, smul_eq_mul, LinearMap.sub_apply]
      constructor
      · show ((N : ℝ) • mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') + (D : ℝ) • ℓf c σ' hσ') v ≤
          (N : ℝ) * ψ c v + (D : ℝ) * gfun c v
        rw [← sub_nonneg, hdiff]
        exact Finset.sum_nonneg hterm_nonneg
      · constructor
        · intro heq
          have hsum0 : ∑ g ∈ θ.support, (θ g) * (((N : ℝ) • mf c (τ0f c σ'' hσ''mem') (hτ0f_mem c σ'' hσ''mem') +
                (D : ℝ) • ℓf c σ'' hσ''mem') g -
              ((N : ℝ) • mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') + (D : ℝ) • ℓf c σ' hσ') g) = 0 := by
            rw [← hdiff]
            show (N : ℝ) * ψ c v + (D : ℝ) * gfun c v -
                ((N : ℝ) • mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') + (D : ℝ) • ℓf c σ' hσ') v = 0
            exact sub_eq_zero.mpr heq.symm
          have hterm0 : ∀ g ∈ θ.support, (θ g) * (((N : ℝ) • mf c (τ0f c σ'' hσ''mem') (hτ0f_mem c σ'' hσ''mem') +
                (D : ℝ) • ℓf c σ'' hσ''mem') g -
              ((N : ℝ) • mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') + (D : ℝ) • ℓf c σ' hσ') g) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum0
          have hgσ' : ∀ g ∈ Set.range (primsval_aux c hσ''tor), g ∈ σ' := by
            intro g hg
            have hg2 := hg
            obtain ⟨ρ, hρ⟩ := hg
            have hgσ'' : g ∈ σ'' := hρ ▸ hprimsval_mem c hσ''tor ρ
            have hgsuppΦ : g ∈ (B.fan c).support := by
              rw [← hsupp_eq c]
              exact (B' c).mem_support.mpr ⟨σ'', hσ''mem', hgσ''⟩
            have hgθ : g ∈ θ.support :=
              Finsupp.mem_support_iff.mpr (hθposrange g hg2).ne'
            have hdiff0 : ((N : ℝ) • mf c (τ0f c σ'' hσ''mem') (hτ0f_mem c σ'' hσ''mem') +
                (D : ℝ) • ℓf c σ'' hσ''mem') g -
                ((N : ℝ) • mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') + (D : ℝ) • ℓf c σ' hσ') g = 0 :=
              (mul_eq_zero.mp (hterm0 g hgθ)).resolve_left (hθposrange g hg2).ne'
            rw [hdiffg g hg2] at hdiff0
            by_cases hgτ0 : g ∈ τ0f c σ' hσ'
            · have hψeq : ψ c g - mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') g = 0 := by
                have h1 := (hmf_spec c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') g
                  hgsuppΦ).2.mpr hgτ0
                rw [← h1]
                simp
              rw [hψeq, mul_zero, zero_add] at hdiff0
              have hleq : ℓf c σ' hσ' g = gfun c g := by
                have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast hDpos.ne'
                have h2 : (D : ℝ) * (gfun c g - ℓf c σ' hσ' g) = 0 := hdiff0
                have h3 : gfun c g - ℓf c σ' hσ' g = 0 :=
                  (mul_eq_zero.mp h2).resolve_left hD0
                linarith [h3]
              exact (hgf_package c σ' hσ' g hgτ0).2 hleq
            · exfalso
              have hψdiff : 0 < ψ c g - mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') g := by
                have hspec := hmf_spec c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') g hgsuppΦ
                have hlt : mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') g < ψ c g :=
                  hspec.1.lt_of_ne' (fun heq2 => hgτ0 (hspec.2.mp heq2.symm))
                exact sub_pos.mpr hlt
              have hgP : g ∈ P c := by
                rw [hPdef]
                apply Finset.mem_biUnion.mpr
                refine ⟨⟨σ'', (B' c).finite_cones.mem_toFinset.mpr hσ''mem'⟩,
                  Finset.mem_attach _ _, ?_⟩
                rw [Set.Finite.mem_toFinset]
                exact ⟨ρ, hρ⟩
              have hNpos := hNspec c σ' hσ' g hgP hψdiff
              rw [hdiff0] at hNpos
              simp at hNpos
          rw [← hθsum]
          show (∑ g ∈ θ.support, (θ g) • g) ∈ σ'
          exact sum_mem (fun g hg => smul_mem σ' (hθpos g)
            (hgσ' g (hθsupp g (Finsupp.mem_support_iff.mp hg))))
        · intro hvσ'
          have h1 : mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') v = ψ c v :=
            (hmf_spec c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') v hvΦ).2.mpr
              (hσ'le c σ' hσ' hvσ')
          show ((N : ℝ) • mf c (τ0f c σ' hσ') (hτ0f_mem c σ' hσ') + (D : ℝ) • ℓf c σ' hσ') v =
            (N : ℝ) * ψ c v + (D : ℝ) * gfun c v
          rw [← h1, hgf_eq c σ' hσ' v hvσ']
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]

end HodgeAtoms
