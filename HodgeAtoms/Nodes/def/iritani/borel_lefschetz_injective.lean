module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_gysin_global
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.borelLambda
import HodgeAtoms.Nodes.def.iritani.borel_loop_integer_grading.api
import HodgeAtoms.Nodes.def.iritani.borel_gysin_global.api
import HodgeAtoms.Nodes.def.iritani.borel_stage_res_injective_low
import HodgeAtoms.Nodes.def.iritani.borel_global_gysin_res_exact
import HodgeAtoms.Nodes.def.iritani.borel_gysin_lambda_injective
import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.hat_surjective.loop_degree
import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.slot_smul

public section

namespace HodgeAtoms

/-- Compatible Lefschetz operators on ordinary and Borel cohomology force
regularity of the weight-one parameter on the entire direct sum. -/
theorem borelLambda_injective_of_lefschetz (Z : Type) [TopologicalSpace Z]
    [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (δ : OrdinaryCohomologyRing Z ℂ →ₗ[ℂ] BorelCohomologyRing Z ℂ)
    (hdeg : ∀ (k : ℕ) (x : OrdinaryCohomologyRing Z ℂ), (∀ i, i ≠ k → x i = 0) →
      ∀ i, i + 1 ≠ k → δ x i = 0)
    (hkerLam : ∀ (k : ℕ) (u : BorelCohomologyRing Z ℂ), (∀ i, i ≠ k → u i = 0) →
      (borelLambda Z ℂ * u = 0 ↔ ∃ x : OrdinaryCohomologyRing Z ℂ,
        (∀ i, i ≠ k + 1 → x i = 0) ∧ δ x = u))
    (hkerDel : ∀ (k : ℕ) (x : OrdinaryCohomologyRing Z ℂ), (∀ i, i ≠ k → x i = 0) →
      (δ x = 0 ↔ ∃ u : BorelCohomologyRing Z ℂ,
        (∀ i, i ≠ k → u i = 0) ∧ borelGlobalRes Z u = x))
    (LT : Module.End ℂ (BorelCohomologyRing Z ℂ))
    (L : Module.End ℂ (OrdinaryCohomologyRing Z ℂ))
    (s : ℂ) (hs : s = 1 ∨ s = -1)
    (hT : ∀ (k : ℤ) (x : BorelCohomologyRing Z ℂ), (∀ j : ℕ, (j : ℤ) ≠ k → x j = 0) →
      ∀ j : ℕ, (j : ℤ) ≠ k + 2 → (LT x) j = 0)
    (hL : ∀ (k : ℤ) (x : OrdinaryCohomologyRing Z ℂ), (∀ j : ℕ, (j : ℤ) ≠ k → x j = 0) →
      ∀ j : ℕ, (j : ℤ) ≠ k + 2 → (L x) j = 0)
    (hc : ∀ x, LT (borelLambda Z ℂ * x) = borelLambda Z ℂ * LT x)
    (hr : ∀ x, borelGlobalRes Z (LT x) = L (borelGlobalRes Z x))
    (hd : ∀ x, δ (L x) = s • LT (δ x))
    (n : ℕ)
    (htop : ∀ (x : OrdinaryCohomologyRing Z ℂ) j, 2 * n < j → x j = 0)
    (hl : ∀ j : ℕ, (j : ℤ) ≤ n → ∀ x : OrdinaryCohomologyRing Z ℂ,
      (∀ i : ℕ, (i : ℤ) ≠ (n : ℤ) + j → x i = 0) →
      ∃! y : OrdinaryCohomologyRing Z ℂ,
        (∀ i : ℕ, (i : ℤ) ≠ (n : ℤ) - j → y i = 0) ∧ (L ^ j) y = x) :
    Function.Injective (fun x : BorelCohomologyRing Z ℂ => borelLambda Z ℂ * x) := by
  let A := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)
  let O := fun k : ℕ =>
    ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)
  let B := borelIntegerDegree (R := ℂ) Z
  let D : ℤ → Submodule ℂ (OrdinaryCohomologyRing Z ℂ) := fun k =>
    { carrier := {x | ∀ j : ℕ, (j : ℤ) ≠ k → x j = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {x y} hx hy j hj => by
        rw [DirectSum.add_apply, hx j hj, hy j hj, add_zero]
      smul_mem' := fun c x hx j hj => by
        rw [DirectSum.smul_apply, hx j hj, smul_zero] }
  have bm (k : ℤ) (x : BorelCohomologyRing Z ℂ) :
      x ∈ B k ↔ ∀ j : ℕ, (j : ℤ) ≠ k → x j = 0 :=
    mem_borelIntegerDegree_iff Z k x
  have dm (k : ℤ) (x : OrdinaryCohomologyRing Z ℂ) :
      x ∈ D k ↔ ∀ j : ℕ, (j : ℤ) ≠ k → x j = 0 := Iff.rfl
  have bn (k : ℕ) (x : BorelCohomologyRing Z ℂ) :
      x ∈ B k ↔ ∀ j, j ≠ k → x j = 0 := by simp only [bm, ne_eq, Nat.cast_inj]
  have dn (k : ℕ) (x : OrdinaryCohomologyRing Z ℂ) :
      x ∈ D k ↔ ∀ j, j ≠ k → x j = 0 := by simp only [dm, ne_eq, Nat.cast_inj]
  have bz (k : ℤ) (hk : k < 0) (x) (hx : x ∈ B k) : x = 0 :=
    DirectSum.ext fun j => (bm k x).mp hx j (by omega)
  have dz (k : ℤ) (hk : k < 0) (x) (hx : x ∈ D k) : x = 0 :=
    DirectSum.ext fun j => (dm k x).mp hx j (by omega)
  have singleForm (V : ℕ → Type) [∀ j, AddCommGroup (V j)] (k : ℕ) (x : DirectSum ℕ V)
      (hx : ∀ j, j ≠ k → x j = 0) : x = DirectSum.of V k (x k) := by
    apply DirectSum.ext
    intro j
    by_cases hj : j = k
    · subst j
      rw [DirectSum.of_eq_same]
    rw [hx j hj, DirectSum.of_eq_of_ne (β := V) k j _ hj]
  have shift (k : ℕ) (x : BorelCohomologyRing Z ℂ) (hx : x ∈ B k) :
      borelLambda Z ℂ * x ∈ B (↑k + 2) := by
    obtain ⟨v, hv⟩ := borelLambda_pow_mul_component Z x k ((bn k x).mp hx) 1
    rw [pow_one] at hv
    rw [hv]
    exact (bm _ _).mpr fun j hj => DirectSum.of_eq_of_ne (β := A) (k + 2) j v (by omega)
  have reg : ∀ k : ℤ, ∀ x ∈ B k, borelLambda Z ℂ * x = 0 → x = 0 := by
    refine borelGysinLambda_injective B D (LinearMap.mulLeft ℂ (borelLambda Z ℂ))
      (borelGlobalRes Z) δ LT L s ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      hc hr hd hs n bz dz ?_ (fun j hj x hx => hl j hj x ((dm _ _).mp hx))
    · intro k x hx
      by_cases hk : k < 0
      · rw [bz k hk x hx, map_zero]
        exact Submodule.zero_mem _
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℤ) = k := ⟨k.toNat, by omega⟩
      exact shift m x hx
    · intro k x hx
      by_cases hk : k < 0
      · rw [bz k hk x hx, map_zero]
        exact Submodule.zero_mem _
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℤ) = k := ⟨k.toNat, by omega⟩
      rw [singleForm A m x ((bn m x).mp hx), borelGlobalRes_of]
      exact (dn _ _).mpr fun j hj => DirectSum.of_eq_of_ne (β := O) m j _ hj
    · intro k x hx
      by_cases hk : k < 0
      · rw [dz k hk x hx, map_zero]
        exact Submodule.zero_mem _
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℤ) = k := ⟨k.toNat, by omega⟩
      exact (bm _ _).mpr fun i hi => hdeg m x ((dn _ _).mp hx) i (by omega)
    · exact fun {k x} hx => (bm _ _).mpr (hT k x ((bm _ _).mp hx))
    · exact fun {k x} hx => (dm _ _).mpr (hL k x ((dm _ _).mp hx))
    · intro k x hx
      by_cases hk : k < 0
      · rw [bz k hk x hx]
        exact iff_of_true (map_zero _) ⟨0, Submodule.zero_mem _, map_zero _⟩
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℤ) = k := ⟨k.toNat, by omega⟩
      by_cases hm : m < 2
      · constructor
        · intro he
          have hx' := singleForm A m x ((bn m x).mp hx)
          rw [hx', borelGlobalRes_of] at he
          have hz : borelStageRes Z m m (x m) = 0 :=
            DirectSum.of_injective (β := O) m (he.trans (map_zero (DirectSum.of O m)).symm)
          have h0 : x m = 0 := borelStageRes_injective_low Z m m hm (by omega)
            (hz.trans (map_zero (borelStageRes Z m m)).symm)
          exact ⟨0, Submodule.zero_mem _, (map_zero _).trans
            (hx'.trans ((congrArg (DirectSum.of A m) h0).trans (map_zero _))).symm⟩
        · rintro ⟨v, hv, rfl⟩
          rw [bz _ (by omega) v hv, map_zero, map_zero]
      obtain ⟨p, rfl⟩ : ∃ p : ℕ, m = p + 2 := ⟨m - 2, by omega⟩
      rw [show ((↑(p + 2 : ℕ) : ℤ) - 2) = ↑p by omega]
      simp only [bn, LinearMap.mulLeft_apply]
      exact borelGlobalGysinResExact Z p x ((bn _ _).mp hx)
    · intro k x hx
      by_cases hk : k < 0
      · rw [bz k hk x hx]
        exact iff_of_true (map_zero _) ⟨0, Submodule.zero_mem _, map_zero _⟩
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℤ) = k := ⟨k.toNat, by omega⟩
      rw [show (↑m : ℤ) + 1 = ↑(m + 1 : ℕ) by omega]
      simp only [dn, LinearMap.mulLeft_apply]
      exact hkerLam m x ((bn _ _).mp hx)
    · intro k x hx
      by_cases hk : k < 0
      · rw [dz k hk x hx]
        exact iff_of_true (map_zero _) ⟨0, Submodule.zero_mem _, map_zero _⟩
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℤ) = k := ⟨k.toNat, by omega⟩
      simp only [bn]
      exact hkerDel m x ((dn _ _).mp hx)
    · intro k hk x hx
      apply DirectSum.ext
      intro j
      by_cases hj : (j : ℤ) = k
      · exact htop x j (by omega)
      exact (dm k x).mp hx j hj
  have ker (x : BorelCohomologyRing Z ℂ) (hx : borelLambda Z ℂ * x = 0) : x = 0 := by
    apply DirectSum.ext
    intro m
    let v := DirectSum.of A m (x m)
    have hv : v ∈ B m := (bn _ _).mpr fun j hj => DirectSum.of_eq_of_ne (β := A) m j _ hj
    have hzero : borelLambda Z ℂ * v = 0 := by
      apply DirectSum.ext
      intro j
      by_cases hj : j = 2 + m
      · subst j
        exact (borelLambda_mul_apply_two_add Z x m).symm.trans
          (congrArg (fun y : BorelCohomologyRing Z ℂ => y (2 + m)) hx)
      exact (bm _ _).mp (shift m v hv) j (by omega)
    exact (DirectSum.of_eq_same (β := A) m (x m)).symm.trans
      (congrArg (fun y : BorelCohomologyRing Z ℂ => y m) (reg m v hv hzero))
  intro x y h
  exact sub_eq_zero.mp (ker (x - y) ((mul_sub _ _ _).trans (sub_eq_zero.mpr h)))

end HodgeAtoms
