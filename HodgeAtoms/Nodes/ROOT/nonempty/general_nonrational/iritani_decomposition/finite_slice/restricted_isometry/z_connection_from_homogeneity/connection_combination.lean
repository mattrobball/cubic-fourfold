module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_z_connection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.operator_values.api

public section

open CategoryTheory
open scoped TensorProduct BigOperators DirectSum

namespace HodgeAtoms

/-- On a section whose coordinates satisfy the Euler identity, the pulled back `z`-connection is
multiplication by `z` with a scalar, minus the divisor direction of a class that maps to `c₁`,
minus the bulk directions with the Euler weights. -/
theorem pullbackZConnection_eq_combination
    {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {J : Type} [Fintype J] (T : AlgCat.{0} ℂ) [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] (d : {k : ℕ // 0 < k} → ℕ)
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (dim : ℕ) (c₁ : ⨁ n, V n) (basis : J → ⨁ n, V n) (deg : J → ℕ) (u : J → T)
    (star : (T ⊗[ℂ] (⨁ n, V n)) →+ (T ⊗[ℂ] (⨁ n, V n)) →+ (T ⊗[ℂ] (⨁ n, V n)))
    {Ξ : Type} (κ : Ξ → ⨁ n, V n) (χ : Ξ → C →+ ℂ) (w : Ξ → ℂ) (ξ : Ξ)
    {K : Type} [Fintype K] (e : K → {k : ℕ // 0 < k}) (x : J → T) (W : ℂ)
    (hbasis : ∀ l, ∃ v, basis l = DirectSum.of V (deg l) v)
    (hstar : ∀ (t : T) f g, star (t • f) g = t • star f g)
    (hz : ∀ t : T, z * t = t * z) (hκ : κ ξ = c₁) (hu0 : ∀ l, ops.zEuler (u l) = 0)
    (hu : ∀ l, ops.curveDerivation (χ ξ) (w ξ) (u l) +
      ∑ α, (1 - (d (e α) : ℂ) / 2) • (b (e α) * ops.bulkDerivative (e α) (u l)) =
        (1 - (deg l : ℂ) / 2) • u l)
    (hx : ∀ l, ops.zEuler (x l) + ops.curveDerivation (χ ξ) (w ξ) (x l) +
      ∑ α, (1 - (d (e α) : ℂ) / 2) • (b (e α) * ops.bulkDerivative (e α) (x l)) =
        ((W - (deg l : ℂ)) / 2) • x l) :
    let f : (⨁ n, V n) ⊗[ℂ] T := ∑ l, basis l ⊗ₜ[ℂ] x l
    let mul (t : T) := LinearMap.lTensor (⨁ n, V n) (LinearMap.mulLeft ℂ t)
    let pull := parameterPullbackOperators T d ops basis u star κ χ w
    pullbackZConnection T d ops dim c₁ basis deg u star f =
      ((W - (dim : ℂ)) / 2) • mul z f - pull.2 ξ f -
        ∑ α, (1 - (d (e α) : ℂ) / 2) • mul (b (e α)) (pull.1 (e α) f) := by
  classical
  dsimp only
  set f : (⨁ n, V n) ⊗[ℂ] T := ∑ l, basis l ⊗ₜ[ℂ] x l with hf
  let H := ⨁ n, V n
  let S : H ⊗[ℂ] T ≃ₗ[ℂ] T ⊗[ℂ] H := TensorProduct.comm ℂ H T
  let uVec : H ⊗[ℂ] T := ∑ l, basis l ⊗ₜ[ℂ] u l
  let X0 : H ⊗[ℂ] T := κ ξ ⊗ₜ[ℂ] (1 : T) +
    LinearMap.lTensor H (ops.curveDerivation (χ ξ) (w ξ)) uVec
  let B0 : K → H ⊗[ℂ] T := fun α =>
    TensorProduct.map ((LinearMap.id : H →ₗ[ℂ] H)) (LinearMap.mulLeft ℂ (b (e α)))
      (LinearMap.lTensor H (ops.bulkDerivative (e α)) uVec)

  -- The parameter vector is killed by `z d/dz`, so the chain-rule star term vanishes.
  have h_uVec_E : LinearMap.lTensor H ops.zEuler uVec = 0 := by
    dsimp only [uVec]
    rw [map_sum]
    exact Finset.sum_eq_zero fun l _ => by
      rw [LinearMap.lTensor_tmul, hu0 l, TensorProduct.tmul_zero]
  have h_star0 :
      S.symm (star (S (LinearMap.lTensor H ops.zEuler uVec)) (S f)) = 0 := by
    rw [h_uVec_E]
    simp

  -- Expansion of the Euler parameter vector.
  have h_uVec_D :
      LinearMap.lTensor H (ops.curveDerivation (χ ξ) (w ξ)) uVec =
        ∑ l, basis l ⊗ₜ[ℂ] (ops.curveDerivation (χ ξ) (w ξ) (u l)) := by
    dsimp only [uVec]
    simp only [map_sum, LinearMap.lTensor_tmul]
  have h_uVec_bulk (α : K) :
      TensorProduct.map ((LinearMap.id : H →ₗ[ℂ] H)) (LinearMap.mulLeft ℂ (b (e α)))
        (LinearMap.lTensor H (ops.bulkDerivative (e α)) uVec) =
        ∑ l, basis l ⊗ₜ[ℂ] (b (e α) * ops.bulkDerivative (e α) (u l)) := by
    dsimp only [uVec]
    simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.mulLeft_apply]
  have h_euler :
      pullbackEulerField T c₁ basis deg u =
        X0 + ∑ α, (1 - (d (e α) : ℂ) / 2) • B0 α := by
    dsimp only [X0, B0]
    rw [pullbackEulerField_def, hκ]
    have hBsum :
        ∑ α, (1 - (d (e α) : ℂ) / 2) •
          TensorProduct.map ((LinearMap.id : H →ₗ[ℂ] H)) (LinearMap.mulLeft ℂ (b (e α)))
            (LinearMap.lTensor H (ops.bulkDerivative (e α)) uVec) =
        ∑ α, (1 - (d (e α) : ℂ) / 2) •
          ∑ l, basis l ⊗ₜ[ℂ]
            (b (e α) * ops.bulkDerivative (e α) (u l)) := by
      apply Finset.sum_congr rfl
      intro α _
      rw [h_uVec_bulk α]
    rw [h_uVec_D, hBsum]
    calc
      c₁ ⊗ₜ[ℂ] (1 : T) + ∑ l, basis l ⊗ₜ[ℂ] ((1 - (deg l : ℂ) / 2) • u l)
          = c₁ ⊗ₜ[ℂ] (1 : T) +
              ∑ l, basis l ⊗ₜ[ℂ]
                (ops.curveDerivation (χ ξ) (w ξ) (u l) +
                  ∑ α, (1 - (d (e α) : ℂ) / 2) •
                    (b (e α) * ops.bulkDerivative (e α) (u l))) := by
            congr 1
            apply Finset.sum_congr rfl
            intro l _
            rw [hu l]
      _ = (c₁ ⊗ₜ[ℂ] (1 : T) +
              ∑ l, basis l ⊗ₜ[ℂ] (ops.curveDerivation (χ ξ) (w ξ) (u l))) +
            ∑ l, basis l ⊗ₜ[ℂ]
              (∑ α, (1 - (d (e α) : ℂ) / 2) •
                (b (e α) * ops.bulkDerivative (e α) (u l))) := by
            have hsplit : ∀ (A B : J → T),
                (∑ l, basis l ⊗ₜ[ℂ] (A l + B l)) =
                  ∑ l, basis l ⊗ₜ[ℂ] A l + ∑ l, basis l ⊗ₜ[ℂ] B l := by
              intro A B
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro l _
              rw [TensorProduct.tmul_add]
            rw [hsplit (fun l => ops.curveDerivation (χ ξ) (w ξ) (u l))
                (fun l => ∑ α, (1 - (d (e α) : ℂ) / 2) •
                  (b (e α) * ops.bulkDerivative (e α) (u l)))]
            rw [add_assoc]
      _ = (c₁ ⊗ₜ[ℂ] (1 : T) +
              ∑ l, basis l ⊗ₜ[ℂ] (ops.curveDerivation (χ ξ) (w ξ) (u l))) +
            ∑ α, (1 - (d (e α) : ℂ) / 2) •
              ∑ l, basis l ⊗ₜ[ℂ]
                (b (e α) * ops.bulkDerivative (e α) (u l)) := by
            congr 1
            calc
              ∑ l, basis l ⊗ₜ[ℂ]
                  (∑ α, (1 - (d (e α) : ℂ) / 2) •
                    (b (e α) * ops.bulkDerivative (e α) (u l)))
                  = ∑ l, ∑ α, basis l ⊗ₜ[ℂ]
                      ((1 - (d (e α) : ℂ) / 2) •
                        (b (e α) * ops.bulkDerivative (e α) (u l))) := by
                    apply Finset.sum_congr rfl
                    intro l _
                    rw [TensorProduct.tmul_sum]
              _ = ∑ l, ∑ α, (1 - (d (e α) : ℂ) / 2) •
                      (basis l ⊗ₜ[ℂ]
                        (b (e α) * ops.bulkDerivative (e α) (u l))) := by
                    apply Finset.sum_congr rfl
                    intro l _
                    apply Finset.sum_congr rfl
                    intro α _
                    rw [← TensorProduct.tmul_smul]
              _ = ∑ α, ∑ l, (1 - (d (e α) : ℂ) / 2) •
                      (basis l ⊗ₜ[ℂ]
                        (b (e α) * ops.bulkDerivative (e α) (u l))) := Finset.sum_comm
              _ = ∑ α, (1 - (d (e α) : ℂ) / 2) •
                      ∑ l, basis l ⊗ₜ[ℂ]
                        (b (e α) * ops.bulkDerivative (e α) (u l)) := by
                    apply Finset.sum_congr rfl
                    intro α _
                    rw [← Finset.smul_sum]

  -- Multiplicativity and additivity of the star term in its first argument.
  have hsmul_eq : ∀ (c : ℂ) (Y : T ⊗[ℂ] H),
      (algebraMap ℂ T c) • Y = c • Y := fun c Y =>
    algebraMap_smul_tensorProduct T c Y
  have h_star_add : ∀ X Y : H ⊗[ℂ] T,
      S.symm (star (S (X + Y)) (S f)) =
        S.symm (star (S X) (S f)) + S.symm (star (S Y) (S f)) := by
    intro X Y
    simp only [map_add, AddMonoidHom.add_apply]
  have h_star_smul (c : ℂ) (X : H ⊗[ℂ] T) :
      S.symm (star (S (c • X)) (S f)) = c • S.symm (star (S X) (S f)) := by
    have hc : S (c • X) = (algebraMap ℂ T c) • S X := by
      rw [S.map_smul, ← hsmul_eq c (S X)]
    rw [hc, hstar (algebraMap ℂ T c) (S X) (S f), hsmul_eq c (star (S X) (S f)),
      S.symm.map_smul]
  let Φ : (H ⊗[ℂ] T) →+ (H ⊗[ℂ] T) :=
    { toFun := fun X => S.symm (star (S X) (S f))
      map_zero' := by simp
      map_add' := h_star_add }
  have h_star_sum (g : K → H ⊗[ℂ] T) :
      S.symm (star (S (∑ α, g α)) (S f)) =
        ∑ α, S.symm (star (S (g α)) (S f)) := by
    exact map_sum Φ g Finset.univ
  have h_star_euler :
      S.symm (star (S (pullbackEulerField T c₁ basis deg u)) (S f)) =
        S.symm (star (S X0) (S f)) +
          ∑ α, (1 - (d (e α) : ℂ) / 2) • S.symm (star (S (B0 α)) (S f)) := by
    rw [h_euler]
    rw [h_star_add X0 (∑ α, (1 - (d (e α) : ℂ) / 2) • B0 α)]
    rw [h_star_sum (fun α => (1 - (d (e α) : ℂ) / 2) • B0 α)]
    congr 1
    apply Finset.sum_congr rfl
    intro α _
    exact h_star_smul (1 - (d (e α) : ℂ) / 2) (B0 α)

  -- Expansion of the pulled back `z`-connection and the pulled back operators.
  have hL_expand :
      pullbackZConnection T d ops dim c₁ basis deg u star f =
        LinearMap.lTensor H (LinearMap.mulLeft ℂ z ∘ₗ ops.zEuler) f +
          TensorProduct.map
            (DirectSum.toModule ℂ ℕ H
              (fun n => ((n : ℂ) / 2 - (dim : ℂ) / 2) • DirectSum.lof ℂ ℕ V n))
            (LinearMap.mulLeft ℂ z) f -
          S.symm (star (S (pullbackEulerField T c₁ basis deg u)) (S f)) +
          S.symm (star (S (LinearMap.lTensor H ops.zEuler uVec)) (S f)) := by
    simpa only [S, uVec, H] using
      pullbackZConnection_apply T d ops dim c₁ basis deg u star f
  have h_curve_expand :
      (parameterPullbackOperators T d ops basis u star κ χ w).2 ξ f =
        LinearMap.lTensor H (LinearMap.mulLeft ℂ z ∘ₗ ops.curveDerivation (χ ξ) (w ξ)) f +
          S.symm (star (S X0) (S f)) := by
    dsimp only [X0]
    simpa only [S, H, uVec] using
      parameterPullbackOperators_curve_apply T d ops basis u star κ χ w ξ f
  have h_bulk_expand (α : K) :
      (parameterPullbackOperators T d ops basis u star κ χ w).1 (e α) f =
        LinearMap.lTensor H (LinearMap.mulLeft ℂ z ∘ₗ ops.bulkDerivative (e α)) f +
          S.symm (star (S (LinearMap.lTensor H (ops.bulkDerivative (e α)) uVec)) (S f)) := by
    simpa only [S, H, uVec] using
      parameterPullbackOperators_bulk_apply T d ops basis u star κ χ w (e α) f
  have h_bulk_star (α : K) :
      LinearMap.lTensor H (LinearMap.mulLeft ℂ (b (e α)))
          (S.symm (star (S (LinearMap.lTensor H (ops.bulkDerivative (e α)) uVec)) (S f))) =
        S.symm (star (S (B0 α)) (S f)) := by
    dsimp only [B0]
    simpa only [S, H] using
      lTensor_mulLeft_starU T star hstar (b (e α))
        (LinearMap.lTensor H (ops.bulkDerivative (e α)) uVec) f
  have h_RHS_sum :
      ∑ α, (1 - (d (e α) : ℂ) / 2) •
        LinearMap.lTensor H (LinearMap.mulLeft ℂ (b (e α)))
          ((parameterPullbackOperators T d ops basis u star κ χ w).1 (e α) f) =
      ∑ α, (1 - (d (e α) : ℂ) / 2) •
        (LinearMap.lTensor H (LinearMap.mulLeft ℂ (b (e α)))
            (LinearMap.lTensor H (LinearMap.mulLeft ℂ z ∘ₗ ops.bulkDerivative (e α)) f) +
          S.symm (star (S (B0 α)) (S f))) := by
    apply Finset.sum_congr rfl
    intro α _
    rw [h_bulk_expand α, map_add, h_bulk_star α]

  -- Derivative part: compare coefficients on the basis sections.
  have h_lTensor_E :
      LinearMap.lTensor H (LinearMap.mulLeft ℂ z ∘ₗ ops.zEuler) f =
        ∑ l, basis l ⊗ₜ[ℂ] (z * ops.zEuler (x l)) := by
    rw [hf]
    simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.comp_apply,
      LinearMap.mulLeft_apply]
  have h_lTensor_z :
      LinearMap.lTensor H (LinearMap.mulLeft ℂ z) f =
        ∑ l, basis l ⊗ₜ[ℂ] (z * x l) := by
    rw [hf]
    simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply]
  have h_lTensor_D :
      LinearMap.lTensor H
          (LinearMap.mulLeft ℂ z ∘ₗ ops.curveDerivation (χ ξ) (w ξ)) f =
        ∑ l, basis l ⊗ₜ[ℂ]
          (z * ops.curveDerivation (χ ξ) (w ξ) (x l)) := by
    rw [hf]
    simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.comp_apply,
      LinearMap.mulLeft_apply]
  have h_lTensor_bulk (α : K) :
      LinearMap.lTensor H (LinearMap.mulLeft ℂ (b (e α)))
        (LinearMap.lTensor H
          (LinearMap.mulLeft ℂ z ∘ₗ ops.bulkDerivative (e α)) f) =
        ∑ l, basis l ⊗ₜ[ℂ]
          (b (e α) * (z * ops.bulkDerivative (e α) (x l))) := by
    rw [hf]
    simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.comp_apply,
      LinearMap.mulLeft_apply]
  have h_mu (l : J) :
      DirectSum.toModule ℂ ℕ H
        (fun n => ((n : ℂ) / 2 - (dim : ℂ) / 2) • DirectSum.lof ℂ ℕ V n)
        (basis l) =
      ((deg l : ℂ) / 2 - (dim : ℂ) / 2) • basis l := by
    obtain ⟨v, hv⟩ := hbasis l
    rw [hv]
    change DirectSum.toModule ℂ ℕ H
        (fun n => ((n : ℂ) / 2 - (dim : ℂ) / 2) • DirectSum.lof ℂ ℕ V n)
        (DirectSum.lof ℂ ℕ V (deg l) v) =
      ((deg l : ℂ) / 2 - (dim : ℂ) / 2) • DirectSum.of V (deg l) v
    rw [DirectSum.toModule_lof]
    simp only [LinearMap.smul_apply, DirectSum.lof_eq_of]
  have h_map_mu :
      TensorProduct.map
          (DirectSum.toModule ℂ ℕ H
            (fun n => ((n : ℂ) / 2 - (dim : ℂ) / 2) • DirectSum.lof ℂ ℕ V n))
          (LinearMap.mulLeft ℂ z) f =
        ∑ l, basis l ⊗ₜ[ℂ]
          (((deg l : ℂ) / 2 - (dim : ℂ) / 2) • (z * x l)) := by
    rw [hf]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.mulLeft_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [h_mu l, TensorProduct.smul_tmul]
  have h_coeff (l : J) :
      z * ops.zEuler (x l) +
          (((deg l : ℂ) / 2 - (dim : ℂ) / 2) • (z * x l)) =
        ((W - (dim : ℂ)) / 2) • (z * x l) -
          z * ops.curveDerivation (χ ξ) (w ξ) (x l) -
          ∑ α, (1 - (d (e α) : ℂ) / 2) •
            (b (e α) * (z * ops.bulkDerivative (e α) (x l))) := by
    have hz_sum :
        z * (∑ α, (1 - (d (e α) : ℂ) / 2) •
            (b (e α) * ops.bulkDerivative (e α) (x l))) =
          ∑ α, (1 - (d (e α) : ℂ) / 2) •
            (b (e α) * (z * ops.bulkDerivative (e α) (x l))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro α _
      rw [Algebra.mul_smul_comm]
      congr 1
      rw [← mul_assoc, hz (b (e α)), mul_assoc]
    have hmul_hx :
        z * ops.zEuler (x l) + z * ops.curveDerivation (χ ξ) (w ξ) (x l) +
            ∑ α, (1 - (d (e α) : ℂ) / 2) •
              (b (e α) * (z * ops.bulkDerivative (e α) (x l))) =
          ((W - (deg l : ℂ)) / 2) • (z * x l) := by
      calc
        z * ops.zEuler (x l) + z * ops.curveDerivation (χ ξ) (w ξ) (x l) +
            ∑ α, (1 - (d (e α) : ℂ) / 2) •
              (b (e α) * (z * ops.bulkDerivative (e α) (x l)))
            = z * (ops.zEuler (x l) + ops.curveDerivation (χ ξ) (w ξ) (x l) +
                ∑ α, (1 - (d (e α) : ℂ) / 2) •
                  (b (e α) * ops.bulkDerivative (e α) (x l))) := by
              rw [mul_add, mul_add, hz_sum]
        _ = z * (((W - (deg l : ℂ)) / 2) • x l) := by rw [hx l]
        _ = ((W - (deg l : ℂ)) / 2) • (z * x l) := by
              rw [Algebra.mul_smul_comm]
    have h1 :
        z * ops.zEuler (x l) =
          ((W - (deg l : ℂ)) / 2) • (z * x l) -
            (z * ops.curveDerivation (χ ξ) (w ξ) (x l) +
              ∑ α, (1 - (d (e α) : ℂ) / 2) •
                (b (e α) * (z * ops.bulkDerivative (e α) (x l)))) := by
      rw [← hmul_hx]
      abel
    have hD' :
        ((W - (dim : ℂ)) / 2) • (z * x l) =
          ((W - (deg l : ℂ)) / 2) • (z * x l) +
            (((deg l : ℂ) / 2 - (dim : ℂ) / 2) • (z * x l)) := by
      rw [← add_smul]
      congr 1
      ring_nf
    calc
      z * ops.zEuler (x l) +
            (((deg l : ℂ) / 2 - (dim : ℂ) / 2) • (z * x l))
          = (((W - (deg l : ℂ)) / 2) • (z * x l) -
                (z * ops.curveDerivation (χ ξ) (w ξ) (x l) +
                  ∑ α, (1 - (d (e α) : ℂ) / 2) •
                    (b (e α) * (z * ops.bulkDerivative (e α) (x l))))) +
              (((deg l : ℂ) / 2 - (dim : ℂ) / 2) • (z * x l)) := by
            rw [h1]
      _ = (((W - (deg l : ℂ)) / 2) • (z * x l) +
              (((deg l : ℂ) / 2 - (dim : ℂ) / 2) • (z * x l))) -
            (z * ops.curveDerivation (χ ξ) (w ξ) (x l) +
              ∑ α, (1 - (d (e α) : ℂ) / 2) •
                (b (e α) * (z * ops.bulkDerivative (e α) (x l)))) := by
            abel
      _ = ((W - (dim : ℂ)) / 2) • (z * x l) -
            (z * ops.curveDerivation (χ ξ) (w ξ) (x l) +
              ∑ α, (1 - (d (e α) : ℂ) / 2) •
                (b (e α) * (z * ops.bulkDerivative (e α) (x l)))) := by
            rw [← hD']
      _ = ((W - (dim : ℂ)) / 2) • (z * x l) -
            z * ops.curveDerivation (χ ξ) (w ξ) (x l) -
            ∑ α, (1 - (d (e α) : ℂ) / 2) •
              (b (e α) * (z * ops.bulkDerivative (e α) (x l))) := by
            abel
  have h_XL :
      LinearMap.lTensor H (LinearMap.mulLeft ℂ z ∘ₗ ops.zEuler) f +
        TensorProduct.map
          (DirectSum.toModule ℂ ℕ H
            (fun n => ((n : ℂ) / 2 - (dim : ℂ) / 2) • DirectSum.lof ℂ ℕ V n))
          (LinearMap.mulLeft ℂ z) f =
      ∑ l, basis l ⊗ₜ[ℂ]
        (z * ops.zEuler (x l) +
          (((deg l : ℂ) / 2 - (dim : ℂ) / 2) • (z * x l))) := by
    rw [h_lTensor_E, h_map_mu, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [← TensorProduct.tmul_add]
  have h_bulk_sum :
      ∑ α, (1 - (d (e α) : ℂ) / 2) •
        LinearMap.lTensor H (LinearMap.mulLeft ℂ (b (e α)))
          (LinearMap.lTensor H
            (LinearMap.mulLeft ℂ z ∘ₗ ops.bulkDerivative (e α)) f) =
      ∑ l, basis l ⊗ₜ[ℂ]
        (∑ α, (1 - (d (e α) : ℂ) / 2) •
          (b (e α) * (z * ops.bulkDerivative (e α) (x l)))) := by
    calc
      ∑ α, (1 - (d (e α) : ℂ) / 2) •
          LinearMap.lTensor H (LinearMap.mulLeft ℂ (b (e α)))
            (LinearMap.lTensor H
              (LinearMap.mulLeft ℂ z ∘ₗ ops.bulkDerivative (e α)) f)
          = ∑ α, (1 - (d (e α) : ℂ) / 2) •
              ∑ l, basis l ⊗ₜ[ℂ]
                (b (e α) * (z * ops.bulkDerivative (e α) (x l))) := by
            apply Finset.sum_congr rfl
            intro α _
            rw [h_lTensor_bulk α]
      _ = ∑ α, ∑ l, (1 - (d (e α) : ℂ) / 2) •
              (basis l ⊗ₜ[ℂ]
                (b (e α) * (z * ops.bulkDerivative (e α) (x l)))) := by
            apply Finset.sum_congr rfl
            intro α _
            rw [Finset.smul_sum]
      _ = ∑ α, ∑ l, basis l ⊗ₜ[ℂ]
              ((1 - (d (e α) : ℂ) / 2) •
                (b (e α) * (z * ops.bulkDerivative (e α) (x l)))) := by
            apply Finset.sum_congr rfl
            intro α _
            apply Finset.sum_congr rfl
            intro l _
            rw [← TensorProduct.tmul_smul]
      _ = ∑ l, ∑ α, basis l ⊗ₜ[ℂ]
              ((1 - (d (e α) : ℂ) / 2) •
                (b (e α) * (z * ops.bulkDerivative (e α) (x l)))) := Finset.sum_comm
      _ = ∑ l, basis l ⊗ₜ[ℂ]
              (∑ α, (1 - (d (e α) : ℂ) / 2) •
                (b (e α) * (z * ops.bulkDerivative (e α) (x l)))) := by
            apply Finset.sum_congr rfl
            intro l _
            rw [← TensorProduct.tmul_sum]
  have h_XR :
      ((W - (dim : ℂ)) / 2) • LinearMap.lTensor H (LinearMap.mulLeft ℂ z) f -
        LinearMap.lTensor H
            (LinearMap.mulLeft ℂ z ∘ₗ ops.curveDerivation (χ ξ) (w ξ)) f -
        ∑ α, (1 - (d (e α) : ℂ) / 2) •
          LinearMap.lTensor H (LinearMap.mulLeft ℂ (b (e α)))
            (LinearMap.lTensor H
              (LinearMap.mulLeft ℂ z ∘ₗ ops.bulkDerivative (e α)) f) =
      ∑ l, basis l ⊗ₜ[ℂ]
        ((((W - (dim : ℂ)) / 2) • (z * x l)) -
          z * ops.curveDerivation (χ ξ) (w ξ) (x l) -
          ∑ α, (1 - (d (e α) : ℂ) / 2) •
            (b (e α) * (z * ops.bulkDerivative (e α) (x l)))) := by
    rw [h_lTensor_z, h_lTensor_D, h_bulk_sum, Finset.smul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_sub]
  have h_X :
      LinearMap.lTensor H (LinearMap.mulLeft ℂ z ∘ₗ ops.zEuler) f +
        TensorProduct.map
          (DirectSum.toModule ℂ ℕ H
            (fun n => ((n : ℂ) / 2 - (dim : ℂ) / 2) • DirectSum.lof ℂ ℕ V n))
          (LinearMap.mulLeft ℂ z) f =
      ((W - (dim : ℂ)) / 2) • LinearMap.lTensor H (LinearMap.mulLeft ℂ z) f -
        LinearMap.lTensor H
            (LinearMap.mulLeft ℂ z ∘ₗ ops.curveDerivation (χ ξ) (w ξ)) f -
        ∑ α, (1 - (d (e α) : ℂ) / 2) •
          LinearMap.lTensor H (LinearMap.mulLeft ℂ (b (e α)))
            (LinearMap.lTensor H
              (LinearMap.mulLeft ℂ z ∘ₗ ops.bulkDerivative (e α)) f) := by
    rw [h_XL, h_XR]
    apply Finset.sum_congr rfl
    intro l _
    rw [h_coeff l]

  -- Assembly.
  rw [hL_expand, h_curve_expand, h_RHS_sum, h_star0, add_zero]
  have hdist :
      ∑ α, (1 - (d (e α) : ℂ) / 2) •
        (LinearMap.lTensor H (LinearMap.mulLeft ℂ (b (e α)))
            (LinearMap.lTensor H
              (LinearMap.mulLeft ℂ z ∘ₗ ops.bulkDerivative (e α)) f) +
          S.symm (star (S (B0 α)) (S f))) =
      (∑ α, (1 - (d (e α) : ℂ) / 2) •
          LinearMap.lTensor H (LinearMap.mulLeft ℂ (b (e α)))
            (LinearMap.lTensor H
              (LinearMap.mulLeft ℂ z ∘ₗ ops.bulkDerivative (e α)) f)) +
        ∑ α, (1 - (d (e α) : ℂ) / 2) •
          S.symm (star (S (B0 α)) (S f)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro α _
    rw [smul_add]
  rw [hdist, h_star_euler, h_X]
  abel

end HodgeAtoms
