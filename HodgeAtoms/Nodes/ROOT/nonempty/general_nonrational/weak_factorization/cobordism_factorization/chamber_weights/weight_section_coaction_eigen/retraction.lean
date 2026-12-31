module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_monomial_span
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear

public section

open scoped TensorProduct

namespace HodgeAtoms

variable {R B H C M MC : Type} [CommRing R] [CommRing B] [CommRing H] [CommRing C]
  [Algebra R B] [Algebra R H] [Algebra R C]
  {M : Type} [AddCommGroup M] [Module B M] [Module R M] [IsScalarTower R B M]
  [SMulCommClass R B M]
  {MC : Type} [AddCommGroup MC] [Module C MC] [Module R MC] [IsScalarTower R C MC]

/-- The algebra map from the tensor product of the coefficient ring and the base ring to
the tensor product of the symmetric algebra with the coefficient ring, induced by the
algebra map of the base into its symmetric algebra. -/
noncomputable def tensorToSymmetricAlgHom :
    (B ⊗[R] H) →ₐ[R] (SymmetricAlgebra B M ⊗[R] H) :=
  Algebra.TensorProduct.map ((Algebra.ofId B (SymmetricAlgebra B M)).restrictScalars R) (AlgHom.id R H)

omit [SMulCommClass R B M] in
/-- The map from the tensor product of the coefficient ring and the base ring to the
tensor product of the symmetric algebra with the coefficient ring sends a pure tensor
`b ⊗ z` to `algebraMap b ⊗ z`. -/
theorem tensorToSymmetricAlgHom_tmul (b : B) (z : H) :
    tensorToSymmetricAlgHom (b ⊗ₜ[R] z) =
      (algebraMap B (SymmetricAlgebra B M) b) ⊗ₜ[R] z := by
  simp [tensorToSymmetricAlgHom, Algebra.TensorProduct.map_tmul]

/-- The action of the tensor product of the base ring and the coefficient ring on the
tensor product of a module with the coefficient ring: `b ⊗ z` acts on `m ⊗ z'` as
`(b • m) ⊗ (z * z')`, extended linearly. -/
noncomputable def tensorActLin : (B ⊗[R] H) →ₗ[R] (M ⊗[R] H →ₗ[R] M ⊗[R] H) :=
  TensorProduct.lift
    { toFun := fun b =>
        { toFun := fun z => TensorProduct.map
            { toFun := fun m => b • m
              map_add' := fun m₁ m₂ => smul_add b m₁ m₂
              map_smul' := fun r m => (smul_comm r b m).symm }
            { toFun := fun h => z * h
              map_add' := fun h₁ h₂ => mul_add z h₁ h₂
              map_smul' := fun r h => by
                simp only [Algebra.smul_def]
                exact mul_left_comm z _ _ }
          map_add' := fun z₁ z₂ => by
            apply TensorProduct.ext'
            intro s z'
            simp [TensorProduct.map_tmul, add_mul, TensorProduct.tmul_add]
          map_smul' := fun r z => by
            apply TensorProduct.ext'
            intro s z'
            simp [TensorProduct.map_tmul, TensorProduct.smul_tmul'] }
      map_add' := fun b₁ b₂ => by
        ext z : 1
        apply TensorProduct.ext'
        intro s z'
        simp [TensorProduct.map_tmul, add_smul, TensorProduct.add_tmul]
      map_smul' := fun r b => by
        ext z : 1
        apply TensorProduct.ext'
        intro s z'
        simp [TensorProduct.map_tmul, TensorProduct.smul_tmul',
          smul_assoc] }

/-- The action of a pure tensor `b ⊗ z` on a pure tensor `s ⊗ z'` is
`(b • s) ⊗ (z * z')`. -/
theorem tensorActLin_tmul_apply (b : B) (z : H) (s : M) (z' : H) :
    tensorActLin (b ⊗ₜ[R] z) (s ⊗ₜ[R] z') = (b • s) ⊗ₜ[R] (z * z') := by
  simp [tensorActLin, TensorProduct.lift.tmul, TensorProduct.map_tmul]

/-- The retraction ring homomorphism from a symmetric algebra over `C` to the tensor
product of a symmetric algebra over `B` with `H`, induced by a ring homomorphism
`e : C → B ⊗ H` and an `R`-linear equivalence `κ : M ⊗ H ≃ M_C` compatible with the
scalar actions through `tensorActLin`, where `C` acts on the target through `e`. -/
noncomputable def symmetricAlgebraRetraction [Algebra C (SymmetricAlgebra B M ⊗[R] H)]
    (e : C →+* B ⊗[R] H) (κ : (M ⊗[R] H) ≃ₗ[R] MC)
    (hκ : ∀ (c : C) (m : MC), κ.symm (c • m) = tensorActLin (e c) (κ.symm m))
    (hAlg : ∀ c : C, algebraMap C (SymmetricAlgebra B M ⊗[R] H) c =
      tensorToSymmetricAlgHom (e c)) :
    SymmetricAlgebra C MC →+* (SymmetricAlgebra B M ⊗[R] H) :=
  (SymmetricAlgebra.lift
    { toFun := fun m => TensorProduct.map ((SymmetricAlgebra.ι B M).restrictScalars R)
        LinearMap.id (κ.symm m)
      map_add' := fun m₁ m₂ => by simp [map_add]
      map_smul' := fun c m => by
        have hcomm : ∀ (w : B ⊗[R] H) (y : M ⊗[R] H),
            TensorProduct.map ((SymmetricAlgebra.ι B M).restrictScalars R) LinearMap.id
                (tensorActLin w y) =
              tensorToSymmetricAlgHom w *
                TensorProduct.map ((SymmetricAlgebra.ι B M).restrictScalars R)
                  LinearMap.id y := by
          intro w y
          induction y using TensorProduct.inductionOn with
          | tmul s z' =>
            induction w using TensorProduct.inductionOn with
            | tmul b z =>
              rw [tensorActLin_tmul_apply, tensorToSymmetricAlgHom_tmul,
                TensorProduct.map_tmul, TensorProduct.map_tmul,
                Algebra.TensorProduct.tmul_mul_tmul]
              simp only [LinearMap.id_apply, LinearMap.restrictScalars_apply, map_smul,
                Algebra.smul_def]
            | add w₁ w₂ ih₁ ih₂ =>
              rw [map_add, LinearMap.add_apply, map_add, ih₁, ih₂, map_add, add_mul]
          | add y₁ y₂ ih₁ ih₂ =>
            simp only [map_add, ih₁, ih₂, mul_add]
        simp only [RingHom.id_apply, Algebra.smul_def, hAlg]
        rw [hκ c m, hcomm] }).toRingHom

omit [Algebra R C] [IsScalarTower R C MC] in
/-- The retraction sends an algebra scalar from `C` to the image of its tensor under
`e` in the tensor product of the symmetric algebra with `H`. -/
theorem symmetricAlgebraRetraction_algebraMap [Algebra C (SymmetricAlgebra B M ⊗[R] H)]
    (e : C →+* B ⊗[R] H) (κ : (M ⊗[R] H) ≃ₗ[R] MC)
    (hκ : ∀ (c : C) (m : MC), κ.symm (c • m) = tensorActLin (e c) (κ.symm m))
    (hAlg : ∀ c : C, algebraMap C (SymmetricAlgebra B M ⊗[R] H) c =
      tensorToSymmetricAlgHom (e c)) (c : C) :
    symmetricAlgebraRetraction e κ hκ hAlg (algebraMap C (SymmetricAlgebra C MC) c) =
      tensorToSymmetricAlgHom (e c) := by
  unfold symmetricAlgebraRetraction
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes, hAlg]

omit [Algebra R C] [IsScalarTower R C MC] in
/-- The retraction sends a generator to the tensor product map applied to the inverse
of `κ`. -/
theorem symmetricAlgebraRetraction_ι [Algebra C (SymmetricAlgebra B M ⊗[R] H)]
    (e : C →+* B ⊗[R] H) (κ : (M ⊗[R] H) ≃ₗ[R] MC)
    (hκ : ∀ (c : C) (m : MC), κ.symm (c • m) = tensorActLin (e c) (κ.symm m))
    (hAlg : ∀ c : C, algebraMap C (SymmetricAlgebra B M ⊗[R] H) c =
      tensorToSymmetricAlgHom (e c)) (m : MC) :
    symmetricAlgebraRetraction e κ hκ hAlg (SymmetricAlgebra.ι C MC m) =
      TensorProduct.map ((SymmetricAlgebra.ι B M).restrictScalars R) LinearMap.id
        (κ.symm m) := by
  unfold symmetricAlgebraRetraction
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, SymmetricAlgebra.lift_ι_apply]
  rfl

omit [Algebra R C] [IsScalarTower R C MC] in
/-- Fact (a) for the retraction: composing with a semilinear map whose scalars map
under `e` to `b ⊗ 1` and whose generators map under `κ.symm` to `m ⊗ 1` gives
`x ↦ x ⊗ 1`. -/
theorem symmetricAlgebraRetraction_mapₛₗ_eq_tmul_one
    [Algebra C (SymmetricAlgebra B M ⊗[R] H)] (e : C →+* B ⊗[R] H)
    (κ : (M ⊗[R] H) ≃ₗ[R] MC)
    (hκ : ∀ (c : C) (m : MC), κ.symm (c • m) = tensorActLin (e c) (κ.symm m))
    (hAlg : ∀ c : C, algebraMap C (SymmetricAlgebra B M ⊗[R] H) c =
      tensorToSymmetricAlgHom (e c))
    {σ : B →+* C} (ψ : M →ₛₗ[σ] MC) (hσ : ∀ b : B, e (σ b) = b ⊗ₜ[R] 1)
    (hψ : ∀ m : M, κ.symm (ψ m) = m ⊗ₜ[R] 1) (x : SymmetricAlgebra B M) :
    symmetricAlgebraRetraction e κ hκ hAlg (SymmetricAlgebra.mapₛₗ ψ x) = x ⊗ₜ[R] 1 := by
  induction x using SymmetricAlgebra.induction with
  | algebraMap b =>
    rw [SymmetricAlgebra.mapₛₗ_algebraMap, symmetricAlgebraRetraction_algebraMap, hσ,
      tensorToSymmetricAlgHom_tmul]
  | ι m =>
    rw [SymmetricAlgebra.mapₛₗ_ι, symmetricAlgebraRetraction_ι, hψ,
      TensorProduct.map_tmul]
    simp
  | mul a b iha ihb =>
    rw [map_mul, map_mul, iha, ihb, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  | add a b iha ihb =>
    rw [map_add, map_add, iha, ihb, TensorProduct.add_tmul]

omit [Algebra R C] [IsScalarTower R C MC] in
/-- Fact (b) for the retraction: composing with a semilinear map whose scalars map
under `e` to `b ⊗ 1` and whose generators map under `κ.symm` to the coaction `ρ`
gives the symmetric weight coaction of `ρ`. -/
theorem symmetricAlgebraRetraction_mapₛₗ_eq_symmetricWeightCoaction
    [Algebra C (SymmetricAlgebra B M ⊗[R] H)] (e : C →+* B ⊗[R] H)
    (κ : (M ⊗[R] H) ≃ₗ[R] MC)
    (hκ : ∀ (c : C) (m : MC), κ.symm (c • m) = tensorActLin (e c) (κ.symm m))
    (hAlg : ∀ c : C, algebraMap C (SymmetricAlgebra B M ⊗[R] H) c =
      tensorToSymmetricAlgHom (e c))
    {σ : B →+* C} (lam : M →ₛₗ[σ] MC) (hσ : ∀ b : B, e (σ b) = b ⊗ₜ[R] 1)
    (ρ : M →ₗ[R] M ⊗[R] H) (hρB : ∀ (b : B) (m : M), ρ (b • m) = b • ρ m)
    (hlam : ∀ m : M, κ.symm (lam m) = ρ m) (x : SymmetricAlgebra B M) :
    symmetricAlgebraRetraction e κ hκ hAlg (SymmetricAlgebra.mapₛₗ lam x) =
      symmetricWeightCoaction ρ hρB x := by
  have hBmap : ∀ b : B, algebraMap B (SymmetricAlgebra B M ⊗[R] H) b =
      (algebraMap B (SymmetricAlgebra B M) b) ⊗ₜ[R] 1 := by
    intro b
    simp only [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
      TensorProduct.smul_tmul']
  induction x using SymmetricAlgebra.induction with
  | algebraMap b =>
    rw [SymmetricAlgebra.mapₛₗ_algebraMap, symmetricAlgebraRetraction_algebraMap, hσ,
      tensorToSymmetricAlgHom_tmul, AlgHom.commutes, hBmap]
  | ι m =>
    rw [SymmetricAlgebra.mapₛₗ_ι, symmetricAlgebraRetraction_ι, hlam,
      symmetricWeightCoaction_ι]
  | mul a b iha ihb =>
    rw [map_mul, map_mul, iha, ihb, map_mul]
  | add a b iha ihb =>
    rw [map_add, map_add, iha, ihb, map_add]

end HodgeAtoms
