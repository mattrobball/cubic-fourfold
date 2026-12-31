module

public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».novikov_monomial
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.completedBorelBilinear
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».novikov_convolution.api
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.borelBulkBilinear
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».novikov_monomial_public.laurentNovikovMonomial
import all HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».novikov_monomial
import all HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».novikov_monomial_public.laurentNovikovMonomial

public noncomputable section
open scoped TensorProduct DirectSum
namespace HodgeAtoms.EquivariantLoop
open NativeFilteredGradedModuleCompletion

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (d : {a : ℕ // 0 < a} → ℕ)
  {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ)

set_option backward.isDefEq.respectTransparency false in
/-- A monomial on a homogeneous coefficient is the image of a single Laurent term. -/
theorem laurentNovikovMonomial_piece (m : M) (k w : ℤ) (x : coefficientPiece Y d w) :
    laurentNovikovMonomial Y d degM energy m k x =
      of (laurentNovikovDegreePiece Y d degM) (laurentNovikovEnergyFiltration Y d energy)
        (laurentNovikovEnergyFiltration_antitone Y d energy) (w + degM m + 2 * k)
        ⟨Finsupp.single m (HahnSeries.single (-k) x), by
          simpa [neg_mul, sub_neg_eq_add] using
            single_mem_laurentNovikovDegreePiece Y d degM w m (-k) x x.2⟩ := by
  classical
  have hx : (DirectSum.coeLinearMap (coefficientPiece Y d))
      (DirectSum.lof ℂ ℤ (fun w => ↥(coefficientPiece Y d w)) w x) =
        (x : borelBulkCompletion Y d) :=
    DirectSum.coeLinearMap_lof (coefficientPiece Y d) w x
  simp only [laurentNovikovMonomial, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  conv_lhs => rw [← hx, LinearEquiv.ofBijective_symm_apply_apply, DirectSum.toModule_lof]
  rfl

/-- The constant inclusion on a homogeneous Borel class is the image of its tensor with one. -/
theorem borelBulkConstant_lof (n : ℕ)
    (x : borelCohomology (ModuleCat.of ℂ ℂ) Y n) :
    borelBulkConstant Y d (DirectSum.lof ℂ ℕ _ n x) =
      of (borelBulkDegreePiece Y d) (borelBulkFiltration Y d)
        (borelBulkFiltration_antitone Y d) (n : ℤ)
        ⟨DirectSum.lof ℂ ℕ _ n x ⊗ₜ[ℂ] 1, by
          refine lof_tmul_mem_gradedTensorDegreePiece
            (V := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) _ n _ x _ ?_
          simpa using one_mem_coneBulkSuperGrading_zero ℂ d⟩ := by
  simp only [borelBulkConstant, DirectSum.toModule_lof, LinearMap.comp_apply]
  rfl

section Bilinear
variable {Y₁ Y₂ Y₃ : Type} [TopologicalSpace Y₁] [MulAction ℂˣ Y₁] [ContinuousSMul ℂˣ Y₁]
  [TopologicalSpace Y₂] [MulAction ℂˣ Y₂] [ContinuousSMul ℂˣ Y₂]
  [TopologicalSpace Y₃] [MulAction ℂˣ Y₃] [ContinuousSMul ℂˣ Y₃]

set_option backward.isDefEq.respectTransparency false in
/-- The polynomial extension agrees with the original bilinear map on constant tensors. -/
theorem borelBulkBilinear_one (d : ℕ+ → ℕ)
    (h : BorelCohomologyRing Y₁ ℂ →ₗ[ℂ] BorelCohomologyRing Y₂ ℂ →ₗ[ℂ]
      BorelCohomologyRing Y₃ ℂ) (a : BorelCohomologyRing Y₁ ℂ)
    (b : BorelCohomologyRing Y₂ ℂ) :
    borelBulkBilinear h d (a ⊗ₜ[ℂ] 1) (b ⊗ₜ[ℂ] 1) = h a b ⊗ₜ[ℂ] 1 := by
  have hp : coneBulkSuperParityMap ℂ d 1 = 1 := by
    rw [Algebra.TensorProduct.one_def, coneBulkSuperParityMap_tmul]
    simp
  rw [borelBulkBilinear_tmul]
  simp [hp, ← two_smul ℂ, smul_smul]
set_option backward.isDefEq.respectTransparency false in
/-- Completion preserves the original bilinear map on constant Borel classes. -/
theorem completedBorelBilinear_constant (d : ℕ+ → ℕ)
    (h : BorelCohomologyRing Y₁ ℂ →ₗ[ℂ] BorelCohomologyRing Y₂ ℂ →ₗ[ℂ]
      BorelCohomologyRing Y₃ ℂ) (c : ℤ) (hh : BorelShiftsDegree h c)
    (a : BorelCohomologyRing Y₁ ℂ) (b : BorelCohomologyRing Y₂ ℂ) :
    completedBorelBilinear h c hh d (borelBulkConstant Y₁ d a) (borelBulkConstant Y₂ d b) =
      borelBulkConstant Y₃ d (h a b) := by
  classical
  have hc : ∀ (n m : ℕ) (x : borelCohomology (ModuleCat.of ℂ ℂ) Y₁ n)
      (y : borelCohomology (ModuleCat.of ℂ ℂ) Y₂ m),
      completedBorelBilinear h c hh d
        (borelBulkConstant Y₁ d (DirectSum.lof ℂ ℕ _ n x))
        (borelBulkConstant Y₂ d (DirectSum.lof ℂ ℕ _ m y)) =
      borelBulkConstant Y₃ d (h (DirectSum.lof ℂ ℕ _ n x) (DirectSum.lof ℂ ℕ _ m y)) := by
    intro n m x y
    let a₀ : borelBulkDegreePiece Y₁ d (n : ℤ) :=
      ⟨DirectSum.lof ℂ ℕ _ n x ⊗ₜ[ℂ] 1, by
        refine lof_tmul_mem_gradedTensorDegreePiece
          (V := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y₁ k : Type)) _ n _ x _ ?_
        simpa using one_mem_coneBulkSuperGrading_zero ℂ d⟩
    let b₀ : borelBulkDegreePiece Y₂ d (m : ℤ) :=
      ⟨DirectSum.lof ℂ ℕ _ m y ⊗ₜ[ℂ] 1, by
        refine lof_tmul_mem_gradedTensorDegreePiece
          (V := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y₂ k : Type)) _ m _ y _ ?_
        simpa using one_mem_coneBulkSuperGrading_zero ℂ d⟩
    rw [borelBulkConstant_lof, borelBulkConstant_lof]
    have hv := bilinearMap_of
      (borelBulkDegreePiece Y₁ d) (borelBulkFiltration Y₁ d) (borelBulkFiltration_antitone Y₁ d)
      (borelBulkDegreePiece Y₂ d) (borelBulkFiltration Y₂ d) (borelBulkFiltration_antitone Y₂ d)
      (borelBulkDegreePiece Y₃ d) (borelBulkFiltration Y₃ d) (borelBulkFiltration_antitone Y₃ d)
      (borelBulkBilinear h d) c (borelBulkBilinear_mem h c hh d)
      (borelBulkBilinear_filtration_left h d) (borelBulkBilinear_filtration_right h d)
      n m a₀ b₀
    change completedBorelBilinear h c hh d _ _ = _ at hv
    rw [hv]
    have hp := borelBulkBilinear_one d h (DirectSum.lof ℂ ℕ _ n x) (DirectSum.lof ℂ ℕ _ m y)
    rcases hh n m x y with hz | ⟨t, ht, z, hz⟩
    · have hz' : borelBulkBilinear h d a₀ b₀ = 0 := by
        change borelBulkBilinear h d (_ ⊗ₜ[ℂ] 1) (_ ⊗ₜ[ℂ] 1) = 0
        rw [hp, hz]
        simp
      rw [hz, map_zero]
      have hz'' : (⟨borelBulkBilinear h d a₀ b₀,
            borelBulkBilinear_mem h c hh d n m a₀ b₀ a₀.2 b₀.2⟩ :
          borelBulkDegreePiece Y₃ d ((n : ℤ) + m + c)) = 0 := Subtype.ext hz'
      rw [hz'', map_zero]
    · have hz' : borelBulkBilinear h d a₀ b₀ = DirectSum.lof ℂ ℕ _ t z ⊗ₜ[ℂ] 1 := by
        change borelBulkBilinear h d (_ ⊗ₜ[ℂ] 1) (_ ⊗ₜ[ℂ] 1) = _
        rw [hp, hz]
      rw [hz, borelBulkConstant_lof]
      have hcongr : ∀ (p q : ℤ) (e : p = q) (A : borelBulkDegreePiece Y₃ d p)
          (B : borelBulkDegreePiece Y₃ d q),
          (A : BorelCohomologyRing Y₃ ℂ ⊗[ℂ] ConeBulkSuperPoly ℂ d) = B →
          of (borelBulkDegreePiece Y₃ d) (borelBulkFiltration Y₃ d)
            (borelBulkFiltration_antitone Y₃ d) p A =
          of (borelBulkDegreePiece Y₃ d) (borelBulkFiltration Y₃ d)
            (borelBulkFiltration_antitone Y₃ d) q B := by
        intro p q e A B hAB
        subst q
        congr 1
        exact Subtype.ext hAB
      exact hcongr _ _ ht.symm _ _ hz'
  induction a using DirectSum.induction_on with
  | zero => simp
  | of n x =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | of m y => simpa only [DirectSum.lof_eq_of] using hc n m x y
    | add b₁ b₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add a₁ a₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

set_option backward.isDefEq.respectTransparency false in
/-- The completed Laurent convolution sends monomials to the monomial of their product. -/
theorem completedLaurentNovikovConvolution_monomial (d : ℕ+ → ℕ)
    {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ)
    (he : ∀ m, 0 ≤ energy m)
    (b : borelBulkCompletion Y₁ d →ₗ[ℂ] borelBulkCompletion Y₂ d →ₗ[ℂ]
      borelBulkCompletion Y₃ d) (c : ℤ)
    (hb : ∀ u v x y, x ∈ coefficientPiece Y₁ d u → y ∈ coefficientPiece Y₂ d v →
      b x y ∈ coefficientPiece Y₃ d (u + v + c))
    (m m' : M) (k l : ℤ) (x : borelBulkCompletion Y₁ d) (y : borelBulkCompletion Y₂ d) :
    completedLaurentNovikovConvolution degM energy he b c hb
      (laurentNovikovMonomial Y₁ d degM energy m k x)
      (laurentNovikovMonomial Y₂ d degM energy m' l y) =
    laurentNovikovMonomial Y₃ d degM energy (m + m') (k + l) (b x y) := by
  classical
  have hc : ∀ (u v : ℤ) (x : coefficientPiece Y₁ d u) (y : coefficientPiece Y₂ d v),
      completedLaurentNovikovConvolution degM energy he b c hb
        (laurentNovikovMonomial Y₁ d degM energy m k x)
        (laurentNovikovMonomial Y₂ d degM energy m' l y) =
      laurentNovikovMonomial Y₃ d degM energy (m + m') (k + l) (b x y) := by
    intro u v x y
    let z : coefficientPiece Y₃ d (u + v + c) := ⟨b x y, hb u v x y x.2 y.2⟩
    have hx := laurentNovikovMonomial_piece Y₁ d degM energy m k u x
    have hy := laurentNovikovMonomial_piece Y₂ d degM energy m' l v y
    have hz := laurentNovikovMonomial_piece Y₃ d degM energy (m + m') (k + l) (u + v + c) z
    rw [hx, hy]
    rw [completedLaurentNovikovConvolution_eq_map, bilinearMap_of]
    have hv := laurentNovikovConvolution_single b m m' (-k) (-l) x y
    have hd : (u + degM m + 2 * k) + (v + degM m' + 2 * l) + c =
        (u + v + c) + degM (m + m') + 2 * (k + l) := by
      simp only [map_add]
      ring
    change _ = laurentNovikovMonomial Y₃ d degM energy (m + m') (k + l) z
    rw [hz]
    have hcongr : ∀ (p q : ℤ) (e : p = q) (A : laurentNovikovDegreePiece Y₃ d degM p)
        (B : laurentNovikovDegreePiece Y₃ d degM q),
        (A : LaurentNovikovModule M (borelBulkCompletion Y₃ d)) = B →
        of (laurentNovikovDegreePiece Y₃ d degM) (laurentNovikovEnergyFiltration Y₃ d energy)
          (laurentNovikovEnergyFiltration_antitone Y₃ d energy) p A =
        of (laurentNovikovDegreePiece Y₃ d degM) (laurentNovikovEnergyFiltration Y₃ d energy)
          (laurentNovikovEnergyFiltration_antitone Y₃ d energy) q B := by
      intro p q e A B hAB
      subst q
      congr 1
      exact Subtype.ext hAB
    apply hcongr _ _ hd
    simpa only [neg_add_rev, add_comm] using hv
  obtain ⟨xs, rfl⟩ := (piece_isInternal (borelBulkDegreePiece Y₁ d) (borelBulkFiltration Y₁ d)
    (borelBulkFiltration_antitone Y₁ d)).surjective x
  obtain ⟨ys, rfl⟩ := (piece_isInternal (borelBulkDegreePiece Y₂ d) (borelBulkFiltration Y₂ d)
    (borelBulkFiltration_antitone Y₂ d)).surjective y
  induction xs using DirectSum.induction_on with
  | zero => simp
  | of u x =>
    induction ys using DirectSum.induction_on with
    | zero => simp
    | of v y => simpa only [DirectSum.coeAddMonoidHom_of] using hc u v x y
    | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
end Bilinear

end HodgeAtoms.EquivariantLoop
