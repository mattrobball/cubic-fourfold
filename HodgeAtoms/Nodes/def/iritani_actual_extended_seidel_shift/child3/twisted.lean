module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.borel_lambda_stage.api

public noncomputable section
open scoped LinearAlgebra.Projectivization
namespace HodgeAtoms
attribute [local instance high] SubMulAction.mulAction

/-- The weight-k Seidel space is the first Borel stage for the power action.
The identification preserves the distinguished fibre and its projection factors
through the intrinsic projective line. -/
theorem seidelSpace_twisted_borel_one (k : ℤ) (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] [Nonempty Y] :
    let S := SeidelSpace k Y
    let j := seidelFibreZero k Y
    let p := seidelProjection k Y
    letI := cocharacterTwistAction k Y
    ∃ (_ : ContinuousSMul ℂˣ Y) (e : S ≃ₜ borelApproximation Y 1)
        (b : C(ℙ ℂ (Fin 2 → ℂ), TauCeti.ComplexProjectiveSpace 1)),
      (∀ y, e (j y) = borelFibreInclusion Y 1 y) ∧
      ∀ x, finiteModelProjectiveProjection Y 1 (e x) = b (p x) := by
  classical
  have hct : Continuous (fun z : ℂˣ × Y => (z.1 ^ k) • z.2) :=
    (continuous_fst.zpow k).smul continuous_snd
  let m := @seidelMk k Y _
  intro S j p
  have hj (y : Y) : j y = m seidelZeroVector y := seidelFibreZero_apply (k:=k) Y y
  have hp (v : SeidelVector) (y : Y) : p (m v y) = Projectivization.mk' ℂ v :=
    seidelProjection_mk (k:=k) Y v y
  letI := cocharacterTwistAction k Y
  let hc : ContinuousSMul ℂˣ Y := ⟨hct⟩
  let e : S ≃ₜ borelApproximation Y 1 := Homeomorph.refl _
  let y₀ := Classical.arbitrary Y
  let q : C(SeidelVector, ℙ ℂ (Fin 2 → ℂ)) :=
    ⟨Projectivization.mk' ℂ, Projectivization.continuous_mk'⟩
  have hq : Topology.IsQuotientMap q := Projectivization.isQuotientMap_mk'
  let c : C(SeidelVector, TauCeti.ComplexProjectiveSpace 1) :=
    (finiteModelProjectiveProjection Y 1).comp
      ⟨fun v => TauCeti.BalancedProduct.mk ℂˣ (⟨v.val,v.property⟩ :
        Units.nonZeroSubMul ℂ (Fin (1+1) → ℂ)) y₀,
        continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)⟩
  have hm (v : SeidelVector) (y : Y) :
      finiteModelProjectiveProjection Y 1 (e (m v y)) = c v :=
    finiteModelProjectiveProjection_mk_eq 1 ⟨v.val,v.property⟩ y y₀
  have hf : Function.FactorsThrough c q := by
    intro v w h
    obtain ⟨s,hs⟩ := (Projectivization.mk'_eq_mk'_iff ℂ v w).mp h
    rw [← hs]
    let w' : Units.nonZeroSubMul ℂ (Fin (1+1) → ℂ) := ⟨w.val,w.property⟩
    change finiteModelProjectiveProjection Y 1 (TauCeti.BalancedProduct.mk ℂˣ (s • w') y₀) = _
    rw [TauCeti.BalancedProduct.mk_smul_left]
    exact finiteModelProjectiveProjection_mk_eq 1 w' _ y₀
  refine ⟨hc,e,hq.lift c hf,?_,?_⟩
  · intro y
    rw [hj,borelFibreInclusion_apply]
    change TauCeti.BalancedProduct.mk ℂˣ (⟨seidelZeroVector.val,seidelZeroVector.property⟩ :
      Units.nonZeroSubMul ℂ (Fin (1+1) → ℂ)) y = _
    congr 1
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [seidelZeroVector_val_zero,seidelZeroVector_val_one, Pi.single_apply]
  · intro x
    obtain ⟨⟨v,y⟩,rfl⟩ := Quotient.exists_rep x
    change finiteModelProjectiveProjection Y 1 (e (m v y)) = (hq.lift c hf) (p (m v y))
    rw [hp]
    exact (hm v y).trans (DFunLike.congr_fun (hq.lift_comp c hf) v).symm

end HodgeAtoms
