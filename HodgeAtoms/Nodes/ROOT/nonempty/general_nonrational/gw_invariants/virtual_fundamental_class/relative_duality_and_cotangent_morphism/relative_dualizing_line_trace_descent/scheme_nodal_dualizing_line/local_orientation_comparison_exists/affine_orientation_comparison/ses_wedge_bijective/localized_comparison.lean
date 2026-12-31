module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Localization.Module
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.ExteriorPower.Localization
public section
open Module TensorProduct exteriorPower
namespace HodgeAtoms
/-- The localization of a wedge map induced by linear maps is the corresponding wedge map of the
localized linear maps. -/
@[blueprint "ses_wedge_bijective_localized_comparison"]
theorem sesWedgeLocalizedComparison
    {R U V W : Type*} [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {a b : ℕ}
    (f : U →ₗ[R] V) (s : W →ₗ[R] V)
    (S : Submonoid R)
    (hlocal : Function.Bijective
      (TensorProduct.lift ((wedge (Localization S)
        (LocalizedModule S V) a b).compl₁₂
          (map a (LocalizedModule.map S f))
          (map b (LocalizedModule.map S s))))) :
    Function.Bijective (LocalizedModule.map S
      (TensorProduct.lift ((wedge R V a b).compl₁₂ (map a f) (map b s)))) := by
  let A := Localization S
  let hU : IsBaseChange A (LocalizedModule.mkLinearMap S U) :=
    IsLocalizedModule.isBaseChange S A (LocalizedModule.mkLinearMap S U)
  let hW : IsBaseChange A (LocalizedModule.mkLinearMap S W) :=
    IsLocalizedModule.isBaseChange S A (LocalizedModule.mkLinearMap S W)
  let hV : IsBaseChange A (LocalizedModule.mkLinearMap S V) :=
    IsLocalizedModule.isBaseChange S A (LocalizedModule.mkLinearMap S V)
  let hExtU : IsBaseChange A (LocalizedModule.mkLinearMap S (⋀[R]^a U)) :=
    IsLocalizedModule.isBaseChange S A (LocalizedModule.mkLinearMap S (⋀[R]^a U))
  let hExtW : IsBaseChange A (LocalizedModule.mkLinearMap S (⋀[R]^b W)) :=
    IsLocalizedModule.isBaseChange S A (LocalizedModule.mkLinearMap S (⋀[R]^b W))
  let hExtV : IsBaseChange A (LocalizedModule.mkLinearMap S (⋀[R]^(a + b) V)) :=
    IsLocalizedModule.isBaseChange S A (LocalizedModule.mkLinearMap S (⋀[R]^(a + b) V))
  let hTen : IsBaseChange A (LocalizedModule.mkLinearMap S ((⋀[R]^a U) ⊗[R] (⋀[R]^b W))) :=
    IsLocalizedModule.isBaseChange S A
      (LocalizedModule.mkLinearMap S ((⋀[R]^a U) ⊗[R] (⋀[R]^b W)))
  -- Equivalences between LocalizedModule and exteriorPower of LocalizedModule
  let eU : LocalizedModule S (⋀[R]^a U) ≃ₗ[A] ⋀[A]^a (LocalizedModule S U) :=
    hExtU.equiv.symm.trans (hU.exteriorPowerEquiv a)
  let eW : LocalizedModule S (⋀[R]^b W) ≃ₗ[A] ⋀[A]^b (LocalizedModule S W) :=
    hExtW.equiv.symm.trans (hW.exteriorPowerEquiv b)
  let eV : LocalizedModule S (⋀[R]^(a + b) V) ≃ₗ[A] ⋀[A]^(a + b) (LocalizedModule S V) :=
    hExtV.equiv.symm.trans (hV.exteriorPowerEquiv (a + b))
  let eSrc : LocalizedModule S ((⋀[R]^a U) ⊗[R] (⋀[R]^b W)) ≃ₗ[A]
      (⋀[A]^a (LocalizedModule S U)) ⊗[A] (⋀[A]^b (LocalizedModule S W)) :=
    hTen.equiv.symm.trans
      ((TensorProduct.AlgebraTensorModule.distribBaseChange R A (⋀[R]^a U) (⋀[R]^b W)).trans
        (TensorProduct.congr (hU.exteriorPowerEquiv a) (hW.exteriorPowerEquiv b)))
  let Φ : (⋀[A]^a (LocalizedModule S U)) ⊗[A] (⋀[A]^b (LocalizedModule S W)) →ₗ[A]
      ⋀[A]^(a + b) (LocalizedModule S V) :=
    TensorProduct.lift ((wedge A (LocalizedModule S V) a b).compl₁₂
      (map a (LocalizedModule.map S f)) (map b (LocalizedModule.map S s)))
  let Ψ : LocalizedModule S ((⋀[R]^a U) ⊗[R] (⋀[R]^b W)) →ₗ[A]
      LocalizedModule S (⋀[R]^(a + b) V) :=
    LocalizedModule.map S (TensorProduct.lift ((wedge R V a b).compl₁₂ (map a f) (map b s)))
  have hcomm : eV.toLinearMap ∘ₗ Ψ = Φ ∘ₗ eSrc.toLinearMap := by
    have hmk_smul : ∀ (r : R) (z : (⋀[R]^a U) ⊗[R] (⋀[R]^b W)),
        LocalizedModule.mkLinearMap S _ (r • z) =
          (algebraMap R A r) • LocalizedModule.mkLinearMap S _ z := by
      intro r z
      rw [map_smul, algebraMap_smul]
    have hgen_pure : ∀ (u : Fin a → U) (w : Fin b → W),
        (eV.toLinearMap ∘ₗ Ψ)
          (LocalizedModule.mkLinearMap S _ (ιMulti R a u ⊗ₜ[R] ιMulti R b w)) =
        (Φ ∘ₗ eSrc.toLinearMap)
          (LocalizedModule.mkLinearMap S _ (ιMulti R a u ⊗ₜ[R] ιMulti R b w)) := by
      intro u w
      have hmk_ten : hTen.equiv.symm
          (LocalizedModule.mkLinearMap S ((⋀[R]^a U) ⊗[R] (⋀[R]^b W))
            (ιMulti R a u ⊗ₜ[R] ιMulti R b w)) =
          (1 : A) ⊗ₜ[R] (ιMulti R a u ⊗ₜ[R] ιMulti R b w) := by
        apply hTen.equiv.injective
        simp [IsBaseChange.equiv_tmul]
      have hmk_v : hExtV.equiv.symm
          (LocalizedModule.mkLinearMap S (⋀[R]^(a + b) V)
            (ιMulti R (a + b) (Fin.append (f ∘ u) (s ∘ w)))) =
          (1 : A) ⊗ₜ[R] (ιMulti R (a + b) (Fin.append (f ∘ u) (s ∘ w))) := by
        apply hExtV.equiv.injective
        simp [IsBaseChange.equiv_tmul]
      have hLHS : (eV.toLinearMap ∘ₗ Ψ)
          (LocalizedModule.mkLinearMap S _ (ιMulti R a u ⊗ₜ[R] ιMulti R b w)) =
          ιMulti A (a + b) (fun i => LocalizedModule.mkLinearMap S V (Fin.append (f ∘ u) (s ∘ w) i)) := by
        change eV (Ψ (LocalizedModule.mkLinearMap S _ (ιMulti R a u ⊗ₜ[R] ιMulti R b w))) = _
        have hΨ : Ψ (LocalizedModule.mkLinearMap S _ (ιMulti R a u ⊗ₜ[R] ιMulti R b w)) =
            LocalizedModule.mkLinearMap S _ (ιMulti R (a + b) (Fin.append (f ∘ u) (s ∘ w))) := by
          dsimp only [Ψ]
          change LocalizedModule.map S _ (LocalizedModule.mk _ 1) = LocalizedModule.mk _ 1
          rw [LocalizedModule.map_mk]
          congr 1
          simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
            exteriorPower.map_apply_ιMulti, exteriorPower.wedge_ιMulti]
        rw [hΨ]
        change (hV.exteriorPowerEquiv (a + b)) (hExtV.equiv.symm _) = _
        rw [hmk_v, IsBaseChange.exteriorPowerEquiv_tmul_ιMulti, one_smul]
      have hRHS : (Φ ∘ₗ eSrc.toLinearMap)
          (LocalizedModule.mkLinearMap S _ (ιMulti R a u ⊗ₜ[R] ιMulti R b w)) =
          ιMulti A (a + b) (fun i => LocalizedModule.mkLinearMap S V (Fin.append (f ∘ u) (s ∘ w) i)) := by
        change Φ (eSrc (LocalizedModule.mkLinearMap S _ (ιMulti R a u ⊗ₜ[R] ιMulti R b w))) = _
        have heSrc : eSrc (LocalizedModule.mkLinearMap S _ (ιMulti R a u ⊗ₜ[R] ιMulti R b w)) =
            ιMulti A a (fun i => LocalizedModule.mkLinearMap S U (u i)) ⊗ₜ[A]
            ιMulti A b (fun j => LocalizedModule.mkLinearMap S W (w j)) := by
          dsimp only [eSrc]
          rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hmk_ten]
          simp [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
            IsBaseChange.exteriorPowerEquiv_tmul_ιMulti]
        rw [heSrc]
        dsimp only [Φ]
        rw [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
          exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti,
          exteriorPower.wedge_ιMulti]
        congr 1
        ext i
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · simp only [Fin.append_left, Function.comp_apply, LocalizedModule.mkLinearMap_apply]
          exact LocalizedModule.map_mk S f (u i₁) 1
        · simp only [Fin.append_right, Function.comp_apply, LocalizedModule.mkLinearMap_apply]
          exact LocalizedModule.map_mk S s (w i₂) 1
      exact hLHS.trans hRHS.symm
    have hgen : ∀ z : (⋀[R]^a U) ⊗[R] (⋀[R]^b W),
        (eV.toLinearMap ∘ₗ Ψ) (LocalizedModule.mkLinearMap S _ z) =
          (Φ ∘ₗ eSrc.toLinearMap) (LocalizedModule.mkLinearMap S _ z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ =>
        rw [map_add (LocalizedModule.mkLinearMap S _), map_add, map_add, h₁, h₂]
      | tmul x y =>
        have hx : x ∈ Submodule.span R (Set.range (ιMulti R a : (Fin a → U) → ⋀[R]^a U)) := by
          rw [exteriorPower.ιMulti_span]; trivial
        induction hx using Submodule.span_induction with
        | zero => simp
        | add x₁ x₂ _ _ h₁ h₂ =>
          rw [TensorProduct.add_tmul, map_add (LocalizedModule.mkLinearMap S _),
            map_add, map_add, h₁, h₂]
        | smul r x₁ _ h₁ =>
          rw [← TensorProduct.smul_tmul', hmk_smul, map_smul, map_smul, h₁]
        | mem x₁ hx₁ =>
          rcases hx₁ with ⟨u, rfl⟩
          have hy : y ∈ Submodule.span R (Set.range (ιMulti R b : (Fin b → W) → ⋀[R]^b W)) := by
            rw [exteriorPower.ιMulti_span]; trivial
          induction hy using Submodule.span_induction with
          | zero => simp
          | add y₁ y₂ _ _ h₁ h₂ =>
            rw [TensorProduct.tmul_add, map_add (LocalizedModule.mkLinearMap S _),
              map_add, map_add, h₁, h₂]
          | smul r y₁ _ h₁ =>
            rw [TensorProduct.tmul_smul, hmk_smul, map_smul, map_smul, h₁]
          | mem y₁ hy₁ =>
            rcases hy₁ with ⟨w, rfl⟩
            exact hgen_pure u w
    ext x
    induction x using LocalizedModule.induction_on with
    | h z t =>
      have hxt : LocalizedModule.mk z t =
          (Localization.mk 1 t : A) • LocalizedModule.mkLinearMap S _ z := by
        change LocalizedModule.mk z t = (Localization.mk 1 t : A) • LocalizedModule.mk z 1
        rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
      rw [hxt, map_smul, map_smul, hgen z]
  have hcomp : Function.Bijective (eV.toLinearMap ∘ₗ Ψ) := by
    rw [hcomm]
    exact hlocal.comp eSrc.bijective
  have hΨ : Ψ = eV.symm.toLinearMap ∘ₗ (eV.toLinearMap ∘ₗ Ψ) := by
    ext x
    simp
  rw [show LocalizedModule.map S
      (TensorProduct.lift ((wedge R V a b).compl₁₂ (map a f) (map b s))) = Ψ from rfl, hΨ]
  exact eV.symm.bijective.comp hcomp
end HodgeAtoms
