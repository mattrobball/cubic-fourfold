module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.carrier_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.section_scalar
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import TauCeti.RingTheory.TensorProduct.IsBaseChange
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- A base change of the ring over itself has a free generator: two scalars with the same
multiple of the image of one are equal. -/
theorem bigJFixed_baseChange_cancel {R S N : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
    {f : R →ₗ[R] N} (hf : IsBaseChange S f) {c c' : S} (h : c • f 1 = c' • f 1) : c = c' := by
  have h' : hf.equiv (c ⊗ₜ[R] (1 : R)) = hf.equiv (c' ⊗ₜ[R] (1 : R)) := by
    rw [hf.equiv_tmul, hf.equiv_tmul]
    exact h
  have h2 := congrArg (TensorProduct.rid R S) (hf.equiv.injective h')
  simpa using h2

/-- If a loop over the identity of an affine test acts by scalars on the sections of two
finite locally free modules, and the mixed basis tensor restricted along the loop followed by
an arrow is a multiple of its restriction along the arrow, then the multiplier is the product of
the two scalars. -/
theorem bigJFixed_loop_coefficient_base {Z₁ Z₂ : StackInGroupoids.{u}}
    (L₀ : StackFiniteLocallyFreeModule Z₁) (M₀ : StackFiniteLocallyFreeModule Z₂)
    {R R₁ : CommRingCat.{u}} (f : Spec R ⟶ Spec R₁)
    {x₁ : Z₁.toSchPseudofunctor.obj ⟨op (Spec R)⟩} {y₁ : Z₁.toSchPseudofunctor.obj ⟨op (Spec R₁)⟩}
    {x₂ : Z₂.toSchPseudofunctor.obj ⟨op (Spec R)⟩} {y₂ : Z₂.toSchPseudofunctor.obj ⟨op (Spec R₁)⟩}
    (l₁ n₁ : (⟨Spec R, x₁⟩ : Z₁.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨Spec R₁, y₁⟩)
    (l₂ n₂ : (⟨Spec R, x₂⟩ : Z₂.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨Spec R₁, y₂⟩)
    (hl₁ : l₁.base = f) (hl₂ : l₂.base = f)
    (ω₁ : (⟨Spec R, x₁⟩ : Z₁.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨Spec R, x₁⟩)
    (ω₂ : (⟨Spec R, x₂⟩ : Z₂.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨Spec R, x₂⟩)
    (hn₁ : n₁ = ω₁ ≫ l₁) (hn₂ : n₂ = ω₂ ≫ l₂)
    (r₁ r₂ : Γ(Spec R, ⊤))
    (hω₁ : ∀ s : L₀.carrier.val.obj (op ⟨Spec R, x₁⟩),
      L₀.carrier.val.map ω₁.op s = gammaSmul' L₀ r₁ s)
    (hω₂ : ∀ s : M₀.carrier.val.obj (op ⟨Spec R, x₂⟩),
      M₀.carrier.val.map ω₂.op s = gammaSmul' M₀ r₂ s)
    (E : R₁ ≃ₗ[R₁] ((ModuleCat.restrictScalars (Scheme.ΓSpecIso R₁).inv.hom).obj
      (L₀.carrier.val.obj (op ⟨Spec R₁, y₁⟩))) ⊗[R₁] ((ModuleCat.restrictScalars (Scheme.ΓSpecIso R₁).inv.hom).obj
      (M₀.carrier.val.obj (op ⟨Spec R₁, y₂⟩))))
    (u₁ u₂ : ((ModuleCat.restrictScalars (Scheme.ΓSpecIso R₁).inv.hom).obj
      (L₀.carrier.val.obj (op ⟨Spec R₁, y₁⟩)))) (v₁ v₂ : ((ModuleCat.restrictScalars (Scheme.ΓSpecIso R₁).inv.hom).obj
      (M₀.carrier.val.obj (op ⟨Spec R₁, y₂⟩))))
    (hE : E 1 = u₁ ⊗ₜ[R₁] v₂ + u₂ ⊗ₜ[R₁] v₁) (c : R)
    (h : id (α := ↥((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (L₀.carrier.val.obj (op ⟨Spec R, x₁⟩)))) (L₀.carrier.val.map n₁.op u₁) ⊗ₜ[R]
          id (α := ↥((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (M₀.carrier.val.obj (op ⟨Spec R, x₂⟩)))) (M₀.carrier.val.map n₂.op v₂) +
        id (α := ↥((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (L₀.carrier.val.obj (op ⟨Spec R, x₁⟩)))) (L₀.carrier.val.map n₁.op u₂) ⊗ₜ[R]
          id (α := ↥((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (M₀.carrier.val.obj (op ⟨Spec R, x₂⟩)))) (M₀.carrier.val.map n₂.op v₁) =
      c • (id (α := ↥((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (L₀.carrier.val.obj (op ⟨Spec R, x₁⟩)))) (L₀.carrier.val.map l₁.op u₁) ⊗ₜ[R]
          id (α := ↥((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (M₀.carrier.val.obj (op ⟨Spec R, x₂⟩)))) (M₀.carrier.val.map l₂.op v₂) +
        id (α := ↥((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (L₀.carrier.val.obj (op ⟨Spec R, x₁⟩)))) (L₀.carrier.val.map l₁.op u₂) ⊗ₜ[R]
          id (α := ↥((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (M₀.carrier.val.obj (op ⟨Spec R, x₂⟩)))) (M₀.carrier.val.map l₂.op v₁))) :
    (Scheme.ΓSpecIso R).inv.hom c = r₁ * r₂ := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  let _ : Algebra R₁ R := φ.hom.toAlgebra
  let _ : Module R₁ ((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (L₀.carrier.val.obj (op ⟨Spec R, x₁⟩))) := Module.compHom ((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (L₀.carrier.val.obj (op ⟨Spec R, x₁⟩))) φ.hom
  have _ : IsScalarTower R₁ R ((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (L₀.carrier.val.obj (op ⟨Spec R, x₁⟩))) := IsScalarTower.of_compHom _ _ _
  let _ : Module R₁ ((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (M₀.carrier.val.obj (op ⟨Spec R, x₂⟩))) := Module.compHom ((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (M₀.carrier.val.obj (op ⟨Spec R, x₂⟩))) φ.hom
  have _ : IsScalarTower R₁ R ((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (M₀.carrier.val.obj (op ⟨Spec R, x₂⟩))) := IsScalarTower.of_compHom _ _ _
  obtain ⟨p₁, hp₁, hp₁'⟩ := bigJFixed_carrier_baseChange L₀ φ x₁ y₁ l₁ hl₁
  obtain ⟨p₂, hp₂, hp₂'⟩ := bigJFixed_carrier_baseChange M₀ φ x₂ y₂ l₂ hl₂
  have hT := IsBaseChange.comp_equiv E _ (hp₁.tensorProduct hp₂)
  have hinv (r : Γ(Spec R, ⊤)) :
      (Scheme.ΓSpecIso R).inv.hom ((Scheme.ΓSpecIso R).hom.hom r) = r :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso R).hom_inv_id r
  have hs₁ (s : L₀.carrier.val.obj (op ⟨Spec R, x₁⟩)) : gammaSmul' L₀ r₁ s =
      (Scheme.ΓSpecIso R).hom.hom r₁ • id (α := ↥((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (L₀.carrier.val.obj (op ⟨Spec R, x₁⟩)))) s :=
    (congrArg (fun r => gammaSmul' L₀ r s) (hinv r₁).symm).trans (gammaSmul'_def L₀ _ s)
  have hs₂ (s : M₀.carrier.val.obj (op ⟨Spec R, x₂⟩)) : gammaSmul' M₀ r₂ s =
      (Scheme.ΓSpecIso R).hom.hom r₂ • id (α := ↥((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (M₀.carrier.val.obj (op ⟨Spec R, x₂⟩)))) s :=
    (congrArg (fun r => gammaSmul' M₀ r s) (hinv r₂).symm).trans (gammaSmul'_def M₀ _ s)
  have ha (w : ((ModuleCat.restrictScalars (Scheme.ΓSpecIso R₁).inv.hom).obj
      (L₀.carrier.val.obj (op ⟨Spec R₁, y₁⟩)))) : id (α := ↥((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (L₀.carrier.val.obj (op ⟨Spec R, x₁⟩)))) (L₀.carrier.val.map n₁.op w) =
      (Scheme.ΓSpecIso R).hom.hom r₁ • p₁ w := by
    rw [hp₁' w, hn₁]
    exact ((ConcreteCategory.congr_hom
      ((L₀.carrier.val.presheaf ⋙ forget AddCommGrpCat).map_comp l₁.op ω₁.op) w).trans
      (hω₁ _)).trans (hs₁ _)
  have hb (w : ((ModuleCat.restrictScalars (Scheme.ΓSpecIso R₁).inv.hom).obj
      (M₀.carrier.val.obj (op ⟨Spec R₁, y₂⟩)))) : id (α := ↥((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (M₀.carrier.val.obj (op ⟨Spec R, x₂⟩)))) (M₀.carrier.val.map n₂.op w) =
      (Scheme.ΓSpecIso R).hom.hom r₂ • p₂ w := by
    rw [hp₂' w, hn₂]
    exact ((ConcreteCategory.congr_hom
      ((M₀.carrier.val.presheaf ⋙ forget AddCommGrpCat).map_comp l₂.op ω₂.op) w).trans
      (hω₂ _)).trans (hs₂ _)
  have ha' (w : ((ModuleCat.restrictScalars (Scheme.ΓSpecIso R₁).inv.hom).obj
      (L₀.carrier.val.obj (op ⟨Spec R₁, y₁⟩)))) : id (α := ↥((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (L₀.carrier.val.obj (op ⟨Spec R, x₁⟩)))) (L₀.carrier.val.map l₁.op w) = p₁ w :=
    (hp₁' w).symm
  have hb' (w : ((ModuleCat.restrictScalars (Scheme.ΓSpecIso R₁).inv.hom).obj
      (M₀.carrier.val.obj (op ⟨Spec R₁, y₂⟩)))) : id (α := ↥((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (M₀.carrier.val.obj (op ⟨Spec R, x₂⟩)))) (M₀.carrier.val.map l₂.op w) = p₂ w :=
    (hp₂' w).symm
  rw [ha u₁, ha u₂, hb v₁, hb v₂, ha' u₁, ha' u₂, hb' v₁, hb' v₂,
    TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul, ← smul_add] at h
  have hV : ((TensorProduct.mapOfCompatibleSMul R R₁ R₁ _ _ ∘ₗ TensorProduct.map p₁ p₂).comp
      E.toLinearMap) 1 = p₁ u₁ ⊗ₜ[R] p₂ v₂ + p₁ u₂ ⊗ₜ[R] p₂ v₁ := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hE, map_add, TensorProduct.map_tmul,
      TensorProduct.mapOfCompatibleSMul_tmul]
  have hc := bigJFixed_baseChange_cancel hT
    (c := (Scheme.ΓSpecIso R).hom.hom r₁ * (Scheme.ΓSpecIso R).hom.hom r₂) (c' := c)
    (by rw [hV]; exact h)
  rw [← hc, map_mul, hinv, hinv]

end HodgeAtoms.Stack
