module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

public section

open CategoryTheory

universe w v₁ v₂ u₁ u₂

namespace HodgeAtoms.Stack

/-- An isomorphism of a family of sections after a fully faithful restriction reflects the
corresponding free comparison map before restriction. -/
theorem isIso_freeHomEquiv_symm_of_sectionFaithful
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J RingCat.{w}} {S : Sheaf K RingCat.{w}}
    (P : SheafOfModules.{w} R ⥤ SheafOfModules.{w} S) [P.Full] [P.Faithful]
    (ρ : ∀ N : SheafOfModules.{w} R, N.sections → (P.obj N).sections)
    (hρ : ∀ (N N' : SheafOfModules.{w} R) (a : N ⟶ N') (s : N.sections),
      ρ N' (SheafOfModules.sectionsMap a s) =
        SheafOfModules.sectionsMap (P.map a) (ρ N s))
    (hρinj : ∀ N : SheafOfModules.{w} R, Function.Injective (ρ N))
    (N : SheafOfModules.{w} R) {I : Type w}
    (σ : I → N.sections) (s : I → (P.obj N).sections)
    (hσ : ∀ j, ρ N (σ j) = s j)
    (hp : IsIso ((P.obj N).freeHomEquiv.symm s)) :
    IsIso (N.freeHomEquiv.symm σ) := by
  classical
  let AFree := SheafOfModules.free (R := R) I
  let u₀ : AFree ⟶ N := N.freeHomEquiv.symm σ
  let b : I → (P.obj AFree).sections := fun j => ρ AFree (SheafOfModules.freeSection j)
  let p := (P.obj N).freeHomEquiv.symm s
  haveI : IsIso p := hp
  let t := (P.obj AFree).freeHomEquiv.symm b
  let v : N ⟶ AFree := P.preimage (inv p ≫ t)
  have hpv : p ≫ P.map v = t := by
    dsimp only [v]
    rw [P.map_preimage, IsIso.hom_inv_id_assoc]
  have hv (j : I) :
      SheafOfModules.sectionsMap (P.map v) (s j) = b j := by
    have eq := congrFun (congrArg (P.obj AFree).freeHomEquiv hpv) j
    rw [SheafOfModules.freeHomEquiv_comp_apply] at eq
    simpa only [p, t, Equiv.apply_symm_apply] using eq
  have hu (j : I) :
      SheafOfModules.sectionsMap u₀ (SheafOfModules.freeSection j) = σ j := by
    exact congrFun (N.freeHomEquiv.apply_symm_apply σ) j
  change IsIso u₀
  refine ⟨⟨v, ?_, ?_⟩⟩
  · apply AFree.freeHomEquiv.injective
    funext j
    apply hρinj AFree
    change ρ AFree (SheafOfModules.sectionsMap v
      (SheafOfModules.sectionsMap u₀ (SheafOfModules.freeSection j))) =
      ρ AFree (SheafOfModules.freeSection j)
    rw [hu j, hρ N AFree v (σ j), hσ j]
    exact hv j
  · apply P.map_injective
    rw [P.map_comp, P.map_id]
    apply (cancel_epi p).mp
    rw [← Category.assoc, hpv, Category.comp_id]
    apply (P.obj N).freeHomEquiv.injective
    funext j
    rw [SheafOfModules.freeHomEquiv_comp_apply]
    simp only [t, p, Equiv.apply_symm_apply]
    change SheafOfModules.sectionsMap (P.map u₀)
      (ρ AFree (SheafOfModules.freeSection j)) = s j
    rw [← hρ AFree N u₀ (SheafOfModules.freeSection j), hu j]
    exact hσ j

end HodgeAtoms.Stack
