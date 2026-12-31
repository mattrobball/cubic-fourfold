module
import StacksFrontier.LinearAlgebra.ExteriorPower.SemilinearDerived
import StacksFrontier.CategoryTheory.Sites.Modules.Localization.InverseImageComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso
import StacksFrontier.CategoryTheory.Adjunction.TransposeConjugate
public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
universe w
set_option backward.isDefEq.respectTransparency false
theorem bigJFixed_tower_conjugate
    {C D : Type*} [Category* C] [Category* D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (ψ : R₁ ≅ R₂) :
    conjugateEquiv adj₁ adj₂ ((conjugateIsoEquiv adj₁ adj₂).symm ψ).hom = ψ.hom := by
  rw [conjugateIsoEquiv_symm_apply_hom]
  exact Equiv.apply_symm_apply _ _

/-- Transposing a pasted arrow is compatible with the pullback comparison. -/
theorem bigJFixed_tower_transpose
    {C D E I : Type*} [Category* C] [Category* D] [Category* E] [Category* I]
    {L₁ : C ⥤ D} {L₂ : D ⥤ E} {L₀ L₃ : C ⥤ E}
    {R₁ : D ⥤ C} {R₂ : E ⥤ D} {R₀ R₃ : E ⥤ C}
    (D₁ : L₁ ⊣ R₁) (D₂ : L₂ ⊣ R₂) (D₀ : L₀ ⊣ R₀) (D₃ : L₃ ⊣ R₃)
    (α : L₃ ≅ L₀) (β : L₀ ≅ L₁ ⋙ L₂) (α₀ : R₀ ≅ R₃) (β₀ : R₂ ⋙ R₁ ≅ R₀)
    (hconjT : conjugateEquiv D₀ D₃ α.hom = α₀.hom)
    (hconjC : conjugateEquiv (D₁.comp D₂) D₀ β.hom = β₀.hom)
    {A : I ⥤ C} {B : I ⥤ D} {Z : I ⥤ E}
    (u : A ⟶ B ⋙ R₁) (k : B ⟶ Z ⋙ R₂) (v : A ⟶ Z ⋙ R₃)
    (hk : u ≫ Functor.whiskerRight k R₁ ≫ Functor.whiskerLeft Z β₀.hom ≫ Functor.whiskerLeft Z α₀.hom = v) :
    ((D₃.whiskerRight I).homEquiv A Z).symm v =
      Functor.whiskerLeft A
          (α.hom ≫ β.hom) ≫
        Functor.whiskerRight (((D₁.whiskerRight I).homEquiv A B).symm u) L₂ ≫ ((D₂.whiskerRight I).homEquiv B Z).symm k := by
  ext X
  rw [Stacks.CategoryTheory.Adjunction.whiskerRight_homEquiv_symm_app, ← hk]
  have happ : (u ≫ Functor.whiskerRight k R₁ ≫ Functor.whiskerLeft Z β₀.hom ≫ Functor.whiskerLeft Z α₀.hom).app X =
      ((u ≫ Functor.whiskerRight k R₁ ≫
        Functor.whiskerLeft Z β₀.hom).app X) ≫
        α₀.hom.app (Z.obj X) := by simp [Category.assoc]
  rw [happ, ← hconjT,
    Stacks.CategoryTheory.homEquiv_symm_conjugateEquiv _ _ α.hom]
  have happ2 : (u ≫ Functor.whiskerRight k R₁ ≫
        Functor.whiskerLeft Z β₀.hom).app X =
      (u.app X ≫ R₁.map (k.app X)) ≫
        β₀.hom.app (Z.obj X) := by simp [Category.assoc]
  rw [happ2, ← hconjC]
  have hstep := Stacks.CategoryTheory.homEquiv_symm_conjugateEquiv
    ((D₁.comp D₂))
    D₀
    β.hom
    (X := (A.obj X))
    (Y := (Z.obj X))
    ((u.app X ≫ R₁.map (k.app X)))
  rw [hstep]
  have hγ : ((D₁.comp D₂).homEquiv _ _).symm
        (u.app X ≫ R₁.map (k.app X)) =
      L₂.map ((((D₁.whiskerRight I).homEquiv A B).symm u).app X) ≫ (((D₂.whiskerRight I).homEquiv B Z).symm k).app X := by
    have e2 : D₂.homEquiv _ _ ((((D₂.whiskerRight I).homEquiv B Z).symm k).app X) = k.app X := by
      rw [Stacks.CategoryTheory.Adjunction.whiskerRight_homEquiv_symm_app, Equiv.apply_symm_apply]
    rw [← e2, Stacks.CategoryTheory.Adjunction.comp_homEquiv_symm_comp,
      Equiv.symm_apply_apply, ← Stacks.CategoryTheory.Adjunction.whiskerRight_homEquiv_symm_app]
  rw [hγ]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.assoc]

end HodgeAtoms.Stack
