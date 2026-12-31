module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

open scoped Classical in
/-- The inclusion of the summand of the character `ψ` followed by the coordinate of `χ` is the
identity when `χ = ψ` and zero otherwise. -/
theorem groupAlgebraCoordIncl_whisker_comp_apply {X : StackInGroupoids.{u}} (r : ℕ)
    (H : DifferentialStackModules X) (ψ χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    ((λ_ H).inv ≫ (groupAlgebraCoordIncl X r ψ ▷ H)) ≫ groupAlgebraCoordApply r H χ =
      if χ = ψ then 𝟙 H else 0 := by
  rw [groupAlgebraCoordApply_def, Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    groupAlgebraCoordIncl_def, groupAlgebraCoordProj_def, Limits.Sigma.ι_π]
  by_cases h : χ = ψ
  · subst h
    rw [dite_eq_left rfl, ite_eq_left rfl, eqToHom_refl, MonoidalCategory.id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id]
  · have hne : ¬ (⟨ψ⟩ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r))) = ⟨χ⟩ :=
      fun h' => h (ULift.up_injective h').symm
    rw [dite_eq_right hne, ite_eq_right h, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
      Limits.comp_zero]

set_option quotPrecheck false in
/-- The endomorphism of a module given by an endomorphism of the structure sheaf. -/
local notation "act[" m ", " L "]" =>
  CategoryTheory.CategoryStruct.comp (MonoidalCategoryStruct.leftUnitor L).inv
    (CategoryTheory.CategoryStruct.comp (MonoidalCategoryStruct.whiskerRight m L)
      (MonoidalCategoryStruct.leftUnitor L).hom)

/-- Two endomorphisms of `p^* H` whose transposes agree on a section give projectors which agree
on that section. -/
theorem weightProjectorOfProjFormula_app_congr {Z X : StackInGroupoids.{u}}
    (r : ℕ) (p : StackInGroupoids.Hom Z X) (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (pf : StackProjectionFormulaData p hX hZ (groupAlgebraSheaf X r))
    (H : DifferentialStackModules X)
    (hH : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) H)
    (α t : (dmModulePullback p hX hZ).obj H ⟶ (dmModulePullback p hX hZ).obj H)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r))
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (s : H.val.obj (op U))
    (hs : ((dmModulePullbackAdj p hX hZ).homEquiv H _ α).val.app (op U) s =
      ((dmModulePullbackAdj p hX hZ).homEquiv H _ t).val.app (op U) s) :
    (dmModuleWeightProjectorOfProjFormula r p hX hZ pf H hH α χ).val.app (op U) s =
      (dmModuleWeightProjectorOfProjFormula r p hX hZ pf H hH t χ).val.app (op U) s := by
  rw [dmModuleWeightProjectorOfProjFormula_def, dmModuleWeightProjectorOfProjFormula_def,
    dmModuleCoactionOfProjFormula_def, dmModuleCoactionOfProjFormula_def, dmModuleCoaction_def,
    dmModuleCoaction_def]
  generalize (dmModulePullbackAdj p hX hZ).homEquiv H _ α = a at hs ⊢
  generalize (dmModulePullbackAdj p hX hZ).homEquiv H _ t = b at hs ⊢
  generalize (pf.moduleProjectionIso H hH).hom = e
  generalize groupAlgebraCoordApply r H χ = q
  exact congrArg (fun z => q.val.app (op U) (e.val.app (op U) z)) hs

open scoped Classical in
/-- If an endomorphism `m` of the structure sheaf of `Z` corresponds to the summand of `ψ` under the
projection formula, then the endomorphism of `p^* H` given by `m` has projector of `χ` equal to the
identity when `χ = ψ` and zero otherwise. -/
theorem weightProjectorOfProjFormula_unitEndomorphism {Z X : StackInGroupoids.{u}}
    (r : ℕ) (p : StackInGroupoids.Hom Z X) (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (pf : StackProjectionFormulaData p hX hZ (groupAlgebraSheaf X r))
    (H : DifferentialStackModules X)
    (hH : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) H)
    (m : 𝟙_ (DifferentialStackModules Z) ⟶ 𝟙_ (DifferentialStackModules Z))
    (ψ χ : TauCeti.SplitTorus.characterGroup (Fin r))
    (hm : (λ_ H).inv ≫ (groupAlgebraCoordIncl X r ψ ▷ H) ≫ (pf.moduleProjectionIso H hH).inv =
      (dmModulePullbackAdj p hX hZ).homEquiv H _ act[m, (dmModulePullback p hX hZ).obj H]) :
    dmModuleWeightProjectorOfProjFormula r p hX hZ pf H hH
      act[m, (dmModulePullback p hX hZ).obj H] χ = if χ = ψ then 𝟙 H else 0 := by
  rw [← groupAlgebraCoordIncl_whisker_comp_apply r H ψ χ, dmModuleWeightProjectorOfProjFormula_def,
    dmModuleCoactionOfProjFormula_def, dmModuleCoaction_def, ← hm]
  generalize pf.moduleProjectionIso H hH = e
  generalize groupAlgebraCoordApply r H χ = q
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

open scoped Classical in
/-- If the transpose of an endomorphism of `p^* H` agrees on a section `s` with the transpose of
multiplication by the monomial of `ψ`, then the projector of `χ` sends `s` to itself when `χ = ψ`
and to zero otherwise. -/
theorem weightProjectorOfProjFormula_app_monomial {Z X : StackInGroupoids.{u}}
    (r : ℕ) (p : StackInGroupoids.Hom Z X) (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (pf : StackProjectionFormulaData p hX hZ (groupAlgebraSheaf X r))
    (H : DifferentialStackModules X)
    (hH : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) H)
    (α : (dmModulePullback p hX hZ).obj H ⟶ (dmModulePullback p hX hZ).obj H)
    (m : 𝟙_ (DifferentialStackModules Z) ⟶ 𝟙_ (DifferentialStackModules Z))
    (ψ χ : TauCeti.SplitTorus.characterGroup (Fin r))
    (hm : (λ_ H).inv ≫ (groupAlgebraCoordIncl X r ψ ▷ H) ≫ (pf.moduleProjectionIso H hH).inv =
      (dmModulePullbackAdj p hX hZ).homEquiv H _ act[m, (dmModulePullback p hX hZ).obj H])
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (s : H.val.obj (op U))
    (hs : ((dmModulePullbackAdj p hX hZ).homEquiv H _ α).val.app (op U) s =
      ((dmModulePullbackAdj p hX hZ).homEquiv H _
        act[m, (dmModulePullback p hX hZ).obj H]).val.app (op U) s) :
    (dmModuleWeightProjectorOfProjFormula r p hX hZ pf H hH α χ).val.app (op U) s =
      if χ = ψ then s else 0 := by
  refine (weightProjectorOfProjFormula_app_congr r p hX hZ pf H hH α _ χ U s hs).trans ?_
  rw [weightProjectorOfProjFormula_unitEndomorphism r p hX hZ pf H hH m ψ χ hm]
  by_cases h : χ = ψ
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

end HodgeAtoms
