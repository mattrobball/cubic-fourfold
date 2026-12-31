module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.section_laws
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_chain_rule

/-!
# Comparing composite differentials along a 2-isomorphism
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

/-- Two composites of differentials along 2-isomorphic composites of maps correspond, when
differentials along the first composite are unique. -/
theorem dmRelativeDifferential_comp_twoIso {B₀ B₁ B₂ X₀ X₁ X₂ : StackInGroupoids.{u}}
    (b₀ : IsDeligneMumford B₀) (b₁ : IsDeligneMumford B₁) (b₂ : IsDeligneMumford B₂)
    (x₀ : IsDeligneMumford X₀) (x₁ : IsDeligneMumford X₁) (x₂ : IsDeligneMumford X₂)
    (p₀ : StackInGroupoids.Hom X₀ B₀) (p₁ : StackInGroupoids.Hom X₁ B₁)
    (p₂ : StackInGroupoids.Hom X₂ B₂) {f f' : StackInGroupoids.Hom X₀ X₁}
    {g g' : StackInGroupoids.Hom X₁ X₂} (η : Cell(X₀, X₂; f.vcomp g, f'.vcomp g'))
    {df : (dmModulePullback f x₁ x₀).obj (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₁ b₁ x₁).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₀ b₀ x₀).structureMap).1}
    {dg : (dmModulePullback g x₂ x₁).obj (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₁ b₁ x₁).structureMap).1}
    {df' : (dmModulePullback f' x₁ x₀).obj (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₁ b₁ x₁).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₀ b₀ x₀).structureMap).1}
    {dg' : (dmModulePullback g' x₂ x₁).obj (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₁ b₁ x₁).structureMap).1}
    (hf : DmRelativeDifferentialOnSections b₁ x₁ b₀ x₀ p₁ p₀ f df)
    (hg : DmRelativeDifferentialOnSections b₂ x₂ b₁ x₁ p₂ p₁ g dg)
    (hf' : DmRelativeDifferentialOnSections b₁ x₁ b₀ x₀ p₁ p₀ f' df')
    (hg' : DmRelativeDifferentialOnSections b₂ x₂ b₁ x₁ p₂ p₁ g' dg')
    (huniq : ∀ e₁ e₂ : (dmModulePullback (f.vcomp g) x₂ x₀).obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1 ⟶
          (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₀ b₀ x₀).structureMap).1,
      DmRelativeDifferentialOnSections b₂ x₂ b₀ x₀ p₂ p₀ (f.vcomp g) e₁ →
      DmRelativeDifferentialOnSections b₂ x₂ b₀ x₀ p₂ p₀ (f.vcomp g) e₂ → e₁ = e₂) :
    (dmModulePullbackComp f g x₀ x₁ x₂).inv.app (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1 ≫
        (dmModulePullback f x₁ x₀).map dg ≫ df =
      (etalePullbackTwoIso x₂ x₀ η).hom.app (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1 ≫
        (dmModulePullbackComp f' g' x₀ x₁ x₂).inv.app (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1 ≫
          (dmModulePullback f' x₁ x₀).map dg' ≫ df' :=
  huniq _ _ (dmRelativeDifferentialChainRule b₀ b₁ b₂ x₀ x₁ x₂ p₀ p₁ p₂ f g hf hg)
    (dmRelativeDifferentialOnSections_twoIso b₂ x₂ b₀ x₀ p₂ p₀ η _
      (dmRelativeDifferentialChainRule b₀ b₁ b₂ x₀ x₁ x₂ p₀ p₁ p₂ f' g' hf' hg'))

end HodgeAtoms
