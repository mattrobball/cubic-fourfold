module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.differential_compare
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_laws.pasting
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.etale_square_pasting
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change

/-!
# Differentials of composable squares: comparison and cancellation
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

/-- Two composites of differentials along 2-isomorphic composites of maps correspond, when the
maps of the first composite lie in 2-commutative squares. -/
theorem dmRelativeDifferential_comp_twoIso_of_squares {B₀ B₁ B₂ X₀ X₁ X₂ : StackInGroupoids.{u}}
    (b₀ : IsDeligneMumford B₀) (b₁ : IsDeligneMumford B₁) (b₂ : IsDeligneMumford B₂)
    (x₀ : IsDeligneMumford X₀) (x₁ : IsDeligneMumford X₁) (x₂ : IsDeligneMumford X₂)
    (p₀ : StackInGroupoids.Hom X₀ B₀) (p₁ : StackInGroupoids.Hom X₁ B₁)
    (p₂ : StackInGroupoids.Hom X₂ B₂) {f f' : StackInGroupoids.Hom X₀ X₁}
    {g g' : StackInGroupoids.Hom X₁ X₂} (η : Cell(X₀, X₂; f.vcomp g, f'.vcomp g'))
    {k₁ : StackInGroupoids.Hom B₀ B₁} {k₂ : StackInGroupoids.Hom B₁ B₂}
    (cf : Cell(X₀, B₁; f.vcomp p₁, p₀.vcomp k₁)) (cg : Cell(X₁, B₂; g.vcomp p₂, p₁.vcomp k₂))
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
    (hg' : DmRelativeDifferentialOnSections b₂ x₂ b₁ x₁ p₂ p₁ g' dg') :
    (dmModulePullbackComp f g x₀ x₁ x₂).inv.app (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1 ≫
        (dmModulePullback f x₁ x₀).map dg ≫ df =
      (etalePullbackTwoIso x₂ x₀ η).hom.app (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1 ≫
        (dmModulePullbackComp f' g' x₀ x₁ x₂).inv.app (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1 ≫
          (dmModulePullback f' x₁ x₀).map dg' ≫ df' :=
  dmRelativeDifferential_comp_twoIso b₀ b₁ b₂ x₀ x₁ x₂ p₀ p₁ p₂ η hf hg hf' hg'
    (fun _ _ h₁ h₂ => dmRelativeDifferentialOnSections_unique b₂ x₂ b₀ x₀ p₂ p₀ (f.vcomp g)
      (k₁.vcomp k₂) (pasteSquareCells cg cf) h₁ h₂)

/-- If the pasted square is 2-Cartesian and the differential of the second square is an
isomorphism, so is the differential of the first square. -/
theorem isIso_dmRelativeDifferential_of_comp {B₀ B₁ B₂ X₀ X₁ X₂ : StackInGroupoids.{u}}
    (b₀ : IsDeligneMumford B₀) (b₁ : IsDeligneMumford B₁) (b₂ : IsDeligneMumford B₂)
    (x₀ : IsDeligneMumford X₀) (x₁ : IsDeligneMumford X₁) (x₂ : IsDeligneMumford X₂)
    (p₀ : StackInGroupoids.Hom X₀ B₀) (p₁ : StackInGroupoids.Hom X₁ B₁)
    (p₂ : StackInGroupoids.Hom X₂ B₂) (f : StackInGroupoids.Hom X₀ X₁)
    (g : StackInGroupoids.Hom X₁ X₂) (k : StackInGroupoids.Hom B₀ B₂)
    (cell : Cell(X₀, B₂; (f.vcomp g).vcomp p₂, p₀.vcomp k))
    (cart : IsTwoCartesian (f.vcomp g) p₀ p₂ k)
    {df : (dmModulePullback f x₁ x₀).obj (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₁ b₁ x₁).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₀ b₀ x₀).structureMap).1}
    {dg : (dmModulePullback g x₂ x₁).obj (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₁ b₁ x₁).structureMap).1}
    (hf : DmRelativeDifferentialOnSections b₁ x₁ b₀ x₀ p₁ p₀ f df)
    (hg : DmRelativeDifferentialOnSections b₂ x₂ b₁ x₁ p₂ p₁ g dg) [IsIso dg] : IsIso df := by
  obtain ⟨t, ht⟩ := (dmRelativeDifferentialBaseChange b₂ x₂ b₀ x₀ p₂ p₀ k (f.vcomp g) cart).exists
  have h := dmRelativeDifferentialOnSections_comp b₀ b₁ b₂ x₀ x₁ x₂ p₀ p₁ p₂ f g hf hg ht k cell
  have h₁ : IsIso ((dmModulePullbackComp f g x₀ x₁ x₂).inv.app
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1 ≫
        (dmModulePullback f x₁ x₀).map dg ≫ df) := h ▸ inferInstance
  have h₂ : IsIso ((dmModulePullback f x₁ x₀).map dg ≫ df) :=
    (isIso_comp_left_iff ((dmModulePullbackComp f g x₀ x₁ x₂).inv.app _) _).mp h₁
  exact (isIso_comp_left_iff ((dmModulePullback f x₁ x₀).map dg) df).mp h₂

end HodgeAtoms
