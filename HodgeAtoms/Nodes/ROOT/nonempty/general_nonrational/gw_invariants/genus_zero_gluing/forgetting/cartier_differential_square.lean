module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.Arrow
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_chain_rule

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.differential_compare
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_laws.pasting
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.etale_square_pasting
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Compare the differential on a chart to the pullback of a differential.
Only the composite needs to lie in a specified commutative square. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_differential_composite"]
theorem forgettingCartier_differential_composite {B₀ B₁ B₁' B₂ X₀ X₁ X₁' X₂ : StackInGroupoids.{u}}
    (b₀ : IsDeligneMumford B₀) (b₁ : IsDeligneMumford B₁) (b₂ : IsDeligneMumford B₂)
    (x₀ : IsDeligneMumford X₀) (x₁ : IsDeligneMumford X₁) (x₂ : IsDeligneMumford X₂)
    (p₀ : StackInGroupoids.Hom X₀ B₀) (p₁ : StackInGroupoids.Hom X₁ B₁)
    (b₁' : IsDeligneMumford B₁') (x₁' : IsDeligneMumford X₁') (p₁' : StackInGroupoids.Hom X₁' B₁')
    (p₂ : StackInGroupoids.Hom X₂ B₂) {f : StackInGroupoids.Hom X₀ X₁} {f' : StackInGroupoids.Hom X₀ X₁'}
    {g : StackInGroupoids.Hom X₁ X₂} {g' : StackInGroupoids.Hom X₁' X₂} (η : Cell(X₀, X₂; f.vcomp g, f'.vcomp g'))
    {k : StackInGroupoids.Hom B₀ B₂}
    (cell : Cell(X₀, B₂; (f.vcomp g).vcomp p₂, p₀.vcomp k))
    {df : (dmModulePullback f x₁ x₀).obj (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₁ b₁ x₁).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₀ b₀ x₀).structureMap).1}
    {dg : (dmModulePullback g x₂ x₁).obj (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₁ b₁ x₁).structureMap).1}
    {df' : (dmModulePullback f' x₁' x₀).obj (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₁' b₁' x₁').structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₀ b₀ x₀).structureMap).1}
    {dg' : (dmModulePullback g' x₂ x₁').obj (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₁' b₁' x₁').structureMap).1}
    (hf : DmRelativeDifferentialOnSections b₁ x₁ b₀ x₀ p₁ p₀ f df)
    (hg : DmRelativeDifferentialOnSections b₂ x₂ b₁ x₁ p₂ p₁ g dg)
    (hf' : DmRelativeDifferentialOnSections b₁' x₁' b₀ x₀ p₁' p₀ f' df')
    (hg' : DmRelativeDifferentialOnSections b₂ x₂ b₁' x₁' p₂ p₁' g' dg') [IsIso df] [IsIso dg'] :
    Nonempty (Arrow.mk ((dmModulePullback f x₁ x₀).map dg) ≅ Arrow.mk df') := by
  let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1
  let α := (dmModulePullbackComp f g x₀ x₁ x₂).app Ω
  let β := (etalePullbackTwoIso x₂ x₀ η).app Ω
  let γ := (dmModulePullbackComp f' g' x₀ x₁' x₂).app Ω
  let τ := (dmModulePullback f' x₁' x₀).mapIso (asIso dg')
  have he : α.inv ≫ (dmModulePullback f x₁ x₀).map dg ≫ df =
      β.hom ≫ γ.inv ≫ τ.hom ≫ df' :=
    dmRelativeDifferentialOnSections_unique b₂ x₂ b₀ x₀ p₂ p₀ (f.vcomp g)
      k cell
      (dmRelativeDifferentialChainRule b₀ b₁ b₂ x₀ x₁ x₂ p₀ p₁ p₂ f g hf hg)
      (dmRelativeDifferentialOnSections_twoIso b₂ x₂ b₀ x₀ p₂ p₀ η _
        (dmRelativeDifferentialChainRule b₀ b₁' b₂ x₀ x₁' x₂ p₀ p₁' p₂ f' g' hf' hg'))
  refine ⟨Arrow.isoMk (α ≪≫ β ≪≫ γ.symm ≪≫ τ) (asIso df) ?_⟩
  change (α.hom ≫ β.hom ≫ γ.inv ≫ τ.hom) ≫ df' =
    (dmModulePullback f x₁ x₀).map dg ≫ df
  rw [Category.assoc, Category.assoc, Category.assoc, ← he, Iso.hom_inv_id_assoc]

/-- Compare the differential on a chart to the pullback of a differential.
The two intermediate curves and their bases may be different. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_differential_square"]
theorem forgettingCartier_differential_square {B₀ B₁ B₁' B₂ X₀ X₁ X₁' X₂ : StackInGroupoids.{u}}
    (b₀ : IsDeligneMumford B₀) (b₁ : IsDeligneMumford B₁) (b₂ : IsDeligneMumford B₂)
    (x₀ : IsDeligneMumford X₀) (x₁ : IsDeligneMumford X₁) (x₂ : IsDeligneMumford X₂)
    (p₀ : StackInGroupoids.Hom X₀ B₀) (p₁ : StackInGroupoids.Hom X₁ B₁)
    (b₁' : IsDeligneMumford B₁') (x₁' : IsDeligneMumford X₁') (p₁' : StackInGroupoids.Hom X₁' B₁')
    (p₂ : StackInGroupoids.Hom X₂ B₂) {f : StackInGroupoids.Hom X₀ X₁} {f' : StackInGroupoids.Hom X₀ X₁'}
    {g : StackInGroupoids.Hom X₁ X₂} {g' : StackInGroupoids.Hom X₁' X₂} (η : Cell(X₀, X₂; f.vcomp g, f'.vcomp g'))
    {k₁ : StackInGroupoids.Hom B₀ B₁} {k₂ : StackInGroupoids.Hom B₁ B₂}
    (cf : Cell(X₀, B₁; f.vcomp p₁, p₀.vcomp k₁)) (cg : Cell(X₁, B₂; g.vcomp p₂, p₁.vcomp k₂))
    {df : (dmModulePullback f x₁ x₀).obj (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₁ b₁ x₁).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₀ b₀ x₀).structureMap).1}
    {dg : (dmModulePullback g x₂ x₁).obj (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₁ b₁ x₁).structureMap).1}
    {df' : (dmModulePullback f' x₁' x₀).obj (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₁' b₁' x₁').structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₀ b₀ x₀).structureMap).1}
    {dg' : (dmModulePullback g' x₂ x₁').obj (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₁' b₁' x₁').structureMap).1}
    (hf : DmRelativeDifferentialOnSections b₁ x₁ b₀ x₀ p₁ p₀ f df)
    (hg : DmRelativeDifferentialOnSections b₂ x₂ b₁ x₁ p₂ p₁ g dg)
    (hf' : DmRelativeDifferentialOnSections b₁' x₁' b₀ x₀ p₁' p₀ f' df')
    (hg' : DmRelativeDifferentialOnSections b₂ x₂ b₁' x₁' p₂ p₁' g' dg') [IsIso df] [IsIso dg'] :
    Nonempty (Arrow.mk ((dmModulePullback f x₁ x₀).map dg) ≅ Arrow.mk df') := by
  exact forgettingCartier_differential_composite b₀ b₁ b₂ x₀ x₁ x₂ p₀ p₁ b₁' x₁' p₁' p₂
    η (pasteSquareCells cg cf) hf hg hf' hg'

end HodgeAtoms.Stack
