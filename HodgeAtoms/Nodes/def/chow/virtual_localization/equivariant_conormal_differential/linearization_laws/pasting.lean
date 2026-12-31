module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_chain_rule
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {B₀ B₁ B₂ X₀ X₁ X₂ : StackInGroupoids.{u}}

/-- Base-change comparisons on composable squares compose to the comparison of the pasted
square: the comparison of the pasted square is the composite `(f ≫ g)^* ⟶ f^* g^*` of the
composition isomorphism with the pullbacks of the two comparisons. -/
theorem dmRelativeDifferentialOnSections_comp
    (b₀ : IsDeligneMumford B₀) (b₁ : IsDeligneMumford B₁) (b₂ : IsDeligneMumford B₂)
    (x₀ : IsDeligneMumford X₀) (x₁ : IsDeligneMumford X₁) (x₂ : IsDeligneMumford X₂)
    (p₀ : StackInGroupoids.Hom X₀ B₀) (p₁ : StackInGroupoids.Hom X₁ B₁)
    (p₂ : StackInGroupoids.Hom X₂ B₂) (f : StackInGroupoids.Hom X₀ X₁)
    (g : StackInGroupoids.Hom X₁ X₂)
    {df : (dmModulePullback f x₁ x₀).obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₁ b₁ x₁).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₀ b₀ x₀).structureMap).1}
    {dg : (dmModulePullback g x₂ x₁).obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₁ b₁ x₁).structureMap).1}
    {e : (dmModulePullback (f.vcomp g) x₂ x₀).obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₀ b₀ x₀).structureMap).1}
    (hf : DmRelativeDifferentialOnSections b₁ x₁ b₀ x₀ p₁ p₀ f df)
    (hg : DmRelativeDifferentialOnSections b₂ x₂ b₁ x₁ p₂ p₁ g dg)
    (he : DmRelativeDifferentialOnSections b₂ x₂ b₀ x₀ p₂ p₀ (f.vcomp g) e)
    (fbot : StackInGroupoids.Hom B₀ B₂)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X₀.toSchPseudofunctor) (G := B₂.toSchPseudofunctor))
      ((f.vcomp g).vcomp p₂) (p₀.vcomp fbot)) :
    e = (dmModulePullbackComp f g x₀ x₁ x₂).inv.app
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1 ≫
      (dmModulePullback f x₁ x₀).map dg ≫ df := by
  obtain ⟨d, _hd, huniq⟩ :=
    dmRelativeDifferentialOnSquare b₂ x₂ b₀ x₀ p₂ p₀ (f.vcomp g) fbot cell
  exact (huniq e he).trans (huniq _ (dmRelativeDifferentialChainRule
    b₀ b₁ b₂ x₀ x₁ x₂ p₀ p₁ p₂ f g hf hg)).symm

/-- A module map satisfying the section equation of a square is unique. -/
theorem dmRelativeDifferentialOnSections_unique
    (b₂ : IsDeligneMumford B₂) (x₂ : IsDeligneMumford X₂)
    (b₀ : IsDeligneMumford B₀) (x₀ : IsDeligneMumford X₀)
    (p₂ : StackInGroupoids.Hom X₂ B₂) (p₀ : StackInGroupoids.Hom X₀ B₀)
    (g : StackInGroupoids.Hom X₀ X₂)
    (fbot : StackInGroupoids.Hom B₀ B₂)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X₀.toSchPseudofunctor) (G := B₂.toSchPseudofunctor))
      (g.vcomp p₂) (p₀.vcomp fbot))
    {d₁ d₂ : (dmModulePullback g x₂ x₀).obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₀ b₀ x₀).structureMap).1}
    (h₁ : DmRelativeDifferentialOnSections b₂ x₂ b₀ x₀ p₂ p₀ g d₁)
    (h₂ : DmRelativeDifferentialOnSections b₂ x₂ b₀ x₀ p₂ p₀ g d₂) : d₁ = d₂ := by
  obtain ⟨d, _hd, huniq⟩ := dmRelativeDifferentialOnSquare b₂ x₂ b₀ x₀ p₂ p₀ g fbot cell
  exact (huniq d₁ h₁).trans (huniq d₂ h₂).symm

/-- The section equation is invariant under replacing a square by an equal one, with the
module-pullback congruence in front. -/
theorem dmRelativeDifferentialOnSections_congr
    {X Y X' Y' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    (p : StackInGroupoids.Hom Y X) (p' : StackInGroupoids.Hom Y' X')
    {g g' : StackInGroupoids.Hom Y' Y} (hg : g = g')
    {d' : (dmModulePullback g' hY hY').obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).1}
    (hd' : DmRelativeDifferentialOnSections hX hY hX' hY' p p' g' d') :
    DmRelativeDifferentialOnSections hX hY hX' hY' p p' g
      ((dmModulePullbackCongr hY hY' hg).hom.app
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1 ≫ d') := by
  cases hg
  rw [dmRelativeDifferentialOnSections_iff] at hd' ⊢
  have hcongr : ∀ (h : g = g), (dmModulePullbackCongr hY hY' h).hom.app
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1 = 𝟙 _ := by
    intro h
    rw [dmModulePullbackCongr_def]
    have hh : congrArg (fun k => dmModulePullback k hY hY') h = rfl := Subsingleton.elim _ _
    rw [hh]
    simp
  rw [hcongr, Category.id_comp]
  exact hd'

/-- Two maps satisfying the section equation for equal squares agree after the
module-pullback congruence. -/
theorem dmRelativeDifferentialOnSections_eq_of_congr
    (b₂ : IsDeligneMumford B₂) (x₂ : IsDeligneMumford X₂)
    (b₀ : IsDeligneMumford B₀) (x₀ : IsDeligneMumford X₀)
    (p₂ : StackInGroupoids.Hom X₂ B₂) (p₀ : StackInGroupoids.Hom X₀ B₀)
    {g g' : StackInGroupoids.Hom X₀ X₂} (hg : g = g')
    (fbot : StackInGroupoids.Hom B₀ B₂)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X₀.toSchPseudofunctor) (G := B₂.toSchPseudofunctor))
      (g.vcomp p₂) (p₀.vcomp fbot))
    {d : (dmModulePullback g x₂ x₀).obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₀ b₀ x₀).structureMap).1}
    {d' : (dmModulePullback g' x₂ x₀).obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1 ⟶
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₀ b₀ x₀).structureMap).1}
    (h : DmRelativeDifferentialOnSections b₂ x₂ b₀ x₀ p₂ p₀ g d)
    (h' : DmRelativeDifferentialOnSections b₂ x₂ b₀ x₀ p₂ p₀ g' d') :
    d = (dmModulePullbackCongr x₂ x₀ hg).hom.app
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p₂ b₂ x₂).structureMap).1 ≫ d' :=
  dmRelativeDifferentialOnSections_unique b₂ x₂ b₀ x₀ p₂ p₀ g fbot cell h
    (dmRelativeDifferentialOnSections_congr b₂ x₂ b₀ x₀ p₂ p₀ hg h')

end HodgeAtoms
