module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.square_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.differential_square_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.section_laws
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_laws.pasting

/-!
# Comparing the action on differentials through two action groupoids

A map between two pullbacks of the restricted differentials which corresponds to the pullbacks of
functions over one action groupoid corresponds to them over every action groupoid to which it maps.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
local notation "Rel(" p ", " hB ", " hX ")" =>
  (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hB hX).structureMap).1

/-- The differential of `p₂ ≅ q ≫ p` is the pullback of the differential of `p` followed by the
differential of `q`. -/
private theorem differential_factor {X X' X'' B B' B'' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (hX'' : IsDeligneMumford X'')
    (hB : IsDeligneMumford B) (hB' : IsDeligneMumford B') (hB'' : IsDeligneMumford B'')
    (t : StackInGroupoids.Hom X B) (t' : StackInGroupoids.Hom X' B')
    (t'' : StackInGroupoids.Hom X'' B'')
    (q : StackInGroupoids.Hom X'' X') (p : StackInGroupoids.Hom X' X)
    (p₂ : StackInGroupoids.Hom X'' X) (η : Cell(X'', X; p₂, q.vcomp p))
    (b₀ : StackInGroupoids.Hom B'' B) (bp : Cell(X'', B; p₂.vcomp t, t''.vcomp b₀))
    {x : (dmModulePullback p hX hX').obj Rel(t, hB, hX) ⟶ Rel(t', hB', hX')}
    (hx : DmRelativeDifferentialOnSections hB hX hB' hX' t t' p x)
    {d : (dmModulePullback q hX' hX'').obj Rel(t', hB', hX') ⟶ Rel(t'', hB'', hX'')}
    (hd : DmRelativeDifferentialOnSections hB' hX' hB'' hX'' t' t'' q d)
    {x₂ : (dmModulePullback p₂ hX hX'').obj Rel(t, hB, hX) ⟶ Rel(t'', hB'', hX'')}
    (hx₂ : DmRelativeDifferentialOnSections hB hX hB'' hX'' t t'' p₂ x₂) :
    x₂ = (etalePullbackTwoIso hX hX'' η).hom.app _ ≫
      (dmModulePullbackComp q p hX'' hX' hX).inv.app _ ≫ (dmModulePullback q hX' hX'').map x ≫ d := by
  let cp : Cell(X'', B; (q.vcomp p).vcomp t, t''.vcomp b₀) :=
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) η t).symm ≪≫ bp
  obtain ⟨e, he, -⟩ := dmRelativeDifferentialOnSquare hB hX hB'' hX'' t t'' (q.vcomp p) b₀ cp
  have h₁ := dmRelativeDifferentialOnSections_comp hB'' hB' hB hX'' hX' hX t'' t' t q p hd hx he b₀ cp
  have h₂ := dmRelativeDifferentialOnSections_twoIso hB hX hB'' hX'' t t'' η e he
  rw [h₁] at h₂
  exact dmRelativeDifferentialOnSections_unique hB hX hB'' hX'' t t'' p₂ b₀ bp hx₂ h₂

/-- Let `q : X'' ⟶ X'` be a map of action groupoids over a base change of the base of `X`. If `β`
corresponds to the pullbacks of functions `x₂`, `y₂` along the projection and the action of `X''`,
it corresponds to the pullbacks of functions `x`, `y` along those of `X'`. -/
theorem squarePullbackMap_of_changed_differentials {F X F' X' X'' B B' B'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hF' : IsDeligneMumford F')
    (hX' : IsDeligneMumford X') (hX'' : IsDeligneMumford X'')
    (hB : IsDeligneMumford B) (hB' : IsDeligneMumford B') (hB'' : IsDeligneMumford B'')
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom F' X')
    (j : StackInGroupoids.Hom F' X'') (q : StackInGroupoids.Hom X'' X')
    (p a : StackInGroupoids.Hom X' X) (p₂ a₂ : StackInGroupoids.Hom X'' X)
    (p' a' : StackInGroupoids.Hom F' F)
    (before : Cell(F', X; p'.vcomp i, h.vcomp p)) (after : Cell(F', X; a'.vcomp i, h.vcomp a))
    (before₂ : Cell(F', X; p'.vcomp i, j.vcomp p₂)) (after₂ : Cell(F', X; a'.vcomp i, j.vcomp a₂))
    (c' : Cell(F', X'; h, j.vcomp q))
    (ηp : Cell(X'', X; p₂, q.vcomp p)) (ηa : Cell(X'', X; a₂, q.vcomp a))
    (hbefore : before₂ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j ηp =
      before ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c' p ≪≫
        Pseudofunctor.StrongTrans.associator j q p)
    (hafter : after₂ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j ηa =
      after ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c' a ≪≫
        Pseudofunctor.StrongTrans.associator j q a)
    (t : StackInGroupoids.Hom X B) (t' : StackInGroupoids.Hom X' B')
    (t'' : StackInGroupoids.Hom X'' B'')
    (b₀ : StackInGroupoids.Hom B'' B) (b₁ : StackInGroupoids.Hom B'' B')
    (bq : Cell(X'', B'; q.vcomp t', t''.vcomp b₁))
    (bp : Cell(X'', B; p₂.vcomp t, t''.vcomp b₀)) (ba : Cell(X'', B; a₂.vcomp t, t''.vcomp b₀))
    (cart : IsTwoCartesian (q.vcomp p) t'' t b₀)
    {x : (dmModulePullback p hX hX').obj Rel(t, hB, hX) ⟶ Rel(t', hB', hX')}
    {y : (dmModulePullback a hX hX').obj Rel(t, hB, hX) ⟶ Rel(t', hB', hX')} (hxi : IsIso x)
    (hx : DmRelativeDifferentialOnSections hB hX hB' hX' t t' p x)
    (hy : DmRelativeDifferentialOnSections hB hX hB' hX' t t' a y)
    {x₂ : (dmModulePullback p₂ hX hX'').obj Rel(t, hB, hX) ⟶ Rel(t'', hB'', hX'')}
    {y₂ : (dmModulePullback a₂ hX hX'').obj Rel(t, hB, hX) ⟶ Rel(t'', hB'', hX'')}
    (hx₂ : DmRelativeDifferentialOnSections hB hX hB'' hX'' t t'' p₂ x₂)
    (hy₂ : DmRelativeDifferentialOnSections hB hX hB'' hX'' t t'' a₂ y₂)
    (β : (dmModulePullback p' hF hF').obj ((dmModulePullback i hX hF).obj Rel(t, hB, hX)) ⟶
      (dmModulePullback a' hF hF').obj ((dmModulePullback i hX hF).obj Rel(t, hB, hX)))
    (hβ : β ≫ squarePullbackMap hF hX hF' hX'' i a₂ a' j after₂ y₂ =
      squarePullbackMap hF hX hF' hX'' i p₂ p' j before₂ x₂) :
    β ≫ squarePullbackMap hF hX hF' hX' i a a' h after y =
      squarePullbackMap hF hX hF' hX' i p p' h before x := by
  obtain ⟨d, hd, -⟩ := dmRelativeDifferentialOnSquare hB' hX' hB'' hX'' t' t'' q b₁ bq
  have hdi : IsIso d := @isIso_dmRelativeDifferential_of_comp _ _ _ _ _ _ hB'' hB' hB hX'' hX' hX
    t'' t' t q p b₀ ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ηp t).symm ≪≫ bp)
    cart _ _ hd hx hxi
  exact squarePullbackMap_change_group hF hX hF' hX' hX'' i h j q p a p₂ a₂ p' a' before after
    before₂ after₂ c' ηp ηa hbefore hafter x y d x₂ y₂
    (differential_factor hX hX' hX'' hB hB' hB'' t t' t'' q p p₂ ηp b₀ bp hx hd hx₂)
    (differential_factor hX hX' hX'' hB hB' hB'' t t' t'' q a a₂ ηa b₀ ba hy hd hy₂) β hβ

end HodgeAtoms
