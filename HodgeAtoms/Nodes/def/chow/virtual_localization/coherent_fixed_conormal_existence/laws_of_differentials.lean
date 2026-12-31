module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.descent_compare
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.module_unit_law
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.composites_agree
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.differential_square_iso
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square

/-!
# The unit law and the cocycle law for the pulled back differentials

For an action that is the projection, the isomorphism on the pullback of the differentials given by
two differentials satisfies the unit law and the cocycle law as soon as the cells agree. All stacks
and all maps are arbitrary.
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

set_option quotPrecheck false in
local notation "Ω(" p ", " b ", " x ")" =>
  (sheafDifferentialPair (inducedEtaleRingedToposMorphism p b x).structureMap).1

/-- The unit law for the isomorphism on the pulled back differentials descended from two
differentials: the square of the unit sections, with a cell from the action along the unit to the
identity, is enough. -/
theorem twoTermUnitLaw_of_differentials {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {F X X' : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom F (schemeStack S)}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) F toBase)
    (hD : IsDeligneMumford (groupSchemeActionProduct G ⟨F, toBase⟩).X)
    (hX' : IsDeligneMumford X') {B₁ B₂ : StackInGroupoids.{u}}
    (b₁ : IsDeligneMumford B₁) (b₂ : IsDeligneMumford B₂) (π₁ : StackInGroupoids.Hom X' B₁)
    (π₂ : StackInGroupoids.Hom X B₂) (i : StackInGroupoids.Hom F X)
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨F, toBase⟩)
        hF hD).obj ((dmModulePullback i hX hF).obj Ω(π₂, b₂, hX)) ≅
      (dmModulePullback action.smul hF hD).obj ((dmModulePullback i hX hF).obj Ω(π₂, b₂, hX)))
    {q : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, toBase⟩).X F}
    {v : StackInGroupoids.Hom F (groupSchemeActionProduct G ⟨F, toBase⟩).X}
    (hv : v = action.unitMap) (hs : q = action.smul)
    (hq : q = groupSchemeActionProjectionPseudofunctor G ⟨F, toBase⟩)
    (j : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, toBase⟩).X X')
    (p a : StackInGroupoids.Hom X' X)
    (before : Cell((groupSchemeActionProduct G ⟨F, toBase⟩).X, X; q.vcomp i, j.vcomp p))
    (after : Cell((groupSchemeActionProduct G ⟨F, toBase⟩).X, X; q.vcomp i, j.vcomp a))
    (uX : StackInGroupoids.Hom X X') (cu : Cell(F, X'; v.vcomp j, i.vcomp uX))
    {o : StackInGroupoids.Hom X X} (ηp : Cell(X, X; uX.vcomp p, o)) (ηa : Cell(X, X; uX.vcomp a, o))
    (hunit : pasteSquareCells before cu ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i ηp =
      pasteSquareCells after cu ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i ηa)
    (pIso : (dmModulePullback p hX hX').obj Ω(π₂, b₂, hX) ≅ Ω(π₁, b₁, hX'))
    (aIso : (dmModulePullback a hX hX').obj Ω(π₂, b₂, hX) ≅ Ω(π₁, b₁, hX'))
    (hlin : HEq lin.hom (fixedModuleDescentIso i j p a q q before after hX hF hX' hD Ω(π₂, b₂, hX)
      (pIso ≪≫ aIso.symm)).hom)
    (hp : DmRelativeDifferentialOnSections b₂ hX b₁ hX' π₂ π₁ p pIso.hom)
    (ha : DmRelativeDifferentialOnSections b₂ hX b₁ hX' π₂ π₁ a aIso.hom)
    {ku : StackInGroupoids.Hom B₂ B₁} {ka : StackInGroupoids.Hom B₁ B₂}
    (su : Cell(X, B₁; uX.vcomp π₁, π₂.vcomp ku)) (sa : Cell(X', B₂; a.vcomp π₂, π₁.vcomp ka))
    (hd : ∃ d : (dmModulePullback uX hX' hX).obj Ω(π₁, b₁, hX') ⟶ Ω(π₂, b₂, hX),
      DmRelativeDifferentialOnSections b₁ hX' b₂ hX π₁ π₂ uX d ∧ IsIso d) :
    twoTermUnitLaw S G hF action hD lin := by
  obtain ⟨d, hd, hiso⟩ := hd
  exact twoTermUnitLaw_of_fixedModuleDescentIso hF hX action hD hX' i lin hv hs hq j p a before
    after uX cu ηp ηa hunit pIso aIso hlin d
    (dmRelativeDifferential_comp_twoIso_of_squares b₂ b₁ b₂ hX hX' hX π₂ π₁ π₂ (ηa ≪≫ ηp.symm)
      su sa hd ha hd hp)

/-- The cocycle law for the isomorphism on the pulled back differentials descended from two
differentials: it is enough that the cells agree along the maps of the triple product. -/
theorem twoTermCocycleLaw_of_differentials {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {F X X' X'' : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom F (schemeStack S)}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) F toBase)
    (hD : IsDeligneMumford (groupSchemeActionProduct G ⟨F, toBase⟩).X)
    (hX' : IsDeligneMumford X')
    (hT : IsDeligneMumford (tripDom (G := G) toBase)) (hX'' : IsDeligneMumford X'')
    {B₀ B₁ B₂ : StackInGroupoids.{u}}
    (b₀ : IsDeligneMumford B₀) (b₁ : IsDeligneMumford B₁) (b₂ : IsDeligneMumford B₂)
    (π₀ : StackInGroupoids.Hom X'' B₀) (π₁ : StackInGroupoids.Hom X' B₁)
    (π₂ : StackInGroupoids.Hom X B₂) (i : StackInGroupoids.Hom F X)
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨F, toBase⟩)
        hF hD).obj ((dmModulePullback i hX hF).obj Ω(π₂, b₂, hX)) ≅
      (dmModulePullback action.smul hF hD).obj ((dmModulePullback i hX hF).obj Ω(π₂, b₂, hX)))
    {q : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, toBase⟩).X F}
    {m b r : StackInGroupoids.Hom (tripDom (G := G) toBase)
      (groupSchemeActionProduct G ⟨F, toBase⟩).X}
    (hm : m = action.mulWhisker) (hb : b = action.assoc.vcomp action.actWhisker)
    (hr : r = action.faceDrop) (hs : q = action.smul)
    (hq : q = groupSchemeActionProjectionPseudofunctor G ⟨F, toBase⟩)
    (j : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, toBase⟩).X X')
    (p a : StackInGroupoids.Hom X' X)
    (before : Cell((groupSchemeActionProduct G ⟨F, toBase⟩).X, X; q.vcomp i, j.vcomp p))
    (after : Cell((groupSchemeActionProduct G ⟨F, toBase⟩).X, X; q.vcomp i, j.vcomp a))
    (i'' : StackInGroupoids.Hom (tripDom (G := G) toBase) X'')
    {mX bX rX : StackInGroupoids.Hom X'' X'}
    (cm : Cell(tripDom (G := G) toBase, X'; m.vcomp j, i''.vcomp mX))
    (cb : Cell(tripDom (G := G) toBase, X'; b.vcomp j, i''.vcomp bX))
    (cr : Cell(tripDom (G := G) toBase, X'; r.vcomp j, i''.vcomp rX))
    (e₁ : m.vcomp q = r.vcomp q) (e₂ : m.vcomp q = b.vcomp q) (e₃ : b.vcomp q = r.vcomp q)
    (η₁ : Cell(X'', X; mX.vcomp p, rX.vcomp p)) (η₂ : Cell(X'', X; mX.vcomp a, bX.vcomp a))
    (η₃ : Cell(X'', X; bX.vcomp p, rX.vcomp a))
    (hcell₁ : eqToIso (congrArg (fun k => k.vcomp i) e₁.symm) ≪≫ pasteSquareCells before cm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i'' η₁ = pasteSquareCells before cr)
    (hcell₂ : eqToIso (congrArg (fun k => k.vcomp i) e₂.symm) ≪≫ pasteSquareCells after cm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i'' η₂ = pasteSquareCells after cb)
    (hcell₃ : eqToIso (congrArg (fun k => k.vcomp i) e₃.symm) ≪≫ pasteSquareCells before cb ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i'' η₃ = pasteSquareCells after cr)
    (pIso : (dmModulePullback p hX hX').obj Ω(π₂, b₂, hX) ≅ Ω(π₁, b₁, hX'))
    (aIso : (dmModulePullback a hX hX').obj Ω(π₂, b₂, hX) ≅ Ω(π₁, b₁, hX'))
    (hlin : HEq lin.inv (fixedModuleDescentIso i j p a q q before after hX hF hX' hD Ω(π₂, b₂, hX)
      (pIso ≪≫ aIso.symm)).inv)
    (hp : DmRelativeDifferentialOnSections b₂ hX b₁ hX' π₂ π₁ p pIso.hom)
    (ha : DmRelativeDifferentialOnSections b₂ hX b₁ hX' π₂ π₁ a aIso.hom)
    {km kb : StackInGroupoids.Hom B₀ B₁} {kp ka : StackInGroupoids.Hom B₁ B₂}
    (sm : Cell(X'', B₁; mX.vcomp π₁, π₀.vcomp km)) (sb : Cell(X'', B₁; bX.vcomp π₁, π₀.vcomp kb))
    (sp : Cell(X', B₂; p.vcomp π₂, π₁.vcomp kp)) (sa : Cell(X', B₂; a.vcomp π₂, π₁.vcomp ka))
    (hdr : ∃ dr : (dmModulePullback rX hX' hX'').obj Ω(π₁, b₁, hX') ⟶ Ω(π₀, b₀, hX''),
      DmRelativeDifferentialOnSections b₁ hX' b₀ hX'' π₁ π₀ rX dr ∧ IsIso dr) :
    twoTermCocycleLaw S G hF action hD hT lin := by
  obtain ⟨dr, hdr, hiso⟩ := hdr
  obtain ⟨dm, db, h₁, h₂, h₃⟩ := exists_differentials_agree b₀ b₁ b₂ hX'' hX' hX π₀ π₁ π₂
    sm sb sp sa η₁ η₂ η₃ hp ha hdr
  exact twoTermCocycleLaw_of_fixedModuleDescentIso hF hX action hD hX' hT hX'' i lin hm hb hr hs hq
    j p a before after i'' cm cb cr e₁ e₂ e₃ η₁ η₂ η₃ hcell₁ hcell₂ hcell₃ pIso aIso hlin dm db dr
    h₁ h₂ h₃

end HodgeAtoms
