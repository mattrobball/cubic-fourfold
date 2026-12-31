module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.section_laws
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.differential_square_iso
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square

/-!
# Agreement of two composites of pullback maps

Two composites of maps of modules along 2-isomorphic composites of maps of stacks agree if they
correspond under the comparison isomorphisms of the pullbacks. Composites of differentials agree.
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

/-- The composites of maps of modules `f^* g^* M ⟶ f^* N ⟶ P` and `f'^* g'^* M ⟶ f'^* N ⟶ P` agree
along a 2-isomorphism of the composites of `f`, `g` and of `f'`, `g'`. -/
abbrev PullbackCompositesAgree {X₀ X₁ X₂ : StackInGroupoids.{u}}
    (x₀ : IsDeligneMumford X₀) (x₁ : IsDeligneMumford X₁) (x₂ : IsDeligneMumford X₂)
    {f f' : StackInGroupoids.Hom X₀ X₁} {g g' : StackInGroupoids.Hom X₁ X₂}
    (η : Cell(X₀, X₂; f.vcomp g, f'.vcomp g')) {M : Mod(X₂)} {N : Mod(X₁)} {P : Mod(X₀)}
    (dg : (dmModulePullback g x₂ x₁).obj M ⟶ N) (df : (dmModulePullback f x₁ x₀).obj N ⟶ P)
    (dg' : (dmModulePullback g' x₂ x₁).obj M ⟶ N)
    (df' : (dmModulePullback f' x₁ x₀).obj N ⟶ P) : Prop :=
  (dmModulePullbackComp f g x₀ x₁ x₂).inv.app M ≫ (dmModulePullback f x₁ x₀).map dg ≫ df =
    (etalePullbackTwoIso x₂ x₀ η).hom.app M ≫ (dmModulePullbackComp f' g' x₀ x₁ x₂).inv.app M ≫
      (dmModulePullback f' x₁ x₀).map dg' ≫ df'

set_option quotPrecheck false in
local notation "Ω(" p ", " b ", " x ")" =>
  (sheafDifferentialPair (inducedEtaleRingedToposMorphism p b x).structureMap).1

/-- Let `m`, `b` and `r` be maps `X₀ ⟶ X₁` and `g`, `a` maps `X₁ ⟶ X₂` over maps of the bases.
For a given differential along `r` there are differentials along `m` and `b` such that the
composites of differentials agree in three pairs. -/
theorem exists_differentials_agree {B₀ B₁ B₂ X₀ X₁ X₂ : StackInGroupoids.{u}}
    (b₀ : IsDeligneMumford B₀) (b₁ : IsDeligneMumford B₁) (b₂ : IsDeligneMumford B₂)
    (x₀ : IsDeligneMumford X₀) (x₁ : IsDeligneMumford X₁) (x₂ : IsDeligneMumford X₂)
    (p₀ : StackInGroupoids.Hom X₀ B₀) (p₁ : StackInGroupoids.Hom X₁ B₁)
    (p₂ : StackInGroupoids.Hom X₂ B₂) {m b r : StackInGroupoids.Hom X₀ X₁}
    {g a : StackInGroupoids.Hom X₁ X₂} {km kb : StackInGroupoids.Hom B₀ B₁}
    {kg ka : StackInGroupoids.Hom B₁ B₂}
    (cm : Cell(X₀, B₁; m.vcomp p₁, p₀.vcomp km)) (cb : Cell(X₀, B₁; b.vcomp p₁, p₀.vcomp kb))
    (cg : Cell(X₁, B₂; g.vcomp p₂, p₁.vcomp kg)) (ca : Cell(X₁, B₂; a.vcomp p₂, p₁.vcomp ka))
    (η₁ : Cell(X₀, X₂; m.vcomp g, r.vcomp g)) (η₂ : Cell(X₀, X₂; m.vcomp a, b.vcomp a))
    (η₃ : Cell(X₀, X₂; b.vcomp g, r.vcomp a))
    {dg : (dmModulePullback g x₂ x₁).obj Ω(p₂, b₂, x₂) ⟶ Ω(p₁, b₁, x₁)}
    {da : (dmModulePullback a x₂ x₁).obj Ω(p₂, b₂, x₂) ⟶ Ω(p₁, b₁, x₁)}
    {dr : (dmModulePullback r x₁ x₀).obj Ω(p₁, b₁, x₁) ⟶ Ω(p₀, b₀, x₀)}
    (hdg : DmRelativeDifferentialOnSections b₂ x₂ b₁ x₁ p₂ p₁ g dg)
    (hda : DmRelativeDifferentialOnSections b₂ x₂ b₁ x₁ p₂ p₁ a da)
    (hdr : DmRelativeDifferentialOnSections b₁ x₁ b₀ x₀ p₁ p₀ r dr) :
    ∃ (dm : (dmModulePullback m x₁ x₀).obj Ω(p₁, b₁, x₁) ⟶ Ω(p₀, b₀, x₀))
      (db : (dmModulePullback b x₁ x₀).obj Ω(p₁, b₁, x₁) ⟶ Ω(p₀, b₀, x₀)),
      PullbackCompositesAgree x₀ x₁ x₂ η₁ dg dm dg dr ∧
        PullbackCompositesAgree x₀ x₁ x₂ η₂ da dm da db ∧
        PullbackCompositesAgree x₀ x₁ x₂ η₃ dg db da dr := by
  obtain ⟨dm, hdm, -⟩ := dmRelativeDifferentialOnSquare b₁ x₁ b₀ x₀ p₁ p₀ m _ cm
  obtain ⟨db, hdb, -⟩ := dmRelativeDifferentialOnSquare b₁ x₁ b₀ x₀ p₁ p₀ b _ cb
  exact ⟨dm, db,
    dmRelativeDifferential_comp_twoIso_of_squares b₀ b₁ b₂ x₀ x₁ x₂ p₀ p₁ p₂ η₁ cm cg
      hdm hdg hdr hdg,
    dmRelativeDifferential_comp_twoIso_of_squares b₀ b₁ b₂ x₀ x₁ x₂ p₀ p₁ p₂ η₂ cm ca
      hdm hda hdb hda,
    dmRelativeDifferential_comp_twoIso_of_squares b₀ b₁ b₂ x₀ x₁ x₂ p₀ p₁ p₂ η₃ cb cg
      hdb hdg hdr hda⟩

end HodgeAtoms
