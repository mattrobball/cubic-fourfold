module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.change_group_differentials

/-!
# Isomorphisms which correspond to the pullback of functions

Let `i : F ⟶ X` be a map of stacks and let `p, a : X'' ⟶ X` be the projection and the action map of
an action groupoid. An isomorphism between the two pullbacks of the restricted differentials of `X`
corresponds to the pullback of functions if it is compatible with the pullbacks of differentials
along `p` and `a`. This passes to every action groupoid to which `X''` maps.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
local notation "Rel(" p ", " hB ", " hX ")" =>
  (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hB hX).structureMap).1
local notation "hSch" => schemeStack_isDeligneMumford

/-- The isomorphism `l` is an isomorphism between the pullbacks along `p'` and `a'` of the restricted
differentials of `X` over `S` which corresponds, around the squares `before` and `after`, to the
pullbacks of functions along `p` and `a` into the differentials of `X''` over `S''`. -/
def RestrictsDifferentials {S S'' : Scheme.{u}} {F X F' X'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hF' : IsDeligneMumford F')
    (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X) (j : StackInGroupoids.Hom F' X'')
    (p a : StackInGroupoids.Hom X'' X) (p' a' : StackInGroupoids.Hom F' F)
    (before : Cell(F', X; p'.vcomp i, j.vcomp p)) (after : Cell(F', X; a'.vcomp i, j.vcomp a))
    (t : StackInGroupoids.Hom X (schemeStack S)) (t'' : StackInGroupoids.Hom X'' (schemeStack S''))
    {A B : DifferentialStackModules F'} (l : A ≅ B) : Prop :=
  ∃ (β : (dmModulePullback p' hF hF').obj ((dmModulePullback i hX hF).obj (dmBaseDifferentials hX t)) ≅
      (dmModulePullback a' hF hF').obj ((dmModulePullback i hX hF).obj (dmBaseDifferentials hX t)))
    (x : (dmModulePullback p hX hX'').obj (dmBaseDifferentials hX t) ⟶ dmBaseDifferentials hX'' t'')
    (y : (dmModulePullback a hX hX'').obj (dmBaseDifferentials hX t) ⟶ dmBaseDifferentials hX'' t''),
    HEq l β ∧
    DmRelativeDifferentialOnSections (hSch S) hX (hSch S'') hX'' t t'' p x ∧
    DmRelativeDifferentialOnSections (hSch S) hX (hSch S'') hX'' t t'' a y ∧
    β.hom ≫ squarePullbackMap hF hX hF' hX'' i a a' j after y =
      squarePullbackMap hF hX hF' hX'' i p p' j before x

/-- The isomorphism `l` is an isomorphism between the pullbacks along `p'` and `s` of the restricted
differentials of `X` over `S` which corresponds, around the squares `before` and `after`, to the
pullbacks of functions along `p` and `a` into the differentials of `X'` over any stack for which
`q : X'' ⟶ X'` lies over a map from `S''`. -/
def RestrictsDifferentialsAlong {S S'' : Scheme.{u}} {F X F' X' X'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hF' : IsDeligneMumford F')
    (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom F' X')
    (p a : StackInGroupoids.Hom X' X) (p' s : StackInGroupoids.Hom F' F)
    (before : Cell(F', X; p'.vcomp i, h.vcomp p)) (after : Cell(F', X; s.vcomp i, h.vcomp a))
    (q : StackInGroupoids.Hom X'' X')
    (t : StackInGroupoids.Hom X (schemeStack S)) (t'' : StackInGroupoids.Hom X'' (schemeStack S''))
    {A B : DifferentialStackModules F'} (l : A ≅ B) : Prop :=
  ∃ (β : (dmModulePullback p' hF hF').obj ((dmModulePullback i hX hF).obj (dmBaseDifferentials hX t)) ≅
      (dmModulePullback s hF hF').obj ((dmModulePullback i hX hF).obj (dmBaseDifferentials hX t))),
    HEq l β ∧
    ∀ (B' : StackInGroupoids.{u}) (hB' : IsDeligneMumford B') (t' : StackInGroupoids.Hom X' B')
      (b₁ : StackInGroupoids.Hom (schemeStack S'') B') (_ : Cell(X'', B'; q.vcomp t', t''.vcomp b₁))
      (x : (dmModulePullback p hX hX').obj (dmBaseDifferentials hX t) ⟶ Rel(t', hB', hX'))
      (y : (dmModulePullback a hX hX').obj (dmBaseDifferentials hX t) ⟶ Rel(t', hB', hX')), IsIso x →
      DmRelativeDifferentialOnSections (hSch S) hX hB' hX' t t' p x →
      DmRelativeDifferentialOnSections (hSch S) hX hB' hX' t t' a y →
      β.hom ≫ squarePullbackMap hF hX hF' hX' i a s h after y =
        squarePullbackMap hF hX hF' hX' i p p' h before x

/-- The isomorphism descended from two isomorphisms onto the differentials of the action groupoid
which pull back functions corresponds to the pullback of functions. -/
theorem RestrictsDifferentials.of_descent {S S'' : Scheme.{u}} {F X F' X'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hF' : IsDeligneMumford F')
    (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X) (j : StackInGroupoids.Hom F' X'')
    (p a : StackInGroupoids.Hom X'' X) (p' a' : StackInGroupoids.Hom F' F)
    (before : Cell(F', X; p'.vcomp i, j.vcomp p)) (after : Cell(F', X; a'.vcomp i, j.vcomp a))
    (t : StackInGroupoids.Hom X (schemeStack S)) (t'' : StackInGroupoids.Hom X'' (schemeStack S''))
    {A B : DifferentialStackModules F'} (l : A ≅ B)
    (x : (dmModulePullback p hX hX'').obj (dmBaseDifferentials hX t) ≅ dmBaseDifferentials hX'' t'')
    (y : (dmModulePullback a hX hX'').obj (dmBaseDifferentials hX t) ≅ dmBaseDifferentials hX'' t'')
    (hx : DmRelativeDifferentialOnSections (hSch S) hX (hSch S'') hX'' t t'' p x.hom)
    (hy : DmRelativeDifferentialOnSections (hSch S) hX (hSch S'') hX'' t t'' a y.hom)
    (hl : HEq l (fixedModuleDescentIso i j p a p' a' before after hX hF hX'' hF'
      (dmBaseDifferentials hX t) (x ≪≫ y.symm))) :
    RestrictsDifferentials hF hX hF' hX'' i j p a p' a' before after t t'' l :=
  ⟨_, x.hom, y.hom, hl, hx, hy, fixedModuleDescentIso_hom_comp_squarePullbackMap hF hX hF' hX''
    i j p a p' a' before after x y⟩

/-- The property only depends on the isomorphism. -/
theorem RestrictsDifferentials.of_heq {S S'' : Scheme.{u}} {F X F' X'' : StackInGroupoids.{u}}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X} {hF' : IsDeligneMumford F'}
    {hX'' : IsDeligneMumford X''}
    {i : StackInGroupoids.Hom F X} {j : StackInGroupoids.Hom F' X''}
    {p a : StackInGroupoids.Hom X'' X} {p' a' : StackInGroupoids.Hom F' F}
    {before : Cell(F', X; p'.vcomp i, j.vcomp p)} {after : Cell(F', X; a'.vcomp i, j.vcomp a)}
    {t : StackInGroupoids.Hom X (schemeStack S)} {t'' : StackInGroupoids.Hom X'' (schemeStack S'')}
    {A B A₁ B₁ : DifferentialStackModules F'} {l : A ≅ B} {l₁ : A₁ ≅ B₁} (hl : HEq l₁ l)
    (H : RestrictsDifferentials hF hX hF' hX'' i j p a p' a' before after t t'' l) :
    RestrictsDifferentials hF hX hF' hX'' i j p a p' a' before after t t'' l₁ := by
  obtain ⟨β, x, y, h, H⟩ := H
  exact ⟨β, x, y, hl.trans h, H⟩

/-- An isomorphism between the pullbacks along `p'` and `s` which corresponds to the pullback of
functions along `q` satisfies the equation of the two squares. -/
theorem RestrictsDifferentialsAlong.comp_squarePullbackMap {S S'' : Scheme.{u}}
    {F X F' X' X'' : StackInGroupoids.{u}}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X} {hF' : IsDeligneMumford F'}
    {hX' : IsDeligneMumford X'}
    {i : StackInGroupoids.Hom F X} {h : StackInGroupoids.Hom F' X'}
    {p a : StackInGroupoids.Hom X' X} {p' s : StackInGroupoids.Hom F' F}
    {before : Cell(F', X; p'.vcomp i, h.vcomp p)} {after : Cell(F', X; s.vcomp i, h.vcomp a)}
    {q : StackInGroupoids.Hom X'' X'}
    {t : StackInGroupoids.Hom X (schemeStack S)} {t'' : StackInGroupoids.Hom X'' (schemeStack S'')}
    {l : (dmModulePullback p' hF hF').obj
        ((dmModulePullback i hX hF).obj (dmBaseDifferentials hX t)) ≅
      (dmModulePullback s hF hF').obj ((dmModulePullback i hX hF).obj (dmBaseDifferentials hX t))}
    (H : RestrictsDifferentialsAlong hF hX hF' hX' i h p a p' s before after q t t'' l)
    {B' : StackInGroupoids.{u}} (hB' : IsDeligneMumford B') (t' : StackInGroupoids.Hom X' B')
    (b₁ : StackInGroupoids.Hom (schemeStack S'') B') (bq : Cell(X'', B'; q.vcomp t', t''.vcomp b₁))
    (x : (dmModulePullback p hX hX').obj (dmBaseDifferentials hX t) ⟶ Rel(t', hB', hX'))
    (y : (dmModulePullback a hX hX').obj (dmBaseDifferentials hX t) ⟶ Rel(t', hB', hX'))
    (hxi : IsIso x)
    (hx : DmRelativeDifferentialOnSections (hSch S) hX hB' hX' t t' p x)
    (hy : DmRelativeDifferentialOnSections (hSch S) hX hB' hX' t t' a y) :
    l.hom ≫ squarePullbackMap hF hX hF' hX' i a s h after y =
      squarePullbackMap hF hX hF' hX' i p p' h before x := by
  obtain ⟨β, hβ, H⟩ := H
  obtain rfl := eq_of_heq hβ
  exact H B' hB' t' b₁ bq x y hxi hx hy

/-- Let `q : X'' ⟶ X'` be a map of action groupoids over a base change of the base of `X`. An
isomorphism which corresponds to the pullback of functions over `X''` corresponds to the pullback of
functions along `q`, for an action map `s` on `F` equal to the projection. -/
theorem RestrictsDifferentials.along {S S'' : Scheme.{u}} {F X F' X' X'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hF' : IsDeligneMumford F')
    (hX' : IsDeligneMumford X') (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom F' X')
    (j : StackInGroupoids.Hom F' X'') (q : StackInGroupoids.Hom X'' X')
    (p a : StackInGroupoids.Hom X' X) (p₂ a₂ : StackInGroupoids.Hom X'' X)
    {p' s m : StackInGroupoids.Hom F' F} (hs : s = p') (hm : p' = m)
    (before : Cell(F', X; p'.vcomp i, h.vcomp p)) (C : Cell(F', X; m.vcomp i, h.vcomp a))
    (before₂ : Cell(F', X; p'.vcomp i, j.vcomp p₂)) (after₂ : Cell(F', X; p'.vcomp i, j.vcomp a₂))
    (c' : Cell(F', X'; h, j.vcomp q))
    (ηp : Cell(X'', X; p₂, q.vcomp p)) (ηa : Cell(X'', X; a₂, q.vcomp a))
    (hbefore : before₂ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j ηp =
      before ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c' p ≪≫
        Pseudofunctor.StrongTrans.associator j q p)
    (hafter : after₂ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j ηa =
      (eqc (congrArg (fun k => k.vcomp i) hm) ≪≫ C) ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c' a ≪≫
        Pseudofunctor.StrongTrans.associator j q a)
    (t : StackInGroupoids.Hom X (schemeStack S)) (t'' : StackInGroupoids.Hom X'' (schemeStack S''))
    (b₀ : StackInGroupoids.Hom (schemeStack S'') (schemeStack S))
    (bp : Cell(X'', schemeStack S; p₂.vcomp t, t''.vcomp b₀))
    (ba : Cell(X'', schemeStack S; a₂.vcomp t, t''.vcomp b₀))
    (hp : p₂ = q.vcomp p) (cart : IsTwoCartesian p₂ t'' t b₀)
    {A B : DifferentialStackModules F'} {l : A ≅ B}
    (H : RestrictsDifferentials hF hX hF' hX'' i j p₂ a₂ p' p' before₂ after₂ t t'' l) :
    RestrictsDifferentialsAlong hF hX hF' hX' i h p a p' s before
      (eqc (congrArg (fun k => k.vcomp i) (hs.trans hm)) ≪≫ C) q t t'' l := by
  subst hs
  subst hp
  obtain ⟨β, x₂, y₂, hβ, hx₂, hy₂, h₂⟩ := H
  refine ⟨β, hβ, fun B' hB' t' b₁ bq x y hxi hx hy => ?_⟩
  exact squarePullbackMap_of_changed_differentials hF hX hF' hX' hX'' (hSch S) hB' (hSch S'')
    i h j q p a _ a₂ _ _ before (eqc (congrArg (fun k => k.vcomp i) hm) ≪≫ C) before₂ after₂ c'
    ηp ηa hbefore hafter t t' t'' b₀ b₁ bq bp ba cart hxi hx hy hx₂ hy₂ β.hom h₂

end HodgeAtoms
