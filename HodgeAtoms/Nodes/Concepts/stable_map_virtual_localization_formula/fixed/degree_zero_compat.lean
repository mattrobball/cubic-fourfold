module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.differentials_compat
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.cotangent_augmentation.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.degree_zero_descent

/-!
# Descent isomorphisms and the action on differentials

Let `p, a : TX ⟶ X` be the projection and the action map of an action groupoid over the base. A map
from a complex with a descent isomorphism to the differentials of `X` is compatible with descent if
the descent isomorphism corresponds to the pullback of functions along `p` and `a`. This property
holds for maps through the cotangent complex, and it passes to a stack mapping to `X`.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
local notation "Rel(" p ", " hB ", " hX ")" =>
  (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hB hX).structureMap).1
local notation "hSch" => schemeStack_isDeligneMumford

/-- The map `β` between the pullbacks along `p'` and `a'` of the restricted differentials of `X`
corresponds, around the squares `before` and `after`, to the isomorphisms given by pullback of
functions along `p` and `a` into the relative differentials of `TX` over `B`. -/
def CorrespondsOnDifferentials {S : Scheme.{u}} {F X TF TX B : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hTF : IsDeligneMumford TF)
    (hTX : IsDeligneMumford TX) (hB : IsDeligneMumford B)
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p a : StackInGroupoids.Hom TX X) (p' a' : StackInGroupoids.Hom TF F)
    (before : Cell(TF, X; p'.vcomp i, h.vcomp p)) (after : Cell(TF, X; a'.vcomp i, h.vcomp a))
    (t : StackInGroupoids.Hom X (schemeStack S)) (t' : StackInGroupoids.Hom TX B)
    (β : (dmModulePullback p' hF hTF).obj ((dmModulePullback i hX hF).obj (dmBaseDifferentials hX t)) ⟶
      (dmModulePullback a' hF hTF).obj ((dmModulePullback i hX hF).obj (dmBaseDifferentials hX t))) :
    Prop :=
  ∀ (x : (dmModulePullback p hX hTX).obj (dmBaseDifferentials hX t) ⟶ Rel(t', hB, hTX))
    (y : (dmModulePullback a hX hTX).obj (dmBaseDifferentials hX t) ⟶ Rel(t', hB, hTX)),
    IsIso x → IsIso y →
    DmRelativeDifferentialOnSections (hSch S) hX hB hTX t t' p x →
    DmRelativeDifferentialOnSections (hSch S) hX hB hTX t t' a y →
    β ≫ squarePullbackMap hF hX hTF hTX i a a' h after y =
      squarePullbackMap hF hX hTF hTX i p p' h before x

/-- An isomorphism which corresponds to the pullback of functions along a map of action groupoids
`q` corresponds to the pullback of functions over every base `B` under which `q` lies over a map. -/
theorem RestrictsDifferentialsAlong.corresponds {S S'' : Scheme.{u}}
    {F X TF TX X'' : StackInGroupoids.{u}}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X} {hTF : IsDeligneMumford TF}
    {hTX : IsDeligneMumford TX}
    {i : StackInGroupoids.Hom F X} {h : StackInGroupoids.Hom TF TX}
    {p a : StackInGroupoids.Hom TX X} {p' s : StackInGroupoids.Hom TF F}
    {before : Cell(TF, X; p'.vcomp i, h.vcomp p)} {after : Cell(TF, X; s.vcomp i, h.vcomp a)}
    {q : StackInGroupoids.Hom X'' TX}
    {t : StackInGroupoids.Hom X (schemeStack S)} {t'' : StackInGroupoids.Hom X'' (schemeStack S'')}
    {l : (dmModulePullback p' hF hTF).obj
        ((dmModulePullback i hX hF).obj (dmBaseDifferentials hX t)) ≅
      (dmModulePullback s hF hTF).obj ((dmModulePullback i hX hF).obj (dmBaseDifferentials hX t))}
    (H : RestrictsDifferentialsAlong hF hX hTF hTX i h p a p' s before after q t t'' l)
    {B : StackInGroupoids.{u}} (hB : IsDeligneMumford B) (t' : StackInGroupoids.Hom TX B)
    (b₁ : StackInGroupoids.Hom (schemeStack S'') B) (bq : Cell(X'', B; q.vcomp t', t''.vcomp b₁)) :
    CorrespondsOnDifferentials hF hX hTF hTX hB i h p a p' s before after t t' l.hom :=
  fun x y hxi _ hx hy => H.comp_squarePullbackMap hB t' b₁ bq x y hxi hx hy

/-- The map `κ` from a complex `K` to the differentials of `X` is compatible with the isomorphism
`δ` between the derived pullbacks of `K` along `p` and `a`: there are isomorphisms given by pullback
of functions along `p` and `a` into the relative differentials of `TX` over `B` to which `δ`
corresponds. -/
def DifferentialsDescend {S : Scheme.{u}} {X TX B : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hTX : IsDeligneMumford TX) (hB : IsDeligneMumford B)
    (p a : StackInGroupoids.Hom TX X)
    (t : StackInGroupoids.Hom X (schemeStack S)) (t' : StackInGroupoids.Hom TX B)
    {K : DerivedCategory (DifferentialStackModules X)}
    (κ : K ⟶ dmDegreeZero (dmBaseDifferentials hX t))
    (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K) : Prop :=
  ∃ (x : (dmModulePullback p hX hTX).obj (dmBaseDifferentials hX t) ⟶ Rel(t', hB, hTX))
    (y : (dmModulePullback a hX hTX).obj (dmBaseDifferentials hX t) ⟶ Rel(t', hB, hTX)),
    IsIso x ∧ IsIso y ∧
    DmRelativeDifferentialOnSections (hSch S) hX hB hTX t t' p x ∧
    DmRelativeDifferentialOnSections (hSch S) hX hB hTX t t' a y ∧
    (dmStackDerivedPullback p hX hTX).map κ ≫ dmDegreeZeroPullback p hX hTX _ ≫
        (DerivedCategory.singleFunctor (DifferentialStackModules TX) 0).map x =
      δ.hom ≫ (dmStackDerivedPullback a hX hTX).map κ ≫ dmDegreeZeroPullback a hX hTX _ ≫
        (DerivedCategory.singleFunctor (DifferentialStackModules TX) 0).map y

/-- Composition of a compatibility for the cotangent complex with an equivariant map. -/
private theorem compat_comp {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] (p a : C₁ ⥤ C₂)
    {E L M : C₁} (φ : E ⟶ L) (κ : L ⟶ M) {P₁ P₂ N Q : C₂} (dp : p.obj M ⟶ P₁) (da : a.obj M ⟶ P₂)
    (x : P₁ ⟶ N) (y : P₂ ⟶ N)
    (s : p.obj E ⟶ a.obj E) (o : p.obj L ⟶ a.obj L) (cp : p.obj L ⟶ Q) (ca : a.obj L ⟶ Q)
    (t : Q ⟶ N) (hs : p.map φ ≫ o = s ≫ a.map φ) (ho : o ≫ ca = cp)
    (hp : cp ≫ t = p.map κ ≫ dp ≫ x) (ha : ca ≫ t = a.map κ ≫ da ≫ y) :
    p.map (φ ≫ κ) ≫ dp ≫ x = s ≫ a.map (φ ≫ κ) ≫ da ≫ y := by
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, ← hp, ← ha, ← ho,
    Category.assoc, reassoc_of% hs]

/-- A map through the cotangent complex of `X` is compatible with descent if it is equivariant and
the comparisons of cotangent complexes for the projection and the action are isomorphisms. -/
theorem DifferentialsDescend.of_cotangent {S : Scheme.{u}} (X : StackOver S)
    (hX : IsDeligneMumford X.X) {TX B : StackInGroupoids.{u}}
    (hTX : IsDeligneMumford TX) (hB : IsDeligneMumford B) (t' : StackInGroupoids.Hom TX B)
    (p a : StackInGroupoids.Hom TX X.X) (bp ba : StackInGroupoids.Hom B (schemeStack S))
    (cp : Cell(TX, schemeStack S; p.vcomp X.toBase, t'.vcomp bp))
    (ca : Cell(TX, schemeStack S; a.vcomp X.toBase, t'.vcomp ba))
    (A : RelativeDmCotangentPresentation X.toBase) (C : RelativeDmCotangentPresentation t')
    (hp : IsIso (RelativeDmCotangentDescent hX hTX (hSch S).isAlgebraicStack hB.isAlgebraicStack
      X.toBase t' p bp cp A C).val)
    (ha : IsIso (RelativeDmCotangentDescent hX hTX (hSch S).isAlgebraicStack hB.isAlgebraicStack
      X.toBase t' a ba ca A C).val)
    (o : (dmStackDerivedPullback p hX hTX).obj (A.cotangentObject hX (hSch S).isAlgebraicStack) ⟶
      (dmStackDerivedPullback a hX hTX).obj (A.cotangentObject hX (hSch S).isAlgebraicStack))
    (ho : o ≫ (RelativeDmCotangentDescent hX hTX (hSch S).isAlgebraicStack hB.isAlgebraicStack
        X.toBase t' a ba ca A C).val =
      (RelativeDmCotangentDescent hX hTX (hSch S).isAlgebraicStack hB.isAlgebraicStack
        X.toBase t' p bp cp A C).val)
    {K : DerivedCategory (DifferentialStackModules X.X)}
    (φ : K ⟶ A.cotangentObject hX (hSch S).isAlgebraicStack)
    (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K)
    (hφ : (dmStackDerivedPullback p hX hTX).map φ ≫ o =
      δ.hom ≫ (dmStackDerivedPullback a hX hTX).map φ) :
    DifferentialsDescend hX hTX hB p a X.toBase t'
      (φ ≫ dmCotangentToDifferentials (X := X) hX A) δ := by
  obtain ⟨e, he⟩ := exists_cotangentAugmentation hTX hB t' C
  obtain ⟨x, hx, hxs, hxi⟩ := he X hX p bp cp A
  obtain ⟨y, hy, hys, hyi⟩ := he X hX a ba ca A
  exact ⟨x, y, hxi hp, hyi ha, hx, hy, compat_comp _ _ φ _ _ _ _ _ δ.hom o _ _ e hφ ho hxs hys⟩

/-- If `κ` is compatible with `δ` and `β` corresponds to the pullback of functions, the restriction
of `κ` along `i` is compatible with the restriction of `δ` and with `β`. -/
theorem DifferentialsDescend.restrict {S : Scheme.{u}} {F X TF TX B : StackInGroupoids.{u}}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X} {hTF : IsDeligneMumford TF}
    {hTX : IsDeligneMumford TX} {hB : IsDeligneMumford B}
    {i : StackInGroupoids.Hom F X} {h : StackInGroupoids.Hom TF TX}
    {p a : StackInGroupoids.Hom TX X} {p' a' : StackInGroupoids.Hom TF F}
    {before : Cell(TF, X; p'.vcomp i, h.vcomp p)} {after : Cell(TF, X; a'.vcomp i, h.vcomp a)}
    {t : StackInGroupoids.Hom X (schemeStack S)} {t' : StackInGroupoids.Hom TX B}
    {K : DerivedCategory (DifferentialStackModules X)}
    {κ : K ⟶ dmDegreeZero (dmBaseDifferentials hX t)}
    {δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K}
    {β : (dmModulePullback p' hF hTF).obj
        ((dmModulePullback i hX hF).obj (dmBaseDifferentials hX t)) ⟶
      (dmModulePullback a' hF hTF).obj ((dmModulePullback i hX hF).obj (dmBaseDifferentials hX t))}
    (H : DifferentialsDescend hX hTX hB p a t t' κ δ)
    (hβ : CorrespondsOnDifferentials hF hX hTF hTX hB i h p a p' a' before after t t' β) :
    (dmStackDerivedPullback p' hF hTF).map
          ((dmStackDerivedPullback i hX hF).map κ ≫ dmDegreeZeroPullback i hX hF _) ≫
        dmDegreeZeroPullback p' hF hTF _ ≫
        (DerivedCategory.singleFunctor (DifferentialStackModules TF) 0).map β =
      (fixedObstructionDescentIso i h p a p' a' before after hX hF hTX hTF K δ).hom ≫
        (dmStackDerivedPullback a' hF hTF).map
          ((dmStackDerivedPullback i hX hF).map κ ≫ dmDegreeZeroPullback i hX hF _) ≫
        dmDegreeZeroPullback a' hF hTF _ := by
  obtain ⟨x, y, hxi, hyi, hx, hy, hs⟩ := H
  exact fixedObstructionDescentIso_degreeZero hF hX hTF hTX i h p a p' a' before after κ x y δ hs β
    (hβ x y hxi hyi hx hy)

end HodgeAtoms
