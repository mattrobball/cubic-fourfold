module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.differentials_compat

/-!
# Restricted differentials along a map of action groupoids, with cells

A cell between action maps along `q` turns an isomorphism which corresponds to the pullback of
functions over `X''` into one which corresponds to the pullback of functions along `q`.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Moving a 2-isomorphism along an associator and back. -/
theorem whiskerLeftIso_eq_associator {B : Type*} [Bicategory B] {a b c d : B} (j : a ⟶ b)
    (q : b ⟶ c) (p : c ⟶ d) {m : a ⟶ d} {p₂ : b ⟶ d} (β : m ≅ j ≫ p₂) (η : p₂ ≅ q ≫ p) :
    β ≪≫ Bicategory.whiskerLeftIso j η =
      (β ≪≫ Bicategory.whiskerLeftIso j η ≪≫ (Bicategory.associator j q p).symm) ≪≫
        Bicategory.whiskerRightIso (Iso.refl (j ≫ q)) p ≪≫ Bicategory.associator j q p := by
  ext
  simp

/-- An isomorphism which corresponds to the pullback of functions over `X''` corresponds to the
pullback of functions along `q`, for some pair of cells over `q`. -/
theorem RestrictsDifferentials.exists_along {S S'' : Scheme.{u}}
    {F X F' X' X'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hF' : IsDeligneMumford F')
    (hX' : IsDeligneMumford X') (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X)
    (j : StackInGroupoids.Hom F' X'') (q : StackInGroupoids.Hom X'' X')
    (p a : StackInGroupoids.Hom X' X) (p₂ a₂ : StackInGroupoids.Hom X'' X)
    {p' s : StackInGroupoids.Hom F' F} (hs : s = p')
    (before₂ : Cell(F', X; p'.vcomp i, j.vcomp p₂)) (after₂ : Cell(F', X; p'.vcomp i, j.vcomp a₂))
    (ηa : Cell(X'', X; a₂, q.vcomp a))
    (t : StackInGroupoids.Hom X (schemeStack S)) (t'' : StackInGroupoids.Hom X'' (schemeStack S''))
    (b₀ : StackInGroupoids.Hom (schemeStack S'') (schemeStack S))
    (bp : Cell(X'', schemeStack S; p₂.vcomp t, t''.vcomp b₀))
    (ba : Cell(X'', schemeStack S; a₂.vcomp t, t''.vcomp b₀))
    (hp : p₂ = q.vcomp p) (cart : IsTwoCartesian p₂ t'' t b₀)
    {A B : DifferentialStackModules F'} {l : A ≅ B}
    (H : RestrictsDifferentials hF hX hF' hX'' i j p₂ a₂ p' p' before₂ after₂ t t'' l) :
    ∃ (before : Cell(F', X; p'.vcomp i, (j.vcomp q).vcomp p))
      (after : Cell(F', X; s.vcomp i, (j.vcomp q).vcomp a)),
      RestrictsDifferentialsAlong hF hX hF' hX' i (j.vcomp q) p a p' s before after q t t'' l :=
  ⟨before₂ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j (eqToIso hp) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) j q p).symm, _,
    RestrictsDifferentials.along hF hX hF' hX' hX'' i (j.vcomp q) j q p a p₂ a₂ hs rfl
      (before₂ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j (eqToIso hp) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) j q p).symm)
      (after₂ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j ηa ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) j q a).symm)
      before₂ after₂ (Iso.refl _) (eqToIso hp) ηa
      (whiskerLeftIso_eq_associator (B := SchPseudofunctor.{u}) j q p before₂ (eqToIso hp))
      ((whiskerLeftIso_eq_associator (B := SchPseudofunctor.{u}) j q a after₂ ηa).trans
        (congrArg (· ≪≫ _) (Iso.refl_trans _).symm))
      t t'' b₀ bp ba hp cart H⟩

end HodgeAtoms
