module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.pasting
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

/-!
# Cotangent comparisons round a commutative square of maps

Two ways round a commutative square of maps give the same comparison with the cotangent complex of
the last corner, once the derived pull-backs are identified.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Two factorizations of one map through isomorphic objects have compatible second factors. -/
private theorem cancel_comparison {𝒜 : Type*} [Category* 𝒜] {A A' B B' L : 𝒜} {c : A ⟶ B} [Epi c]
    {s : B ⟶ B'} {q : A ⟶ A'} {c' : A' ⟶ B'} {r' : B' ⟶ L} {r : B ⟶ L} {D : A ⟶ L} {D' : A' ⟶ L}
    (h₁ : c ≫ s = q ≫ c') (h₂ : D' = c' ≫ r') (h₃ : D = c ≫ r) (h₄ : D = q ≫ D') :
    s ≫ r' = r := by
  rw [← cancel_epi c, ← Category.assoc, h₁, Category.assoc, ← h₂, ← h₄, h₃]

/-- The second factor of a map that agrees with an isomorphism is an isomorphism. -/
private theorem isIso_of_comparison {𝒜 : Type*} [Category* 𝒜] {A A' B L : 𝒜} {c : A ⟶ B}
    (hc : IsIso c) {q : A ⟶ A'} (hq : IsIso q) {r : B ⟶ L} {D : A ⟶ L} {D' : A' ⟶ L}
    (h₃ : D = c ≫ r) (h₄ : D = q ≫ D') (hD' : IsIso D') : IsIso r := by
  have h : r = inv c ≫ q ≫ D' := by rw [← h₄, h₃, IsIso.inv_hom_id_assoc]
  rw [h]
  infer_instance

/-- Two commutative squares side by side form a commutative rectangle. -/
private theorem paste_eq {X S X' S' X'' S'' : SchPseudofunctor.{u}}
    {f : X ⟶ S} {f' : X' ⟶ S'} {f'' : X'' ⟶ S''} {g : X' ⟶ X} {h : S' ⟶ S} {g' : X'' ⟶ X'}
    {h' : S'' ⟶ S'} (e : g ≫ f = f' ≫ h) (e' : g' ≫ f' = f'' ≫ h') :
    (g' ≫ g) ≫ f = f'' ≫ h' ≫ h :=
  (strongTrans_vcomp_assoc g' g f).trans ((congrArg (g' ≫ ·) e).trans
    ((strongTrans_vcomp_assoc g' f' h).symm.trans ((congrArg (· ≫ h) e').trans
      (strongTrans_vcomp_assoc f'' h' h))))

variable {X S X' S' X'' S'' : StackInGroupoids.{u}}
  (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (hX'' : IsDeligneMumford X'')
  (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') (hS'' : IsAlgebraicStack S'')
  {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {f'' : X''.toSchPseudofunctor ⟶ S''.toSchPseudofunctor}
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X')]
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X'')]

/-- The cotangent comparisons along the two ways round a commutative square of maps agree. -/
@[blueprint "dm_cotangent_descent_square_comparison"]
theorem relativeDmCotangentDescent_squareIso
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {d₁ d₂ : X''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor}
    {δ₁ δ₂ : S''.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (e₁ : g₁ ≫ f = f' ≫ h₁) (e₂ : g₂ ≫ f = f' ≫ h₂)
    (e₁' : d₁ ≫ f' = f'' ≫ δ₁) (e₂' : d₂ ≫ f' = f'' ≫ δ₂)
    (H : Pseudofunctor.StrongTrans.vcomp d₁ g₁ = Pseudofunctor.StrongTrans.vcomp d₂ g₂)
    (K : Pseudofunctor.StrongTrans.vcomp δ₁ h₁ = Pseudofunctor.StrongTrans.vcomp δ₂ h₂)
    (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation f')
    (C : RelativeDmCotangentPresentation f'') :
    (dmDerivedPullbackSquareIso hX hX' hX' hX'' H (A.cotangentObject hX hS)).hom ≫
        (dmStackDerivedPullback d₂ hX' hX'').map
          (RelativeDmCotangentDescent hX hX' hS hS' f f' g₂ h₂ (eqToIso e₂) A B).val ≫
          (RelativeDmCotangentDescent hX' hX'' hS' hS'' f' f'' d₂ δ₂ (eqToIso e₂') B C).val =
      (dmStackDerivedPullback d₁ hX' hX'').map
          (RelativeDmCotangentDescent hX hX' hS hS' f f' g₁ h₁ (eqToIso e₁) A B).val ≫
        (RelativeDmCotangentDescent hX' hX'' hS' hS'' f' f'' d₁ δ₁ (eqToIso e₁') B C).val :=
  cancel_comparison
    (dmDerivedPullbackSquareIso_hom hX hX' hX' hX'' H (A.cotangentObject hX hS))
    (relativeDmCotangentDescent_comp_eqToIso hX hX' hX'' hS hS' hS'' e₂ e₂' (paste_eq e₂ e₂') A B C)
    (relativeDmCotangentDescent_comp_eqToIso hX hX' hX'' hS hS' hS'' e₁ e₁' (paste_eq e₁ e₁') A B C)
    (relativeDmCotangentDescent_congr hX hX'' hS hS'' H K (paste_eq e₁ e₁') (paste_eq e₂ e₂') A C)

/-- The cotangent comparison along a section of a map is the identification of the pull-back of
the pull-back with the cotangent complex. -/
@[blueprint "dm_cotangent_descent_section_comparison"]
theorem relativeDmCotangentDescent_sectionIso
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {d : X.toSchPseudofunctor ⟶ X'.toSchPseudofunctor}
    {δ : S.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (e : g ≫ f = f' ≫ h) (e' : d ≫ f' = f ≫ δ)
    (H : Pseudofunctor.StrongTrans.vcomp d g =
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (K : Pseudofunctor.StrongTrans.vcomp δ h =
      Pseudofunctor.StrongTrans.id S.toSchPseudofunctor)
    (i : 𝟙 X.toSchPseudofunctor ≫ f = f ≫ 𝟙 S.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation f') :
    (dmDerivedPullbackSectionIso hX hX' H (A.cotangentObject hX hS)).hom =
      (dmStackDerivedPullback d hX' hX).map
          (RelativeDmCotangentDescent hX hX' hS hS' f f' g h (eqToIso e) A B).val ≫
        (RelativeDmCotangentDescent hX' hX hS' hS f' f d δ (eqToIso e') B A).val :=
  (Category.comp_id _).symm.trans (cancel_comparison
    (dmDerivedPullbackSectionIso_hom hX hX' H (A.cotangentObject hX hS))
    ((relativeDmCotangentDescent_id_eqToIso hX hS i A).trans (Category.comp_id _).symm)
    (relativeDmCotangentDescent_comp_eqToIso hX hX' hX hS hS' hS e e' (paste_eq e e') A B A)
    (relativeDmCotangentDescent_congr hX hX hS hS H K (paste_eq e e') i A A))

/-- The pulled back comparison is an isomorphism when the comparison of the composite square
is one. -/
@[blueprint "dm_cotangent_descent_composite_isomorphism"]
theorem isIso_relativeDmCotangentDescent_comp
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {d : X''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor}
    {δ : S''.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {s : X''.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {t : S''.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (e : g ≫ f = f' ≫ h) (e' : d ≫ f' = f'' ≫ δ) (E : s ≫ f = f'' ≫ t)
    (H : d ≫ g = s) (K : δ ≫ h = t)
    (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation f')
    (C : RelativeDmCotangentPresentation f'')
    (hiso : IsIso (RelativeDmCotangentDescent hX hX'' hS hS'' f f'' s t (eqToIso E) A C).val) :
    IsIso ((dmStackDerivedPullback d hX' hX'').map
        (RelativeDmCotangentDescent hX hX' hS hS' f f' g h (eqToIso e) A B).val ≫
      (RelativeDmCotangentDescent hX' hX'' hS' hS'' f' f'' d δ (eqToIso e') B C).val) :=
  isIso_of_comparison
    (inferInstanceAs (IsIso ((dmDerivedPullbackCompIso g d hX hX' hX'').app
      (A.cotangentObject hX hS)).hom))
    (inferInstanceAs (IsIso (dmStackDerivedPullbackEqualityAppIso (d ≫ g) s H hX hX''
      (A.cotangentObject hX hS)).hom))
    (relativeDmCotangentDescent_comp_eqToIso hX hX' hX'' hS hS' hS'' e e' (paste_eq e e') A B C)
    (relativeDmCotangentDescent_congr hX hX'' hS hS'' H K (paste_eq e e') E A C) hiso

end HodgeAtoms.Stack
