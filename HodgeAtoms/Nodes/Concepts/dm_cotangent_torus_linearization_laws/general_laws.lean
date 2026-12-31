module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.comparison_squares

/-!
# Descent equations for an isomorphism defined by two cotangent comparisons

An isomorphism between two pull-backs of a cotangent complex that is compatible with their
comparisons with the cotangent complex upstairs satisfies the cocycle and unit equations.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Isomorphisms between objects over a fixed object satisfy the cocycle equation when all of them
are compatible with the maps to the fixed object and one of these maps is an isomorphism. -/
private theorem cocycle_of_comparisons {𝒜 : Type*} [Category* 𝒜] {P₀ P₁ P₂ Q₀ Q₁ Q₂ L : 𝒜}
    {θ₁ : P₁ ≅ Q₁} {c₀₁ : P₁ ≅ P₀} {θ₀ : P₀ ≅ Q₀} {c₀₂ : Q₀ ≅ P₂} {θ₂ : P₂ ≅ Q₂} {c₂₁ : Q₂ ≅ Q₁}
    {x₀ : P₀ ⟶ L} {x₁ : P₁ ⟶ L} {x₂ : P₂ ⟶ L} {y₀ : Q₀ ⟶ L} {y₁ : Q₁ ⟶ L} {y₂ : Q₂ ⟶ L}
    (h₀ : θ₀.hom ≫ y₀ = x₀) (h₁ : θ₁.hom ≫ y₁ = x₁) (h₂ : θ₂.hom ≫ y₂ = x₂)
    (k₀₁ : c₀₁.hom ≫ x₀ = x₁) (k₀₂ : c₀₂.hom ≫ x₂ = y₀) (k₂₁ : c₂₁.hom ≫ y₁ = y₂)
    (hx : IsIso x₁) : θ₁ = c₀₁ ≪≫ θ₀ ≪≫ c₀₂ ≪≫ θ₂ ≪≫ c₂₁ := by
  have e : y₁ = θ₁.inv ≫ x₁ := by rw [← h₁, Iso.inv_hom_id_assoc]
  have : IsIso y₁ := by
    rw [e]
    infer_instance
  apply Iso.ext
  rw [← cancel_mono y₁, h₁]
  simp only [Iso.trans_hom, Category.assoc, k₂₁, h₂, k₀₂, h₀, k₀₁]

/-- An isomorphism compatible with two isomorphisms to a fixed object is their quotient. -/
private theorem unit_of_comparisons {𝒜 : Type*} [Category* 𝒜] {P Q E : 𝒜} {θ : P ≅ Q} {a : P ≅ E}
    {b : Q ≅ E} {x : P ⟶ E} {y : Q ⟶ E} (h : θ.hom ≫ y = x) (ha : a.hom = x) (hb : b.hom = y) :
    θ = a ≪≫ b.symm := by
  apply Iso.ext
  rw [← cancel_mono b.hom, hb, h, Iso.trans_hom, Iso.symm_hom, Category.assoc, ← hb,
    Iso.inv_hom_id, Category.comp_id, ha]

/-- A functor carries a compatibility with two maps to one with their images, followed by any
further map. -/
private theorem map_comparison {𝒜 𝒜' : Type*} [Category* 𝒜] [Category* 𝒜'] (F : 𝒜 ⥤ 𝒜')
    {P Q L : 𝒜} {M : 𝒜'} {θ : P ≅ Q} {x : P ⟶ L} {y : Q ⟶ L} (h : θ.hom ≫ y = x)
    (r : F.obj L ⟶ M) : (F.mapIso θ).hom ≫ F.map y ≫ r = F.map x ≫ r := by
  rw [Functor.mapIso_hom, ← Category.assoc, ← F.map_comp, h]

variable {X S X' S' X'' S'' : StackInGroupoids.{u}}
  (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (hX'' : IsDeligneMumford X'')
  (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') (hS'' : IsAlgebraicStack S'')
  {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {f'' : X''.toSchPseudofunctor ⟶ S''.toSchPseudofunctor}
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X')]
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X'')]

/-- The cocycle equation for an isomorphism between the pull-backs of a cotangent complex along
two maps `p` and `a` which is compatible with the cotangent comparisons of `p` and `a`. The faces
are `d₀`, `d₁` and `d₂`. -/
@[blueprint "dm_cotangent_descent_cocycle"]
theorem relativeDmCotangentDescent_cocycle
    {p a : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p' a' : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {d₀ d₁ d₂ : X''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor}
    {δ₀ δ₁ δ₂ : S''.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (ep : p ≫ f = f' ≫ p') (ea : a ≫ f = f' ≫ a')
    (e₀ : d₀ ≫ f' = f'' ≫ δ₀) (e₁ : d₁ ≫ f' = f'' ≫ δ₁) (e₂ : d₂ ≫ f' = f'' ≫ δ₂)
    (H₀₁ : Pseudofunctor.StrongTrans.vcomp d₁ p = Pseudofunctor.StrongTrans.vcomp d₀ p)
    (K₀₁ : Pseudofunctor.StrongTrans.vcomp δ₁ p' = Pseudofunctor.StrongTrans.vcomp δ₀ p')
    (H₀₂ : Pseudofunctor.StrongTrans.vcomp d₀ a = Pseudofunctor.StrongTrans.vcomp d₂ p)
    (K₀₂ : Pseudofunctor.StrongTrans.vcomp δ₀ a' = Pseudofunctor.StrongTrans.vcomp δ₂ p')
    (H₂₁ : Pseudofunctor.StrongTrans.vcomp d₂ a = Pseudofunctor.StrongTrans.vcomp d₁ a)
    (K₂₁ : Pseudofunctor.StrongTrans.vcomp δ₂ a' = Pseudofunctor.StrongTrans.vcomp δ₁ a')
    (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation f')
    (C : RelativeDmCotangentPresentation f'')
    (hiso : IsIso ((dmStackDerivedPullback d₁ hX' hX'').map
        (RelativeDmCotangentDescent hX hX' hS hS' f f' p p' (eqToIso ep) A B).val ≫
      (RelativeDmCotangentDescent hX' hX'' hS' hS'' f' f'' d₁ δ₁ (eqToIso e₁) B C).val))
    (θ : (dmStackDerivedPullback p hX hX').obj (A.cotangentObject hX hS) ≅
      (dmStackDerivedPullback a hX hX').obj (A.cotangentObject hX hS))
    (hθ : θ.hom ≫ (RelativeDmCotangentDescent hX hX' hS hS' f f' a a' (eqToIso ea) A B).val =
      (RelativeDmCotangentDescent hX hX' hS hS' f f' p p' (eqToIso ep) A B).val) :
    (dmStackDerivedPullback d₁ hX' hX'').mapIso θ =
      dmDerivedCocycleIso hX hX' hX'' inferInstance inferInstance inferInstance H₀₁ H₀₂ H₂₁
        (A.cotangentObject hX hS) θ :=
  (cocycle_of_comparisons (map_comparison _ hθ _) (map_comparison _ hθ _) (map_comparison _ hθ _)
    (relativeDmCotangentDescent_squareIso hX hX' hX'' hS hS' hS'' ep ep e₁ e₀ H₀₁ K₀₁ A B C)
    (relativeDmCotangentDescent_squareIso hX hX' hX'' hS hS' hS'' ea ep e₀ e₂ H₀₂ K₀₂ A B C)
    (relativeDmCotangentDescent_squareIso hX hX' hX'' hS hS' hS'' ea ea e₂ e₁ H₂₁ K₂₁ A B C) hiso).trans
    (dmDerivedCocycleIso_eq hX hX' hX'' H₀₁ H₀₂ H₂₁ (A.cotangentObject hX hS) θ).symm

/-- The unit equation for an isomorphism between the pull-backs of a cotangent complex along two
maps `p` and `a` with a common section `w`, when it is compatible with the cotangent comparisons
of `p` and `a`. -/
@[blueprint "dm_cotangent_descent_unit"]
theorem relativeDmCotangentDescent_unit
    {p a : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p' a' : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {w : X.toSchPseudofunctor ⟶ X'.toSchPseudofunctor}
    {w' : S.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (ep : p ≫ f = f' ≫ p') (ea : a ≫ f = f' ≫ a') (ew : w ≫ f' = f ≫ w')
    (Hp : Pseudofunctor.StrongTrans.vcomp w p =
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (Kp : Pseudofunctor.StrongTrans.vcomp w' p' =
      Pseudofunctor.StrongTrans.id S.toSchPseudofunctor)
    (Ha : Pseudofunctor.StrongTrans.vcomp w a =
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (Ka : Pseudofunctor.StrongTrans.vcomp w' a' =
      Pseudofunctor.StrongTrans.id S.toSchPseudofunctor)
    (i : 𝟙 X.toSchPseudofunctor ≫ f = f ≫ 𝟙 S.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation f')
    (θ : (dmStackDerivedPullback p hX hX').obj (A.cotangentObject hX hS) ≅
      (dmStackDerivedPullback a hX hX').obj (A.cotangentObject hX hS))
    (hθ : θ.hom ≫ (RelativeDmCotangentDescent hX hX' hS hS' f f' a a' (eqToIso ea) A B).val =
      (RelativeDmCotangentDescent hX hX' hS hS' f f' p p' (eqToIso ep) A B).val) :
    (dmStackDerivedPullback w hX' hX).mapIso θ =
      dmDerivedUnitIso hX hX' inferInstance inferInstance Hp Ha (A.cotangentObject hX hS) :=
  (unit_of_comparisons (map_comparison _ hθ _)
    (relativeDmCotangentDescent_sectionIso hX hX' hS hS' ep ew Hp Kp i A B)
    (relativeDmCotangentDescent_sectionIso hX hX' hS hS' ea ew Ha Ka i A B)).trans
    (dmDerivedUnitIso_eq hX hX' Hp Ha (A.cotangentObject hX hS)).symm

end HodgeAtoms.Stack
