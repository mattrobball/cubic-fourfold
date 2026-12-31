module

public import Mathlib.CategoryTheory.CommSq
public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fiber_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.sum_unit
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.base_data

/-!
# Step of the joint monoidal assignment: simultaneous family of base data

For all pairs of morphisms of sheaves of abelian groups `d : A ⟶ B` and `d' : A' ⟶ B'` at once,
there exists a family `F d d'` of fibre-compatible monoidal stack-morphism data from `[B/A]` to
`[B'/A']` whose sum and zero modifications have the canonical slice components.
-/

public noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

private theorem exists_family_of_forall_exists {S : Type*} {H : S → S → Type*}
    {γ : ∀ {A B A' B' : S}, H A B → H A' B' → Sort*}
    {p q r : ∀ {A B A' B' : S} (d : H A B) (d' : H A' B'), γ d d' → Prop}
    (h : ∀ {A B A' B' : S} (d : H A B) (d' : H A' B'),
      ∃ x : γ d d', p d d' x ∧ q d d' x ∧ r d d' x) :
    ∃ F : ∀ {A B A' B' : S} (d : H A B) (d' : H A' B'), γ d d',
      (∀ {A B A' B' : S} (d : H A B) (d' : H A' B'), p d d' (F d d')) ∧
      (∀ {A B A' B' : S} {d : H A B} {d' : H A' B'}, q d d' (F d d')) ∧
      ∀ {A B A' B' : S} (d : H A B) (d' : H A' B'), r d d' (F d d') :=
  ⟨fun d d' => (h d d').choose, fun d d' => (h d d').choose_spec.1,
    fun {_ _ _ _ d d'} => (h d d').choose_spec.2.1, fun d d' => (h d d').choose_spec.2.2⟩

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- For all pairs of morphisms `d : A ⟶ B` and `d' : A' ⟶ B'` of sheaves of abelian groups at
once, there is a family `F d d'` of fibre-compatible monoidal stack-morphism data from `[B/A]` to
`[B'/A']` whose sum modification has at every `U` the canonical slice sum isomorphism of
`QuotientObject.pushforward_local_additive` and whose zero modification has at every `U` the
canonical slice zero isomorphism of `QuotientObject.pushforward_sum_unit`. -/
@[blueprint "def.stack_layer.users.normal_cone.joint_monoidal_assignment.base_family"]
theorem QuotientObject.MonoidalStackMorphism.exists_fiberCompatible_sum_zero_family :
    ∃ F : ∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B'),
      QuotientObject.MonoidalStackMorphism J A B A' B' d d'
        (Classical.choose (abelianQuotientStack_picardStructure J A B d))
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d'))
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))),
    (∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B'),
      QuotientObject.MonoidalStackMorphism.fiberCompatible d d' (F d d')) ∧
    (∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
      (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
      (comm' : d ≫ ψ₁ = ψ₀ ≫ d'),
      let σ := (F d d').sumTarget φ₀ ψ₀ φ₁ ψ₁ comm comm'
      let Γ := (F d d').sumComparison φ₀ ψ₀ φ₁ ψ₁ comm comm'
      ∀ U : C,
        let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
        letI := M' U
        let restrict := J.overPullback AddCommGrpCat U
        let e := Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
          (restrict.map φ₀) (restrict.map ψ₀) (restrict.map φ₁) (restrict.map ψ₁)
          (restrict.map_commSq (CommSq.mk comm)).w (restrict.map_commSq (CommSq.mk comm')).w).2
        ∃ (hl : ((F d d').trans (φ₀ + ψ₀) (φ₁ + ψ₁)
              (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm'])).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (φ₀ + ψ₀)) (restrict.map (φ₁ + ψ₁)) (restrict.map_commSq (CommSq.mk (f := d) (g := (φ₀ + ψ₀)) (h := (φ₁ + ψ₁)) (i := d') (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm']))).w)).toCatHom)
          (hr : σ.app ⟨op U⟩ = (((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).prod'
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk comm')).w)) ⋙
            tensor (sliceQuotientObjects J A' B' d' U)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm) ∧
    (∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B') (U : C),
      letI := (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
      let z := Classical.choose (QuotientObject.pushforward_sum_unit (J := J) (d := d) (d' := d') U)
      ∃ (hl : ((F d d').trans 0 0 (by simp)).app ⟨op U⟩ =
          ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (0 : A ⟶ A')) (restrict.map (0 : B ⟶ B')) (restrict.map_commSq (CommSq.mk (f := d) (g := (0 : A ⟶ A')) (h := (0 : B ⟶ B')) (i := d') (by simp))).w)).toCatHom)
        (hr : (F d d').zeroTarget.app ⟨op U⟩ =
          ((Functor.const (sliceQuotientObjects J A B d U)).obj
            (𝟙_ (sliceQuotientObjects J A' B' d' U))).toCatHom),
        (F d d').zeroComparison.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk z).hom ≫ eqToHom hr.symm) := by
  rename_i category sheafify locallyBijective
  exact exists_family_of_forall_exists
    (H := fun A B : Sheaf J AddCommGrpCat.{w} => (A ⟶ B))
    (@QuotientObject.MonoidalStackMorphism.exists_fiberCompatible_sum_zero
      C category J sheafify locallyBijective)

end HodgeAtoms.Stack
