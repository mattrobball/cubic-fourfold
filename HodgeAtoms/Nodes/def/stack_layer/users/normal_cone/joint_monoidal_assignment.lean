module

public import Mathlib.CategoryTheory.CommSq
public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fiber_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.composition_monoidality
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.sum_unit
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.base_family
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.identity_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.composition_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.homotopy_modification

/-!
# A joint choice of monoidal stack morphisms for push-forward along chain maps

For all morphisms of sheaves of abelian groups `d : A ⟶ B` and `d' : A' ⟶ B'` at once, there is
monoidal stack-morphism data `F d d'` between the quotient stacks `[B/A]` and `[B'/A']` (with the
Picard structures selected from `abelianQuotientStack_picardStructure`) built from the slice
push-forwards (`QuotientObject.MonoidalStackMorphism.fiberCompatible`), whose sum and zero
modifications have the canonical slice components, and with invertible monoidal modifications for
identity, composition and every chain homotopy with the canonical slice components.

This restates, on TauCeti's torsors, the project's old
`two_term_complex_functoriality.joint_monoidal_assignment`.
-/

@[expose] public noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

private theorem exists_family_of_clauses {S : Type*} {H : S → S → Type*}
    {γ : ∀ {A B A' B' : S}, H A B → H A' B' → Sort*}
    {p h : ∀ {A B A' B' : S} (d : H A B) (d' : H A' B'), γ d d' → Prop}
    {i : ∀ {A B : S} (d : H A B), γ d d → Prop}
    {c : ∀ {A B A' B' A'' B'' : S} (d : H A B) (d' : H A' B') (d'' : H A'' B''),
      γ d d' → γ d' d'' → γ d d'' → Prop}
    {s z : (∀ {A B A' B' : S} (d : H A B) (d' : H A' B'), γ d d') → Prop}
    (hc : ∀ {A B A' B' A'' B'' : S} {d : H A B} {d' : H A' B'} {d'' : H A'' B''}
      (F₁ : γ d d') (_ : p d d' F₁) (F₂ : γ d' d'') (_ : p d' d'' F₂)
      (F₃ : γ d d'') (_ : p d d'' F₃), c d d' d'' F₁ F₂ F₃)
    (hh : ∀ {A B A' B' : S} {d : H A B} {d' : H A' B'} (F : γ d d') (_ : p d d' F), h d d' F)
    (hi : ∀ {A B : S} (d : H A B) (F : γ d d) (_ : p d d F), i d F)
    (hbase : ∃ F : ∀ {A B A' B' : S} (d : H A B) (d' : H A' B'), γ d d',
      (∀ {A B A' B' : S} (d : H A B) (d' : H A' B'), p d d' (F d d')) ∧ s @F ∧ z @F) :
    ∃ F : ∀ {A B A' B' : S} (d : H A B) (d' : H A' B'), γ d d',
      (∀ {A B A' B' : S} (d : H A B) (d' : H A' B'), p d d' (F d d')) ∧
      (∀ {A B : S} (d : H A B), i d (F d d)) ∧
      (∀ {A B A' B' A'' B'' : S} {d : H A B} {d' : H A' B'} {d'' : H A'' B''},
        c d d' d'' (F d d') (F d' d'') (F d d'')) ∧
      s @F ∧
      (∀ {A B A' B' : S} {d : H A B} {d' : H A' B'}, h d d' (F d d')) ∧
      z @F := by
  obtain ⟨F, hF, hs, hz⟩ := hbase
  exact ⟨F, hF, fun d => hi d _ (hF d d), hc _ (hF _ _) _ (hF _ _) _ (hF _ _), hs,
    hh _ (hF _ _), hz⟩

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

set_option maxHeartbeats 400000 in
set_option Elab.async false in
/-- For all two-term complexes at once, the slice push-forwards along chain maps admit a joint
choice of braided monoidal stack morphisms: their fibre and restriction structures are the
selected structures of the quotient Picard stacks, their sum and zero modifications have the
canonical slice components, and identity, composition and every chain homotopy have invertible
monoidal modifications with the canonical slice components. -/
@[blueprint "def.stack_layer.users.normal_cone.joint_monoidal_assignment"]
theorem QuotientObject.exists_joint_monoidal_assignment :
    ∃ F : ∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B'),
      QuotientObject.MonoidalStackMorphism J A B A' B' d d'
        (Classical.choose (abelianQuotientStack_picardStructure J A B d))
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d'))
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))),
    let η := fun {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B')
      (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') => (F d d').trans φ₀ φ₁ comm
    (∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B'),
      QuotientObject.MonoidalStackMorphism.fiberCompatible d d' (F d d')) ∧
    (∀ {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B),
      ∃ Γ : Pseudofunctor.StrongTrans.Modification (η d d (𝟙 _) (𝟙 _) (by simp))
        (Pseudofunctor.StrongTrans.id (abelianQuotientStack J A B d)),
      (∀ U : C, IsIso (Γ.app ⟨op U⟩)) ∧
      (∀ U : C,
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : ((η d d (𝟙 _) (𝟙 _) (by simp)).app ⟨op U⟩).toFunctor.Braided :=
          (F d d).fiber (𝟙 _) (𝟙 _) (by simp) U
        letI : ((Pseudofunctor.StrongTrans.id (abelianQuotientStack J A B d)).app ⟨op U⟩).toFunctor.Monoidal :=
          inferInstanceAs (𝟭 ((abelianQuotientStack J A B d).obj ⟨op U⟩)).Monoidal
        NatTrans.IsMonoidal (Γ.app ⟨op U⟩).toNatTrans) ∧
      ∀ U : C,
        let ι := @Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over U))
        let e := ι ((J.overPullback AddCommGrpCat U).map d)
        ∃ (hl : (η d d (𝟙 _) (𝟙 _) (by simp)).app ⟨op U⟩ =
            (QuotientObject.pushforward (𝟙 (A.over U)) (𝟙 (B.over U)) (by simp)).toCatHom)
          (hr : (Pseudofunctor.StrongTrans.id (abelianQuotientStack J A B d)).app ⟨op U⟩ =
            (𝟭 (sliceQuotientObjects J A B d U)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm) ∧
    (∀ {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
      {d' : A' ⟶ B'} {d'' : A'' ⟶ B''} (φ₀ : A ⟶ A') (φ₁ : B ⟶ B')
      (comm : d ≫ φ₁ = φ₀ ≫ d') (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'')
      (comm' : d' ≫ ψ₁ = ψ₀ ≫ d''),
      ∃ Γ : Pseudofunctor.StrongTrans.Modification
        (η d d'' (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
          (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc]))
        (Pseudofunctor.StrongTrans.vcomp (η d d' φ₀ φ₁ comm) (η d' d'' ψ₀ ψ₁ comm')),
      QuotientObject.MonoidalStackMorphism.compositionMonoidal _ _ _ _ _ _
        (F d d') (F d' d'') (F d d'') φ₀ φ₁ comm ψ₀ ψ₁ comm' Γ ∧
      ∀ U : C,
        let c := @Classical.choose _ _ (Classical.choose_spec
          (QuotientObject.pushforward_coherence (J := J.over U)))
        let e := c ((J.overPullback AddCommGrpCat U).map φ₀)
          ((J.overPullback AddCommGrpCat U).map φ₁)
          (by rw [← Functor.map_comp, ← Functor.map_comp, comm])
          ((J.overPullback AddCommGrpCat U).map ψ₀)
          ((J.overPullback AddCommGrpCat U).map ψ₁)
          (by rw [← Functor.map_comp, ← Functor.map_comp, comm'])
        ∃ (hl : (η d d'' (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
              (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc])).app ⟨op U⟩ =
            (QuotientObject.pushforward
              ((J.overPullback AddCommGrpCat U).map φ₀ ≫ (J.overPullback AddCommGrpCat U).map ψ₀)
              ((J.overPullback AddCommGrpCat U).map φ₁ ≫ (J.overPullback AddCommGrpCat U).map ψ₁)
              (by rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, comm,
                Category.assoc, ← Functor.map_comp, ← Functor.map_comp, comm', Category.assoc])).toCatHom)
          (hr : (Pseudofunctor.StrongTrans.vcomp (η d d' φ₀ φ₁ comm)
              (η d' d'' ψ₀ ψ₁ comm')).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w) ⋙
              (let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk comm')).w)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm) ∧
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
        ∃ (hl : (η d d' (φ₀ + ψ₀) (φ₁ + ψ₁)
              (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm'])).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (φ₀ + ψ₀)) (restrict.map (φ₁ + ψ₁)) (restrict.map_commSq (CommSq.mk (f := d) (g := (φ₀ + ψ₀)) (h := (φ₁ + ψ₁)) (i := d') (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm']))).w)).toCatHom)
          (hr : σ.app ⟨op U⟩ = (((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).prod'
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk comm')).w)) ⋙
            tensor (sliceQuotientObjects J A' B' d' U)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm) ∧
    (∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
      (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
      (comm' : d ≫ ψ₁ = ψ₀ ≫ d') (k : B ⟶ A')
      (hk₀ : d ≫ k = ψ₀ - φ₀) (hk₁ : k ≫ d' = ψ₁ - φ₁),
      ∃ Γ : Pseudofunctor.StrongTrans.Modification (η d d' φ₀ φ₁ comm) (η d d' ψ₀ ψ₁ comm'),
      (∀ U : C, IsIso (Γ.app ⟨op U⟩)) ∧
      (∀ U : C,
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
        letI : ((η d d' φ₀ φ₁ comm).app ⟨op U⟩).toFunctor.Braided := (F d d').fiber φ₀ φ₁ comm U
        letI : ((η d d' ψ₀ ψ₁ comm').app ⟨op U⟩).toFunctor.Braided := (F d d').fiber ψ₀ ψ₁ comm' U
        NatTrans.IsMonoidal (Γ.app ⟨op U⟩).toNatTrans) ∧
      ∀ U : C,
        ∃ (hl : (η d d' φ₀ φ₁ comm).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).toCatHom)
          (hr : (η d d' ψ₀ ψ₁ comm').app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk comm')).w)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫
            (Cat.Hom.isoMk ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.homotopyIso (J := J.over U) (restrict.map_commSq (CommSq.mk comm)).w (restrict.map_commSq (CommSq.mk comm')).w (restrict.map k) (by rw [← Functor.map_comp, hk₀]; rfl) (by rw [← Functor.map_comp, hk₁]; rfl)))).hom ≫
            eqToHom hr.symm) ∧
    (∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B') (U : C),
      letI := (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
      let z := Classical.choose (QuotientObject.pushforward_sum_unit (J := J) (d := d) (d' := d') U)
      ∃ (hl : (η d d' 0 0 (by simp)).app ⟨op U⟩ =
          ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (0 : A ⟶ A')) (restrict.map (0 : B ⟶ B')) (restrict.map_commSq (CommSq.mk (f := d) (g := (0 : A ⟶ A')) (h := (0 : B ⟶ B')) (i := d') (by simp))).w)).toCatHom)
        (hr : (F d d').zeroTarget.app ⟨op U⟩ =
          ((Functor.const (sliceQuotientObjects J A B d U)).obj
            (𝟙_ (sliceQuotientObjects J A' B' d' U))).toCatHom),
        (F d d').zeroComparison.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk z).hom ≫ eqToHom hr.symm) := by
  have h := exists_family_of_clauses
    (H := fun A B : Sheaf J AddCommGrpCat.{w} => (A ⟶ B))
    (@QuotientObject.MonoidalStackMorphism.exists_composition_modification C _ J _ _)
    (@QuotientObject.MonoidalStackMorphism.exists_homotopy_modification C _ J _ _)
    (@QuotientObject.MonoidalStackMorphism.exists_identity_modification C _ J _ _)
    (@QuotientObject.MonoidalStackMorphism.exists_fiberCompatible_sum_zero_family C _ J _ _)
  exact h

end HodgeAtoms.Stack
