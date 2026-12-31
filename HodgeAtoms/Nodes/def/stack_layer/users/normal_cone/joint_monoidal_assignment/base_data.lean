module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fiber_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.sum_unit
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.base_data.sum_fields
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.base_data.zero_fields

/-!
# Step of the joint monoidal assignment: fibre-compatible data with canonical sum and zero

For one pair of morphisms of sheaves of abelian groups `d : A ⟶ B` and `d' : A' ⟶ B'`, there is
fibre-compatible monoidal stack-morphism data from `[B/A]` to `[B'/A']` whose sum and zero
modifications have the canonical slice components.
-/

@[expose] public noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

private theorem exists_zero_update
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
    {M : ∀ U : C, MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩)}
    {M' : ∀ U : C, MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)}
    {S : ∀ U : C, letI := M U; SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩)}
    {S' : ∀ U : C, letI := M' U; SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)}
    {P Q : QuotientObject.MonoidalStackMorphism J A B A' B' d d' M M' S S' → Prop}
    {R : ∀ (F : QuotientObject.MonoidalStackMorphism J A B A' B' d d' M M' S S')
      (G : Pseudofunctor.StrongTrans (abelianQuotientStack J A B d)
        (abelianQuotientStack J A' B' d')),
      Pseudofunctor.StrongTrans.Modification (F.trans 0 0 (by simp)) G → Prop}
    (hPQ : ∃ F, P F ∧ Q F)
    (hz : ∀ F, P F → ∃ (G : Pseudofunctor.StrongTrans (abelianQuotientStack J A B d)
        (abelianQuotientStack J A' B' d'))
      (_ : ∀ U : C, letI := M' U
        G.app ⟨op U⟩ = ((Functor.const ((abelianQuotientStack J A B d).obj ⟨op U⟩)).obj
          (𝟙_ ((abelianQuotientStack J A' B' d').obj ⟨op U⟩))).toCatHom)
      (hG : ∀ U : C, letI := M U; letI := M' U; (G.app ⟨op U⟩).toFunctor.Monoidal)
      (γ : Pseudofunctor.StrongTrans.Modification (F.trans 0 0 (by simp)) G),
      (∀ U : C,
        letI := M U; letI := M' U; letI := S U; letI := S' U
        letI : ((F.trans 0 0 (by simp)).app ⟨op U⟩).toFunctor.Braided := F.fiber 0 0 (by simp) U
        letI : (G.app ⟨op U⟩).toFunctor.Monoidal := hG U
        NatTrans.IsMonoidal (γ.app ⟨op U⟩).toNatTrans) ∧
      (∀ U : C, IsIso (γ.app ⟨op U⟩)) ∧ R F G γ)
    (hP : ∀ F G h₁ h₂ γ h₃ h₄, P F → P { F with
      zeroTarget := G, zeroTarget_app := h₁, zeroTargetFiber := h₂
      zeroComparison := γ, zeroMonoidal := h₃, zeroInvertible := h₄ })
    (hQ : ∀ F G h₁ h₂ γ h₃ h₄, Q F → Q { F with
      zeroTarget := G, zeroTarget_app := h₁, zeroTargetFiber := h₂
      zeroComparison := γ, zeroMonoidal := h₃, zeroInvertible := h₄ })
    (hR : ∀ F G h₁ h₂ γ h₃ h₄, R F G γ → R { F with
      zeroTarget := G, zeroTarget_app := h₁, zeroTargetFiber := h₂
      zeroComparison := γ, zeroMonoidal := h₃, zeroInvertible := h₄ } G γ) :
    ∃ F, P F ∧ Q F ∧ R F F.zeroTarget F.zeroComparison := by
  obtain ⟨F, hF, hQF⟩ := hPQ
  obtain ⟨G, h₁, h₂, γ, h₃, h₄, hγ⟩ := hz F hF
  exact ⟨_, hP F G h₁ h₂ γ h₃ h₄ hF, hQ F G h₁ h₂ γ h₃ h₄ hQF, hR F G h₁ h₂ γ h₃ h₄ hγ⟩

/-- For one pair `d`, `d'`, there is fibre-compatible monoidal stack-morphism data from `[B/A]`
to `[B'/A']` whose sum modification has at every `U` the slice sum isomorphism of
`QuotientObject.pushforward_local_additive` and whose zero modification has at every `U` the
isomorphism of `QuotientObject.pushforward_sum_unit`. -/
@[blueprint "def.stack_layer.users.normal_cone.joint_monoidal_assignment.base_data"]
theorem QuotientObject.MonoidalStackMorphism.exists_fiberCompatible_sum_zero
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B') :
    ∃ F : QuotientObject.MonoidalStackMorphism J A B A' B' d d'
        (Classical.choose (abelianQuotientStack_picardStructure J A B d))
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d'))
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))),
      QuotientObject.MonoidalStackMorphism.fiberCompatible d d' F ∧
      (∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
        (comm' : d ≫ ψ₁ = ψ₀ ≫ d'),
        let σ := F.sumTarget φ₀ ψ₀ φ₁ ψ₁ comm comm'
        let Γ := F.sumComparison φ₀ ψ₀ φ₁ ψ₁ comm comm'
        ∀ U : C,
        let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
        letI := M' U
        let restrict := J.overPullback AddCommGrpCat U
        let e := Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
          (restrict.map φ₀) (restrict.map ψ₀) (restrict.map φ₁) (restrict.map ψ₁)
          (restrict.map_commSq (CommSq.mk comm)).w (restrict.map_commSq (CommSq.mk comm')).w).2
        ∃ (hl : (F.trans (φ₀ + ψ₀) (φ₁ + ψ₁)
              (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm'])).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (φ₀ + ψ₀)) (restrict.map (φ₁ + ψ₁)) (restrict.map_commSq (CommSq.mk (f := d) (g := (φ₀ + ψ₀)) (h := (φ₁ + ψ₁)) (i := d') (by rw [Preadditive.comp_add, Preadditive.add_comp, comm, comm']))).w)).toCatHom)
          (hr : σ.app ⟨op U⟩ = (((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).prod'
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk comm')).w)) ⋙
            tensor (sliceQuotientObjects J A' B' d' U)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm) ∧
      (∀ U : C,
      letI := (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
      let z := Classical.choose (QuotientObject.pushforward_sum_unit (J := J) (d := d) (d' := d') U)
      ∃ (hl : (F.trans 0 0 (by simp)).app ⟨op U⟩ =
          ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (0 : A ⟶ A')) (restrict.map (0 : B ⟶ B')) (restrict.map_commSq (CommSq.mk (f := d) (g := (0 : A ⟶ A')) (h := (0 : B ⟶ B')) (i := d') (by simp))).w)).toCatHom)
        (hr : F.zeroTarget.app ⟨op U⟩ =
          ((Functor.const (sliceQuotientObjects J A B d U)).obj
            (𝟙_ (sliceQuotientObjects J A' B' d' U))).toCatHom),
        F.zeroComparison.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk z).hom ≫ eqToHom hr.symm) := by
  exact exists_zero_update
    (QuotientObject.MonoidalStackMorphism.exists_fiberCompatible_sum_fields (d := d) (d' := d'))
    (QuotientObject.MonoidalStackMorphism.zero_fields_for_fiber_compatible (d := d) (d' := d'))
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)

end HodgeAtoms.Stack
