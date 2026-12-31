module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fiber_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.homotopy_isomorphism
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.homotopy_additivity
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_homotopy_restriction_naturality
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.naturality_eqToHom_conj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.isMonoidal_eqToHom_conj

/-!
# Step of the joint monoidal assignment: the homotopy modification

For fibre-compatible monoidal stack-morphism data from `[B/A]` to `[B'/A']`, every chain homotopy
between two chain maps gives an invertible monoidal modification between their transformations, with
the slice homotopy isomorphisms as components.
-/
@[expose] public noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- For fibre-compatible data `F` from `[B/A]` to `[B'/A']` and a homotopy `k` from `φ` to `ψ`
(`k d = ψ₀ - φ₀`, `d' k = ψ₁ - φ₁`), there is a modification from `η(φ)` to `η(ψ)`, invertible and
monoidal at every `U`, whose component at `U` is the slice homotopy isomorphism
`QuotientObject.homotopyIso`. -/
@[blueprint "def.stack_layer.users.normal_cone.joint_monoidal_assignment.homotopy_modification"]
theorem QuotientObject.MonoidalStackMorphism.exists_homotopy_modification
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
    (F : QuotientObject.MonoidalStackMorphism J A B A' B' d d'
      (Classical.choose (abelianQuotientStack_picardStructure J A B d))
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d'))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))))
    (hF : QuotientObject.MonoidalStackMorphism.fiberCompatible d d' F)
    (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (comm' : d ≫ ψ₁ = ψ₀ ≫ d') (k : B ⟶ A')
    (hk₀ : d ≫ k = ψ₀ - φ₀) (hk₁ : k ≫ d' = ψ₁ - φ₁) :
      ∃ Γ : Pseudofunctor.StrongTrans.Modification (F.trans φ₀ φ₁ comm) (F.trans ψ₀ ψ₁ comm'),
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
        letI : ((F.trans φ₀ φ₁ comm).app ⟨op U⟩).toFunctor.Braided := F.fiber φ₀ φ₁ comm U
        letI : ((F.trans ψ₀ ψ₁ comm').app ⟨op U⟩).toFunctor.Braided := F.fiber ψ₀ ψ₁ comm' U
        NatTrans.IsMonoidal (Γ.app ⟨op U⟩).toNatTrans) ∧
      ∀ U : C,
        ∃ (hl : (F.trans φ₀ φ₁ comm).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)).toCatHom)
          (hr : (F.trans ψ₀ ψ₁ comm').app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk comm')).w)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫
            (Cat.Hom.isoMk ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.homotopyIso (J := J.over U) (restrict.map_commSq (CommSq.mk comm)).w (restrict.map_commSq (CommSq.mk comm')).w (restrict.map k) (by rw [← Functor.map_comp, hk₀]; rfl) (by rw [← Functor.map_comp, hk₁]; rfl)))).hom ≫
            eqToHom hr.symm := by
  let θ (U : C) :=
    (let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.homotopyIso (J := J.over U) (restrict.map_commSq (CommSq.mk comm)).w (restrict.map_commSq (CommSq.mk comm')).w (restrict.map k) (by rw [← Functor.map_comp, hk₀]; rfl) (by rw [← Functor.map_comp, hk₁]; rfl))
  let appU (U : C) : (F.trans φ₀ φ₁ comm).app ⟨op U⟩ ⟶ (F.trans ψ₀ ψ₁ comm').app ⟨op U⟩ :=
    eqToHom (hF.1 φ₀ φ₁ comm U) ≫ (Cat.Hom.isoMk (θ U)).hom ≫ eqToHom (hF.1 ψ₀ ψ₁ comm' U).symm
  have key : ∀ {U V : C} (g : V ⟶ U),
      Bicategory.whiskerLeft ((abelianQuotientStack J A B d).map g.op.toLoc) (appU V) ≫
          ((F.trans ψ₀ ψ₁ comm').naturality g.op.toLoc).hom =
        ((F.trans φ₀ φ₁ comm).naturality g.op.toLoc).hom ≫
          Bicategory.whiskerRight (appU U) ((abelianQuotientStack J A' B' d').map g.op.toLoc) := by
    intro U V g
    rw [F.trans_naturality φ₀ φ₁ comm g, F.trans_naturality ψ₀ ψ₁ comm' g]
    exact naturality_eqToHom_conj (XU := (abelianQuotientStack J A B d).obj ⟨op U⟩)
      (XV := (abelianQuotientStack J A B d).obj ⟨op V⟩)
      (YU := (abelianQuotientStack J A' B' d').obj ⟨op U⟩)
      (YV := (abelianQuotientStack J A' B' d').obj ⟨op V⟩)
      (QuotientObject.pullbackFunctor J A B d g) (QuotientObject.pullbackFunctor J A' B' d' g)
      (F.trans_app φ₀ φ₁ comm U) (F.trans_app ψ₀ ψ₁ comm' U)
      (F.trans_app φ₀ φ₁ comm V) (F.trans_app ψ₀ ψ₁ comm' V) _ _ _ _
      (QuotientObject.sliceHomotopy_restriction_naturality comm comm' k hk₀ hk₁ g)
  let Γ : Pseudofunctor.StrongTrans.Modification
      (F.trans φ₀ φ₁ comm) (F.trans ψ₀ ψ₁ comm') :=
    { app := fun a => appU a.as.unop
      naturality := fun f => key f.as.unop }
  refine ⟨Γ, fun U => ?_, fun U => ?_, fun U => ⟨hF.1 φ₀ φ₁ comm U, hF.1 ψ₀ ψ₁ comm' U, rfl⟩⟩
  · exact IsIso.comp_isIso' (Iso.isIso_hom (eqToIso (hF.1 φ₀ φ₁ comm U))) (IsIso.comp_isIso' (Iso.isIso_hom _) (Iso.isIso_hom (eqToIso (hF.1 ψ₀ ψ₁ comm' U).symm)))
  · let restrict := J.overPullback AddCommGrpCat U
    have key := QuotientObject.homotopy_additive (d := d) (d' := d') U
      (restrict.map_commSq (CommSq.mk comm)).w (restrict.map_commSq (CommSq.mk comm')).w
      (restrict.map k) (by rw [← Functor.map_comp, hk₀]; rfl) (by rw [← Functor.map_comp, hk₁]; rfl)
    exact isMonoidal_eqToHom_conj (X := (abelianQuotientStack J A B d).obj ⟨op U⟩)
      (Y := (abelianQuotientStack J A' B' d').obj ⟨op U⟩)
      (iX := (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U)
      (iY := (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U)
      (bX := ((Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J A B d))) U).toBraidedCategory)
      (bY := ((Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J A' B' d'))) U).toBraidedCategory) (hF.1 φ₀ φ₁ comm U) (hF.1 ψ₀ ψ₁ comm' U)
      (F.fiber φ₀ φ₁ comm U) (F.fiber ψ₀ ψ₁ comm' U) _ _
      (hF.2.1 φ₀ φ₁ comm U) (hF.2.1 ψ₀ ψ₁ comm' U) (θ U).hom key

end HodgeAtoms.Stack
