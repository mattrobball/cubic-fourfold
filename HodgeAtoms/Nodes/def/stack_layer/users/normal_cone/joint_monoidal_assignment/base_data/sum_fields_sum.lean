module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.monoidal_stack_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.base_data.sum_fields_trans
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.sum_unit
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.pushforward_sum_isMonoidal
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.strong_trans_transport
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ModuleLiftOverPullback

public noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B')

/-- The constant-unit strong transformation with its monoidal structure and the
invertible monoidal modification from the zero-map transformation: the target is
transported along `pushforward_sum_unit`, and monoidality is transported along
the resulting component isomorphism from the braided structure at zero. -/
private theorem sumFieldsZero
    (η : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B'), d ≫ φ₁ = φ₀ ≫ d' →
      Pseudofunctor.StrongTrans (abelianQuotientStack J A B d)
        (abelianQuotientStack J A' B' d'))
    (happ : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
      (η φ₀ φ₁ h).app ⟨op U⟩ =
        (QuotientObject.pushforward (J := J.over U) ((J.overPullback AddCommGrpCat U).map φ₀)
          ((J.overPullback AddCommGrpCat U).map φ₁)
          (by rw [← Functor.map_comp, ← Functor.map_comp, h])).toCatHom)
    (b : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
      letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
      letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
      letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
      letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (Classical.choose_spec
          (abelianQuotientStack_picardStructure J A' B' d'))) U
      ((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.Braided) :
    ∃ Z : Pseudofunctor.StrongTrans (abelianQuotientStack J A B d)
        (abelianQuotientStack J A' B' d'),
    ∃ ζ : ∀ U : C,
      let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
      let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
      letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := M U
      letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := M' U
      (Z.app ⟨op U⟩).toFunctor.Monoidal,
    ∃ γ : Pseudofunctor.StrongTrans.Modification (η 0 0 (by simp)) Z,
      (∀ U : C,
        let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := M' U
        Z.app ⟨op U⟩ =
          ((Functor.const ((abelianQuotientStack J A B d).obj ⟨op U⟩)).obj
            (𝟙_ ((abelianQuotientStack J A' B' d').obj ⟨op U⟩))).toCatHom) ∧
      (∀ U : C,
          let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
          let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
          let Sbr := Classical.choose (Classical.choose_spec
            (abelianQuotientStack_picardStructure J A B d))
          let Sbr' := Classical.choose (Classical.choose_spec
            (abelianQuotientStack_picardStructure J A' B' d'))
          letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := M U
          letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := M' U
          letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := Sbr U
          letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := Sbr' U
          letI := b 0 0 (by simp) U
          letI := ζ U
          NatTrans.IsMonoidal (γ.app ⟨op U⟩).toNatTrans
      ) ∧
      ∀ U : C, IsIso (γ.app ⟨op U⟩) := by
  classical
  have hTarget :
      ∃ Z : Pseudofunctor.StrongTrans (abelianQuotientStack J A B d)
          (abelianQuotientStack J A' B' d'),
      ∃ γ : Pseudofunctor.StrongTrans.Modification (η 0 0 (by simp)) Z,
        (∀ U : C,
          let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
          letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := M' U
          Z.app ⟨op U⟩ =
            ((Functor.const ((abelianQuotientStack J A B d).obj ⟨op U⟩)).obj
              (𝟙_ ((abelianQuotientStack J A' B' d').obj ⟨op U⟩))).toCatHom) ∧
        ∀ U : C, IsIso (γ.app ⟨op U⟩) := by
    classical
    let F := abelianQuotientStack J A B d
    let Gst := abelianQuotientStack J A' B' d'
    let M0 := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
    have h0 : d ≫ (0 : B ⟶ B') = (0 : A ⟶ A') ≫ d' := by simp
    have happSq (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C) :
        (η φ₀ φ₁ h).app ⟨op U⟩ =
          ((let restrict := J.overPullback AddCommGrpCat U;
            QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁)
              (restrict.map_commSq (CommSq.mk h)).w)).toCatHom := by
      refine (happ φ₀ φ₁ h U).trans ?_
      congr 1
    let T0 := η 0 0 h0
    let S0 : ∀ a : LocallyDiscrete Cᵒᵖ, F.obj a ⟶ Gst.obj a := fun a =>
      letI : MonoidalCategory (Gst.obj a) := M0 a.as.unop
      ((Functor.const (F.obj a)).obj (𝟙_ (Gst.obj a))).toCatHom
    let z (U : C) :=
      letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) := M0 U
      Classical.choose (QuotientObject.pushforward_sum_unit (J := J) (d := d) (d' := d') U)
    let i0 : ∀ a, T0.app a ≅ S0 a := fun a =>
      let U := a.as.unop
      eqToIso (happSq 0 0 h0 U) ≪≫ Cat.Hom.isoMk (z U)
    obtain ⟨Z, hZ, γ, hγ⟩ := strongTrans_transport_exists T0 S0 i0
    have hγIso : ∀ U : C, IsIso (γ.app ⟨op U⟩) := by
      intro U
      rw [hγ ⟨op U⟩]
      exact IsIso.comp_isIso
    refine ⟨Z, γ, ?_, hγIso⟩
    intro U M'
    let : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := M' U
    exact hZ ⟨op U⟩
  obtain ⟨Z, γ, hZapp, hγIso⟩ := hTarget
  have hMono :
      ∃ ζ : ∀ U : C,
        let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
        let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := M U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := M' U
        (Z.app ⟨op U⟩).toFunctor.Monoidal,
        ∀ U : C,
          let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
          let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
          let Sbr := Classical.choose (Classical.choose_spec
            (abelianQuotientStack_picardStructure J A B d))
          let Sbr' := Classical.choose (Classical.choose_spec
            (abelianQuotientStack_picardStructure J A' B' d'))
          letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := M U
          letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := M' U
          letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := Sbr U
          letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := Sbr' U
          letI := b 0 0 (by simp) U
          letI := ζ U
          NatTrans.IsMonoidal (γ.app ⟨op U⟩).toNatTrans := by
    let e (U : C) := Cat.Hom.toNatIso (asIso (γ.app ⟨op U⟩))
    refine ⟨?_, ?_⟩
    · intro U M M'
      letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := M U
      letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := M' U
      letI : ((η 0 0 (by simp)).app ⟨op U⟩).toFunctor.Monoidal :=
        Functor.Braided.toMonoidal (self := b 0 0 (by simp) U)
      exact Functor.Monoidal.transport (e U)
    · intro U M M' Sbr Sbr'
      let : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := M U
      let : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := M' U
      let : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := Sbr U
      let : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := Sbr' U
      let : ((η 0 0 (by simp)).app ⟨op U⟩).toFunctor.Braided := b 0 0 (by simp) U
      exact Functor.Monoidal.natTransIsMonoidal_of_transport (e U)
  obtain ⟨ζ, hγmono⟩ := hMono
  exact ⟨Z, ζ, γ, hZapp, hγmono, hγIso⟩

/-- Construction part of `sumFieldsSum`: the tensor-target strong transformations, their
canonical monoidal structures, the invertible sum modifications in component form, and the
heterogeneous equality of each canonical structure with the structure on the η-factor tensor
functor. Split from `sumFieldsSum` so each declaration fits its own heartbeat budget;
monoidality of the modifications is proved in `sumFieldsSum` from this data. -/
private theorem sumFieldsData
    (η : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B'), d ≫ φ₁ = φ₀ ≫ d' →
      Pseudofunctor.StrongTrans (abelianQuotientStack J A B d) (abelianQuotientStack J A' B' d'))
    (happ : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
      (η φ₀ φ₁ h).app ⟨op U⟩ =
        (QuotientObject.pushforward (J := J.over U) ((J.overPullback AddCommGrpCat U).map φ₀)
          ((J.overPullback AddCommGrpCat U).map φ₁)
          (by rw [← Functor.map_comp, ← Functor.map_comp, h])).toCatHom)
    (b : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
      letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
      letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
      letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
      letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
      ((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.Braided)
    (hB : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
      letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
      letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
      letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
      letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
      let restrict := J.overPullback AddCommGrpCat U
      HEq (b φ₀ φ₁ h U)
        (Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
          (restrict.map φ₀) 0 (restrict.map φ₁) 0
          (restrict.map_commSq (CommSq.mk h)).w (by simp)).1))
    :
        ∃ (σ : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (_h : d ≫ φ₁ = φ₀ ≫ d') (_k : d ≫ ψ₁ = ψ₀ ≫ d'),
        Pseudofunctor.StrongTrans (abelianQuotientStack J A B d) (abelianQuotientStack J A' B' d'))
      (τ : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        ((σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩).toFunctor.Monoidal)
      (Γ : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d'),
        Pseudofunctor.StrongTrans.Modification
          (η (φ₀ + ψ₀) (φ₁ + ψ₁) (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k]))
          (σ φ₀ ψ₀ φ₁ ψ₁ h k))
      (hσapp : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        (σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩ =
          ((((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.prod' ((η ψ₀ ψ₁ k).app ⟨op U⟩).toFunctor) ⋙
             tensor ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)).toCatHom)
      (hcanon : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
        letI := b φ₀ φ₁ h U
        letI := b ψ₀ ψ₁ k U
        let canonical : ((σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩).toFunctor.Monoidal := by
          rw [hσapp φ₀ ψ₀ φ₁ ψ₁ h k U]
          rw [Functor.toCatHom_toFunctor]
          exact inferInstanceAs ((((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.prod'
            ((η ψ₀ ψ₁ k).app ⟨op U⟩).toFunctor ⋙
            tensor ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)).Monoidal)
        τ φ₀ ψ₀ φ₁ ψ₁ h k U = canonical)
      (hiso : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        IsIso ((Γ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩)),
          (∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d')
        (U : C),
        let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
        letI := M' U
        let restrict := J.overPullback AddCommGrpCat U
        let e := Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
          (restrict.map φ₀) (restrict.map ψ₀) (restrict.map φ₁) (restrict.map ψ₁)
          (restrict.map_commSq (CommSq.mk h)).w (restrict.map_commSq (CommSq.mk k)).w).2
        ∃ (hl : (η (φ₀ + ψ₀) (φ₁ + ψ₁)
              (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k])).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (φ₀ + ψ₀)) (restrict.map (φ₁ + ψ₁)) (restrict.map_commSq (CommSq.mk (f := d) (g := (φ₀ + ψ₀)) (h := (φ₁ + ψ₁)) (i := d') (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k]))).w)).toCatHom)
          (hr : (σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩ = (((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk h)).w)).prod'
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk k)).w)) ⋙
            tensor (sliceQuotientObjects J A' B' d' U)).toCatHom),
          (Γ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm) ∧
      (∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
        letI := b φ₀ φ₁ h U
        letI := b ψ₀ ψ₁ k U
        HEq (τ φ₀ ψ₀ φ₁ ψ₁ h k U)
          (inferInstance : ((((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.prod'
              ((η ψ₀ ψ₁ k).app ⟨op U⟩).toFunctor) ⋙
            tensor ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)).Monoidal)) := by
  classical
  let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
  let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
  let Sbr := Classical.choose (Classical.choose_spec
    (abelianQuotientStack_picardStructure J A B d))
  let Sbr' := Classical.choose (Classical.choose_spec
    (abelianQuotientStack_picardStructure J A' B' d'))
  have happSq (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C) :
      (η φ₀ φ₁ h).app ⟨op U⟩ =
        ((let restrict := J.overPullback AddCommGrpCat U;
          QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁)
            (restrict.map_commSq (CommSq.mk h)).w)).toCatHom := by
    refine (happ φ₀ φ₁ h U).trans ?_
    congr 1
  have etaToPush (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C) :
      ((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor =
        (let restrict := J.overPullback AddCommGrpCat U;
          QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁)
            (restrict.map_commSq (CommSq.mk h)).w) := by
    rw [happSq φ₀ φ₁ h U]
    exact Functor.toCatHom_toFunctor _
  let sumH (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B')
      (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') :
      d ≫ (φ₁ + ψ₁) = (φ₀ + ψ₀) ≫ d' :=
    by rw [Preadditive.comp_add, Preadditive.add_comp, h, k]
  let Ssum (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B')
      (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') :
      ∀ a : LocallyDiscrete Cᵒᵖ, (abelianQuotientStack J A B d).obj a ⟶ (abelianQuotientStack J A' B' d').obj a := fun a =>
    let U := a.as.unop
    let restrict := J.overPullback AddCommGrpCat U
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) := M' U
    (((QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁)
          (restrict.map_commSq (CommSq.mk h)).w).prod'
      (QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁)
          (restrict.map_commSq (CommSq.mk k)).w)) ⋙
      tensor (sliceQuotientObjects J A' B' d' U)).toCatHom
  let esum (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B')
      (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C) :=
    let restrict := J.overPullback AddCommGrpCat U
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) := M' U
    Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
      (restrict.map φ₀) (restrict.map ψ₀) (restrict.map φ₁) (restrict.map ψ₁)
      (restrict.map_commSq (CommSq.mk h)).w
      (restrict.map_commSq (CommSq.mk k)).w).2
  let Isum (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B')
      (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') :
      ∀ a, (η (φ₀ + ψ₀) (φ₁ + ψ₁) (sumH φ₀ ψ₀ φ₁ ψ₁ h k)).app a ≅
        Ssum φ₀ ψ₀ φ₁ ψ₁ h k a := fun a =>
    eqToIso (happSq (φ₀ + ψ₀) (φ₁ + ψ₁) (sumH φ₀ ψ₀ φ₁ ψ₁ h k) a.as.unop) ≪≫
      Cat.Hom.isoMk (esum φ₀ ψ₀ φ₁ ψ₁ h k a.as.unop)
  let data (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B')
      (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') :=
    strongTrans_transport_exists (η (φ₀ + ψ₀) (φ₁ + ψ₁) (sumH φ₀ ψ₀ φ₁ ψ₁ h k))
      (Ssum φ₀ ψ₀ φ₁ ψ₁ h k) (Isum φ₀ ψ₀ φ₁ ψ₁ h k)
  let σ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B')
      (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') :=
    Classical.choose (data φ₀ ψ₀ φ₁ ψ₁ h k)
  let afterσ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B')
      (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') :=
    Classical.choose_spec (data φ₀ ψ₀ φ₁ ψ₁ h k)
  let hσ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B')
      (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') :=
    Classical.choose (afterσ φ₀ ψ₀ φ₁ ψ₁ h k)
  let afterHσ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B')
      (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') :=
    Classical.choose_spec (afterσ φ₀ ψ₀ φ₁ ψ₁ h k)
  let Γ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B')
      (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') :=
    Classical.choose (afterHσ φ₀ ψ₀ φ₁ ψ₁ h k)
  let hΓ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B')
      (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') :=
    Classical.choose_spec (afterHσ φ₀ ψ₀ φ₁ ψ₁ h k)
  have hσapp : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B')
      (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
      letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := M' U
      (σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩ =
        ((((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.prod'
            ((η ψ₀ ψ₁ k).app ⟨op U⟩).toFunctor) ⋙
          tensor ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)).toCatHom := by
    intro φ₀ ψ₀ φ₁ ψ₁ h k U
    let : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := M' U
    rw [hσ φ₀ ψ₀ φ₁ ψ₁ h k ⟨op U⟩]
    rw [etaToPush φ₀ φ₁ h U, etaToPush ψ₀ ψ₁ k U]
    rfl
  let τ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B')
      (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C) :
      letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := M U
      letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := M' U
      ((σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩).toFunctor.Monoidal :=
    letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := M U
    letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := M' U
    letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := Sbr U
    letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := Sbr' U
    letI := b φ₀ φ₁ h U
    letI := b ψ₀ ψ₁ k U
    by
      rw [hσapp φ₀ ψ₀ φ₁ ψ₁ h k U]
      rw [Functor.toCatHom_toFunctor]
      exact inferInstance
  have hΓeq : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B')
      (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
      (Γ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩ =
        eqToHom (happSq (φ₀ + ψ₀) (φ₁ + ψ₁) (sumH φ₀ ψ₀ φ₁ ψ₁ h k) U) ≫
          (Cat.Hom.isoMk (esum φ₀ ψ₀ φ₁ ψ₁ h k U)).hom ≫
          eqToHom (hσ φ₀ ψ₀ φ₁ ψ₁ h k ⟨op U⟩).symm := by
    intro φ₀ ψ₀ φ₁ ψ₁ h k U
    have hihom : (Isum φ₀ ψ₀ φ₁ ψ₁ h k ⟨op U⟩).hom =
        eqToHom (happSq (φ₀ + ψ₀) (φ₁ + ψ₁) (sumH φ₀ ψ₀ φ₁ ψ₁ h k) U) ≫
          (Cat.Hom.isoMk (esum φ₀ ψ₀ φ₁ ψ₁ h k U)).hom := rfl
    rw [hΓ φ₀ ψ₀ φ₁ ψ₁ h k ⟨op U⟩, hihom]
    exact Category.assoc _ _ _
  have hform : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d')
        (U : C),
        let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
        letI := M' U
        let restrict := J.overPullback AddCommGrpCat U
        let e := Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
          (restrict.map φ₀) (restrict.map ψ₀) (restrict.map φ₁) (restrict.map ψ₁)
          (restrict.map_commSq (CommSq.mk h)).w (restrict.map_commSq (CommSq.mk k)).w).2
        ∃ (hl : (η (φ₀ + ψ₀) (φ₁ + ψ₁)
              (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k])).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (φ₀ + ψ₀)) (restrict.map (φ₁ + ψ₁)) (restrict.map_commSq (CommSq.mk (f := d) (g := (φ₀ + ψ₀)) (h := (φ₁ + ψ₁)) (i := d') (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k]))).w)).toCatHom)
          (hr : (σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩ = (((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk h)).w)).prod'
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk k)).w)) ⋙
            tensor (sliceQuotientObjects J A' B' d' U)).toCatHom),
          (Γ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm := by
    intro φ₀ ψ₀ φ₁ ψ₁ h k U
    refine ⟨happSq (φ₀ + ψ₀) (φ₁ + ψ₁) (sumH φ₀ ψ₀ φ₁ ψ₁ h k) U,
      hσ φ₀ ψ₀ φ₁ ψ₁ h k ⟨op U⟩, ?_⟩
    exact hΓeq φ₀ ψ₀ φ₁ ψ₁ h k U
  have hiso : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d')
      (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C), IsIso ((Γ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩) := by
    intro φ₀ ψ₀ φ₁ ψ₁ h k U
    rw [hΓ φ₀ ψ₀ φ₁ ψ₁ h k ⟨op U⟩]
    exact IsIso.comp_isIso
  have hcanon : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
        letI := b φ₀ φ₁ h U
        letI := b ψ₀ ψ₁ k U
        let canonical : ((σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩).toFunctor.Monoidal := by
          rw [hσapp φ₀ ψ₀ φ₁ ψ₁ h k U]
          rw [Functor.toCatHom_toFunctor]
          exact inferInstanceAs ((((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.prod'
            ((η ψ₀ ψ₁ k).app ⟨op U⟩).toFunctor ⋙
            tensor ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)).Monoidal)
        τ φ₀ ψ₀ φ₁ ψ₁ h k U = canonical := by
    intro φ₀ ψ₀ φ₁ ψ₁ h k U
    rfl
  have hτHEq : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
        letI := b φ₀ φ₁ h U
        letI := b ψ₀ ψ₁ k U
        HEq (τ φ₀ ψ₀ φ₁ ψ₁ h k U)
          (inferInstance : ((((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.prod'
              ((η ψ₀ ψ₁ k).app ⟨op U⟩).toFunctor) ⋙
            tensor ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)).Monoidal) := by
    intro φ₀ ψ₀ φ₁ ψ₁ h k U
    letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := M U
    letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := M' U
    letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := Sbr U
    letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := Sbr' U
    letI := b φ₀ φ₁ h U
    letI := b ψ₀ ψ₁ k U
    have hfun : (((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.prod'
        ((η ψ₀ ψ₁ k).app ⟨op U⟩).toFunctor) ⋙
        tensor ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) =
        ((σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩).toFunctor := by
      rw [hσapp φ₀ ψ₀ φ₁ ψ₁ h k U, Functor.toCatHom_toFunctor,
        etaToPush φ₀ φ₁ h U, etaToPush ψ₀ ψ₁ k U]
    exact cast_heq (congrArg (fun F : _ ⥤ _ => F.Monoidal) hfun)
        (inferInstance : ((((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.prod'
            ((η ψ₀ ψ₁ k).app ⟨op U⟩).toFunctor) ⋙
          tensor ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)).Monoidal)
  refine ⟨σ, τ, Γ, hσapp, hcanon, hiso, hform, hτHEq⟩


/-- Monoidality of the sum modifications from `sumFieldsData`: the modification at each
`U` is invertible-monoidal for the η-sum braided structure and the canonical tensor structure,
via `QuotientObject.pushforward_sum_isMonoidal` transported along the component identifications
and the heterogeneous equalities `hB`. Split from `sumFieldsSum` for heartbeat budget. -/
private theorem sumFieldsMono
    (η : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B'), d ≫ φ₁ = φ₀ ≫ d' →
      Pseudofunctor.StrongTrans (abelianQuotientStack J A B d) (abelianQuotientStack J A' B' d'))
    (happ : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
      (η φ₀ φ₁ h).app ⟨op U⟩ =
        (QuotientObject.pushforward (J := J.over U) ((J.overPullback AddCommGrpCat U).map φ₀)
          ((J.overPullback AddCommGrpCat U).map φ₁)
          (by rw [← Functor.map_comp, ← Functor.map_comp, h])).toCatHom)
    (b : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
      letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
      letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
      letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
      letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
      ((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.Braided)
    (hB : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
      letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
      letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
      letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
      letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
      let restrict := J.overPullback AddCommGrpCat U
      HEq (b φ₀ φ₁ h U)
        (Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
          (restrict.map φ₀) 0 (restrict.map φ₁) 0
          (restrict.map_commSq (CommSq.mk h)).w (by simp)).1))
    (σ : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (_h : d ≫ φ₁ = φ₀ ≫ d') (_k : d ≫ ψ₁ = ψ₀ ≫ d'),
        Pseudofunctor.StrongTrans (abelianQuotientStack J A B d) (abelianQuotientStack J A' B' d'))
      (τ : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        ((σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩).toFunctor.Monoidal)
      (Γ : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d'),
        Pseudofunctor.StrongTrans.Modification
          (η (φ₀ + ψ₀) (φ₁ + ψ₁) (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k]))
          (σ φ₀ ψ₀ φ₁ ψ₁ h k))
    (hform : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d')
        (U : C),
        let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
        letI := M' U
        let restrict := J.overPullback AddCommGrpCat U
        let e := Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
          (restrict.map φ₀) (restrict.map ψ₀) (restrict.map φ₁) (restrict.map ψ₁)
          (restrict.map_commSq (CommSq.mk h)).w (restrict.map_commSq (CommSq.mk k)).w).2
        ∃ (hl : (η (φ₀ + ψ₀) (φ₁ + ψ₁)
              (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k])).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (φ₀ + ψ₀)) (restrict.map (φ₁ + ψ₁)) (restrict.map_commSq (CommSq.mk (f := d) (g := (φ₀ + ψ₀)) (h := (φ₁ + ψ₁)) (i := d') (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k]))).w)).toCatHom)
          (hr : (σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩ = (((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk h)).w)).prod'
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk k)).w)) ⋙
            tensor (sliceQuotientObjects J A' B' d' U)).toCatHom),
          (Γ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm)
    (hτHEq : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
        letI := b φ₀ φ₁ h U
        letI := b ψ₀ ψ₁ k U
        HEq (τ φ₀ ψ₀ φ₁ ψ₁ h k U)
          (inferInstance : ((((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.prod'
              ((η ψ₀ ψ₁ k).app ⟨op U⟩).toFunctor) ⋙
            tensor ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)).Monoidal))
    :
      ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
        letI := b (φ₀ + ψ₀) (φ₁ + ψ₁) (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k]) U
        letI := τ φ₀ ψ₀ φ₁ ψ₁ h k U
        NatTrans.IsMonoidal ((Γ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩).toNatTrans := by
  classical
  let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
  let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
  let Sbr := Classical.choose (Classical.choose_spec
    (abelianQuotientStack_picardStructure J A B d))
  let Sbr' := Classical.choose (Classical.choose_spec
    (abelianQuotientStack_picardStructure J A' B' d'))
  have happSq (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C) :
      (η φ₀ φ₁ h).app ⟨op U⟩ =
        ((let restrict := J.overPullback AddCommGrpCat U;
          QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁)
            (restrict.map_commSq (CommSq.mk h)).w)).toCatHom := by
    refine (happ φ₀ φ₁ h U).trans ?_
    congr 1
  have etaToPush (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C) :
      ((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor =
        (let restrict := J.overPullback AddCommGrpCat U;
          QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁)
            (restrict.map_commSq (CommSq.mk h)).w) := by
    rw [happSq φ₀ φ₁ h U]
    exact Functor.toCatHom_toFunctor _
  let sumH (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B')
      (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') :
      d ≫ (φ₁ + ψ₁) = (φ₀ + ψ₀) ≫ d' :=
    by rw [Preadditive.comp_add, Preadditive.add_comp, h, k]
  have auxHEqMon : ∀ {X Y : Cat} [MonoidalCategory X] [BraidedCategory X]
      [MonoidalCategory Y] [BraidedCategory Y] {F G : X ⥤ Y} (hFG : F = G)
      {a : F.Braided} {b : G.Braided},
      HEq a b → HEq a.toMonoidal b.toMonoidal := by
    intro X Y _ _ _ _ F G hFG a b h
    subst hFG
    obtain rfl := eq_of_heq h
    exact HEq.rfl
  intro φ₀ ψ₀ φ₁ ψ₁ h k U
  letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := M U
  letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := M' U
  letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := Sbr U
  letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := Sbr' U
  obtain ⟨hl, hr, hΓU⟩ := hform φ₀ ψ₀ φ₁ ψ₁ h k U
  rw [hΓU]
  let restrict := J.overPullback AddCommGrpCat U
  let commφ : ((J.overPullback AddCommGrpCat U).map d) ≫ (restrict.map φ₁) =
      (restrict.map φ₀) ≫ ((J.overPullback AddCommGrpCat U).map d') :=
    (restrict.map_commSq (CommSq.mk h)).w
  let commψ : ((J.overPullback AddCommGrpCat U).map d) ≫ (restrict.map ψ₁) =
      (restrict.map ψ₀) ≫ ((J.overPullback AddCommGrpCat U).map d') :=
    (restrict.map_commSq (CommSq.mk k)).w
  let commsum : ((J.overPullback AddCommGrpCat U).map d) ≫
      (restrict.map φ₁ + restrict.map ψ₁) =
      (restrict.map φ₀ + restrict.map ψ₀) ≫ ((J.overPullback AddCommGrpCat U).map d') := by
    simp only [← Functor.map_add]
    exact (restrict.map_commSq (CommSq.mk (sumH φ₀ ψ₀ φ₁ ψ₁ h k))).w
  let hAddφ := QuotientObject.pushforward_local_additive (d := d) (d' := d') U
    (restrict.map φ₀) 0 (restrict.map φ₁) 0 commφ (by simp)
  let hAddψ := QuotientObject.pushforward_local_additive (d := d) (d' := d') U
    (restrict.map ψ₀) 0 (restrict.map ψ₁) 0 commψ (by simp)
  let hAddSum := QuotientObject.pushforward_local_additive (d := d) (d' := d') U
    (restrict.map φ₀ + restrict.map ψ₀) 0 (restrict.map φ₁ + restrict.map ψ₁) 0 commsum (by simp)
  let hAdd := QuotientObject.pushforward_local_additive (d := d) (d' := d') U
    (restrict.map φ₀) (restrict.map ψ₀) (restrict.map φ₁) (restrict.map ψ₁) commφ commψ
  letI := b φ₀ φ₁ h U
  letI := b ψ₀ ψ₁ k U
  refine QuotientObject.pushforward_sum_isMonoidal (d := d) (d' := d') U
    (quotientPicardSection J A B d U) (quotientPicardSection J A' B' d' U) ?_hμ' ?_hα' ?_hβ'
    (restrict.map φ₀) (restrict.map ψ₀) (restrict.map φ₁) (restrict.map ψ₁)
    commφ commψ commsum
    (Classical.choose hAddSum.1).toMonoidal (Classical.choose hAddφ.1).toMonoidal
    (Classical.choose hAddψ.1).toMonoidal
    ?_hgenSum ?_hgen₁ ?_hgen₂
    (Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U (restrict.map φ₀) (restrict.map ψ₀) (restrict.map φ₁) (restrict.map ψ₁) commφ commψ).2) ?_heq
    hl
    hr
    (etaToPush φ₀ φ₁ h U) (etaToPush ψ₀ ψ₁ k U)
    (auxHEqMon (etaToPush φ₀ φ₁ h U) (hB φ₀ φ₁ h U))
    (auxHEqMon (etaToPush ψ₀ ψ₁ k U) (hB ψ₀ ψ₁ k U))
    (b (φ₀ + ψ₀) (φ₁ + ψ₁) (sumH φ₀ ψ₀ φ₁ ψ₁ h k) U).toMonoidal
    (τ φ₀ ψ₀ φ₁ ψ₁ h k U)
    (auxHEqMon (etaToPush (φ₀ + ψ₀) (φ₁ + ψ₁) (sumH φ₀ ψ₀ φ₁ ψ₁ h k) U)
      (hB (φ₀ + ψ₀) (φ₁ + ψ₁) (sumH φ₀ ψ₀ φ₁ ψ₁ h k) U)) ?_hT'
  · exact ((quotientPicardSection_spec J A' B' d').1 U).2.2.2.2.2.2.2.2
  · exact ((quotientPicardSection_spec J A' B' d').1 U).2.2.2.2.1
  · exact ((quotientPicardSection_spec J A' B' d').1 U).2.2.2.2.2.1
  · intro x y W p q
    have hs := Classical.choose_spec hAddSum.1 x y W p q 0 0
    simpa using hs
  · intro x y W p q
    have hs := Classical.choose_spec hAddφ.1 x y W p q 0 0
    simpa using hs
  · intro x y W p q
    have hs := Classical.choose_spec hAddψ.1 x y W p q 0 0
    simpa using hs
  · intro x W p
    have hs := Classical.choose_spec hAdd.2 x W p 0 0
    have hesum : Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U (restrict.map φ₀) (restrict.map ψ₀) (restrict.map φ₁) (restrict.map ψ₁) commφ commψ).2 = Classical.choose hAdd.2 := rfl
    rw [hesum]
    simpa using hs
  · exact hτHEq φ₀ ψ₀ φ₁ ψ₁ h k U


/-- Sum part of `exists_sum_sum_fields`: tensor-component strong transformations obtained by
transporting the sum transformation along the slice sum isomorphisms (so restriction comparisons
are those of the sum, conjugated by those isos), together with invertible monoidal modifications.
Extracted for heartbeat budget; monoidality is `pushforward_sum_isMonoidal` along `happ` and `hB`. -/
private theorem sumFieldsSum
    (η : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B'), d ≫ φ₁ = φ₀ ≫ d' →
      Pseudofunctor.StrongTrans (abelianQuotientStack J A B d) (abelianQuotientStack J A' B' d'))
    (happ : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
      (η φ₀ φ₁ h).app ⟨op U⟩ =
        (QuotientObject.pushforward (J := J.over U) ((J.overPullback AddCommGrpCat U).map φ₀)
          ((J.overPullback AddCommGrpCat U).map φ₁)
          (by rw [← Functor.map_comp, ← Functor.map_comp, h])).toCatHom)
    (b : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
      letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
      letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
      letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
      letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
      ((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.Braided)
    (hB : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
      letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
      letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
      letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
      letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
      let restrict := J.overPullback AddCommGrpCat U
      HEq (b φ₀ φ₁ h U)
        (Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
          (restrict.map φ₀) 0 (restrict.map φ₁) 0
          (restrict.map_commSq (CommSq.mk h)).w (by simp)).1))
    :
        ∃ (σ : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (_h : d ≫ φ₁ = φ₀ ≫ d') (_k : d ≫ ψ₁ = ψ₀ ≫ d'),
        Pseudofunctor.StrongTrans (abelianQuotientStack J A B d) (abelianQuotientStack J A' B' d'))
      (τ : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        ((σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩).toFunctor.Monoidal)
      (Γ : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d'),
        Pseudofunctor.StrongTrans.Modification
          (η (φ₀ + ψ₀) (φ₁ + ψ₁) (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k]))
          (σ φ₀ ψ₀ φ₁ ψ₁ h k))
      (hσapp : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        (σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩ =
          ((((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.prod' ((η ψ₀ ψ₁ k).app ⟨op U⟩).toFunctor) ⋙
             tensor ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)).toCatHom)
      (hcanon : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
        letI := b φ₀ φ₁ h U
        letI := b ψ₀ ψ₁ k U
        let canonical : ((σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩).toFunctor.Monoidal := by
          rw [hσapp φ₀ ψ₀ φ₁ ψ₁ h k U]
          rw [Functor.toCatHom_toFunctor]
          exact inferInstanceAs ((((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.prod'
            ((η ψ₀ ψ₁ k).app ⟨op U⟩).toFunctor ⋙
            tensor ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)).Monoidal)
        τ φ₀ ψ₀ φ₁ ψ₁ h k U = canonical)
      (hmono : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
        letI := b (φ₀ + ψ₀) (φ₁ + ψ₁) (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k]) U
        letI := τ φ₀ ψ₀ φ₁ ψ₁ h k U
        NatTrans.IsMonoidal ((Γ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩).toNatTrans)
      (hiso : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        IsIso ((Γ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩)),
          (∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d')
        (U : C),
        let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
        letI := M' U
        let restrict := J.overPullback AddCommGrpCat U
        let e := Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
          (restrict.map φ₀) (restrict.map ψ₀) (restrict.map φ₁) (restrict.map ψ₁)
          (restrict.map_commSq (CommSq.mk h)).w (restrict.map_commSq (CommSq.mk k)).w).2
        ∃ (hl : (η (φ₀ + ψ₀) (φ₁ + ψ₁)
              (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k])).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (φ₀ + ψ₀)) (restrict.map (φ₁ + ψ₁)) (restrict.map_commSq (CommSq.mk (f := d) (g := (φ₀ + ψ₀)) (h := (φ₁ + ψ₁)) (i := d') (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k]))).w)).toCatHom)
          (hr : (σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩ = (((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk h)).w)).prod'
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk k)).w)) ⋙
            tensor (sliceQuotientObjects J A' B' d' U)).toCatHom),
          (Γ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm) := by
  classical
  obtain ⟨σ, τ, Γ, hσapp, hcanon, hiso, hform, hτHEq⟩ := sumFieldsData d d' η happ b hB
  exact ⟨σ, τ, Γ, hσapp, hcanon, sumFieldsMono d d' η happ b hB σ τ Γ hform hτHEq, hiso, hform⟩

/-- Given a chain-map family of strong transformations with the canonical components, the
canonical restriction-comparison naturality isomorphisms, the fibre braided structures chosen
by local additivity, the Picard restriction monoidal structures, and monoidality of the
naturalities for those structures (all as supplied by `sum_fields_trans`), there are pointwise
tensor targets with canonical monoidal structures and invertible monoidal sum modifications
whose components are the slice sum isomorphisms. It also provides the constant-unit strong
transformation with a monoidal structure and an invertible monoidal zero modification.
Canonical components and braided structures alone do not suffice. -/
@[blueprint "def.stack_layer.users.normal_cone.joint_monoidal_assignment.base_data.sum_fields_sum"]
theorem QuotientObject.MonoidalStackMorphism.exists_sum_sum_fields
    (η : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B'), d ≫ φ₁ = φ₀ ≫ d' →
      Pseudofunctor.StrongTrans (abelianQuotientStack J A B d) (abelianQuotientStack J A' B' d'))
    (happ : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
      (η φ₀ φ₁ h).app ⟨op U⟩ =
        (QuotientObject.pushforward (J := J.over U) ((J.overPullback AddCommGrpCat U).map φ₀)
          ((J.overPullback AddCommGrpCat U).map φ₁)
          (by rw [← Functor.map_comp, ← Functor.map_comp, h])).toCatHom)
    (hnat : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') {U V : C} (g : V ⟶ U),
      (η φ₀ φ₁ h).naturality g.op.toLoc =
        eqToIso (congrArg (fun F => (abelianQuotientStack J A B d).map g.op.toLoc ≫ F)
          (happ φ₀ φ₁ h V)) ≪≫
        Cat.Hom.isoMk (QuotientObject.restrictionPullbackComparison φ₀ φ₁ h g) ≪≫
        eqToIso (congrArg (fun F => F ≫ (abelianQuotientStack J A' B' d').map g.op.toLoc)
          (happ φ₀ φ₁ h U).symm))
    (b : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
      letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
      letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
      letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
      letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
      ((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.Braided)
    (hB : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
      letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
      letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
      letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
      letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
      let restrict := J.overPullback AddCommGrpCat U
      HEq (b φ₀ φ₁ h U)
        (Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
          (restrict.map φ₀) 0 (restrict.map φ₁) 0
          (restrict.map_commSq (CommSq.mk h)).w (by simp)).1))
    (sr : ∀ {U V : C} (g : V ⟶ U),
      letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
      letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
      ((abelianQuotientStack J A B d).map g.op.toLoc).toFunctor.Monoidal)
    (tr : ∀ {U V : C} (g : V ⟶ U),
      letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
      letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
      ((abelianQuotientStack J A' B' d').map g.op.toLoc).toFunctor.Monoidal)
    (hsr : ∀ {U V : C} (g : V ⟶ U),
      letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
      letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
      letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
      letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
      sr g = Classical.choose ((Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))).2 g))
    (htr : ∀ {U V : C} (g : V ⟶ U),
      letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
      letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
      letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
      letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
      tr g = Classical.choose ((Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d')))).2 g))
    (hnatMono : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') {U V : C} (g : V ⟶ U),
      letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
      letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
      letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
      letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
      letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
      letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) V
      letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
      letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
        (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) V
      letI := b φ₀ φ₁ h U
      letI := b φ₀ φ₁ h V
      letI := sr g
      letI := tr g
      letI : ((abelianQuotientStack J A B d).map g.op.toLoc ≫ (η φ₀ φ₁ h).app ⟨op V⟩).toFunctor.LaxMonoidal :=
        inferInstanceAs (((abelianQuotientStack J A B d).map g.op.toLoc).toFunctor ⋙ ((η φ₀ φ₁ h).app ⟨op V⟩).toFunctor).LaxMonoidal
      letI : ((η φ₀ φ₁ h).app ⟨op U⟩ ≫ (abelianQuotientStack J A' B' d').map g.op.toLoc).toFunctor.LaxMonoidal :=
        inferInstanceAs (((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor ⋙ ((abelianQuotientStack J A' B' d').map g.op.toLoc).toFunctor).LaxMonoidal
      NatTrans.IsMonoidal ((η φ₀ φ₁ h).naturality g.op.toLoc).hom.toNatTrans) :
    ∃ (σ : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (_h : d ≫ φ₁ = φ₀ ≫ d') (_k : d ≫ ψ₁ = ψ₀ ≫ d'),
        Pseudofunctor.StrongTrans (abelianQuotientStack J A B d) (abelianQuotientStack J A' B' d'))
      (τ : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        ((σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩).toFunctor.Monoidal)
      (Γ : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d'),
        Pseudofunctor.StrongTrans.Modification
          (η (φ₀ + ψ₀) (φ₁ + ψ₁) (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k]))
          (σ φ₀ ψ₀ φ₁ ψ₁ h k))
      (hσapp : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        (σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩ =
          ((((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.prod' ((η ψ₀ ψ₁ k).app ⟨op U⟩).toFunctor) ⋙
             tensor ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)).toCatHom)
      (hcanon : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
        letI := b φ₀ φ₁ h U
        letI := b ψ₀ ψ₁ k U
        let canonical : ((σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩).toFunctor.Monoidal := by
          rw [hσapp φ₀ ψ₀ φ₁ ψ₁ h k U]
          exact inferInstanceAs ((((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.prod'
            ((η ψ₀ ψ₁ k).app ⟨op U⟩).toFunctor ⋙
            tensor ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)).Monoidal)
        τ φ₀ ψ₀ φ₁ ψ₁ h k U = canonical)
      (hmono : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
        letI := b (φ₀ + ψ₀) (φ₁ + ψ₁) (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k]) U
        letI := τ φ₀ ψ₀ φ₁ ψ₁ h k U
        NatTrans.IsMonoidal ((Γ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩).toNatTrans)
      (hiso : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        IsIso ((Γ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩))
      (Z : Pseudofunctor.StrongTrans (abelianQuotientStack J A B d) (abelianQuotientStack J A' B' d'))
      (ζ : ∀ U : C,
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        (Z.app ⟨op U⟩).toFunctor.Monoidal)
      (γ : Pseudofunctor.StrongTrans.Modification (η 0 0 (by simp)) Z)
      (hZapp : ∀ U : C,
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        Z.app ⟨op U⟩ = ((Functor.const ((abelianQuotientStack J A B d).obj ⟨op U⟩)).obj
          (𝟙_ ((abelianQuotientStack J A' B' d').obj ⟨op U⟩))).toCatHom),
      (∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d')
        (U : C),
        let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
        letI := M' U
        let restrict := J.overPullback AddCommGrpCat U
        let e := Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
          (restrict.map φ₀) (restrict.map ψ₀) (restrict.map φ₁) (restrict.map ψ₁)
          (restrict.map_commSq (CommSq.mk h)).w (restrict.map_commSq (CommSq.mk k)).w).2
        ∃ (hl : (η (φ₀ + ψ₀) (φ₁ + ψ₁)
              (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k])).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (φ₀ + ψ₀)) (restrict.map (φ₁ + ψ₁)) (restrict.map_commSq (CommSq.mk (f := d) (g := (φ₀ + ψ₀)) (h := (φ₁ + ψ₁)) (i := d') (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k]))).w)).toCatHom)
          (hr : (σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩ = (((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk h)).w)).prod'
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk k)).w)) ⋙
            tensor (sliceQuotientObjects J A' B' d' U)).toCatHom),
          (Γ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm) ∧
      (∀ U : C,
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
        letI := b 0 0 (by simp) U
        letI := ζ U
        NatTrans.IsMonoidal (γ.app ⟨op U⟩).toNatTrans) ∧
      ∀ U : C, IsIso (γ.app ⟨op U⟩) := by
  refine Exists.imp ?_ (sumFieldsSum d d' η happ b hB)
  intro σ h1
  refine Exists.imp ?_ h1
  intro τ h2
  refine Exists.imp ?_ h2
  intro Γ hΓ
  refine Exists.imp ?_ hΓ
  intro hσapp h3
  refine Exists.imp ?_ h3
  intro hcanon h4
  refine Exists.imp ?_ h4
  intro hmono h5
  refine Exists.imp ?_ h5
  intro hiso hform
  refine Exists.imp ?_ (sumFieldsZero d d' η happ b)
  intro Z hz1
  refine Exists.imp ?_ hz1
  intro ζ hz2
  refine Exists.imp ?_ hz2
  intro γ hz
  exact ⟨hz.1, hform, hz.2⟩

/-- The packaged trans, sum and zero existentials at the selected Picard structures, as
existentials over the chain-map transformations and all their fibre, sum and zero fields. -/
theorem QuotientObject.MonoidalStackMorphism.exists_sum_fields_packaged :
    ∃ (η : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B'), d ≫ φ₁ = φ₀ ≫ d' →
        Pseudofunctor.StrongTrans (abelianQuotientStack J A B d) (abelianQuotientStack J A' B' d'))
      (happ : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
        (η φ₀ φ₁ h).app ⟨op U⟩ =
          (QuotientObject.pushforward (J := J.over U) ((J.overPullback AddCommGrpCat U).map φ₀)
            ((J.overPullback AddCommGrpCat U).map φ₁)
            (by rw [← Functor.map_comp, ← Functor.map_comp, h])).toCatHom)
      (hnat : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') {U V : C} (g : V ⟶ U),
        (η φ₀ φ₁ h).naturality g.op.toLoc =
          eqToIso (congrArg (fun F => (abelianQuotientStack J A B d).map g.op.toLoc ≫ F)
            (happ φ₀ φ₁ h V)) ≪≫
          Cat.Hom.isoMk (QuotientObject.restrictionPullbackComparison φ₀ φ₁ h g) ≪≫
          eqToIso (congrArg (fun F => F ≫ (abelianQuotientStack J A' B' d').map g.op.toLoc)
            (happ φ₀ φ₁ h U).symm))
      (b : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
        ((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.Braided)
      (hB : ∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
        let restrict := J.overPullback AddCommGrpCat U
        HEq (b φ₀ φ₁ h U)
          (Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
            (restrict.map φ₀) 0 (restrict.map φ₁) 0
            (restrict.map_commSq (CommSq.mk h)).w (by simp)).1))
      (sr : ∀ {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
        ((abelianQuotientStack J A B d).map g.op.toLoc).toFunctor.Monoidal)
      (tr : ∀ {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
        ((abelianQuotientStack J A' B' d').map g.op.toLoc).toFunctor.Monoidal)
      (hsr : ∀ {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
        sr g = Classical.choose ((Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))).2 g))
      (htr : ∀ {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
        tr g = Classical.choose ((Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d')))).2 g)),
      (∀ (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') {U V : C} (g : V ⟶ U),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) V
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) V
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op V⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) V
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op V⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) V
        letI := b φ₀ φ₁ h U
        letI := b φ₀ φ₁ h V
        letI := sr g
        letI := tr g
        letI : ((abelianQuotientStack J A B d).map g.op.toLoc ≫ (η φ₀ φ₁ h).app ⟨op V⟩).toFunctor.LaxMonoidal :=
          inferInstanceAs (((abelianQuotientStack J A B d).map g.op.toLoc).toFunctor ⋙ ((η φ₀ φ₁ h).app ⟨op V⟩).toFunctor).LaxMonoidal
        letI : ((η φ₀ φ₁ h).app ⟨op U⟩ ≫ (abelianQuotientStack J A' B' d').map g.op.toLoc).toFunctor.LaxMonoidal :=
          inferInstanceAs (((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor ⋙ ((abelianQuotientStack J A' B' d').map g.op.toLoc).toFunctor).LaxMonoidal
        NatTrans.IsMonoidal ((η φ₀ φ₁ h).naturality g.op.toLoc).hom.toNatTrans) ∧
      (∃ (σ : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (_h : d ≫ φ₁ = φ₀ ≫ d') (_k : d ≫ ψ₁ = ψ₀ ≫ d'),
        Pseudofunctor.StrongTrans (abelianQuotientStack J A B d) (abelianQuotientStack J A' B' d'))
      (τ : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        ((σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩).toFunctor.Monoidal)
      (Γ : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d'),
        Pseudofunctor.StrongTrans.Modification
          (η (φ₀ + ψ₀) (φ₁ + ψ₁) (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k]))
          (σ φ₀ ψ₀ φ₁ ψ₁ h k))
      (hσapp : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        (σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩ =
          ((((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.prod' ((η ψ₀ ψ₁ k).app ⟨op U⟩).toFunctor) ⋙
             tensor ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)).toCatHom)
      (hcanon : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
        letI := b φ₀ φ₁ h U
        letI := b ψ₀ ψ₁ k U
        let canonical : ((σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩).toFunctor.Monoidal := by
          rw [hσapp φ₀ ψ₀ φ₁ ψ₁ h k U]
          exact inferInstanceAs ((((η φ₀ φ₁ h).app ⟨op U⟩).toFunctor.prod'
            ((η ψ₀ ψ₁ k).app ⟨op U⟩).toFunctor ⋙
            tensor ((abelianQuotientStack J A' B' d').obj ⟨op U⟩)).Monoidal)
        τ φ₀ ψ₀ φ₁ ψ₁ h k U = canonical)
      (hmono : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
        letI := b (φ₀ + ψ₀) (φ₁ + ψ₁) (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k]) U
        letI := τ φ₀ ψ₀ φ₁ ψ₁ h k U
        NatTrans.IsMonoidal ((Γ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩).toNatTrans)
      (hiso : ∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d') (U : C),
        IsIso ((Γ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩))
      (Z : Pseudofunctor.StrongTrans (abelianQuotientStack J A B d) (abelianQuotientStack J A' B' d'))
      (ζ : ∀ U : C,
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        (Z.app ⟨op U⟩).toFunctor.Monoidal)
      (γ : Pseudofunctor.StrongTrans.Modification (η 0 0 (by simp)) Z)
      (hZapp : ∀ U : C,
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        Z.app ⟨op U⟩ = ((Functor.const ((abelianQuotientStack J A B d).obj ⟨op U⟩)).obj
          (𝟙_ ((abelianQuotientStack J A' B' d').obj ⟨op U⟩))).toCatHom),
      (∀ (φ₀ ψ₀ : A ⟶ A') (φ₁ ψ₁ : B ⟶ B') (h : d ≫ φ₁ = φ₀ ≫ d') (k : d ≫ ψ₁ = ψ₀ ≫ d')
        (U : C),
        let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
        letI := M' U
        let restrict := J.overPullback AddCommGrpCat U
        let e := Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
          (restrict.map φ₀) (restrict.map ψ₀) (restrict.map φ₁) (restrict.map ψ₁)
          (restrict.map_commSq (CommSq.mk h)).w (restrict.map_commSq (CommSq.mk k)).w).2
        ∃ (hl : (η (φ₀ + ψ₀) (φ₁ + ψ₁)
              (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k])).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (φ₀ + ψ₀)) (restrict.map (φ₁ + ψ₁)) (restrict.map_commSq (CommSq.mk (f := d) (g := (φ₀ + ψ₀)) (h := (φ₁ + ψ₁)) (i := d') (by rw [Preadditive.comp_add, Preadditive.add_comp, h, k]))).w)).toCatHom)
          (hr : (σ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩ = (((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk h)).w)).prod'
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk k)).w)) ⋙
            tensor (sliceQuotientObjects J A' B' d' U)).toCatHom),
          (Γ φ₀ ψ₀ φ₁ ψ₁ h k).app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm) ∧
      (∀ U : C,
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
        letI := b 0 0 (by simp) U
        letI := ζ U
        NatTrans.IsMonoidal (γ.app ⟨op U⟩).toNatTrans) ∧
      ∀ U : C, IsIso (γ.app ⟨op U⟩)) := by
  refine Exists.imp ?_ (QuotientObject.MonoidalStackMorphism.exists_trans_sum_fields d d')
  intro η hη
  refine Exists.imp ?_ hη
  intro happ h1
  refine Exists.imp ?_ h1
  intro hnat h2
  refine Exists.imp ?_ h2
  intro b h3
  refine Exists.imp ?_ h3
  intro hB h4
  refine Exists.imp ?_ h4
  intro sr h5
  refine Exists.imp ?_ h5
  intro tr h6
  refine Exists.imp ?_ h6
  intro hsr h7
  refine Exists.imp ?_ h7
  intro htr hnatMono
  exact ⟨hnatMono, QuotientObject.MonoidalStackMorphism.exists_sum_sum_fields d d' η happ hnat
    b hB sr tr hsr htr hnatMono⟩

end HodgeAtoms.Stack
