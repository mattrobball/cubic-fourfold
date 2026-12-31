module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.common_open_bundle.slice_fibre
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_comp_iso
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! # The section given by an isomorphism of torsors commutes with base change

Let `x_a` be a torsor over `B_a` and let `P_a ×_S V ⟶ E` be a map over `B_a`. A map of torsors
`q^* P_a ⟶ t^* P_b` together with an equivariant map `P_b ⟶ V` gives a map
`q^* P_a ⟶ P_a ×_S V ⟶ E`. If it descends to a section over `T`, then the section for a base
change is the base change of the section.
-/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack

universe u

/-- The section over `T` obtained by descent from a map of torsors is compatible with base
change. -/
theorem torsorSection_pull {S : Scheme.{u}} {G P : Over S} [GrpObj G] [ModObj G P]
    {Ba Bb V : Over S} (x_a : QuotientStackObj G P Ba) (x_b : QuotientStackObj G P Bb)
    (eps_b : x_b.E ⟶ V) {E_Ba' : Over Ba.left}
    (covE' : Limits.pullback x_a.E.hom V.hom ⟶ E_Ba'.left)
    {T' T : Scheme.{u}} (s : T' ⟶ T) (qa' : T ⟶ Ba.left)
    (t_b : Over.mk (qa' ≫ Ba.hom) ⟶ Bb)
    (v₀ : QuotientStackHom
      (QuotientStack.pullbackObj (Over.homMk qa' rfl : Over.mk (qa' ≫ Ba.hom) ⟶ Ba) x_a)
      (QuotientStack.pullbackObj t_b x_b))
    (σ₁' : Over.mk (s ≫ qa') ⟶ E_Ba') (σ₂' : Over.mk qa' ⟶ E_Ba')
    (h1 : let sOver : Over.mk ((s ≫ qa') ≫ Ba.hom) ⟶ Over.mk (qa' ≫ Ba.hom) :=
        Over.homMk s (by simp [Category.assoc])
      let sqaOver : Over.mk ((s ≫ qa') ≫ Ba.hom) ⟶ Ba := Over.homMk (s ≫ qa') rfl
      let v' : QuotientStackHom
          (QuotientStack.pullbackObj sqaOver x_a)
          (QuotientStack.pullbackObj (sOver ≫ t_b) x_b) :=
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientSlice G P) v₀
          sOver sqaOver (sOver ≫ t_b) (Over.OverMorphism.ext rfl) rfl
      let φ₁ := (v'.u ≫ Limits.pullback.fst x_b.π (sOver ≫ t_b)) ≫ eps_b
      Limits.pullback.lift
          (Limits.pullback.fst x_a.π sqaOver).left φ₁.left
          ((Limits.pullback.fst x_a.π sqaOver).w.trans φ₁.w.symm) ≫ covE' =
        (Limits.pullback.snd x_a.π sqaOver).left ≫ σ₁'.left)
    (h2 : let qaOver : Over.mk (qa' ≫ Ba.hom) ⟶ Ba := Over.homMk qa' rfl
      let φ₂ := (v₀.u ≫ Limits.pullback.fst x_b.π t_b) ≫ eps_b
      Limits.pullback.lift
          (Limits.pullback.fst x_a.π qaOver).left φ₂.left
          ((Limits.pullback.fst x_a.π qaOver).w.trans φ₂.w.symm) ≫ covE' =
        (Limits.pullback.snd x_a.π qaOver).left ≫ σ₂'.left) :
    σ₁'.left = s ≫ σ₂'.left := by
  let _ := x_a.act
  let _ := x_b.act
  let _ : IsFppfGTorsor x_a.π := x_a.isTorsor
  let _ : IsFppfGTorsor x_b.π := x_b.isTorsor
  let sOver : Over.mk ((s ≫ qa') ≫ Ba.hom) ⟶ Over.mk (qa' ≫ Ba.hom) :=
    Over.homMk s (by simp [Category.assoc])
  let qaOver : Over.mk (qa' ≫ Ba.hom) ⟶ Ba := Over.homMk qa' rfl
  let sqaOver : Over.mk ((s ≫ qa') ≫ Ba.hom) ⟶ Ba := Over.homMk (s ≫ qa') rfl
  let v' : QuotientStackHom
      (QuotientStack.pullbackObj sqaOver x_a)
      (QuotientStack.pullbackObj (sOver ≫ t_b) x_b) :=
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientSlice G P) v₀
      sOver sqaOver (sOver ≫ t_b) (Over.OverMorphism.ext rfl) rfl
  let p₂' := Limits.pullback.snd x_a.π sqaOver
  have h_epi : Epi p₂'.left := by
    let x_a' := QuotientStack.pullbackObj sqaOver x_a
    have : Flat p₂'.left := x_a'.isTorsor.isFlat
    have : Surjective p₂'.left := x_a'.isTorsor.isSurjective
    have : LocallyOfFinitePresentation p₂'.left := x_a'.isTorsor.locallyOfFinitePresentation
    have : EffectiveEpi p₂'.left := inferInstance
    exact inferInstance
  let gE : Limits.pullback x_a.π sqaOver ⟶ Limits.pullback x_a.π qaOver :=
    Limits.pullback.lift (Limits.pullback.fst x_a.π sqaOver)
      (p₂' ≫ sOver)
      (((Limits.pullback.condition (f := x_a.π) (g := sqaOver)).trans
        (congrArg (p₂' ≫ ·) (show sqaOver = sOver ≫ qaOver from Over.OverMorphism.ext rfl))).trans
        (Category.assoc _ _ _).symm)
  have hgE_p₂ : p₂'.left ≫ s = gE.left ≫ (Limits.pullback.snd x_a.π qaOver).left :=
    ((Over.comp_left p₂' sOver).symm.trans
      (congrArg CommaMorphism.left (Limits.pullback.lift_snd _ _ _)).symm).trans
      (Over.comp_left gE (Limits.pullback.snd x_a.π qaOver))
  have h_cancel : ∀ {C : Type _} [Category C] {P₁ P₂ A B X E : C}
      (p : P₁ ⟶ A) [Epi p] (s₀ : A ⟶ B) (g : P₁ ⟶ P₂) (p₂ : P₂ ⟶ B)
      (σ₁'' : A ⟶ E) (σ₂'' : B ⟶ E) (l₁ : P₁ ⟶ X) (l₂ : P₂ ⟶ X) (c : X ⟶ E),
      p ≫ s₀ = g ≫ p₂ → l₁ ≫ c = p ≫ σ₁'' → l₂ ≫ c = p₂ ≫ σ₂'' → l₁ = g ≫ l₂ →
      σ₁'' = s₀ ≫ σ₂'' := by
    intro _ _ _ _ _ _ _ _ p _ s₀ g p₂ σ₁'' σ₂'' l₁ l₂ c hgp h1' h2' hl
    apply (cancel_epi p).mp
    rw [← h1', hl, Category.assoc, h2', ← Category.assoc, ← hgp, Category.assoc]
  have h_pb_lift : ∀ {C : Type _} [Category C] {P₁ P₂ A B Z : C}
      (fA : A ⟶ Z) (fB : B ⟶ Z) [Limits.HasPullback fA fB]
      (g : P₁ ⟶ P₂) (a₁ : P₁ ⟶ A) (b₁ : P₁ ⟶ B) (w₁ : a₁ ≫ fA = b₁ ≫ fB)
      (a₂ : P₂ ⟶ A) (b₂ : P₂ ⟶ B) (w₂ : a₂ ≫ fA = b₂ ≫ fB),
      a₁ = g ≫ a₂ → b₁ = g ≫ b₂ →
      Limits.pullback.lift a₁ b₁ w₁ = g ≫ Limits.pullback.lift a₂ b₂ w₂ := by
    intro _ _ _ _ _ _ _ fA fB _ g a₁ b₁ w₁ a₂ b₂ w₂ ha hb
    apply Limits.pullback.hom_ext
    · rw [Limits.pullback.lift_fst, Category.assoc, Limits.pullback.lift_fst, ha]
    · rw [Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd, hb]
  have hψ : v'.u ≫ Limits.pullback.fst x_b.π (sOver ≫ t_b) =
      gE ≫ v₀.u ≫ Limits.pullback.fst x_b.π t_b := by
    have hgen : ∀ (sqa' : Over.mk ((s ≫ qa') ≫ Ba.hom) ⟶ Ba)
        (hsqa : sOver ≫ qaOver = sqa')
        (gE' : Limits.pullback x_a.π sqa' ⟶ Limits.pullback x_a.π qaOver),
        gE' ≫ Limits.pullback.fst x_a.π qaOver = Limits.pullback.fst x_a.π sqa' →
        gE' ≫ Limits.pullback.snd x_a.π qaOver = Limits.pullback.snd x_a.π sqa' ≫ sOver →
        (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientSlice G P) v₀
          sOver sqa' (sOver ≫ t_b) hsqa rfl).u ≫
          Limits.pullback.fst x_b.π (sOver ≫ t_b) =
        gE' ≫ v₀.u ≫ Limits.pullback.fst x_b.π t_b := by
      intro sqa' hsqa gE' hfst hsnd
      subst hsqa
      have hpullHom_u : (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientSlice G P)
            v₀ sOver (sOver ≫ qaOver) (sOver ≫ t_b) rfl rfl).u =
          (QuotientStack.pullbackCompHom sOver qaOver x_a).u ≫
            (QuotientStack.pullbackHom sOver v₀).u ≫
            (QuotientStack.pullbackCompInv sOver t_b x_b).u :=
        congrArg QuotientStackHom.u (pullHom_comp_eq (Q := quotientSlice G P) v₀ sOver)
      have h1' : (QuotientStack.pullbackCompInv sOver t_b x_b).u ≫
          Limits.pullback.fst x_b.π (sOver ≫ t_b) =
          Limits.pullback.fst (Limits.pullback.snd x_b.π t_b) sOver ≫
            Limits.pullback.fst x_b.π t_b :=
        pullbackLeftPullbackSndIso_hom_fst x_b.π t_b sOver
      have h2' : (QuotientStack.pullbackHom sOver v₀).u ≫
          Limits.pullback.fst (Limits.pullback.snd x_b.π t_b) sOver =
          Limits.pullback.fst (Limits.pullback.snd x_a.π qaOver) sOver ≫ v₀.u :=
        Limits.pullback.lift_fst _ _ _
      have h3' : (QuotientStack.pullbackCompHom sOver qaOver x_a).u ≫
          Limits.pullback.fst (Limits.pullback.snd x_a.π qaOver) sOver = gE' := by
        apply Limits.pullback.hom_ext
        · exact (Category.assoc _ _ _).trans ((pullbackLeftPullbackSndIso_inv_fst x_a.π qaOver sOver).trans hfst.symm)
        · exact (Category.assoc _ _ _).trans ((pullbackLeftPullbackSndIso_inv_fst_snd x_a.π qaOver sOver).trans hsnd.symm)
      have hcomp4 : ∀ {C : Type _} [Category C] {w₀ w₁ w₂ w₃ w₄ w₅ w₆ : C}
          (a₁ : w₀ ⟶ w₁) (a₂ : w₁ ⟶ w₂) (a₃ : w₂ ⟶ w₃) (b₃ : w₃ ⟶ w₆)
          (p₂ : w₂ ⟶ w₅) (p₁ : w₁ ⟶ w₄) (f : w₄ ⟶ w₅) (q : w₅ ⟶ w₆) (g : w₀ ⟶ w₄),
          a₃ ≫ b₃ = p₂ ≫ q → a₂ ≫ p₂ = p₁ ≫ f → a₁ ≫ p₁ = g →
          (a₁ ≫ a₂ ≫ a₃) ≫ b₃ = g ≫ f ≫ q := by
        intro _ _ _ _ _ _ _ _ _ a₁ a₂ a₃ b₃ p₂ p₁ f q g h1'' h2'' h3''
        rw [Category.assoc, Category.assoc, h1'', ← Category.assoc a₂, h2'', Category.assoc,
          ← Category.assoc a₁, h3'']
      exact (congrArg (· ≫ Limits.pullback.fst x_b.π (sOver ≫ t_b)) hpullHom_u).trans
        (hcomp4 _ _ _ _ _ _ _ _ _ h1' h2' h3')
    exact hgen sqaOver (Over.OverMorphism.ext rfl) gE
      (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_snd _ _ _)
  have hψ_eps : (v'.u ≫ Limits.pullback.fst x_b.π (sOver ≫ t_b)) ≫ eps_b =
      gE ≫ ((v₀.u ≫ Limits.pullback.fst x_b.π t_b) ≫ eps_b) :=
    (congrArg (· ≫ eps_b) hψ).trans (Category.assoc gE _ eps_b)
  refine h_cancel p₂'.left s gE.left (Limits.pullback.snd x_a.π qaOver).left σ₁'.left σ₂'.left _ _ covE'
    hgE_p₂ h1 h2 ?_
  exact h_pb_lift x_a.E.hom V.hom gE.left _ _ _ _ _ _
    ((congrArg CommaMorphism.left (Limits.pullback.lift_fst _ _ _)).symm.trans (Over.comp_left _ _))
    ((congrArg CommaMorphism.left hψ_eps).trans (Over.comp_left _ _))

end HodgeAtoms.Stack
