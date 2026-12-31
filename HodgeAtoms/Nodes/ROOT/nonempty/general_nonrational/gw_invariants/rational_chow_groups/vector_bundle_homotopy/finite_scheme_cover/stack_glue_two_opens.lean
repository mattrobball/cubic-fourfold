module

public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.Sites.Descent.DescentData
import Mathlib.AlgebraicGeometry.Cover.Open
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.site_equivalence_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace HodgeAtoms.Stack

universe v' u' v₁ u₁ u

section
variable {C : Type u₁} [Category.{v₁} C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}

private theorem pullHom_eqToHom {X₁ : C} {M₁ : F.obj (.mk (op X₁))}
    {Y : C} {f₁ f₂ : Y ⟶ X₁} (h : f₁ = f₂) {Y' : C} (g : Y' ⟶ Y) (g₁ g₂ : Y' ⟶ X₁)
    (h₁ : g ≫ f₁ = g₁) (h₂ : g ≫ f₂ = g₂) :
    pullHom (eqToHom (by rw [h]) : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      (F.map f₂.op.toLoc).toFunctor.obj M₁) g g₁ g₂ h₁ h₂ =
      eqToHom (by rw [← h₁, ← h₂, h]) := by
  subst h h₁ h₂
  exact pullHom_id' g _ rfl

end

variable (X : StackInGroupoids.{u}) {S : Scheme.{u}} (O : Bool → S.Opens)
  (x : ∀ b, X.toSchPseudofunctor.obj (.mk (op (O b).toScheme)))
  (e : (X.toSchPseudofunctor.map
      (S.homOfLE (inf_le_left : O true ⊓ O false ≤ O true)).op.toLoc).toFunctor.obj (x true) ≅
    (X.toSchPseudofunctor.map
      (S.homOfLE (inf_le_right : O true ⊓ O false ≤ O false)).op.toLoc).toFunctor.obj (x false))

/-- The transition maps of the gluing datum of two objects over two opens. -/
private noncomputable def glueHom {Y : Scheme.{u}} (q : Y ⟶ S) : ∀ (i₁ i₂ : Bool)
    (f₁ : Y ⟶ (O i₁).toScheme) (f₂ : Y ⟶ (O i₂).toScheme)
    (_ : f₁ ≫ (O i₁).ι = q) (_ : f₂ ≫ (O i₂).ι = q),
    ((X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj (x i₁) ⟶
      (X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj (x i₂))
  | true, true, _, _, h₁, h₂ =>
      eqToHom (by rw [(cancel_mono (O true).ι).mp (h₁.trans h₂.symm)])
  | false, false, _, _, h₁, h₂ =>
      eqToHom (by rw [(cancel_mono (O false).ι).mp (h₁.trans h₂.symm)])
  | true, false, f₁, f₂, h₁, h₂ =>
      pullHom e.hom ((isPullback_opens_inf (O true) (O false)).lift f₁ f₂ (h₁.trans h₂.symm))
        f₁ f₂ (IsPullback.lift_fst _ _ _ _) (IsPullback.lift_snd _ _ _ _)
  | false, true, f₁, f₂, h₁, h₂ =>
      pullHom e.inv ((isPullback_opens_inf (O true) (O false)).lift f₂ f₁ (h₂.trans h₁.symm))
        f₁ f₂ (IsPullback.lift_snd _ _ _ _) (IsPullback.lift_fst _ _ _ _)

private noncomputable def glueData :
    X.toSchPseudofunctor.DescentData (fun b : Bool => (O b).ι) where
  obj := x
  hom Y q i₁ i₂ f₁ f₂ h₁ h₂ := glueHom X O x e q i₁ i₂ f₁ f₂ h₁ h₂
  pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
    cases i₁ <;> cases i₂
    · exact pullHom_eqToHom ((cancel_mono (O false).ι).mp (hf₁.trans hf₂.symm)) g _ _ hgf₁ hgf₂
    · simp only [glueHom, pullHom_pullHom]
      congr 1
      apply (isPullback_opens_inf (O true) (O false)).hom_ext <;>
        simp [hgf₁, hgf₂]
    · simp only [glueHom, pullHom_pullHom]
      congr 1
      apply (isPullback_opens_inf (O true) (O false)).hom_ext <;>
        simp [hgf₁, hgf₂]
    · exact pullHom_eqToHom ((cancel_mono (O true).ι).mp (hf₁.trans hf₂.symm)) g _ _ hgf₁ hgf₂
  hom_self Y q i g hg := by cases i <;> rfl
  hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := by
    by_cases h12 : i₁ = i₂
    · subst h12
      obtain rfl : f₁ = f₂ := (cancel_mono (O i₁).ι).mp (hf₁.trans hf₂.symm)
      cases i₁ <;> simp [glueHom]
    by_cases h23 : i₂ = i₃
    · subst h23
      obtain rfl : f₂ = f₃ := (cancel_mono (O i₂).ι).mp (hf₂.trans hf₃.symm)
      cases i₂ <;> simp [glueHom]
    obtain rfl : i₁ = i₃ := by revert h12 h23; cases i₁ <;> cases i₂ <;> cases i₃ <;> simp
    obtain rfl : f₁ = f₃ := (cancel_mono (O i₁).ι).mp (hf₁.trans hf₃.symm)
    cases i₁ <;> cases i₂
    · exact absurd rfl h12
    · simp only [glueHom, eqToHom_refl]
      rw [pullHom_comp_pullHom, e.inv_hom_id, pullHom_id']
    · simp only [glueHom, eqToHom_refl]
      rw [pullHom_comp_pullHom, e.hom_inv_id, pullHom_id']
    · exact absurd rfl h12

include e in
private theorem exists_glue_bool (hO : (⨆ b, O b) = ⊤) :
    ∃ y : X.toSchPseudofunctor.obj (.mk (op S)), ∀ b,
      Nonempty ((X.toSchPseudofunctor.map (O b).ι.op.toLoc).toFunctor.obj y ≅ x b) := by
  have hcov : Sieve.ofArrows (fun b => (O b).toScheme) (fun b => (O b).ι) ∈
      Scheme.fppfTopology S :=
    Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage S
      (S.openCoverOfIsOpenCover O hO).mem_grothendieckTopology
  have hEq : (X.toSchPseudofunctor.toDescentData (fun b => (O b).ι)).IsEquivalence :=
    X.toSchPseudofunctor.isEquivalence_toDescentData _ hcov
  let D := glueData X O x e
  let eU := (X.toSchPseudofunctor.toDescentData (fun b => (O b).ι)).objObjPreimageIso D
  exact ⟨(X.toSchPseudofunctor.toDescentData (fun b => (O b).ι)).objPreimage D, fun b =>
    ⟨{ hom := eU.hom.hom b
       inv := eU.inv.hom b
       hom_inv_id := congrArg (fun f => f.hom b) eU.hom_inv_id
       inv_hom_id := congrArg (fun f => f.hom b) eU.inv_hom_id }⟩⟩

/-- Two objects of a stack over two opens covering a scheme, with an isomorphism over the
intersection, glue to an object over the whole scheme. No cocycle condition is needed. -/
theorem exists_glue_two_opens (X : StackInGroupoids.{u}) {S : Scheme.{u}} (W₁ W₂ : S.Opens)
    (hW : W₁ ⊔ W₂ = ⊤)
    (x₁ : X.toSchPseudofunctor.obj (.mk (op W₁.toScheme)))
    (x₂ : X.toSchPseudofunctor.obj (.mk (op W₂.toScheme)))
    (e : (X.toSchPseudofunctor.map
        (S.homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁)).op.toLoc).toFunctor.obj x₁ ≅
      (X.toSchPseudofunctor.map
        (S.homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op.toLoc).toFunctor.obj x₂) :
    ∃ x : X.toSchPseudofunctor.obj (.mk (op S)),
      Nonempty ((X.toSchPseudofunctor.map W₁.ι.op.toLoc).toFunctor.obj x ≅ x₁) ∧
      Nonempty ((X.toSchPseudofunctor.map W₂.ι.op.toLoc).toFunctor.obj x ≅ x₂) := by
  obtain ⟨O, h₁, h₂⟩ : ∃ O : Bool → S.Opens, O true = W₁ ∧ O false = W₂ :=
    ⟨fun b => Bool.rec W₂ W₁ b, rfl, rfl⟩
  subst h₁ h₂
  obtain ⟨x, h₁, h₂⟩ : ∃ x : ∀ b, X.toSchPseudofunctor.obj (.mk (op (O b).toScheme)),
      x true = x₁ ∧ x false = x₂ := ⟨fun b => Bool.rec x₂ x₁ b, rfl, rfl⟩
  subst h₁ h₂
  obtain ⟨y, hy⟩ := exists_glue_bool X O x e (by rw [iSup_bool_eq]; exact hW)
  exact ⟨y, hy true, hy false⟩

end HodgeAtoms.Stack
