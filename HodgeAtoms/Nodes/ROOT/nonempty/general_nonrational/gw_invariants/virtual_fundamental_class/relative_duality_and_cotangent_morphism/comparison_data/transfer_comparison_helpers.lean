module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change_slice_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
/-- Transport a strong-transformation object across an equality of pseudofunctor targets,
keeping the comparison as a heterogeneous equality. -/
theorem stableMapTransfer_e01_components
    {S : Scheme.{0}}
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {M : SchPseudofunctor.{0}}
    (hComp : (Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1}) =
      ((Over.forget S).op.toPseudofunctor.comp M).comp catULift.{1})
    {X : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})}
    {W : U₀ ⟶ ((Over.forget S).op.toPseudofunctor.comp M).comp catULift.{1}}
    (α : ∀ a, X.app a ≅ W.app a)
    (hα : ∀ {a b} (f : a ⟶ b), U₀.map f ◁ (α b).hom ≫ (W.naturality f).hom =
      (X.naturality f).hom ≫ (α a).hom ▷
        (((Over.forget S).op.toPseudofunctor.comp M).comp catULift.{1}).map f) :
    ∃ X' : U₀ ⟶ ((Over.forget S).op.toPseudofunctor.comp M).comp catULift.{1},
      HEq X' X ∧ Nonempty (X' ≅ W) := by
  let W' : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1}) :=
    cast (congrArg (fun P => U₀ ⟶ P) hComp.symm) W
  have hW' : HEq W' W := cast_heq _ _
  have hApp : ∀ a, W'.app a = W.app a := fun a => by
    have hA : ∀ {P₁ P₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}} (_ : P₁ = P₂)
        (Z₁ : U₀ ⟶ P₁) (Z₂ : U₀ ⟶ P₂), HEq Z₁ Z₂ → HEq (Z₁.app a) (Z₂.app a) := by
      rintro P₁ _ rfl Z₁ _ rfl; rfl
    exact eq_of_heq (hA hComp W' W hW')
  have hNat : ∀ {a b} (f : a ⟶ b), HEq (W'.naturality f).hom (W.naturality f).hom := by
    intro a b f
    have hN : ∀ {P₁ P₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}} (_ : P₁ = P₂)
        (Z₁ : U₀ ⟶ P₁) (Z₂ : U₀ ⟶ P₂), HEq Z₁ Z₂ →
        HEq (Z₁.naturality f).hom (Z₂.naturality f).hom := by
      rintro P₁ _ rfl Z₁ _ rfl; rfl
    exact hN hComp W' W hW'
  have hEq : ∀ {A B : Cat.{1, 1}} {x₁ x₂ y₁ y₂ : A ⟶ B} (hx : x₁ = x₂) (hy : y₁ = y₂)
      {u₁ : x₁ ⟶ y₁} {u₂ : x₂ ⟶ y₂}, HEq u₁ u₂ →
      eqToHom hx.symm ≫ u₁ = u₂ ≫ eqToHom hy.symm := by
    rintro A B x _ y _ rfl rfl u _ rfl; simp
  have hWL : ∀ {A B D : Cat.{1, 1}} (m : A ⟶ B) {x y : B ⟶ D} (he : x = y),
      m ◁ eqToHom he = eqToHom (congrArg (m ≫ ·) he) := by
    rintro _ _ _ _ _ _ rfl; simp
  have hWR : ∀ {A B D : Cat.{1, 1}} (m : B ⟶ D) {x y : A ⟶ B} (he : x = y),
      eqToHom he ▷ m = eqToHom (congrArg (· ≫ m) he) := by
    rintro _ _ _ _ _ _ rfl; simp
  let i : X ≅ W' := Pseudofunctor.StrongTrans.isoMk
    (fun a => α a ≪≫ eqToIso (hApp a).symm) (fun {a b} f => by
      have hc := hEq (congrArg (U₀.map f ≫ ·) (hApp b))
        (congrArg (· ≫ (((Over.forget S).op.toPseudofunctor.comp M).comp catULift.{1}).map f)
          (hApp a)) (hNat f)
      simp only [Iso.trans_hom, eqToIso.hom, Bicategory.whiskerLeft_comp,
        Bicategory.comp_whiskerRight, Category.assoc]
      rw [hWL]
      refine (congrArg (_ ≫ ·) hc).trans ?_
      rw [← Category.assoc]
      refine (congrArg (· ≫ _) (hα f)).trans ?_
      rw [Category.assoc]
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
      exact (hWR _ _).symm)
  have aux : ∀ {A B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}} (hAB : A = B)
      {X₀ : U₀ ⟶ A} {Y₀ : U₀ ⟶ B},
      (X₀ ≅ cast (congrArg (fun P => U₀ ⟶ P) hAB.symm) Y₀) →
      Nonempty (cast (congrArg (fun P => U₀ ⟶ P) hAB) X₀ ≅ Y₀) := by
    rintro A B rfl X₀ Y₀ e; exact ⟨e⟩
  exact ⟨cast (congrArg (fun P => U₀ ⟶ P) hComp) X, cast_heq _ _, aux hComp i⟩

/-- Eliminate a cast of the source map and a cast of the comparison equivalence in one step. -/
theorem stableMapTransfer_cast_elim
    {S : Scheme.{0}}
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {P₁ P₂ B' C' : SchPseudofunctor.{0}}
    (hP : P₁ = P₂) (p : P₁ ⟶ B') (q : C' ⟶ B')
    (eAbs : sliceExtension U₀ ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (hU : TauCeti.Stack.twoFiberProduct p q =
      TauCeti.Stack.twoFiberProduct
        (Eq.rec (motive := fun X _ => X ⟶ B') p hP) q)
    (Φ : ∀ (p₂ : P₂ ⟶ B')
      (e₂ : sliceExtension U₀ ⟶
        (TauCeti.Stack.twoFiberProduct p₂ q).comp catULift.{1}), Prop)
    (hall : ∀ p₂ e₂, HEq p₂ p → HEq e₂ eAbs → Φ p₂ e₂) :
    Φ (Eq.rec (motive := fun X _ => X ⟶ B') p hP)
      (cast (congrArg (fun V : SchPseudofunctor.{0} =>
        sliceExtension U₀ ⟶ V.comp catULift.{1}) hU) eAbs) := by
  cases hP
  exact hall _ _ HEq.rfl HEq.rfl

/-- Build the first projection comparison data, up to heterogeneous equalities of the source
map and comparison equivalence. -/
theorem stableMapTransfer_e02_fst
    {S : Scheme.{0}}
    {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {P₁ P₂ B' C' : SchPseudofunctor.{0}}
    (hP : P₁ = P₂) (p : P₁ ⟶ B') (q : C' ⟶ B')
    (iU : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U₀))
    (eAbs : sliceExtension U₀ ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (p₂ : P₂ ⟶ B')
    (e₂ : sliceExtension U₀ ⟶
      (TauCeti.Stack.twoFiberProduct p₂ q).comp catULift.{1})
    (hp : HEq p₂ p) (he : HEq e₂ eAbs)
    (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp P₁)
    (π₀ : U₀ ⟶ M₀.comp catULift.{1})
    (eπ : ∀ T, (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft
      (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).app T ≅
        (π₀ ≫ liftStrongTrans.{1} iM).app T)
    (hπ : ∀ {a b} (f : a ⟶ b),
      U₀.map f ◁ (eπ b).hom ≫ ((π₀ ≫ liftStrongTrans.{1} iM).naturality f).hom =
        ((iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft
          (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).naturality f).hom ≫
        (eπ a).hom ▷ (((Over.forget S).op.toPseudofunctor.comp P₁).comp catULift.{1}).map f)
    (hComp : (Over.forget S).op.toPseudofunctor.comp (P₂.comp catULift.{1}) =
      ((Over.forget S).op.toPseudofunctor.comp P₂).comp catULift.{1}) :
    ∃ X' : U₀ ⟶ ((Over.forget S).op.toPseudofunctor.comp P₂).comp catULift.{1},
      HEq X' (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft
        (e₂ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p₂ q))) ∧
      Nonempty (X' ≅ π₀ ≫ liftStrongTrans.{1}
        (Eq.rec (motive := fun X _ =>
          M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp X) iM hP)) := by
  cases hP
  cases eq_of_heq hp
  cases eq_of_heq he
  obtain ⟨X', hX', hiso⟩ := stableMapTransfer_e01_components hComp eπ hπ
  exact ⟨X', hX', hiso⟩

/-- Build the second projection comparison data, up to heterogeneous equalities of the source
map and comparison equivalence. -/
theorem stableMapTransfer_e03_snd
    {S : Scheme.{0}}
    {C₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {P₁ P₂ B' : SchPseudofunctor.{0}}
    (hP : P₁ = P₂) (p : P₁ ⟶ B')
    (q : sliceExtension C₀ ⟶ B')
    (iU : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U₀))
    (eAbs : sliceExtension U₀ ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (p₂ : P₂ ⟶ B')
    (e₂ : sliceExtension U₀ ⟶
      (TauCeti.Stack.twoFiberProduct p₂ q).comp catULift.{1})
    (hp : HEq p₂ p) (he : HEq e₂ eAbs)
    (iC : C₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension C₀))
    (π₀ : U₀ ⟶ C₀.comp catULift.{1})
    (ep : ∀ T, (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft
      (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q))).app T ≅
        (π₀ ≫ liftStrongTrans.{1} iC).app T)
    (hpNat : ∀ {a b} (f : a ⟶ b),
      U₀.map f ◁ (ep b).hom ≫ ((π₀ ≫ liftStrongTrans.{1} iC).naturality f).hom =
        ((iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft
          (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q))).naturality f).hom ≫
        (ep a).hom ▷
          (((Over.forget S).op.toPseudofunctor.comp (sliceExtension C₀)).comp catULift.{1}).map f)
    (hComp : (Over.forget S).op.toPseudofunctor.comp
        ((sliceExtension C₀).comp catULift.{1}) =
      ((Over.forget S).op.toPseudofunctor.comp (sliceExtension C₀)).comp catULift.{1}) :
    ∃ X' : U₀ ⟶
        ((Over.forget S).op.toPseudofunctor.comp (sliceExtension C₀)).comp catULift.{1},
      HEq X' (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft
        (e₂ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p₂ q))) ∧
      Nonempty (X' ≅ π₀ ≫ liftStrongTrans.{1} iC) := by
  cases hP
  cases eq_of_heq hp
  cases eq_of_heq he
  obtain ⟨X', hX', hiso⟩ := stableMapTransfer_e01_components hComp ep hpNat
  exact ⟨X', hX', hiso⟩

/-- The left second-projection strong transformation is invariant under the two
heterogeneous equalities. -/
theorem stableMapTransfer_left_snd_heq
    {S : Scheme.{0}}
    {C₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {P₁ P₂ B' : SchPseudofunctor.{0}}
    (hP : P₁ = P₂) (p : P₁ ⟶ B')
    (q : sliceExtension C₀ ⟶ B')
    (iU : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U₀))
    (eAbs : sliceExtension U₀ ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (p₂ : P₂ ⟶ B')
    (e₂ : sliceExtension U₀ ⟶
      (TauCeti.Stack.twoFiberProduct p₂ q).comp catULift.{1})
    (hp : HEq p₂ p) (he : HEq e₂ eAbs) :
    HEq (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft
      (e₂ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p₂ q)))
      (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft
      (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q))) := by
  cases hP
  cases eq_of_heq hp
  cases eq_of_heq he
  rfl

/-- Turn a heterogeneous equality to the raw left side into an isomorphism for the recast
left side. -/
theorem stableMapTransfer_eqRec_iso
    {S : Scheme.{0}}
    {U₀ P R : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (e : P = R)
    {X : U₀ ⟶ P} {X' : U₀ ⟶ R} {W : U₀ ⟶ R}
    (hX : HEq X' X) (h : Nonempty (X' ≅ W)) :
    Nonempty (Eq.rec (motive := fun Q _ => U₀ ⟶ Q) X e ≅ W) := by
  cases e
  cases eq_of_heq hX
  exact h

/-- Transfer representability of a source map across a heterogeneous equality. -/
theorem stableMapTransfer_e04_rep
    {S : Scheme.{0}} {P₁ P₂ B' : SchPseudofunctor.{0}}
    (hP : P₁ = P₂) (p : P₁ ⟶ B') (p₂ : P₂ ⟶ B') (hp : HEq p₂ p)
    (h : IsRepresentableWith (fun _ _ _ => True) p) :
    IsRepresentableWith (fun _ _ _ => True) p₂ := by
  cases hP
  cases eq_of_heq hp
  exact h

/-- Transfer objectwise cartesianness of a square across a heterogeneous equality. -/
theorem stableMapTransfer_e05_cart
    {S : Scheme.{0}} {P₁ P₂ B' C' : SchPseudofunctor.{0}}
    (hP : P₁ = P₂) (p : P₁ ⟶ B') (q : C' ⟶ B') (p₂ : P₂ ⟶ B') (hp : HEq p₂ p)
    (h : twoFibreProductObjectwiseCartesian p q) :
    twoFibreProductObjectwiseCartesian p₂ q := by
  cases hP
  cases eq_of_heq hp
  exact h

/-- Transfer fibrewise equivalence of the comparison map across heterogeneous equalities. -/
theorem stableMapTransfer_e06_equiv
    {S : Scheme.{0}}
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {P₁ P₂ B' C' : SchPseudofunctor.{0}}
    (hP : P₁ = P₂) (p : P₁ ⟶ B') (q : C' ⟶ B')
    (eAbs : sliceExtension U₀ ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (p₂ : P₂ ⟶ B')
    (e₂ : sliceExtension U₀ ⟶
      (TauCeti.Stack.twoFiberProduct p₂ q).comp catULift.{1})
    (hp : HEq p₂ p) (he : HEq e₂ eAbs)
    (hEq : ∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence) :
    ∀ T : Scheme.{0}, (e₂.app ⟨op T⟩).toFunctor.IsEquivalence := by
  cases hP
  cases eq_of_heq hp
  cases eq_of_heq he
  exact hEq

end HodgeAtoms.Stack
