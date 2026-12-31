module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_function_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import HodgeAtoms.Nodes.«def».chow.stack_function_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairNativeComparison
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_factorization_exists
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.openImmersion_presheaf_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_toStack_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Transport identification for a coarse-pair package, in abstract form over an equality
of (stack, point) pairs: the coarse-pair function-field isomorphism `φW` between the two
selected dense affine opens is the transport along the identifications of the two function
fields with the function fields at the two points. -/
private theorem transport_eq_of_coarse {Z₁ Z₂ : StackInGroupoids.{u}}
    {ξ₁ : StackPoints Z₁} {ξ₂ : StackPoints Z₂}
    (E : (⟨Z₁, ξ₁⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) = ⟨Z₂, ξ₂⟩)
    {V₁ : ClosedSubstack Z₁} {V₂ : ClosedSubstack Z₂}
    (hV : Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
      ClosedSubstack w.1) V₁ E = V₂)
    (hTo : V₁.toStack = V₂.toStack)
    (M₁ M₂ : AlgSpace.{u})
    (π₁ : StackInGroupoids.Hom V₁.toStack (ofAlgSpace M₁))
    (π₂ : StackInGroupoids.Hom V₂.toStack (ofAlgSpace M₂))
    (S₁ S₂ : Scheme.{u}) [AlgebraicGeometry.IsIntegral S₁] [AlgebraicGeometry.IsIntegral S₂] [IsAffine S₁] [IsAffine S₂]
    (j₁ : yoneda.obj S₁ ⟶ M₁.obj) (j₂ : yoneda.obj S₂ ⟶ M₂.obj)
    (hj₂ : (@IsOpenImmersion).presheaf j₂)
    (C : Scheme.{u}) (p₁ : C ⟶ S₁) (p₂ : C ⟶ S₂)
    (eM : M₁ ≅ M₂) (φW : S₁.functionField ≃+* S₂.functionField)
    (hModM : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π₁.vcomp (HodgeAtoms.Stack.ofPresheafHom eM.hom.hom))
      (Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
        StackInGroupoids.Hom Z (ofAlgSpace M₂)) π₂ hTo.symm)))
    (hComm : yoneda.map p₂ ≫ j₂ = yoneda.map p₁ ≫ j₁ ≫ eM.hom.hom)
    (hp₁open : IsOpenImmersion p₁) (hp₂open : IsOpenImmersion p₂)
    (hp₁dense : DenseRange p₁) (hp₂dense : DenseRange p₂)
    (hpull : ∀ [AlgebraicGeometry.IsIntegral C] [IsDominant p₁] [IsDominant p₂] (x : S₁.functionField),
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₂) (φW x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₁) x)
    (incl₁ : StackInGroupoids.Hom V₁.toStack Z₁)
    (incl₂ : StackInGroupoids.Hom V₂.toStack Z₂)
    (hincl₁ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : V₁.toStack.toSchPseudofunctor.obj T),
      ((incl₁.app T).toFunctor.obj x) = x.obj)
    (hincl₂ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : V₂.toStack.toSchPseudofunctor.obj T),
      ((incl₂.app T).toFunctor.obj x) = x.obj)
    (a₁ : S₁.functionField ≃+* functionField Z₁ ξ₁)
    (a₂ : S₂.functionField ≃+* functionField Z₂ ξ₂)
    (ha₁ : ∀ (T : Scheme.{u}) (x : V₁.toStack.toSchPseudofunctor.obj (.mk (op T)))
      (hT : AlgebraicGeometry.IsReduced T)
      (hx : ∀ t : T, StackPoints.ofObj ((incl₁.app (.mk (op T))).toFunctor.obj x) t = ξ₁)
      (g : T ⟶ Spec S₁.functionField),
      j₁.app (op T) (g ≫ S₁.fromSpecStalk (genericPoint S₁)) =
        pt M₁.obj ((π₁.app (.mk (op T))).toFunctor.obj x) →
      ∀ f : S₁.functionField,
        (a₁ f).1 ⟨⟨T, ((incl₁.app (.mk (op T))).toFunctor.obj x)⟩, hT, hx⟩ =
          g.appTop ((Scheme.ΓSpecIso S₁.functionField).inv f))
    (ha₂ : ∀ (T : Scheme.{u}) (x : V₂.toStack.toSchPseudofunctor.obj (.mk (op T)))
      (hT : AlgebraicGeometry.IsReduced T)
      (hx : ∀ t : T, StackPoints.ofObj ((incl₂.app (.mk (op T))).toFunctor.obj x) t = ξ₂)
      (g : T ⟶ Spec S₂.functionField),
      j₂.app (op T) (g ≫ S₂.fromSpecStalk (genericPoint S₂)) =
        pt M₂.obj ((π₂.app (.mk (op T))).toFunctor.obj x) →
      ∀ f : S₂.functionField,
        (a₂ f).1 ⟨⟨T, ((incl₂.app (.mk (op T))).toFunctor.obj x)⟩, hT, hx⟩ =
          g.appTop ((Scheme.ΓSpecIso S₂.functionField).inv f))
    (hfact₂ : ∀ (T : Scheme.{u}) (y : Z₂.toSchPseudofunctor.obj (.mk (op T))),
      AlgebraicGeometry.IsReduced T →
      (∀ t : T, StackPoints.ofObj y t = ξ₂) →
      ∃ (x : V₂.toStack.toSchPseudofunctor.obj (.mk (op T)))
        (g : T ⟶ Spec S₂.functionField),
        Nonempty (((incl₂.app (.mk (op T))).toFunctor.obj x) ≅ y) ∧
        j₂.app (op T) (g ≫ S₂.fromSpecStalk (genericPoint S₂)) =
          pt M₂.obj ((π₂.app (.mk (op T))).toFunctor.obj x))
    (hpair : ∃ (S : Scheme.{u})
      (x0 : V₁.toStack.toSchPseudofunctor.obj (.mk (op S)))
      (g0 : S ⟶ Spec S₁.functionField),
      AlgebraicGeometry.IsReduced S ∧ Nonempty S ∧
      (∀ t : S, StackPoints.ofObj ((incl₁.app (.mk (op S))).toFunctor.obj x0) t = ξ₁) ∧
      j₁.app (op S) (g0 ≫ S₁.fromSpecStalk (genericPoint S₁)) =
        pt M₁.obj ((π₁.app (.mk (op S))).toFunctor.obj x0) ∧
      Function.Injective
        (fun f : S₁.functionField => g0.appTop ((Scheme.ΓSpecIso S₁.functionField).inv f))) :
    ∀ f : S₁.functionField, a₂ (φW f) =
      Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        functionField w.1 w.2) (a₁ f) E := by
  obtain ⟨hZeq, hξheq⟩ : Z₁ = Z₂ ∧ HEq ξ₁ ξ₂ := by
    simpa [Sigma.mk.injEq] using E
  subst hZeq
  obtain rfl : ξ₁ = ξ₂ := eq_of_heq hξheq
  cases E
  have hV' : V₁ = V₂ := hV
  subst hV'
  change ∀ f : S₁.functionField, a₂ (φW f) = a₁ f
  have hπ₂eq : Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
      StackInGroupoids.Hom Z (ofAlgSpace M₂)) π₂ hTo.symm = π₂ := by
    cases hTo; rfl
  rw [hπ₂eq] at hModM
  intro f
  obtain ⟨S, x0, g0, hSred, hSne, hx0, hg0factor, hinj⟩ := hpair
  obtain ⟨x2, g2, hiso2, hg2factor⟩ :=
    hfact₂ S ((incl₁.app (.mk (op S))).toFunctor.obj x0) hSred hx0
  obtain ⟨i2⟩ := hiso2
  have hx2 : ∀ t : S,
      StackPoints.ofObj ((incl₂.app (.mk (op S))).toFunctor.obj x2) t = ξ₁ :=
    fun t => (coarseGenericPoint_eq_of_iso _ _ i2 t).trans (hx0 t)
  have hiV : Nonempty (x2 ≅ x0) := by
    have hi2 : x2.obj ≅ x0.obj := by
      rw [← hincl₂ (.mk (op S)) x2, ← hincl₁ (.mk (op S)) x0]; exact i2
    exact ⟨{
      hom := ⟨hi2.hom⟩
      inv := ⟨hi2.inv⟩
      hom_inv_id := by apply InducedCategory.hom_ext; exact hi2.hom_inv_id
      inv_hom_id := by apply InducedCategory.hom_ext; exact hi2.inv_hom_id }⟩
  obtain ⟨iV⟩ := hiV
  have hpt2 : pt M₂.obj ((π₂.app (.mk (op S))).toFunctor.obj x2) =
      pt M₂.obj ((π₂.app (.mk (op S))).toFunctor.obj x0) :=
    hom_eq M₂.obj ((π₂.app (.mk (op S))).toFunctor.map iV.hom)
  have hπeq : π₁.vcomp (HodgeAtoms.Stack.ofPresheafHom eM.hom.hom) = π₂ :=
    strongTrans_eq_of_modification_ofAlgSpace hModM
  let α : S ⟶ S₁ := g0 ≫ S₁.fromSpecStalk (genericPoint S₁)
  let β : S ⟶ S₂ := g2 ≫ S₂.fromSpecStalk (genericPoint S₂)
  have hαβ : yoneda.map β ≫ j₂ = yoneda.map α ≫ j₁ ≫ eM.hom.hom := by
    apply yonedaEquiv.injective
    have hptα : eM.hom.hom.app (op S) (pt M₁.obj ((π₁.app (.mk (op S))).toFunctor.obj x0)) =
        pt M₂.obj ((π₂.app (.mk (op S))).toFunctor.obj x0) := by
      have h := congrArg (fun η : V₁.toStack.toSchPseudofunctor.StrongTrans
          (ofAlgSpace M₂).toSchPseudofunctor =>
        pt M₂.obj ((η.app (.mk (op S))).toFunctor.obj x0)) hπeq
      have h2 : pt M₂.obj (((π₁.vcomp (HodgeAtoms.Stack.ofPresheafHom eM.hom.hom)).app
            (.mk (op S))).toFunctor.obj x0) =
          eM.hom.hom.app (op S) (pt M₁.obj ((π₁.app (.mk (op S))).toFunctor.obj x0)) := rfl
      rw [hπeq] at h2
      exact h2.symm
    have eL : yonedaEquiv (yoneda.map β ≫ j₂) =
        pt M₂.obj ((π₂.app (.mk (op S))).toFunctor.obj x0) := by
      have h1 : yonedaEquiv (yoneda.map β ≫ j₂) = j₂.app (op S) β := by simp [yonedaEquiv]
      rw [h1]
      exact hg2factor.trans hpt2
    have eR : yonedaEquiv (yoneda.map α ≫ j₁ ≫ eM.hom.hom) =
        pt M₂.obj ((π₂.app (.mk (op S))).toFunctor.obj x0) := by
      have h1 : yonedaEquiv (yoneda.map α ≫ j₁ ≫ eM.hom.hom) =
          eM.hom.hom.app (op S) (j₁.app (op S) α) := by simp [yonedaEquiv]
      rw [h1, hg0factor]
      exact hptα
    exact eL.trans eR.symm
  haveI : IsOpenImmersion p₁ := hp₁open
  haveI : IsOpenImmersion p₂ := hp₂open
  haveI : Nonempty C := hp₁dense.nonempty
  haveI : AlgebraicGeometry.IsIntegral C := isIntegral_of_isOpenImmersion p₁
  haveI : IsDominant p₁ := ⟨hp₁dense⟩
  haveI : IsDominant p₂ := ⟨hp₂dense⟩
  have hαpt : ∀ s : S, α s = genericPoint S₁ := by
    intro s
    change (g0 ≫ S₁.fromSpecStalk (genericPoint S₁)) s = genericPoint S₁
    rw [Scheme.Hom.comp_apply]
    haveI : Subsingleton (Spec S₁.functionField) :=
      PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField _)
    rw [Subsingleton.elim (g0 s) (IsLocalRing.closedPoint (S₁.presheaf.stalk (genericPoint S₁)))]
    exact Scheme.fromSpecStalk_closedPoint
  have hrange : Set.range α ⊆ Set.range p₁ := by
    rintro _ ⟨s, rfl⟩
    rw [hαpt s]
    exact ⟨genericPoint C, p₁.genericPoint_eq_of_isDominant⟩
  let αC : S ⟶ C := IsOpenImmersion.lift p₁ α hrange
  have hαC1 : αC ≫ p₁ = α := IsOpenImmersion.lift_fac p₁ α hrange
  have hβ : αC ≫ p₂ = β := by
    apply openImmersion_presheaf_cancel hj₂
    calc yoneda.map (αC ≫ p₂) ≫ j₂ = yoneda.map αC ≫ (yoneda.map p₂ ≫ j₂) := by
          simp [yoneda.map_comp]
      _ = yoneda.map αC ≫ (yoneda.map p₁ ≫ j₁ ≫ eM.hom.hom) := by rw [hComm]
      _ = yoneda.map (αC ≫ p₁) ≫ j₁ ≫ eM.hom.hom := by simp [yoneda.map_comp]
      _ = yoneda.map α ≫ j₁ ≫ eM.hom.hom := by rw [hαC1]
      _ = yoneda.map β ≫ j₂ := hαβ.symm
  -- Representatives of `f` and `φW f` as fractions of global sections.
  obtain ⟨⟨a, b⟩, hab⟩ := @IsLocalization.surj _ _
    ((isAffineOpen_top S₁).primeIdealOf ⟨genericPoint S₁, trivial⟩).asIdeal.primeCompl
    _ _ _ ((isAffineOpen_top S₁).isLocalization_stalk ⟨genericPoint S₁, trivial⟩) f
  have hmul : f * S₁.germToFunctionField ⊤ (b : Γ(S₁, ⊤)) =
      S₁.germToFunctionField ⊤ a := hab
  have hb_ne : S₁.germToFunctionField ⊤ (b : Γ(S₁, ⊤)) ≠ 0 := by
    intro h0
    have hb0 : (b : Γ(S₁, ⊤)) = 0 :=
      S₁.germToFunctionField_injective ⊤ (h0.trans (map_zero _).symm)
    exact b.2 (hb0.symm ▸
      ((isAffineOpen_top S₁).primeIdealOf ⟨genericPoint S₁, trivial⟩).asIdeal.zero_mem)
  obtain ⟨⟨a', b'⟩, hab'⟩ := @IsLocalization.surj _ _
    ((isAffineOpen_top S₂).primeIdealOf ⟨genericPoint S₂, trivial⟩).asIdeal.primeCompl
    _ _ _ ((isAffineOpen_top S₂).isLocalization_stalk ⟨genericPoint S₂, trivial⟩) (φW f)
  have hmul' : φW f * S₂.germToFunctionField ⊤ (b' : Γ(S₂, ⊤)) =
      S₂.germToFunctionField ⊤ a' := hab'
  have hb'_ne : S₂.germToFunctionField ⊤ (b' : Γ(S₂, ⊤)) ≠ 0 := by
    intro h0
    have hb0 : (b' : Γ(S₂, ⊤)) = 0 :=
      S₂.germToFunctionField_injective ⊤ (h0.trans (map_zero _).symm)
    exact b'.2 (hb0.symm ▸
      ((isAffineOpen_top S₂).primeIdealOf ⟨genericPoint S₂, trivial⟩).asIdeal.zero_mem)
  have hgerm₁ : ∀ s : Γ(S₁, ⊤),
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₁)
        (S₁.germToFunctionField ⊤ s) =
        C.germToFunctionField ⊤ (p₁.appTop s) := by
    intro s
    have h := ConcreteCategory.congr_hom (p₁.appLE_germToFunctionField ⊤ ⊤ le_top) s
    simp only [CategoryTheory.comp_apply] at h
    have happLE : Scheme.Hom.appLE p₁ ⊤ ⊤ le_top s = Scheme.Hom.appTop p₁ s := by
      simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
      rfl
    rw [happLE] at h
    exact h.symm
  have hgerm₂ : ∀ s : Γ(S₂, ⊤),
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₂)
        (S₂.germToFunctionField ⊤ s) =
        C.germToFunctionField ⊤ (p₂.appTop s) := by
    intro s
    have h := ConcreteCategory.congr_hom (p₂.appLE_germToFunctionField ⊤ ⊤ le_top) s
    simp only [CategoryTheory.comp_apply] at h
    have happLE : Scheme.Hom.appLE p₂ ⊤ ⊤ le_top s = Scheme.Hom.appTop p₂ s := by
      simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
      rfl
    rw [happLE] at h
    exact h.symm
  have hsec : p₂.appTop a' * p₁.appTop b = p₁.appTop a * p₂.appTop b' := by
    apply C.germToFunctionField_injective ⊤
    have e1 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₂)
        (S₂.germToFunctionField ⊤ a') =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₁) f *
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₂)
            (S₂.germToFunctionField ⊤ b') := by
      rw [← hmul', map_mul, hpull f]
    have e2 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₁)
        (S₁.germToFunctionField ⊤ a) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₁) f *
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₁)
            (S₁.germToFunctionField ⊤ b) := by
      rw [← hmul, map_mul]
    calc C.germToFunctionField ⊤ (p₂.appTop a' * p₁.appTop b)
        = (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₂)
            (S₂.germToFunctionField ⊤ a') *
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₁)
            (S₁.germToFunctionField ⊤ b) := by
          rw [map_mul, ← hgerm₂ a', ← hgerm₁ b]
      _ = C.germToFunctionField ⊤ (p₁.appTop a * p₂.appTop b') := by
          rw [map_mul, ← hgerm₁ a, ← hgerm₂ b', e1, e2]; ring
  have happ₁ : ∀ s : Γ(S₁, ⊤), αC.appTop (p₁.appTop s) =
      g0.appTop ((Scheme.ΓSpecIso S₁.functionField).inv
        (S₁.germToFunctionField ⊤ s)) := by
    intro s
    have h1 : αC.appTop (p₁.appTop s) = α.appTop s := by
      rw [← hαC1]
      exact (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop αC p₁) s).symm
    have h2 : α.appTop s =
        g0.appTop ((S₁.fromSpecStalk (genericPoint S₁)).appTop s) := by
      exact ConcreteCategory.congr_hom
        (Scheme.Hom.comp_appTop g0 (S₁.fromSpecStalk (genericPoint S₁))) s
    have h3 : (S₁.fromSpecStalk (genericPoint S₁)).appTop s =
        (Scheme.ΓSpecIso S₁.functionField).inv (S₁.germToFunctionField ⊤ s) :=
      ConcreteCategory.congr_hom Scheme.fromSpecStalk_appTop s
    exact h1.trans (h2.trans (congrArg _ h3))
  have happ₂ : ∀ s : Γ(S₂, ⊤), αC.appTop (p₂.appTop s) =
      g2.appTop ((Scheme.ΓSpecIso S₂.functionField).inv
        (S₂.germToFunctionField ⊤ s)) := by
    intro s
    have h1 : αC.appTop (p₂.appTop s) = β.appTop s := by
      rw [← hβ]
      exact (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop αC p₂) s).symm
    have h2 : β.appTop s =
        g2.appTop ((S₂.fromSpecStalk (genericPoint S₂)).appTop s) := by
      exact ConcreteCategory.congr_hom
        (Scheme.Hom.comp_appTop g2 (S₂.fromSpecStalk (genericPoint S₂))) s
    have h3 : (S₂.fromSpecStalk (genericPoint S₂)).appTop s =
        (Scheme.ΓSpecIso S₂.functionField).inv (S₂.germToFunctionField ⊤ s) :=
      ConcreteCategory.congr_hom Scheme.fromSpecStalk_appTop s
    exact h1.trans (h2.trans (congrArg _ h3))
  have hunitb : IsUnit (αC.appTop (p₁.appTop (b : Γ(S₁, ⊤)))) := by
    rw [happ₁]
    exact (isUnit_iff_ne_zero.mpr hb_ne).map
      (Scheme.ΓSpecIso S₁.functionField).inv.hom |>.map g0.appTop.hom
  have hunitb' : IsUnit (αC.appTop (p₂.appTop (b' : Γ(S₂, ⊤)))) := by
    rw [happ₂]
    exact (isUnit_iff_ne_zero.mpr hb'_ne).map
      (Scheme.ΓSpecIso S₂.functionField).inv.hom |>.map g2.appTop.hom
  have key₁ : g0.appTop ((Scheme.ΓSpecIso S₁.functionField).inv f) *
        αC.appTop (p₁.appTop (b : Γ(S₁, ⊤))) =
      αC.appTop (p₁.appTop a) := by
    rw [happ₁ a, happ₁ b, ← map_mul, ← map_mul, hmul]
  have key₂ : g2.appTop ((Scheme.ΓSpecIso S₂.functionField).inv (φW f)) *
        αC.appTop (p₂.appTop (b' : Γ(S₂, ⊤))) =
      αC.appTop (p₂.appTop a') := by
    rw [happ₂ a', happ₂ b', ← map_mul, ← map_mul, hmul']
  have hsecS : αC.appTop (p₂.appTop a') * αC.appTop (p₁.appTop (b : Γ(S₁, ⊤))) =
      αC.appTop (p₁.appTop a) * αC.appTop (p₂.appTop (b' : Γ(S₂, ⊤))) := by
    rw [← map_mul, ← map_mul, hsec]
  have hγ : g2.appTop ((Scheme.ΓSpecIso S₂.functionField).inv (φW f)) =
      g0.appTop ((Scheme.ΓSpecIso S₁.functionField).inv f) := by
    apply IsUnit.mul_right_cancel (hunitb.mul hunitb')
    calc g2.appTop ((Scheme.ΓSpecIso S₂.functionField).inv (φW f)) *
          (αC.appTop (p₁.appTop (b : Γ(S₁, ⊤))) *
            αC.appTop (p₂.appTop (b' : Γ(S₂, ⊤))))
        = (g2.appTop ((Scheme.ΓSpecIso S₂.functionField).inv (φW f)) *
            αC.appTop (p₂.appTop (b' : Γ(S₂, ⊤)))) *
          αC.appTop (p₁.appTop (b : Γ(S₁, ⊤))) := by ring
      _ = αC.appTop (p₂.appTop a') * αC.appTop (p₁.appTop (b : Γ(S₁, ⊤))) := by
          rw [key₂]
      _ = αC.appTop (p₁.appTop a) * αC.appTop (p₂.appTop (b' : Γ(S₂, ⊤))) := hsecS
      _ = (g0.appTop ((Scheme.ΓSpecIso S₁.functionField).inv f) *
            αC.appTop (p₁.appTop (b : Γ(S₁, ⊤)))) *
          αC.appTop (p₂.appTop (b' : Γ(S₂, ⊤))) := by rw [key₁]
      _ = g0.appTop ((Scheme.ΓSpecIso S₁.functionField).inv f) *
          (αC.appTop (p₁.appTop (b : Γ(S₁, ⊤))) *
            αC.appTop (p₂.appTop (b' : Γ(S₂, ⊤)))) := by ring
  have hev1 := ha₁ S x0 hSred hx0 g0 hg0factor f
  have hev2 := ha₂ S x2 hSred hx2 g2 hg2factor (φW f)
  have hev2' : (a₂ (φW f)).1 ⟨⟨S, ((incl₁.app (.mk (op S))).toFunctor.obj x0)⟩, hSred, hx0⟩ =
      (a₂ (φW f)).1 ⟨⟨S, ((incl₂.app (.mk (op S))).toFunctor.obj x2)⟩, hSred, hx2⟩ := by
    have hmem := (a₂ (φW f)).property
    have hisoS : ((incl₁.app (.mk (op S))).toFunctor.obj x0) ≅
        (Z₁.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.obj
          ((incl₂.app (.mk (op S))).toFunctor.obj x2) :=
      i2.symm ≪≫ ((Cat.Hom.toNatIso
        (Z₁.toSchPseudofunctor.mapId (.mk (op S)))).symm.app _)
    have h := hmem ⟨⟨S, ((incl₂.app (.mk (op S))).toFunctor.obj x2)⟩, hSred, hx2⟩
      ⟨⟨S, ((incl₁.app (.mk (op S))).toFunctor.obj x0)⟩, hSred, hx0⟩ (𝟙 S) ⟨hisoS⟩
    simpa using h
  have hinjEval : Function.Injective
      (fun r : functionField Z₁ ξ₁ =>
        r.1 ⟨⟨S, ((incl₁.app (.mk (op S))).toFunctor.obj x0)⟩, hSred, hx0⟩) := by
    have hcomp : Function.Injective
        ((fun r : functionField Z₁ ξ₁ =>
          r.1 ⟨⟨S, ((incl₁.app (.mk (op S))).toFunctor.obj x0)⟩, hSred, hx0⟩) ∘ a₁) := by
      have heqfun : ((fun r : functionField Z₁ ξ₁ =>
            r.1 ⟨⟨S, ((incl₁.app (.mk (op S))).toFunctor.obj x0)⟩, hSred, hx0⟩) ∘ a₁) =
          (fun f : S₁.functionField =>
            g0.appTop ((Scheme.ΓSpecIso S₁.functionField).inv f)) :=
        funext fun f => ha₁ S x0 hSred hx0 g0 hg0factor f
      rw [heqfun]; exact hinj
    exact (Function.Injective.of_comp_iff' _ a₁.toEquiv.bijective).mp hcomp
  apply hinjEval
  simp only [hev2', hev2, hγ, hev1]

/-- The coarse-pair package for `W, W'` over the two bases, with its function-field
isomorphism identified with the transport along the generic-point identifications at
`ξ, ζ`. -/
@[blueprint "stack_div_anchor_model_retarget_generic_evaluation_field_package_transport"]
theorem stackDivAnchorModelRetargetGenericEvaluationFieldPackageTransport {K K' : Type u}
    [Field K] [Field K']
    (X : StackOver (Spec (CommRingCat.of K)))
    (Y : StackOver (Spec (CommRingCat.of K')))
    (ξ : StackPoints X.X) (ζ : StackPoints Y.X)
    (hY : (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) = ⟨X.X, ξ⟩)
    (W : IntegralClosedSubstack X)
    (U₀ : Scheme.{u}) (t₀ : StackInGroupoids.Hom (schemeStack U₀) W.W.toStack)
    (ht₀ : IsRepresentableWith (HoldsViaSome @Etale) t₀)
    (hts₀ : IsRepresentableWith (HoldsViaSome @Surjective) t₀)
    (hξ : closure {ξ} = Set.range (StackPoints.ofScheme
      (t₀.vcomp (ClosedSubstack.inclusionOver X W.W).left)))
    (W' : IntegralClosedSubstack Y)
    (U' : Scheme.{u}) (t' : StackInGroupoids.Hom (schemeStack U') W'.W.toStack)
    (ht' : IsRepresentableWith (HoldsViaSome @Etale) t')
    (hts' : IsRepresentableWith (HoldsViaSome @Surjective) t')
    (hζ : closure {ζ} = Set.range (StackPoints.ofScheme
      (t'.vcomp (ClosedSubstack.inclusionOver Y W'.W).left)))
    (hToStack : W'.W.toStack = W.W.toStack)
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1]
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen Y W').2.2.1] :
    ∃ (eWM : (selectedCoarseDenseAffineOpen X W).1.left ≅
        (selectedCoarseDenseAffineOpen Y W').1.left)
      (CW : Scheme.{u})
      (pW₁ : CW ⟶ (selectedCoarseDenseAffineOpen X W).2.2.1)
      (pW₂ : CW ⟶ (selectedCoarseDenseAffineOpen Y W').2.2.1)
      (φW : substackFunctionField X W ≃+* substackFunctionField Y W'),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((selectedCoarseDenseAffineOpen X W).2.1.left.vcomp
          (HodgeAtoms.Stack.ofPresheafHom eWM.hom.hom))
        (Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
          StackInGroupoids.Hom Z
            (ofAlgSpace (selectedCoarseDenseAffineOpen Y W').1.left))
          (selectedCoarseDenseAffineOpen Y W').2.1.left hToStack)) ∧
      (yoneda.map pW₂ ≫ (selectedCoarseDenseAffineOpen Y W').2.2.2.1 =
        yoneda.map pW₁ ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1 ≫ eWM.hom.hom) ∧
      IsOpenImmersion pW₁ ∧ IsOpenImmersion pW₂ ∧
      DenseRange pW₁ ∧ DenseRange pW₂ ∧
      (∀ [AlgebraicGeometry.IsIntegral CW] [IsDominant pW₁] [IsDominant pW₂]
        (x : substackFunctionField X W),
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap pW₂) (φW x) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap pW₁) x) ∧
      ∀ x : substackFunctionField X W,
        φW x = ((((coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose.trans
          (RingEquiv.cast
            (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
              functionField p.1 p.2)
            (Eq.symm hY))).trans
          (coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose.symm) x) := by
  classical
  let AW := selectedCoarseDenseAffineOpen X W
  let AW' := selectedCoarseDenseAffineOpen Y W'
  haveI : AlgebraicGeometry.IsIntegral AW.2.2.1 := (selectedCoarseDenseAffineOpen_properties X W).2.2
  haveI : AlgebraicGeometry.IsIntegral AW'.2.2.1 := (selectedCoarseDenseAffineOpen_properties Y W').2.2
  haveI : IsAffine AW.2.2.1 := (selectedCoarseDenseAffineOpen_properties X W).1
  haveI : IsAffine AW'.2.2.1 := (selectedCoarseDenseAffineOpen_properties Y W').1
  let hπ2 : StackInGroupoids.Hom W.W.toStack (ofAlgSpace AW'.1.left) :=
    Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
      StackInGroupoids.Hom Z (ofAlgSpace AW'.1.left)) AW'.2.1.left hToStack
  have hPtransport : ∀ {Z₁ Z₂ : StackInGroupoids.{u}} (hh : Z₁ = Z₂)
      (π₁ : StackInGroupoids.Hom Z₁ (ofAlgSpace AW'.1.left))
      (π₂ : StackInGroupoids.Hom Z₂ (ofAlgSpace AW'.1.left)),
      π₂ = Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
        StackInGroupoids.Hom Z (ofAlgSpace AW'.1.left)) π₁ hh →
      (((∀ (A : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u})
          (g : StackInGroupoids.Hom Z₁ (ofAlgSpace A)),
          ∃! f : AW'.1.left ⟶ A,
            Nonempty (Pseudofunctor.StrongTrans.Modification
              (π₁.vcomp (HodgeAtoms.Stack.ofPresheafHom f.hom)) g)) ∧
        IsGeometricPointBijection Z₁ AW'.1.left π₁) ↔
      ((∀ (A : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u})
          (g : StackInGroupoids.Hom Z₂ (ofAlgSpace A)),
          ∃! f : AW'.1.left ⟶ A,
            Nonempty (Pseudofunctor.StrongTrans.Modification
              (π₂.vcomp (HodgeAtoms.Stack.ofPresheafHom f.hom)) g)) ∧
        IsGeometricPointBijection Z₂ AW'.1.left π₂)) := by
    intro Z₁ Z₂ hh π₁ π₂ hπ
    subst hh
    subst hπ
    exact Iff.rfl
  have hπ2eq : AW'.2.1.left =
      Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
        StackInGroupoids.Hom Z (ofAlgSpace AW'.1.left)) hπ2 hToStack.symm := by
    have hgen : ∀ {Z₁ Z₂ : StackInGroupoids.{u}} (hh : Z₁ = Z₂)
        (π : StackInGroupoids.Hom Z₂ (ofAlgSpace AW'.1.left)),
        Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
          StackInGroupoids.Hom Z (ofAlgSpace AW'.1.left))
          (Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
            StackInGroupoids.Hom Z (ofAlgSpace AW'.1.left)) π hh.symm) hh = π := by
      intro Z₁ Z₂ hh π
      subst hh
      rfl
    exact (hgen hToStack.symm AW'.2.1.left).symm.trans rfl
  have hCoarse2 : coarseModuliSpaceDMStack (W.W.toStackOver X)
      AW.2.2.2.2.1 AW.2.2.2.2.2.1 AW.2.2.2.2.2.2.1 AW'.1.left hπ2 :=
    (hPtransport hToStack.symm hπ2 AW'.2.1.left hπ2eq).mpr AW'.2.2.2.2.2.2.2.1
  obtain ⟨eWM, CW, pW₁, pW₂, φW, hModW, hCommW, ho1, ho2, hd1, hd2, hpullW⟩ :=
    coarsePairNativeComparison (W.W.toStackOver X)
      AW.2.2.2.2.1 AW.2.2.2.2.2.1 AW.2.2.2.2.2.2.1
      AW.1.left AW'.1.left AW.2.1.left hπ2
      AW.2.2.2.2.2.2.2.1 hCoarse2
      AW.2.2.1 AW'.2.2.1 AW.2.2.2.1 AW'.2.2.2.1
      AW.2.2.2.2.2.2.2.2.2.1 AW'.2.2.2.2.2.2.2.2.2.1
      AW.2.2.2.2.2.2.2.2.2.2 AW'.2.2.2.2.2.2.2.2.2.2
  let a₁ := (coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose
  let a₂ := (coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose
  have ha₁prop := (coarseGenericFunctionField X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩).exists.choose_spec
  have ha₂prop := (coarseGenericFunctionField Y W' ζ ⟨U', t', ht', hts', hζ⟩).exists.choose_spec
  obtain ⟨aξrep, hξrep⟩ := Quot.exists_rep ξ
  have hyξ : ∀ s : aξrep.S, StackPoints.ofObj aξrep.x s = ξ := by
    intro s
    rw [StackPoints.ofObj_eq_quot_mk, ← hξrep]
    apply stackPoints_exact.mpr
    refine ⟨Spec (aξrep.S.residueField s),
      ⟨aξrep.S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, aξrep.S.fromSpecResidueField s, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso
      (X.X.toSchPseudofunctor.mapId (.mk (op (Spec (aξrep.S.residueField s)))))).app _
  obtain ⟨Kfield, hKfield, ⟨isoSK⟩⟩ := aξrep.isSpecOfField
  haveI : _root_.IsReduced Kfield := by
    haveI : IsDomain Kfield := hKfield.isDomain
    exact ⟨fun x hx => by
      obtain ⟨n, hn⟩ := hx
      cases n with
      | zero => simp at hn
      | succ n => exact (pow_eq_zero_iff (Nat.succ_ne_zero n)).mp hn⟩
  haveI : Field Kfield := hKfield.toField
  have hSred : AlgebraicGeometry.IsReduced aξrep.S := isReduced_of_isOpenImmersion isoSK.hom
  have hSne : Nonempty aξrep.S := ⟨isoSK.symm.hom (Classical.arbitrary (Spec Kfield))⟩
  obtain ⟨x0, g0, hx0iso, hg0factor⟩ :=
    coarseGenericFactorization_exists X W ξ ⟨U₀, t₀, ht₀, hts₀, hξ⟩
      aξrep.S aξrep.x hSred hyξ
  have hx0pt : ∀ t : aξrep.S,
      StackPoints.ofObj
        (((ClosedSubstack.inclusionOver X W.W).left.app (.mk (op aξrep.S))).toFunctor.obj x0) t =
        ξ := by
    intro t
    obtain ⟨i0⟩ := hx0iso
    exact (coarseGenericPoint_eq_of_iso _ _ i0 t).trans (hyξ t)
  have hinj0 : Function.Injective
      (fun f : AW.2.2.1.functionField =>
        g0.appTop ((Scheme.ΓSpecIso AW.2.2.1.functionField).inv f)) := by
    haveI : Nontrivial Γ(aξrep.S, ⊤) := by
      obtain ⟨s0⟩ := hSne
      refine ⟨1, 0, fun h => ?_⟩
      have h2 := congrArg (aξrep.S.presheaf.germ ⊤ s0 trivial) h
      simp at h2
    exact RingHom.injective
      ((g0.appTop.hom).comp (Scheme.ΓSpecIso AW.2.2.1.functionField).inv.hom)
  have hmodel := (stackDivAnchorModelToStackEq X Y ξ ζ hY W U₀ t₀ ht₀ hts₀ hξ
    W' U' t' ht' hts' hζ).2
  have hV : Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
      ClosedSubstack w.1) W.W hY.symm = W'.W := by
    have key : ∀ {P Q : Σ Z : StackInGroupoids.{u}, StackPoints Z} (E : P = Q)
        (V : ClosedSubstack P.1) (V' : ClosedSubstack Q.1),
        Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
          ClosedSubstack w.1) V E = V' →
        Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
          ClosedSubstack w.1) V' E.symm = V := by
      intro P Q E V V' h
      subst E
      exact h.symm
    exact key hY W'.W W.W hmodel
  have hmain := transport_eq_of_coarse hY.symm hV hToStack.symm
    AW.1.left AW'.1.left AW.2.1.left AW'.2.1.left
    AW.2.2.1 AW'.2.2.1 AW.2.2.2.1 AW'.2.2.2.1 AW'.2.2.2.2.2.2.2.2.2.1
    CW pW₁ pW₂ eWM φW hModW hCommW ho1 ho2 hd1 hd2 hpullW
    (ClosedSubstack.inclusionOver X W.W).left
    (ClosedSubstack.inclusionOver Y W'.W).left
    (fun T x => rfl) (fun T x => rfl)
    a₁ a₂ ha₁prop ha₂prop
    (coarseGenericFactorization_exists Y W' ζ ⟨U', t', ht', hts', hζ⟩)
    ⟨aξrep.S, x0, g0, hSred, hSne, hx0pt, hg0factor, hinj0⟩
  refine ⟨eWM, CW, pW₁, pW₂, φW, hModW, hCommW, ho1, ho2, hd1, hd2, hpullW, fun x => ?_⟩
  refine EquivLike.injective a₂ ?_
  refine (hmain x).trans ?_
  change Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
      functionField w.1 w.2) (a₁ x) hY.symm =
    a₂ (((a₁.trans (RingEquiv.cast
      (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        functionField p.1 p.2) (Eq.symm hY))).trans a₂.symm) x)
  simp only [RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
  have keycast : ∀ {P Q : Σ Z : StackInGroupoids.{u}, StackPoints Z} (E : P = Q)
      (y : functionField P.1 P.2),
      Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        functionField w.1 w.2) y E =
      (RingEquiv.cast (R := fun p : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        functionField p.1 p.2) E) y := by
    intro P Q E y
    subst E
    rfl
  exact keycast hY.symm (a₁ x)

end HodgeAtoms.Stack
