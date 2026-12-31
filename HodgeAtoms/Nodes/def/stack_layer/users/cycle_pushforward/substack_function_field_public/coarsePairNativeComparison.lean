module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry_public.representedCommonOpen_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseFactorizations_inverse

/-!
# The function field of an integral closed substack

New-layer restatement (stacks over a base scheme `S`, any universe `u`; algebraic spaces are
TauCeti's `AlgSpace`) of the old file `…/cycle_pushforward/substack_function_field.lean` (stated
there over `Spec ℂ` at universe 0). Nothing here uses the complex numbers. The coarse space is
chosen from `coarseModuliSpace_exists` over a separated Noetherian base. The old `ℂ`-algebra
isomorphism of function fields becomes a ring isomorphism, determined by its compatibility with the
two open immersions.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory








section CoarsePairGerm

variable {B : Scheme.{u}} (X : StackOver B) (W : IntegralClosedSubstack X)


end CoarsePairGerm


/-- For a stack `F` over `B` that is Deligne--Mumford, separated and of finite type over `B`, two
coarse moduli spaces `(M₁, π₁)`, `(M₂, π₂)` of `F`, and integral schemes `V₁`, `V₂` with
representable open immersions `j₁ : h_{V₁} ⟶ M₁`, `j₂ : h_{V₂} ⟶ M₂` of dense range on points:
the isomorphism `e : M₁ ≅ M₂` given by the two coarse factorizations (with `e ∘ π₁ ≅ π₂`), the
represented pullback `C` of `j₂` and `j₁ ≫ e` with its projections `p₁ : C ⟶ V₁`,
`p₂ : C ⟶ V₂` (open immersions of dense range, with `j₂ ∘ p₂ = e ∘ j₁ ∘ p₁`), and the ring
isomorphism `φ : κ(V₁) ≃ κ(V₂)` of function fields with `p₂^* (φ x) = p₁^* x` for every `x`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.native_coarse_field_comparison"]
def coarsePairNativeComparison {B : Scheme.{u}} (F : StackOver B)
    (hDM : IsDeligneMumford F.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack F)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack F)
    (M₁ M₂ : AlgSpace.{u})
    (π₁ : StackInGroupoids.Hom F.X (ofAlgSpace M₁))
    (π₂ : StackInGroupoids.Hom F.X (ofAlgSpace M₂))
    (hCoarse₁ : coarseModuliSpaceDMStack F hDM hSep hFT M₁ π₁)
    (hCoarse₂ : coarseModuliSpaceDMStack F hDM hSep hFT M₂ π₂)
    (V₁ V₂ : Scheme.{u}) [AlgebraicGeometry.IsIntegral V₁] [AlgebraicGeometry.IsIntegral V₂]
    (j₁ : yoneda.obj V₁ ⟶ M₁.obj) (j₂ : yoneda.obj V₂ ⟶ M₂.obj)
    (hj₁ : (@IsOpenImmersion).presheaf j₁) (hj₂ : (@IsOpenImmersion).presheaf j₂)
    (hd₁ : DenseRange (Points.map j₁)) (hd₂ : DenseRange (Points.map j₂)) :
    Σ (e : M₁ ≅ M₂), Σ (C : Scheme.{u}), Σ (p₁ : C ⟶ V₁), Σ (p₂ : C ⟶ V₂),
      {φ : V₁.functionField ≃+* V₂.functionField //
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (π₁.vcomp (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)) π₂) ∧
        yoneda.map p₂ ≫ j₂ = yoneda.map p₁ ≫ j₁ ≫ e.hom.hom ∧
        IsOpenImmersion p₁ ∧ IsOpenImmersion p₂ ∧
        DenseRange p₁ ∧ DenseRange p₂ ∧
        ∀ [_hC : AlgebraicGeometry.IsIntegral C] [_hdom₁ : IsDominant p₁] [_hdom₂ : IsDominant p₂]
          (x : V₁.functionField),
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₂) (φ x) = (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₁) x} := by
  have nativeOpen_functionFieldMap_isIso
      {A B : Scheme.{u}} [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B]
      (p : A ⟶ B) [IsOpenImmersion p] [IsDominant p] :
      IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap p) := by
    let q : B.functionField ⟶ A.functionField :=
      B.presheaf.stalkSpecializes (specializes_of_eq p.genericPoint_eq_of_isDominant) ≫
        p.stalkMap (genericPoint A)
    have hq : q = (AlgebraicGeometry.Scheme.Hom.functionFieldMap p) := by
      apply (p.eq_functionFieldMap_iff q).mpr
      dsimp only [q]
      rw [Spec.map_comp_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
        Scheme.SpecMap_stalkMap_fromSpecStalk]
    have hi : IsIso (B.presheaf.stalkSpecializes
        (specializes_of_eq p.genericPoint_eq_of_isDominant)) := by
      simpa only [TopCat.Presheaf.stalkCongr_inv] using
        (B.presheaf.stalkCongr
          (inseparable_iff_eq.mpr p.genericPoint_eq_of_isDominant)).isIso_inv
    rw [← hq]
    dsimp only [q]
    infer_instance
  classical
  let f : M₁ ⟶ M₂ := (hCoarse₁.1 M₂ π₂).choose
  let g : M₂ ⟶ M₁ := (hCoarse₂.1 M₁ π₁).choose
  have hf := (hCoarse₁.1 M₂ π₂).choose_spec.1
  have hg := (hCoarse₂.1 M₁ π₁).choose_spec.1
  have hinv := coarseFactorizations_inverse F hDM hSep hFT M₁ M₂
    π₁ π₂ hCoarse₁ hCoarse₂ f g hf hg
  let e : M₁ ≅ M₂ := ⟨f, g, hinv.1, hinv.2⟩
  let eP : M₁.obj ≅ M₂.obj := AlgSpace.toPresheaf.mapIso e
  let C : Scheme.{u} := hj₂.rep.pullback (j₁ ≫ eP.hom)
  let p₁ : C ⟶ V₁ := hj₂.rep.snd (j₁ ≫ eP.hom)
  let p₂ : C ⟶ V₂ := hj₂.rep.fst' (j₁ ≫ eP.hom)
  have hgeo := representedCommonOpen_geometry M₁.obj M₂.obj eP V₁ V₂ j₁ j₂ hj₁ hj₂ hd₁ hd₂
  letI : IsOpenImmersion p₁ := hj₂.property_snd (j₁ ≫ eP.hom)
  letI : IsOpenImmersion p₂ := hgeo.1
  letI : Nonempty C := hgeo.2.1.nonempty
  letI : AlgebraicGeometry.IsIntegral C := isIntegral_of_isOpenImmersion p₁
  letI : IsDominant p₁ := ⟨hgeo.2.1⟩
  letI : IsDominant p₂ := ⟨hgeo.2.2⟩
  letI : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₁) := nativeOpen_functionFieldMap_isIso p₁
  letI : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₂) := nativeOpen_functionFieldMap_isIso p₂
  let a₁ : V₁.functionField ≃+* C.functionField :=
    (asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₁)).commRingCatIsoToRingEquiv
  let a₂ : V₂.functionField ≃+* C.functionField :=
    (asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₂)).commRingCatIsoToRingEquiv
  refine ⟨e, C, p₁, p₂, a₁.trans a₂.symm, hf, ?_, inferInstance,
    inferInstance, hgeo.2.1, hgeo.2.2, ?_⟩
  · change yoneda.map (hj₂.rep.fst' (j₁ ≫ eP.hom)) ≫ j₂ =
      yoneda.map (hj₂.rep.snd (j₁ ≫ eP.hom)) ≫ j₁ ≫ eP.hom
    rw [hj₂.rep.map_fst']
    exact hj₂.rep.w (j₁ ≫ eP.hom)
  · intro hC hdom₁ hdom₂ x
    have h₁ : AlgebraicGeometry.Scheme.Hom.functionFieldMap p₁ x = a₁ x := rfl
    have h₂ : ∀ y, (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₂) y = a₂ y := fun _ => rfl
    rw [h₁, h₂]
    exact a₂.apply_symm_apply (a₁ x)


/- The pointwise range statement is separated as a child: it is the stack-to-coarse-space
   compatibility needed before applying the open immersion argument below. -/


end HodgeAtoms.Stack
