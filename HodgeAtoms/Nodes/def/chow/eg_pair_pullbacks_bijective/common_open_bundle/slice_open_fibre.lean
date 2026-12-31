module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.common_open_bundle.slice_fibre

/-! # A 2-fibre product that is an open part of a scheme

Let `F` be a stack in groupoids on schemes over `S`, and let `D` be the stack over `S` that it
gives. Suppose that the sections over `q : T ⟶ X₁` of a scheme `E` over `X₁` that avoid a closed
subset `Z` correspond, compatibly with base change, to the maps `t : T ⟶ X₂` over `S` with a
morphism `q^* x₁ ⟶ t^* x₂` in `F`. Then `E \ Z` is the 2-fibre product of the maps to `D` that
classify `x₁` and `x₂`.
-/

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite Limits
open TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- If the sections of `E` over `T ⟶ X₁` that avoid `Z` correspond, compatibly with base change,
to the pairs of a map `t : T ⟶ X₂` over `S` and a morphism `q^* x₁ ⟶ t^* x₂` in `F`, then the open
part `E \ Z` is the 2-fibre product of the maps classifying `x₁` and `x₂`. -/
theorem exists_twoFiber_slice_openComplement {S : Scheme.{u}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{u, u + 1})
    {X₁ X₂ : Scheme.{u}} (w₁ : X₁ ⟶ S) (w₂ : X₂ ⟶ S)
    (x₁ : F.obj ⟨op (Over.mk w₁)⟩) (x₂ : F.obj ⟨op (Over.mk w₂)⟩)
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) (hS : F.IsStack (Scheme.fppfTopology.over S))
    (cA : StackInGroupoids.Hom (schemeStack X₁) (StackOver.ofSlice F hG hS).X)
    (cB : StackInGroupoids.Hom (schemeStack X₂) (StackOver.ofSlice F hG hS).X)
    (mA : (cA.app ⟨op X₁⟩).toFunctor.obj ⟨⟨𝟙 X₁⟩⟩ ≅ SliceExtension.mk w₁ x₁)
    (mB : (cB.app ⟨op X₂⟩).toFunctor.obj ⟨⟨𝟙 X₂⟩⟩ ≅ SliceExtension.mk w₂ x₂)
    {E : Over X₁} (Z : Set E.left) (hZ : IsClosed Z)
    (toData : ∀ {T : Scheme.{u}} (q : T ⟶ X₁) (σ : Over.mk q ⟶ E), Set.range σ.left.base ⊆ Zᶜ →
      Σ t : Over.mk (q ≫ w₁) ⟶ Over.mk w₂,
        ((F.map (Over.homMk (U := Over.mk (q ≫ w₁)) (V := Over.mk w₁) q rfl).op.toLoc).toFunctor.obj
          x₁ ⟶ (F.map t.op.toLoc).toFunctor.obj x₂))
    (ofData : ∀ {T : Scheme.{u}} (q : T ⟶ X₁) (t : Over.mk (q ≫ w₁) ⟶ Over.mk w₂),
        ((F.map (Over.homMk (U := Over.mk (q ≫ w₁)) (V := Over.mk w₁) q rfl).op.toLoc).toFunctor.obj
          x₁ ⟶ (F.map t.op.toLoc).toFunctor.obj x₂) →
      { σ : Over.mk q ⟶ E // Set.range σ.left.base ⊆ Zᶜ })
    (h1 : ∀ {T : Scheme.{u}} (q : T ⟶ X₁) (σ : Over.mk q ⟶ E) (hσ : Set.range σ.left.base ⊆ Zᶜ),
      (ofData q (toData q σ hσ).1 (toData q σ hσ).2).1 = σ)
    (h2 : ∀ {T : Scheme.{u}} (q : T ⟶ X₁) (t) (v),
      toData q (ofData q t v).1 (ofData q t v).2 = ⟨t, v⟩)
    (h3 : ∀ {T' T : Scheme.{u}} (s : T' ⟶ T) (q : T ⟶ X₁) (t) (v)
      (s' : Over.mk ((s ≫ q) ≫ w₁) ⟶ Over.mk (q ≫ w₁)) (_ : s'.left = s)
      (hq : s' ≫ (Over.homMk (U := Over.mk (q ≫ w₁)) (V := Over.mk w₁) q rfl) =
        Over.homMk (U := Over.mk ((s ≫ q) ≫ w₁)) (V := Over.mk w₁) (s ≫ q) rfl),
      (ofData (s ≫ q) (s' ≫ t) (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := F) v s'
        (Over.homMk (U := Over.mk ((s ≫ q) ≫ w₁)) (V := Over.mk w₁) (s ≫ q) rfl) (s' ≫ t)
        hq rfl)).1.left = s ≫ (ofData q t v).1.left) :
    ∃ G : TauCeti.Stack.twoFiberProduct.{u + 1, u} cA cB ⟶
        (schemeStack ((⟨Zᶜ, hZ.isOpen_compl⟩ : E.left.Opens) : Scheme.{u})).toSchPseudofunctor,
      (∀ X, (G.app X).toFunctor.IsEquivalence) ∧
      Nonempty (G ≫ schemeStackMap (Scheme.Opens.ι (X := E.left) ⟨Zᶜ, hZ.isOpen_compl⟩ ≫ E.hom) ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} cA cB) := by
  let Ω : E.left.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  have hr : ∀ {T : Scheme.{u}} (g : T ⟶ E.left),
      Set.range g.base ⊆ Zᶜ → Set.range g.base ⊆ Set.range Ω.ι.base := fun g hg =>
    hg.trans (Scheme.Opens.range_ι Ω).symm.subset
  have hinj : ∀ {T : Scheme.{u}} (q : T ⟶ X₁)
      (σ σ' : { σ : Over.mk q ⟶ E // Set.range σ.left.base ⊆ Zᶜ }), σ.1.left = σ'.1.left →
      toData q σ.1 σ.2 = toData q σ'.1 σ'.2 := by
    rintro T q ⟨σ, hσ⟩ ⟨σ', hσ'⟩ h
    obtain rfl : σ = σ' := Over.OverMorphism.ext h
    rfl
  exact exists_twoFiber_slice_overEquiv F w₁ w₂ x₁ x₂ hG hS cA cB mA mB (Ω.ι ≫ E.hom)
    (pnt := fun {T} q t v => IsOpenImmersion.lift Ω.ι (ofData q t v).1.left
      (hr _ (ofData q t v).2))
    (pnt_r := fun {T} q t v => (IsOpenImmersion.lift_fac_assoc _ _ _ _).trans
      (Over.w (ofData q t v).1))
    (pnt_inj := fun {T} q t t' v v' h => by
      have h' := congrArg (· ≫ Ω.ι) h
      simp only [IsOpenImmersion.lift_fac] at h'
      exact (h2 q t v).symm.trans ((hinj q _ _ h').trans (h2 q t' v')))
    (pnt_surj := fun {T} g => by
      have hσ : Set.range (g ≫ Ω.ι).base ⊆ Zᶜ := by
        rintro _ ⟨x, rfl⟩
        exact (g.base x).2
      let σ : Over.mk (g ≫ Ω.ι ≫ E.hom) ⟶ E := Over.homMk (g ≫ Ω.ι) (Category.assoc _ _ _)
      refine ⟨(toData _ σ hσ).1, (toData _ σ hσ).2, (cancel_mono Ω.ι).1 ?_⟩
      exact (IsOpenImmersion.lift_fac _ _ _).trans (congrArg (fun τ => τ.left) (h1 _ σ hσ)))
    (pnt_pull := fun {T' T} s q t v s' hs' hq => by
      refine (cancel_mono Ω.ι).1 ((IsOpenImmersion.lift_fac _ _ _).trans ?_)
      refine Eq.trans ?_ (((Category.assoc _ _ _).trans
        (congrArg (s ≫ ·) (IsOpenImmersion.lift_fac _ _ _))).symm)
      exact h3 s q t v s' hs' hq)

end HodgeAtoms.Stack
