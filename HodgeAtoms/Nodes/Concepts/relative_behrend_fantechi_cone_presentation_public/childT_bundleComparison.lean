module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w

/-- A strong transformation of discrete pseudofunctors induced by an equality of presheaves of
types is a fibrewise equivalence: after substituting the equality it is the identity. -/
theorem ofPresheafMap_eqToHom_app_isEquivalence {C : Type u} [Category.{v} C]
    {P Q : Cᵒᵖ ⥤ Type w} (h : P = Q) (X : LocallyDiscrete Cᵒᵖ) :
    ((CategoryTheory.Pseudofunctor.ofPresheafMap (eqToHom h)).app X).toFunctor.IsEquivalence := by
  cases h
  refine Functor.isEquivalence_of_iso (F := 𝟭 _)
    (G := ((CategoryTheory.Pseudofunctor.ofPresheafMap (C := C)
      (eqToHom (rfl : P = P))).app X).toFunctor) ?_
  exact NatIso.ofComponents (fun M => Iso.refl M) (fun f => Subsingleton.elim _ _)

/-- For a fixed étale atlas `t : h_U ⟶ X` and a total-space package `V₁` for `M₁`, the scheme
stack of the total space of `M₁.pullback x` is fiberwise equivalent, over `U`, to the 2-fibre
product of the bundle projection `V₁.proj` along `t`. This comparison involves neither the
ambient quotient stack nor `M₀`. -/
theorem bundleComparison_chartwise {S : Scheme.{0}} {X : StackOver S}
    (hX : IsDeligneMumford X.X) {r₁ : ℕ}
    (M₁ : StackFiniteLocallyFreeModule X.X)
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r₁ M₁)
    (U : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack U) X.X) :
    let x : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor :=
      ⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩⟩
    let F₁ : FiniteLocallyFreeSheaf U := M₁.pullback x
    let VT : Over U := (MorphismProperty.Over.forget _ _ U).obj ((totalSpaceScheme U).obj F₁)
    ∃ e : StackOver.Hom
        ⟨_, HodgeAtoms.schemeStackMap VT.hom⟩
        ⟨twoFibreProductStack V₁.proj t,
          TauCeti.Stack.twoFiberProduct.snd.{1, 0} V₁.proj t⟩,
      e.left.IsFiberwiseEquiv := by
  classical
  let x : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor :=
    ⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩⟩
  let F₁ : FiniteLocallyFreeSheaf U := M₁.pullback x
  let VT : Over U := (MorphismProperty.Over.forget _ _ U).obj ((totalSpaceScheme U).obj F₁)
  obtain ⟨R, hSpace, hBase⟩ :=
    bundle_spaceRep (X := X.X) (hX := hX) (r := r₁) (E := M₁) V₁.toBundleTotalGeography U t
  let f : Pseudofunctor.StrongTrans
      (CategoryTheory.Pseudofunctor.ofPresheaf (yoneda.obj VT.left))
      (TauCeti.Stack.twoFiberProduct V₁.proj t) :=
    Pseudofunctor.StrongTrans.vcomp (G := CategoryTheory.Pseudofunctor.ofPresheaf R.space)
      (CategoryTheory.Pseudofunctor.ofPresheafMap (eqToHom hSpace.symm))
      R.bicategoricalEquivalence.hom
  have hf : ∀ T, ((f.app (.mk (op T))).toFunctor).IsEquivalence := by
    intro T
    haveI : ((CategoryTheory.Pseudofunctor.ofPresheafMap (eqToHom hSpace.symm)).app
        (.mk (op T))).toFunctor.IsEquivalence :=
      ofPresheafMap_eqToHom_app_isEquivalence hSpace.symm (.mk (op T))
    haveI : ((R.bicategoricalEquivalence.hom.app (.mk (op T))).toFunctor).IsEquivalence :=
      R.isEquivalence (Opposite.op T)
    exact inferInstanceAs (Functor.IsEquivalence
      (((CategoryTheory.Pseudofunctor.ofPresheafMap (eqToHom hSpace.symm)).app (.mk (op T))).toFunctor ⋙
        ((R.bicategoricalEquivalence.hom.app (.mk (op T))).toFunctor)))
  let 𝒳 : StackOver U := ⟨schemeStack VT.left, HodgeAtoms.schemeStackMap VT.hom⟩
  let 𝒴 : StackOver U := ⟨twoFibreProductStack V₁.proj t,
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} V₁.proj t⟩
  refine ⟨StackOver.Hom.mk' (𝒳 := 𝒳) (𝒴 := 𝒴) f ?_, ?_⟩
  · intro T y
    let y' : (CategoryTheory.Pseudofunctor.ofPresheaf.{1} R.space).obj (.mk (op T)) :=
      ((CategoryTheory.Pseudofunctor.ofPresheafMap (eqToHom hSpace.symm)).app (.mk (op T))).toFunctor.obj y
    let z : (TauCeti.Stack.twoFiberProduct.{1, 0} V₁.proj t).obj (.mk (op T)) :=
      (R.bicategoricalEquivalence.hom.app (.mk (op T))).toFunctor.obj y'
    have hz : (f.app (.mk (op T))).toFunctor.obj y = z := rfl
    rw [hz]
    refine Pseudofunctor.ofPresheaf.eq_of_hom ?_
    have h1 : ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} V₁.proj t).app (.mk (op T))).toFunctor.obj z ⟶
        ((ofPresheafHom R.toBase).app (.mk (op T))).toFunctor.obj y' :=
      ((SpaceRep.bicategoricalEquivalenceToBase R).hom.as.app (.mk (op T))).toNatTrans.app y'
    have hb : R.toBase.app (op T) y'.down.as =
        (yoneda.map VT.hom).app (op T) y.down.as := by
      have h := congrArg (fun (η : yoneda.obj VT.left ⟶ yoneda.obj U) => η.app (op T) y.down.as) hBase
      have hcast : y'.down.as = (eqToHom hSpace.symm).app (op T) y.down.as := rfl
      rw [hcast]
      simpa [NatTrans.comp_app] using h
    have h2 : ((ofPresheafHom R.toBase).app (.mk (op T))).toFunctor.obj y' ⟶
        ((HodgeAtoms.schemeStackMap VT.hom).app (.mk (op T))).toFunctor.obj y :=
      Pseudofunctor.ofPresheaf.homMk hb
    exact h1 ≫ h2
  · exact StackInGroupoids.Hom.isFiberwiseEquiv_iff _ |>.mpr hf
