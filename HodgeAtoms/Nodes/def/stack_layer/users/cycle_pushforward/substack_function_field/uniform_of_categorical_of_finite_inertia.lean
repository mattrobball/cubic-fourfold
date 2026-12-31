module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.uniform_categorical_comparison
import StacksFrontier.AlgebraicGeometry.Spaces.Limits.FlatImageSystem
import StacksFrontier.CategoryTheory.TwoFibreProduct.IdentityCospan
import StacksFrontier.CategoryTheory.TwoFibreProduct.Pasting
import StacksFrontier.CategoryTheory.TwoFibreProduct.IsTwoFibreProductOfEquivalence
import StacksFrontier.AlgebraicGeometry.Stacks.KeelMori.DiscreteTwoFibreProduct
import StacksFrontier.AlgebraicGeometry.Stacks.KeelMori.EtaleModuliSquare

public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u w

/-- The existing categorical moduli map of a finite-inertia algebraic stack is
uniform: transport the uniform map supplied by
`exists_uniformCategoricalComparison_of_isFinite_inertia` back along the
isomorphism of targets, using that the isomorphism is flat and that the
comparison square on `𝒳` is a 2-fibre product. -/
@[blueprint "uniform_of_categorical_of_finite_inertia"]
theorem isUniform_of_isCategorical_of_isFinite_inertia
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {𝒳 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS}
    (hI : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsFinite B S hS
      (Stacks.AlgebraicGeometry.Stack.inertiaProjectionAlgebraicStacks B S hS 𝒳))
    {Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    {f : 𝒳 ⟶ Stacks.AlgebraicGeometry.Stack.algebraicSpaceStack.{u, w} B S hS Y.obj Y.property}
    (hf : Stacks.AlgebraicGeometry.Stack.IsCategoricalModuliSpace B S hS Y f.hom) :
    Stacks.AlgebraicGeometry.Stack.IsUniformCategoricalModuliSpace B S hS Y f.hom := by
  obtain ⟨Y₀, f₀, hunif, e, he⟩ :=
    exists_uniformCategoricalComparison_of_isFinite_inertia hI hf
  -- The comparison square on `𝒳`: first leg `f`, second leg the identity.
  let P : Stacks.CategoryTheory.Bicategory.TwoCommSq
      (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.hom.hom).val f₀.hom :=
    { pt := 𝒳.val
      fst := f.hom
      snd := 𝟙 𝒳.val
      iso := eqToIso he ≪≫ (λ_ f₀.hom).symm }
  have hflat : Stacks.AlgebraicGeometry.Space.IsFlat B S hS e.hom.hom :=
    Stacks.AlgebraicGeometry.Space.isFlat_of_isIso e.hom.hom Y₀.property
  have hP : Stacks.CategoryTheory.Bicategory.IsTwoFibreProduct P := by
    let eiso : Y.obj ≅ Y₀.obj :=
      { hom := e.hom.hom
        inv := e.inv.hom
        hom_inv_id := by
          have h := congrArg (fun m : Y ⟶ Y => m.hom) e.hom_inv_id
          exact h
        inv_hom_id := by
          have h := congrArg (fun m : Y₀ ⟶ Y₀ => m.hom) e.inv_hom_id
          exact h }
    have hcancel : ∀ {W : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS)}
        (x y : W ⟶ Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS Y.obj),
        x ≫ (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.hom.hom).val =
          y ≫ (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.hom.hom).val → x = y :=
      fun x y h => Stacks.AlgebraicGeometry.Stack.cancel_associatedMap_of_iso B S hS eiso x y h
    have h1 := Stacks.AlgebraicGeometry.Stack.isTwoFibreProduct_postcompose_of_cancel B S hS
      (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.hom.hom).val hcancel
      (Stacks.CategoryTheory.Bicategory.TwoCommSq.idCospan f.hom)
      (Stacks.CategoryTheory.Bicategory.isTwoFibreProduct_idCospan f.hom)
      ((α_ f.hom (𝟙 _) (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.hom.hom).val).symm ≪≫
        Bicategory.whiskerRightIso (ρ_ f.hom)
          (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.hom.hom).val ≪≫
        (λ_ (f.hom ≫ (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.hom.hom).val)).symm)
    -- Read a square over `(e1, f₀)` over the postcomposed cospan
    -- `(𝟙 ≫ e1, f ≫ e1)`, using `he : f ≫ e1 = f₀`; the target
    -- `fibredCategory Y₀` is discrete, so compatibility is automatic.
    let low : Stacks.CategoryTheory.Bicategory.TwoCommSq
        (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.hom.hom).val f₀.hom →
        Stacks.CategoryTheory.Bicategory.TwoCommSq (𝟙 _ ≫ (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.hom.hom).val)
          (f.hom ≫ (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.hom.hom).val) :=
      fun Q => ⟨Q.pt, Q.fst, Q.snd,
        (α_ Q.fst (𝟙 _) (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.hom.hom).val).symm ≪≫
          Bicategory.whiskerRightIso (ρ_ Q.fst)
            (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.hom.hom).val ≪≫ Q.iso ≪≫
          Bicategory.whiskerLeftIso Q.snd (eqToIso he).symm⟩
    let up : ∀ Q : Stacks.CategoryTheory.Bicategory.TwoCommSq
          (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.hom.hom).val f₀.hom,
        Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom (low Q)
          ⟨(Stacks.CategoryTheory.Bicategory.TwoCommSq.idCospan f.hom).pt, (Stacks.CategoryTheory.Bicategory.TwoCommSq.idCospan f.hom).fst,
            (Stacks.CategoryTheory.Bicategory.TwoCommSq.idCospan f.hom).snd,
            (α_ f.hom (𝟙 _) (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.hom.hom).val).symm ≪≫
              Bicategory.whiskerRightIso (ρ_ f.hom)
                (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.hom.hom).val ≪≫
              (λ_ (f.hom ≫ (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.hom.hom).val)).symm⟩ →
        Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom Q P :=
      fun Q p =>
        { hom := p.hom
          isoFst := p.isoFst
          isoSnd := p.isoSnd
          compat := (Stacks.AlgebraicGeometry.Stack.subsingleton_hom₂ B S hS _ _).elim _ _ }
    let down : ∀ Q : Stacks.CategoryTheory.Bicategory.TwoCommSq
          (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.hom.hom).val f₀.hom,
        Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom Q P → Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom (low Q)
          ⟨(Stacks.CategoryTheory.Bicategory.TwoCommSq.idCospan f.hom).pt, (Stacks.CategoryTheory.Bicategory.TwoCommSq.idCospan f.hom).fst,
            (Stacks.CategoryTheory.Bicategory.TwoCommSq.idCospan f.hom).snd,
            (α_ f.hom (𝟙 _) (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.hom.hom).val).symm ≪≫
              Bicategory.whiskerRightIso (ρ_ f.hom)
                (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.hom.hom).val ≪≫
              (λ_ (f.hom ≫ (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS e.hom.hom).val)).symm⟩ :=
      fun Q p =>
        { hom := p.hom
          isoFst := p.isoFst
          isoSnd := p.isoSnd
          compat := (Stacks.AlgebraicGeometry.Stack.subsingleton_hom₂ B S hS _ _).elim _ _ }
    refine CategoryTheory.Limits.IsTerminal.ofUniqueHom
      (fun Q => _root_.Quotient.mk _ (up Q (Stacks.CategoryTheory.Bicategory.twoFibreProductPreHom h1 (low Q)))) ?_
    intro Q m
    induction m using _root_.Quotient.inductionOn with
    | h q =>
      apply _root_.Quotient.sound
      obtain ⟨θ, h₁, h₂⟩ := Stacks.CategoryTheory.Bicategory.twoFibreProductPreHom_rel h1 (down Q q)
        (Stacks.CategoryTheory.Bicategory.twoFibreProductPreHom h1 (low Q))
      exact ⟨θ, h₁, h₂⟩
  exact Stacks.AlgebraicGeometry.Stack.isUniformCategoricalModuliSpace_fst
    B S hS hunif e.hom hflat P hP

end HodgeAtoms.Stack
