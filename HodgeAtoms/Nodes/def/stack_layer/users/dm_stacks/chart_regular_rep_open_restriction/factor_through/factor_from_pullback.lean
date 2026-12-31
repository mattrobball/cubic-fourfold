module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- If every point of an open subscheme lifts to a scheme chart of the stack pullback, the
restricted chart factors through the source stack and carries the pullback modification. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.factor_through.factor_from_pullback"]
theorem chartRegularRep_openRestriction_factorThrough_factorFromPullback
    {Y Z : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom Y Z)
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) Z) (O : U.Opens)
    (V : Scheme.{u}) (ι : V ⟶ U)
    (η : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack φ p))
    (hι : IsOpenImmersion ι)
    (hmod : Nonempty
      ((show (schemeStack V).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)).vcomp p) ≅
        (show (schemeStack V).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          ((η.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} φ p)).vcomp φ))))
    (hsub : ∀ x : O.toScheme, ∃ y : V, ι y = O.ι.base x) :
    ∃ tO : StackInGroupoids.Hom (schemeStack O.toScheme) Y,
      Nonempty
        ((show (schemeStack O.toScheme).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
            (tO.vcomp φ)) ≅
          (show (schemeStack O.toScheme).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map O.ι)).vcomp p))) := by
  -- every point of `O` maps into the image of the open immersion `ι`
  have hrange : Set.range ⇑(O.ι : O.toScheme ⟶ U) ⊆ Set.range ⇑ι := by
    rintro z ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hsub x
    exact ⟨y, hy⟩
  -- so `O.ι` factors through `ι` at the scheme level
  let w : O.toScheme ⟶ V := IsOpenImmersion.lift ι O.ι (H := hι) hrange
  have hw : w ≫ ι = O.ι := IsOpenImmersion.lift_fac ι O.ι (H := hι) hrange
  obtain ⟨hmodIso⟩ := hmod
  refine ⟨(HodgeAtoms.Stack.ofPresheafHom (yoneda.map w)).vcomp
      (η.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} φ p)), ⟨?_⟩⟩
  have hw' : yoneda.map w ≫ yoneda.map ι = yoneda.map O.ι := by
    rw [← Functor.map_comp, hw]
  have hc : HodgeAtoms.Stack.ofPresheafHom (yoneda.map O.ι) =
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map w ≫ yoneda.map ι) :=
    congrArg _ hw'.symm
  have hcb : HodgeAtoms.Stack.ofPresheafHom (yoneda.map O.ι) ≅
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map w)).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)) :=
    (eqToIso hc).trans (Pseudofunctor.ofPresheafMapComp (yoneda.map w) (yoneda.map ι))
  have h1 := Bicategory.associator
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map w))
    (η.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} φ p))
    (show Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from φ)
  have h2 := Bicategory.whiskerLeftIso
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map w)) hmodIso.symm
  have h3 := (Bicategory.associator
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map w))
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι))
    (show (schemeStack U).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from p)).symm
  have h4 := Bicategory.whiskerRightIso hcb.symm
    (show (schemeStack U).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from p)
  exact ((h1.trans h2).trans h3).trans h4

end HodgeAtoms.Stack.IntegralSubstack
