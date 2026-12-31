module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_public.bundleChartMorphism
public import HodgeAtoms.Nodes.def.stack_layer.scheme_stack_hom_t
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_public.bundleChartMorphism.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_bundleComparison

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (ι map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The chart representation can be chosen so that the bundle chart morphism
recovers the original scheme point, for all test schemes. -/
theorem exists_bundleChartEquiv_eval {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {d : ℕ} {E : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d E)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) X) :
    let x : X.toSchPseudofunctor.CoGrothendieck :=
      ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
    let Y := ((totalSpaceScheme T).obj (E.pullback x)).left
    ∃ e : StackInGroupoids.Hom (schemeStack Y) (StackInGroupoids.twoFiberProduct V.proj t),
      e.IsFiberwiseEquiv ∧ ∀ (S : Scheme.{u}) (z : S ⟶ Y),
        let c : CategoricalPullback (V.proj.app ⟨op S⟩).toFunctor (t.app ⟨op S⟩).toFunctor :=
          (e.app ⟨op S⟩).toFunctor.obj ⟨⟨z⟩⟩
        (bundleChartMorphism V (y := ⟨S, c.fst⟩)
          ((ι X.toSchPseudofunctor S).map c.iso.hom ≫
            (map t).map (schemeStackHomT S c.snd.down.as))).left = z := by
  intro x Y
  obtain ⟨R, h, -, hsec⟩ := bundle_spaceRep_chart V.toBundleTotalGeography T t
  let e : StackInGroupoids.Hom (schemeStack Y) (StackInGroupoids.twoFiberProduct V.proj t) :=
    Pseudofunctor.StrongTrans.vcomp (G := Pseudofunctor.ofPresheaf R.space)
      (Pseudofunctor.ofPresheafMap (eqToHom h.symm)) R.bicategoricalEquivalence.hom
  refine ⟨e, (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mpr ?_, ?_⟩
  · intro S
    have : ((Pseudofunctor.ofPresheafMap (eqToHom h.symm)).app ⟨op S⟩).toFunctor.IsEquivalence :=
      ofPresheafMap_eqToHom_app_isEquivalence h.symm ⟨op S⟩
    have : (R.bicategoricalEquivalence.hom.app ⟨op S⟩).toFunctor.IsEquivalence :=
      R.isEquivalence (op S)
    exact inferInstanceAs (Functor.IsEquivalence
      (((Pseudofunctor.ofPresheafMap (eqToHom h.symm)).app ⟨op S⟩).toFunctor ⋙
        (R.bicategoricalEquivalence.hom.app ⟨op S⟩).toFunctor))
  · intro S z
    have he : (e.app ⟨op S⟩).toFunctor.obj ⟨⟨z⟩⟩ =
        (R.equiv (op S)).obj ⟨⟨(eqToHom h.symm).app (op S) z⟩⟩ :=
      R.bicategoricalEquivalence_hom_app_obj (op S) _
    rw [he]
    intro c
    let a := (ι X.toSchPseudofunctor S).map c.iso.hom ≫
      (map t).map (schemeStackHomT S c.snd.down.as)
    obtain ⟨φ, hφ, hs⟩ := hsec (op S) z
    have hc : bundleChartMorphism V (y := ⟨S, c.fst⟩) a = φ := by
      apply (bundleChartMorphism_eq_iff V (y := ⟨S, c.fst⟩) a φ).2
      symm
      apply (bundleChartSection_eq_iff E a φ _).2
      exact (Equiv.symm_apply_eq _).2 ((Equiv.symm_apply_eq _).2 hs)
    exact (congrArg Over.Hom.left hc).trans hφ

end HodgeAtoms.Stack
