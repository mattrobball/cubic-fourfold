module

public import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_public.bundleChartMorphism
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack_hom_t.api
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell_public.stackTwoFibreProductCartesianSquare
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.is_representable_with_fst
public import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_public.bundleChartSection
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_eval
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_public.bundleChartMorphism.api
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (ι map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The total space over a scheme chart is itself a Cartesian chart, with
the universal section evaluated by the original point of the total space. -/
theorem regularSpecialization_bundleAtlas {X : StackInGroupoids.{0}} {hX : IsDeligneMumford X}
    {d : ℕ} {E : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d E)
    {T : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack T) X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) :
    let x : X.toSchPseudofunctor.CoGrothendieck :=
      ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
    let Y := (MorphismProperty.Over.forget _ _ x.base).obj
      ((totalSpaceScheme x.base).obj (E.pullback x))
    ∃ v : StackInGroupoids.Hom (schemeStack Y.left) V.total,
      IsTwoCartesian v (schemeStackMap Y.hom) V.proj t ∧
      IsRepresentableWith (HoldsViaSome @Etale) v ∧
      ∀ (S : Scheme.{0}) (z : S ⟶ Y.left),
        let y : V.total.toSchPseudofunctor.CoGrothendieck :=
          ⟨S, (v.app ⟨op S⟩).toFunctor.obj ⟨⟨z⟩⟩⟩
        ∃ (a : (map V.proj).obj y ⟶ x) (φ : Over.mk a.base ⟶ Y),
          φ.left = z ∧ V.universal.1 (op y) = bundleChartSection E a φ := by
  intro x Y
  obtain ⟨e, he, ev⟩ := exists_bundleChartEquiv_eval V t
  let v := e.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} V.proj t)
  let w := e.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} V.proj t)
  have hw : w = schemeStackMap Y.hom := by
    apply strongTrans_eq_of_pt
    intro S z
    let c : CategoricalPullback (V.proj.app ⟨op S⟩).toFunctor (t.app ⟨op S⟩).toFunctor :=
      (e.app ⟨op S⟩).toFunctor.obj z
    let a := (ι X.toSchPseudofunctor S).map c.iso.hom ≫
      (map t).map (schemeStackHomT S c.snd.down.as)
    change c.snd.down.as = z.down.as ≫ Y.hom
    have h : (bundleChartMorphism V (y := ⟨S, c.fst⟩) a).left ≫ Y.hom =
        𝟙 S ≫ (schemeStackHomT S c.snd.down.as).base :=
      Over.w (bundleChartMorphism V (y := ⟨S, c.fst⟩) a)
    rw [show (bundleChartMorphism V (y := ⟨S, c.fst⟩) a).left = z.down.as from
      ev S z.down.as, schemeStackHomT_base, Category.id_comp] at h
    exact h.symm
  have sq : IsTwoCartesian v (schemeStackMap Y.hom) V.proj t := by
    rw [← hw]
    let i : StackInGroupoids.Hom (schemeStack T) (schemeStack T) :=
      𝟙 (schemeStack T).toSchPseudofunctor
    have hi : i.IsFiberwiseEquiv := (StackInGroupoids.Hom.isFiberwiseEquiv_iff i).2 fun U =>
      inferInstanceAs ((𝟭 ((schemeStack T).toSchPseudofunctor.obj ⟨op U⟩)).IsEquivalence)
    let p : StackInGroupoids.Hom (StackInGroupoids.twoFiberProduct V.proj t) V.total :=
      TauCeti.Stack.twoFiberProduct.fst.{1,0} V.proj t
    let q : StackInGroupoids.Hom (StackInGroupoids.twoFiberProduct V.proj t) (schemeStack T) :=
      TauCeti.Stack.twoFiberProduct.snd.{1,0} V.proj t
    have hp : IsTwoCartesian p q V.proj t :=
      ⟨stackTwoFibreProductCartesianSquare V.proj t, rfl, HEq.rfl, HEq.rfl⟩
    have hq : IsTwoCartesian e w q i := by
      refine isTwoCartesian_of_isFiberwiseEquiv he hi
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) w).inv.as ?_
      intro U
      rw [← Pseudofunctor.StrongTrans.isoApp_inv]
      infer_instance
    exact isTwoCartesian_of_iso_bottom (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) t)
      (isTwoCartesian_paste_left hp hq rfl rfl)
  refine ⟨v, sq, isRepresentableWith_fst_of_isTwoCartesian sq ht, ?_⟩
  intro S z y
  let c : CategoricalPullback (V.proj.app ⟨op S⟩).toFunctor (t.app ⟨op S⟩).toFunctor :=
    (e.app ⟨op S⟩).toFunctor.obj ⟨⟨z⟩⟩
  let a : (map V.proj).obj y ⟶ x := (ι X.toSchPseudofunctor S).map c.iso.hom ≫
    (map t).map (schemeStackHomT S c.snd.down.as)
  exact ⟨a, bundleChartMorphism V a, ev S z, (bundleChartMorphism_eq_iff V a _).mp rfl⟩

end HodgeAtoms.Stack
