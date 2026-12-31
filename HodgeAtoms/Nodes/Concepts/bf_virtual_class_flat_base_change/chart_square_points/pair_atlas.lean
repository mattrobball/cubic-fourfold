module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.space_rep_cover
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_ambient_chart
import HodgeAtoms.Nodes.Concepts.etale_chart_cube_cells
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

open Bicategory
open TauCeti.Stack (twoFiberProduct)

set_option backward.isDefEq.respectTransparency false in
/-- An étale chart of the pullback, retaining the comparison on each lifted point. -/
theorem exists_etale_pair_chart {F G : SchPseudofunctor.{0}} {D : Scheme.{0}}
    (L : F ⟶ G) (A : (schemeStack D).toSchPseudofunctor ⟶ G)
    (hL : IsRepresentableWith (HoldsViaSome @Etale) L)
    (hA : IsRepresentableWith (HoldsViaSome @Etale) A) :
    ∃ (V : Scheme.{0}) (h : V ⟶ D) (_ : Etale h)
      (s : (schemeStack V).toSchPseudofunctor ⟶ F)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) s)
      (c : s ≫ L ≅ HodgeAtoms.schemeStackMap h ≫ A),
      ∀ {T : Scheme.{0}} (z : (twoFiberProduct.{1, 0} L A).obj ⟨op T⟩),
        ∃ (Y : Scheme.{0}) (q : Y ⟶ T) (w : Y ⟶ V), Etale q ∧ Surjective q ∧
          Nonempty ((twoFiberProduct.map.{1, 0} L A q.op).obj z ≅
            ((twoFiberProduct.lift.{1, 0} L A s (HodgeAtoms.schemeStackMap h) c).app
              ⟨op Y⟩).toFunctor.obj (schemePt w)) := by
  obtain ⟨R, hR⟩ := hL.2.2 D A
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists _).mp hR
  let h : π.U ⟶ D := yoneda.preimage (π.a ≫ R.toBase)
  have hm : yoneda.map h = π.a ≫ R.toBase := yoneda.map_preimage _
  let a : (schemeStack π.U).toSchPseudofunctor ⟶ Pseudofunctor.ofPresheaf.{1} R.space :=
    ofPresheafHom π.a
  let v : (schemeStack π.U).toSchPseudofunctor ⟶ twoFiberProduct.{1, 0} L A :=
    a ≫ R.bicategoricalEquivalence.hom
  have he : IsRepresentableWith (HoldsViaSome @Etale) R.bicategoricalEquivalence.hom := by
    refine isRepresentableWith_holdsViaSome_of_app_isEquivalence
      (fun S => inferInstance) (twoFiberProductFst_isRepresentableWith_gen L A hL.1 hA.1 hA).1
      R.bicategoricalEquivalence.hom ?_ _
        (fun S => inferInstance)
    intro b
    exact Bicategory.Equivalence.isEquivalence_hom_app R.bicategoricalEquivalence ⟨b⟩
  have hv : IsRepresentableWith (HoldsViaSome @Etale) v :=
    compositionRepresentableEtale a _ (etalePresentation_representable π).1 he
  let s := v ≫ twoFiberProduct.fst.{1, 0} L A
  have hs : IsRepresentableWith (HoldsViaSome @Etale) s :=
    compositionRepresentableEtale v _ hv
      (twoFiberProductFst_isRepresentableWith_gen L A hL.1 hA.1 hA)
  let b : v ≫ twoFiberProduct.snd.{1, 0} L A ≅ HodgeAtoms.schemeStackMap h :=
    α_ a R.bicategoricalEquivalence.hom _ ≪≫
      whiskerLeftIso a R.bicategoricalEquivalenceToBase ≪≫
      (Pseudofunctor.ofPresheafMapComp π.a R.toBase).symm ≪≫
      eqToIso (congrArg ofPresheafHom hm.symm) ≪≫
      eqToIso (HodgeAtoms.schemeStackMap_def h).symm
  let c : s ≫ L ≅ HodgeAtoms.schemeStackMap h ≫ A :=
    chartSquareIso L A v ≪≫ whiskerRightIso b A
  refine ⟨π.U, h, hπ, s, hs, c, ?_⟩
  intro T z
  obtain ⟨Y, q, w, hq, hsur, ⟨d⟩⟩ := exists_cover_lift_spaceRep R π z
  refine ⟨Y, q, w, hq, hsur, ⟨d ≪≫ ?_⟩⟩
  let t := schemePt (d := op Y) w
  let B := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp b ⟨op Y⟩)).app t
  refine CategoricalPullback.mkIso (Iso.refl _) B ?_
  simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp,
    B, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  exact congrArg (fun u => u ≫ (A.app ⟨op Y⟩).toFunctor.map
    ((b.hom.as.app ⟨op Y⟩).toNatTrans.app t))
    (chartSquareIso_hom_app L A v ⟨op Y⟩ t)

end HodgeAtoms.Stack

