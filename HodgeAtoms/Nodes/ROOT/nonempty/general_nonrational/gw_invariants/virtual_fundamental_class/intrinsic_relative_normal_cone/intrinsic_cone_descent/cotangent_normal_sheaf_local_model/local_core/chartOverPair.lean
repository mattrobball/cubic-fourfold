module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_over_lift
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smoothRestrictionAutomorphismAux


public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The two identity section pairs compose over the chart triangle to
the comparison of the two slice functors. -/
theorem chartOver_pair {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {U V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (g : V ⟶ U)
    (h : IsRepresentableWith (HoldsViaSome @Etale) (Pseudofunctor.ofPresheafMap g.φ.hom)) :
    let Z : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor :=
      ⟨V.V, Pseudofunctor.ofPresheafMap g.φ.hom, h⟩
    let L := sliceChartFunctor hX V ⋙ Over.map g
    let R := sliceChartFunctor (algebraicSpace_isDeligneMumford U.V) Z ⋙
      Over.forget Z ⋙ sliceChartFunctor hX U
    let hU := algebraicSpace_isDeligneMumford U.V
    let hV := algebraicSpace_isDeligneMumford V.V
    ∀ (e : L ≅ R) (Q : AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor),
    EtaleSiteHom.φ (e.hom.app Q).left = 𝟙 Q.V →
    let A := (R.obj Q).left
    let B := ((sliceChartFunctor hU Z).obj Q).left
    let s : (sectionPairPresheaf U.v A hX hU).obj (op B) :=
      ⟨𝟙 Q.V, (EtaleSiteHom.iso (𝟙 A)).symm⟩
    let t : (sectionPairPresheaf Z.v B hU hV).obj (op Q) :=
      ⟨𝟙 Q.V, (EtaleSiteHom.iso (𝟙 B)).symm⟩
    let c := etaleCompositeSectionPair U.v Z.v hX hU hV A B Q s t
    let d : (sectionPairPresheaf V.v A hX hV).obj (op Q) :=
      ⟨c.1, c.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) Q.v g.iso.symm⟩
    (⟨d.1, d.2.symm⟩ : EtaleSiteHom (L.obj Q).left A) = (e.hom.app Q).left := by
  intro Z L R hU hV e Q he A B s t c d
  apply chartHom_eq_of_comp_eq (R.obj Q).hom
  · exact (Category.id_comp (𝟙 Q.V)).trans he.symm
  rw [Over.w]
  refine EtaleSiteHom.ext_α ?_ ?_
  · exact (congrArg (· ≫ (R.obj Q).hom.φ) (Category.id_comp (𝟙 Q.V))).trans
      (Category.id_comp _)
  intro T x
  apply heq_of_eq
  rw [etaleSiteHom_comp_α_hom_gen]
  refine Eq.trans ?_ (etaleSiteHom_comp_α_hom_gen (sliceChartArrow hX V Q) g T x).symm
  have hc := etaleCompositeSectionPair_snd_app U.v Z.v hX hU hV A B Q s t
    ⟨T⟩ (ULift.up (Discrete.mk x))
  have hs : (s.2.hom.as.app ⟨T⟩).toNatTrans.app
      (ULift.up (Discrete.mk x)) = 𝟙 _ := by rfl
  have ht : (t.2.hom.as.app ⟨T⟩).toNatTrans.app
      (ULift.up (Discrete.mk x)) = 𝟙 _ := by rfl
  have hc₀ : (c.2.hom.as.app ⟨T⟩).toNatTrans.app
      (ULift.up (Discrete.mk x)) = 𝟙 _ := by
    refine hc.trans ?_
    erw [hs, ht, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  have hc₁ : (c.2.inv.as.app ⟨T⟩).toNatTrans.app
      (ULift.up (Discrete.mk x)) = 𝟙 _ := by
    have hh := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c.2 ⟨T⟩)).hom_inv_id_app
      (ULift.up (Discrete.mk x))
    rw [Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_hom,
      Pseudofunctor.StrongTrans.isoApp_inv, hc₀, Category.id_comp] at hh
    exact hh
  simp only [EtaleSiteHom.α, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  let y : (ofAlgSpace V.V).toSchPseudofunctor.obj ⟨T⟩ := ULift.up (Discrete.mk ((sliceChartArrow hX V Q).φ.hom.app T x))
  let b := (g.iso.hom.as.app ⟨T⟩).toNatTrans.app y
  change (b ≫ (c.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) ≫ 𝟙 _ = 𝟙 _ ≫ b
  erw [hc₁, Category.comp_id, Category.comp_id, Category.id_comp]

end HodgeAtoms.Stack.CotangentLocal
