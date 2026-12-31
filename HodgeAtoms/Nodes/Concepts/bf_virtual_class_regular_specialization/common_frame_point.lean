module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_projection
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.smooth_refinement_chart
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_eval.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.common_etale_refinement
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import Mathlib.AlgebraicGeometry.PullbackCarrier

public section
open CategoryTheory AlgebraicGeometry Opposite Bicategory Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "η(" U ")" => (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck)
local notation "ar(" A "," t "," f "," e ")" => ((coGrothendieckMapIso e).hom.app η(A) ≫
  (map t).map (schemeStackHomT A (𝟙 A ≫ f)))

set_option backward.isDefEq.respectTransparency false in
/-- Two given chart lifts of a field point admit a common affine refinement
after extending the field, preserving both specified arrows and with ambient
scheme étale over the two-fibre product. -/
theorem regularSpecialization_commonFramePoint {X S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} (hX : IsDeligneMumford X)
    (d c : RelativeConeEmbeddingChart p) (x : X.toSchPseudofunctor.CoGrothendieck)
    (u : x ⟶ d.point) (v : x ⟶ c.point) {F : Type} [Field F]
    (hx : Nonempty (x.base ≅ Spec (.of F))) :
    ∃ (L : Type) (_ : Field L) (y : X.toSchPseudofunctor.CoGrothendieck)
      (_ : Nonempty (y.base ≅ Spec (.of L))) (f : y ⟶ x) (e : RelativeConeEmbeddingChart p)
      (_ : IsAffine e.P) (_ : IsAffine e.U)
      (b : NormalSheafChartChange p coneSchemeMapComp e d)
      (a : NormalSheafChartChange p coneSchemeMapComp e c) (r : y ⟶ e.point),
      let pt := fun (D : RelativeConeEmbeddingChart p)
        (q : NormalSheafChartChange p coneSchemeMapComp e D) =>
        (show e.point ⟶ D.point from
          (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor e.U).map
            ((q.sourceCell.hom.as.app ⟨op e.U⟩).toNatTrans.app ⟨⟨𝟙 e.U⟩⟩) ≫
            (map D.toSource).map (schemeStackHomT e.U (𝟙 e.U ≫ q.ambient.chartMap)))
      r ≫ pt d b = f ≫ u ∧ r ≫ pt c a = f ≫ v ∧
      ∃ chart : StackInGroupoids.Hom (schemeStack e.P)
        (twoFibreProductStack d.toTarget c.toTarget),
        IsRepresentableWith (HoldsViaSome @Etale) chart ∧
        Nonempty (chart ≫ TauCeti.Stack.twoFiberProduct.fst d.toTarget c.toTarget ≅
          schemeStackMap b.ambient.ambientMap) ∧
        Nonempty (chart ≫ TauCeti.Stack.twoFiberProduct.snd d.toTarget c.toTarget ≅
          schemeStackMap a.ambient.ambientMap) := by
  obtain ⟨o,i,j,x',w,h,hi,hj,_,hw,ei,ej⟩ :=
    exists_common_etale_refinement hX d.toSource d.etale c.toSource c.etale u v
  obtain ⟨t,m,n,_,hn,emn,_⟩ := exists_schemePointObject_of_point o
  have hi' : Etale (n ≫ i).base := by
    change Etale (n.base ≫ i.base)
    rwa [hn, Category.id_comp]
  have hj' : Etale (n ≫ j).base := by
    change Etale (n.base ≫ j.base)
    rwa [hn, Category.id_comp]
  obtain ⟨α,hα⟩ := exists_iso_pointArrow_eval t d.toSource (n ≫ i) _ rfl
  obtain ⟨β,hβ⟩ := exists_iso_pointArrow_eval t c.toSource (n ≫ j) _ rfl
  let D : RelativeConeChartLift (p := p) t := ⟨d, (n ≫ i).base, hi', α.symm⟩
  let C : RelativeConeChartLift (p := p) t := ⟨c, (n ≫ j).base, hj', β.symm⟩
  obtain ⟨cover,H⟩ := regularSpecialization_affineRefinementChart D C
  let l := h ≫ m
  obtain ⟨ξ⟩ := hx
  obtain ⟨x₀,-⟩ := Surjective.surj (f := w.base) (ξ.inv default)
  let : Scheme.JointlySurjective Scheme.etalePrecoverage := by
    unfold Scheme.etalePrecoverage
    infer_instance
  obtain ⟨idx,z,hz⟩ := cover.exists_eq (l.base x₀)
  let s := cover.f idx
  obtain ⟨z₀,-,-⟩ := Scheme.Pullback.exists_preimage_pullback (f := l.base) (g := s) x₀ z hz.symm
  let P := pullback l.base s
  let K := P.residueField z₀
  let φ := P.fromSpecResidueField z₀
  let g := φ ≫ pullback.fst l.base s
  let y : X.toSchPseudofunctor.CoGrothendieck :=
    ⟨Spec K, (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x'.fiber⟩
  let k : y ⟶ x' := ⟨g, 𝟙 _⟩
  obtain ⟨q,_,hq⟩ := StackBigFlatSite.factor_over _ X.isGroupoid (k ≫ l) (evalArrow t s)
    (φ ≫ pullback.snd l.base s) (by
      rw [evalArrow_base, Category.assoc, ← pullback.condition, ← Category.assoc]
      rfl)
  obtain ⟨hs,e,_,_,b,a,hb,ha,hP,hU,_,_,pb,pa,chart⟩ := H idx
  let r : y ⟶ e.chart.point := q ≫ ar(cover.X idx,e.chart.toSource,e.map,e.overSource.symm)
  refine ⟨K, inferInstance, y, ⟨Iso.refl _⟩, k ≫ w, e.chart,hP,hU,b,a,r,?_⟩
  intro pt
  refine ⟨?_,?_,chart⟩
  · have hh := regularSpecialization_frameProjection D s hs e b hb pb
    have hd : ar(o.base,D.chart.toSource,D.map,D.overSource.symm) = n ≫ i := by
      rw [regularSpecialization_frameEval]
      exact hα
    unfold r
    rw [Category.assoc]
    rw [coGrothendieckMapIso_hom_app b.sourceCell] at hh
    erw [hh, hd, ← Category.assoc, hq]
    unfold l
    rw [Category.assoc, Category.assoc, ← Category.assoc m, emn, Category.id_comp, ei, Category.assoc]
  · have hh := regularSpecialization_frameProjection C s hs e a ha pa
    have hc : ar(o.base,C.chart.toSource,C.map,C.overSource.symm) = n ≫ j := by
      rw [regularSpecialization_frameEval]
      exact hβ
    unfold r
    rw [Category.assoc]
    rw [coGrothendieckMapIso_hom_app a.sourceCell] at hh
    erw [hh, hc, ← Category.assoc, hq]
    unfold l
    rw [Category.assoc, Category.assoc, ← Category.assoc m, emn, Category.id_comp, ej, Category.assoc]
end HodgeAtoms.Stack
