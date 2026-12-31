module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat.base_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_section_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.flat_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.counit_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.flat_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.section_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chartSlice_lift_affine
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalClosed
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack
section
universe w t s
variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
  {E : Type t} [Category.{s} E] (p : E ⥤ C) (q : E ⥤ D)
  {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
  {v : Sheaf.RingedToposMorphism R T}
  (d : v.geometric.R ⋙ sheafToPresheaf J (Type w) ⋙
      (Functor.whiskeringLeft _ _ _).obj p.op ≅
    sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
  (W : E)
  [HasWeakSheafify (J.over (p.obj W)) (Type w)]
  [HasWeakSheafify (K.over (q.obj W)) (Type w)]
  [HasWeakSheafify (J.over (p.obj W)) AddCommGrpCat.{w}]
  [HasWeakSheafify (K.over (q.obj W)) AddCommGrpCat.{w}]
  [(J.over (p.obj W)).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(K.over (q.obj W)).WEqualsLocallyBijective AddCommGrpCat.{w}]

set_option backward.isDefEq.respectTransparency false in
/-- A point of the inverse image of a chart representable factors on sections
through the universal point, which has surjective scalar map. -/
theorem chartSlice_scalar_surjective
    (dat : ChartSliceData R T v (p.obj W) (q.obj W)
      (geometricChartComparison p q v.geometric d W))
    (hβ : IsIso ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
      v.geometric).homEquiv R T v.structureMap))
    {A : E} (f : A ⟶ W) (U : Over (q.obj W))
    (x : (dat.vA.geometric.L.obj ((presheafToSheaf (J.over (p.obj W)) (Type w)).obj
      (yoneda.obj (Over.mk (p.map f))))).obj.obj (op U))
    (hB : Presheaf.IsSheaf (K.over (q.obj W)) (yoneda.obj (Over.mk (q.map f)))) :
    ∃ (g : U ⟶ Over.mk (q.map f))
      (z : (dat.vA.geometric.L.obj ((presheafToSheaf (J.over (p.obj W)) (Type w)).obj
        (yoneda.obj (Over.mk (p.map f))))).obj.obj (op (Over.mk (q.map f)))),
      Function.Surjective (cotangentPulledBackRingSections dat.vA.geometric dat.vA.structureMap z) ∧
      ∀ (F : Sheaf (K.over (q.obj W)) (Type w)),
        Function.Bijective (evaluateDirectImageSection (F := F) dat.vA.geometric z) ∧
        ∀ a : (dat.vA.geometric.R.obj F).obj.obj (op (Over.mk (p.map f))),
          evaluateDirectImageSection dat.vA.geometric x a =
            F.obj.map g.op (evaluateDirectImageSection dat.vA.geometric z a) := by
  obtain ⟨σ, _, hσ⟩ := exists_sliceSectionIso p q d W dat
  obtain ⟨z, hz⟩ := sectionIso_universalPoint dat.vA.geometric _ _ (σ f)
  obtain ⟨g, hg⟩ := evaluateDirectImageSection_of_sectionIso dat.vA.geometric _ U _ x hB (σ f)
  refine ⟨g, z, ?_, ?_⟩
  · intro y
    let d₀ := (d.app ((sheafCompose K (forget CommRingCat.{w})).obj T)).app (op A)
    let β := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
      v.geometric).homEquiv R T v.structureMap
    have : IsIso β := hβ
    let β₀ := ((sheafToPresheaf J CommRingCat.{w}).mapIso (asIso β)).app (op (p.obj A))
    obtain ⟨b, hb⟩ := d₀.toEquiv.surjective y
    obtain ⟨a, ha⟩ := ((forget CommRingCat.{w}).mapIso β₀).toEquiv.surjective b
    refine ⟨a, ?_⟩
    rw [← evaluateDirectImageSection_ring, hz, hσ]
    exact (congrArg d₀.toEquiv ha).trans hb
  · intro G
    constructor
    · rw [show evaluateDirectImageSection (F := G) dat.vA.geometric z = (σ f).hom.app G from
        funext (hz G)]
      exact ((σ f).app G).toEquiv.bijective
    · intro a
      rw [hg, hz]

end

set_option backward.isDefEq.respectTransparency false in
theorem chartCounit_isIso_of_quasicoherent
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (structureSheafCommRing (sliceExtension F))
      site.structureSheafAsSmall.{0, 1, 1})
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hX v) :
    let X := sliceExtension F
    let R := structureSheafCommRing.{0} X
    let T := site.structureSheafAsSmall.{0, 1, 1}
    let Charts := InducedCategory (AlgebraicSpaceEtaleObject X)
      (fun Z : SchemeChartEtaleObjectData X => Z.object)
    let q : Charts ⥤ AsSmall.{1} F.CoGrothendieck := schemeChartToBigFlat F ⋙ AsSmall.up
    let p : Charts ⥤ AlgebraicSpaceEtaleObject X := inducedFunctor _
    let b := q ⋙ (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    ∀
      (d : v.geometric.R ⋙ sheafToPresheaf (etaleTopology X) (Type 1) ⋙
          (Functor.whiskeringLeft _ _ _).obj p.op ≅
        sheafToPresheaf _ (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
      (Z : Charts)
      (dat : ChartSliceData R T v (p.obj Z) (q.obj Z)
        (geometricChartComparison p q v.geometric d Z))
      (M : QuasicoherentSheaf (b.obj Z).left),
      IsIso ((Sheaf.modulePullbackDirectImageCounit (R.over (p.obj Z)) (T.over (q.obj Z))
        dat.vA).app ((flatSlice_vectorModuleRealization F site (q.obj Z)).choose_spec.choose.obj M)) := by
  intro X R T Charts q p b d Z dat M
  have : ∀ U : Over S, IsGroupoid (F.obj ⟨op U⟩) := fun U => hF (op U)
  have : HasPullbacks (AlgebraicSpaceEtaleObject X) := etaleSite_hasPullbacks X
  have : HasBinaryProducts (Over (p.obj Z)) := hasBinaryProducts_of_hasTerminal_and_pullbacks _
  let Y := q.obj Z
  let good (B : Over Y) := IsAffine (AsSmall.down.obj B.left).base.left
  apply isIso_modulePullbackDirectImageCounit_of_points dat.vA _ good
    (flatSlice_affine_cover F site Y) (flatSlice_section_lifts F site Y M)
  intro U W x
  obtain ⟨H, hH, step⟩ := chartSlice_lift_affine dat.vA.geometric x
  refine ⟨H, hH, ?_⟩
  intro U' k hk
  obtain ⟨W', i, ⟨A, hA, ⟨e⟩⟩, x', hx⟩ := step k hk
  refine ⟨W', i, x', hx, ?_⟩
  let D : SchemeChartEtaleObjectData X := ⟨W'.left, A, e⟩
  let f : (show Charts from D) ⟶ Z := InducedCategory.homMk W'.hom
  let B : Over Y := Over.mk (q.map f)
  have hβ := chartComparison_beta_iso_of_canonical F hF hStk site hX v hv
  obtain ⟨g, z, hs, hz⟩ := chartSlice_scalar_surjective p q d Z dat hβ f U' x'
    (flatSlice_yoneda_isSheaf F site Y B)
  refine ⟨B, g, z, ?_, hs, hz⟩
  obtain ⟨hscheme, _⟩ := schemeChartToBigFlat_base_map F
  have he : (AsSmall.down.obj B.left).base.left = A := hscheme D
  change IsAffine (AsSmall.down.obj B.left).base.left
  exact he.symm ▸ hA

end HodgeAtoms.Stack
