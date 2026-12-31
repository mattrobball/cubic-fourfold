module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_counit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_projection_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartSliceRepresentableComparison.api

public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace HodgeAtoms.Stack
universe w

/-- Every specified presentation of restriction to a slice carries the
tautological section of the restricted sheafified representable. -/
theorem exists_tautologicalSliceSection
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [HasSheafify J (Type w)] (R : Sheaf J CommRingCat.{w}) (U : C)
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (e : r.geometric.L ≅ J.overPullback (Type w) U) :
    ∃ t : ⊤_ (Sheaf (J.over U) (Type w)) ⟶
        r.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)),
      ∀ (B : Over U) x, ((t ≫ e.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app (op B)) x =
        ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op B.left) B.hom := by
  obtain ⟨r', e', t, _, ht, _⟩ := sliceProjectionRingedMorphism R U
  refine ⟨(t ≫ e'.hom.app _) ≫ e.inv.app _, ?_⟩
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  exact ht

set_option backward.isDefEq.respectTransparency false in
/-- The representable comparison on a single isomorphic test over the
source chart already forces compatibility of the two tautological sections. -/
theorem chartSliceSection_of_representable
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J (Type w)] [HasSheafify K (Type w)]
    {U : C} {V : D}
    [HasWeakSheafify (J.over U) (Type w)] [HasWeakSheafify (K.over V) (Type w)]
    {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
    {v : Sheaf.RingedToposMorphism R T}
    {chartMap : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V)}
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (rEt : Sheaf.RingedToposMorphism R (R.over U))
    (rFl : Sheaf.RingedToposMorphism T (T.over V))
    (vA : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    (square : Sheaf.RingedToposMorphism.Iso (rEt.comp vA) (v.comp rFl))
    (eEt : rEt.geometric.L ≅ J.overPullback (Type w) U)
    (eFl : rFl.geometric.L ≅ K.overPullback (Type w) V)
    (B : Over U) (W : Over V) (hB : IsIso B.hom)
    (absolute : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj B.left)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj W.left))
    (hnat : v.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map B.hom)) ≫
        chartMap = absolute ≫ (presheafToSheaf K (Type w)).map (yoneda.map W.hom))
    (relative : vA.geometric.L.obj
        ((presheafToSheaf (J.over U) (Type w)).obj (yoneda.obj B)) ≅
        (presheafToSheaf (K.over V) (Type w)).obj (yoneda.obj W))
    (hc : isChartSliceRepresentableComparison U V B W R T v rEt rFl vA square
        eEt eFl absolute relative) :
    ∃ (tEt : ⊤_ (Sheaf (J.over U) (Type w)) ⟶
        rEt.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
      (tFl : ⊤_ (Sheaf (K.over V) (Type w)) ⟶
        rFl.geometric.L.obj ((presheafToSheaf K (Type w)).obj (yoneda.obj V))),
      (∀ (B : Over U) x,
        ((tEt ≫ eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app (op B)) x =
        ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op B.left) B.hom) ∧
      (∀ (B : Over V) x,
        ((tFl ≫ eFl.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V))).hom.app (op B)) x =
        ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj V)).app (op B.left) B.hom) ∧
      vA.geometric.L.map tEt ≫
        square.toGeometricIso.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
        rFl.geometric.L.map chartMap = terminal.from _ ≫ tFl := by
  obtain ⟨tEt, he⟩ := exists_tautologicalSliceSection R U rEt eEt
  obtain ⟨tFl, hf⟩ := exists_tautologicalSliceSection T V rFl eFl
  refine ⟨tEt, tFl, he, hf, ?_⟩
  have pb := chartSliceYonedaProjection_isPullback J B _ he
  have pf := chartSliceYonedaProjection_isPullback K W _ hf
  have hi := pb.isIso_snd_of_isIso (by infer_instance)
  let f := (presheafToSheaf J (Type w)).map (yoneda.map B.hom)
  let g := (presheafToSheaf K (Type w)).map (yoneda.map W.hom)
  have hE : terminal.from ((presheafToSheaf (J.over U) (Type w)).obj (yoneda.obj B)) ≫ tEt =
      chartSliceYonedaProjection J B ≫ eEt.inv.app _ ≫ rEt.geometric.L.map f := by
    rw [← eEt.inv.naturality, ← Category.assoc, pb.w, Category.assoc, Category.assoc,
      Iso.hom_inv_id_app, Category.comp_id]
  have hF : chartSliceYonedaProjection K W ≫ eFl.inv.app _ ≫ rFl.geometric.L.map g =
      terminal.from _ ≫ tFl := by
    rw [← eFl.inv.naturality, ← Category.assoc, pf.w, Category.assoc, Category.assoc,
      Iso.hom_inv_id_app, Category.comp_id]
  have hn : vA.geometric.L.map (rEt.geometric.L.map f) ≫
        square.toGeometricIso.alpha.hom.app _ =
      square.toGeometricIso.alpha.hom.app _ ≫ rFl.geometric.L.map (v.geometric.L.map f) :=
    square.toGeometricIso.alpha.hom.naturality f
  rw [isChartSliceRepresentableComparison_iff] at hc
  have hc' := congrArg (fun k => k ≫ eFl.inv.app _) hc.w
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    Iso.hom_inv_id_app, Category.comp_id] at hc'
  apply (cancel_epi (vA.geometric.L.map (terminal.from
    ((presheafToSheaf (J.over U) (Type w)).obj (yoneda.obj B))))).mp
  rw [← Category.assoc, ← Functor.map_comp, hE, ← Category.assoc (chartSliceYonedaProjection J B), Functor.map_comp,
    Category.assoc, ← Category.assoc (vA.geometric.L.map (rEt.geometric.L.map f)), hn,
    Category.assoc, ← Functor.map_comp, hnat, rFl.geometric.L.map_comp absolute]
  have hh := congrArg (fun k => k ≫ rFl.geometric.L.map g) hc'
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc] at hh
  rw [← hh, hF, ← Category.assoc, ← Category.assoc (vA.geometric.L.map _)]
  exact congrArg (fun k => k ≫ tFl) (terminal.hom_ext _ _)

end HodgeAtoms.Stack
