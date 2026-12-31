module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.flat_tensor_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_row_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.resolved_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.tensor_localization_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.ringedToposUnitSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_flat_pullback_delta
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open TauCeti.SheafOfModules (ringCatSheaf)
universe w
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

@[blueprint "HodgeAtoms.Stack.dmTraceKernel_singleTensor_pullback"]
theorem dmTraceKernel_singleTensor_pullback
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (g : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    {V N : SheafOfModules.{w} (ringCatSheaf R)}
    {V' N' : SheafOfModules.{w} (ringCatSheaf S)}
    (hV : _root_.Flat R V) (hV' : _root_.Flat S V')
    (a : (modulePullback R S g).obj V ⟶ V')
    (b : (modulePullback R S g).obj N ⟶ N') (n : ℤ) :
    let A := SheafOfModules.{w} (ringCatSheaf R)
    let B := SheafOfModules.{w} (ringCatSheaf S)
    letI := TauCeti.SheafOfModules.monoidalPreadditive R
    letI := TauCeti.SheafOfModules.monoidalPreadditive S
    letI := derived_monoidal_structure R
    letI := derived_monoidal_structure S
    letI := moduleDirectImageLaxMonoidal R S g
    letI := modulePullbackMonoidal R S g
    letI : (ringedToposTotalLeftPullback R S g).Monoidal :=
      (pullback_symmetric_monoidal R S g).toMonoidal
    let L := ringedToposTotalLeftPullback R S g
    let F := modulePullback R S g
    let e := (flatSingleTensorComparison R V hV n).choose_spec.choose
    let f := (flatSingleTensorComparison S V' hV' n).choose_spec.choose
    L.map (e.hom.app N) ≫ ringedToposSinglePullbackComparison g n (V ⊗ N) ≫
        (DerivedCategory.singleFunctor B n).map (δ F V N ≫ (a ⊗ₘ b)) =
      δ L ((DerivedCategory.singleFunctor A 0).obj V) ((DerivedCategory.singleFunctor A n).obj N) ≫
        ((ringedToposSinglePullbackComparison g 0 V ≫ (DerivedCategory.singleFunctor B 0).map a) ⊗ₘ
          (ringedToposSinglePullbackComparison g n N ≫ (DerivedCategory.singleFunctor B n).map b)) ≫
        f.hom.app N' := by
  intro A B
  letI := TauCeti.SheafOfModules.monoidalPreadditive R
  letI := TauCeti.SheafOfModules.monoidalPreadditive S
  letI := derived_monoidal_structure R
  letI := derived_monoidal_structure S
  letI := moduleDirectImageLaxMonoidal R S g
  letI := modulePullbackMonoidal R S g
  letI : (ringedToposTotalLeftPullback R S g).Monoidal :=
    (pullback_symmetric_monoidal R S g).toMonoidal
  intro L F e f
  letI : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso R S g).choose
  letI : F.IsLeftAdjoint := (modulePullbackDirectImageAdjunction R S g).isLeftAdjoint
  letI := (SchemeFlatCochain.sourceData R).monoidal
  letI := (SchemeFlatCochain.sourceData S).monoidal
  let c := ComplexShape.up ℤ
  let P := F.mapHomologicalComplex c
  let Q := DerivedCategory.Q (C := A)
  let T := DerivedCategory.Q (C := B)
  let G := flatKFlatCochainPullback R S g
  let X := (CochainComplex.singleFunctor A 0).obj V
  let Y := (CochainComplex.singleFunctor A n).obj N
  obtain ⟨u⟩ := (FlatKResolution.exists R).1 Y
  haveI := u.quasi_iso
  let Pc := (SchemeFlatCochain.sourceData R).flatKFlat
  let x : Pc.FullSubcategory := ⟨X, (flatSingleTensorComparison R V hV n).choose⟩
  let y : Pc.FullSubcategory := ⟨u.P, u.kFlat, u.flat_terms⟩
  let a' := (HomologicalComplex.singleMapHomologicalComplex F c 0).hom.app V ≫
    (CochainComplex.singleFunctor B 0).map a
  let b' := (HomologicalComplex.singleMapHomologicalComplex F c n).hom.app N ≫
    (CochainComplex.singleFunctor B n).map b
  let d' := (HomologicalComplex.singleMapHomologicalComplex F c n).hom.app (V ⊗ N) ≫
    (CochainComplex.singleFunctor B n).map (δ F V N ≫ (a ⊗ₘ b))
  let r := (((curriedTensor A).mapBifunctorSingleRowZeroNatIso V).app Y ≪≫
    (HomologicalComplex.singleMapHomologicalComplex (tensorLeft V) c n).app N).hom
  let s := (((curriedTensor B).mapBifunctorSingleRowZeroNatIso V').app
    ((CochainComplex.singleFunctor B n).obj N') ≪≫
    (HomologicalComplex.singleMapHomologicalComplex (tensorLeft V') c n).app N').hom
  have h := dmTraceKernel_tensor_localization_square Q T P L
    (ringedToposPullbackCochainComparison R S g) (𝟙 X) u.toK a' b' d' r s
    (e.hom.app N) (f.hom.app N')
    (ringedSiteDerivedFlatTensorIso R x.obj y.obj x.property y.property).hom
    (ringedSiteDerivedFlatTensorIso S (G.obj x).obj (G.obj y).obj
      (G.obj x).property (G.obj y).property).hom
    (dmTraceKernel_resolved_tensor R V hV n N X u.P x.property y.property (𝟙 X) u.toK)
    (dmTraceKernel_resolved_tensor S V' hV' n N' (G.obj x).obj (G.obj y).obj
      (G.obj x).property (G.obj y).property (P.map (𝟙 X) ≫ a') (P.map u.toK ≫ b'))
    (dmTraceKernel_singleRow_pullback R S F a b n)
    (by
      have hk := dmTraceKernel_flat_tensor_pullback R S g x y
      have hd := flatKFlatCochainPullback_δ_hom R S g x y
      exact hk.trans (congrArg (fun t => L.map
        (ringedSiteDerivedFlatTensorIso R x.obj y.obj x.property y.property).hom ≫
        (ringedToposPullbackCochainComparison R S g).app (X ⊗ u.P) ≫ T.map t) hd))
  dsimp only [a', b', d', T] at h
  rw [ringedToposSinglePullbackComparison_eq_comp R S g n (V ⊗ N),
    ringedToposSinglePullbackComparison_eq_comp R S g 0 V,
    ringedToposSinglePullbackComparison_eq_comp R S g n N]
  simp only [Category.assoc, CategoryTheory.Functor.map_comp] at h ⊢
  exact h

end HodgeAtoms.Stack
