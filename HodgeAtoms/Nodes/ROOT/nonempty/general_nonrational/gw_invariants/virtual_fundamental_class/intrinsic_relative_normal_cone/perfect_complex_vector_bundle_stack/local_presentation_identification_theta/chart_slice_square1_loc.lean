module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_transition_morphisms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_slice_module_restriction_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data_public.ChartSliceData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1_helpers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.proj_derived_iso_is_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_iso_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_slice_dual_comparison_is_iso
import StacksFrontier.Algebra.Homology.InternalHomComplex

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

universe w

set_option backward.isDefEq.respectTransparency false in
/-- Square 1 in `loc`: compatibility of `chartSliceAlphaLoc` and
`chartSliceDeltaLoc` with `derivedSliceModuleRestrictionComp` for any chart
morphism with pasting coherence. Step of
`local_presentation_identification_theta`. -/
@[blueprint "chart_slice_square1_loc"]
theorem chartSlice_square1_loc
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J (Type w)] [HasSheafify K (Type w)]
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (v : Sheaf.RingedToposMorphism R T)
    {U U' : C} {V V' : D} (a : U' ⟶ U) (b : V' ⟶ V)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U').HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V').HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify (K.over V) AddCommGrpCat.{w}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify (K.over V') AddCommGrpCat.{w}]
    [(K.over V').WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U')))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V')))]
    {chartMap : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V)}
    {chartMap' : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U')) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V')}
    (dat : ChartSliceData R T v U V chartMap)
    (dat' : ChartSliceData R T v U' V' chartMap')
    (sq : Sheaf.RingedToposMorphism.Iso
      ((sliceMapRingedMorphism R a).comp dat'.vA)
      (dat.vA.comp (sliceMapRingedMorphism T b)))
    (hPaste :
      let gEt := sliceMapRingedMorphism R a
      let gFl := sliceMapRingedMorphism T b
      let projEt := sliceProjTwoIso R a dat.rEt dat'.rEt dat.eEt dat'.eEt dat.hStructEt dat'.hStructEt
      let projFl := sliceProjTwoIso T b dat.rFl dat'.rFl dat.eFl dat'.eFl dat.hStructFl dat'.hStructFl
      Functor.isoWhiskerLeft dat.rEt.geometric.L sq.toGeometricIso.alpha =
        (Functor.associator dat.rEt.geometric.L gEt.geometric.L dat'.vA.geometric.L).symm ≪≫
          Functor.isoWhiskerRight projEt.toGeometricIso.alpha dat'.vA.geometric.L ≪≫
          dat'.square.toGeometricIso.alpha ≪≫
          Functor.isoWhiskerLeft v.geometric.L projFl.toGeometricIso.alpha.symm ≪≫
          (Functor.associator v.geometric.L dat.rFl.geometric.L gFl.geometric.L).symm ≪≫
          Functor.isoWhiskerRight dat.square.toGeometricIso.alpha.symm gFl.geometric.L ≪≫
          Functor.associator dat.rEt.geometric.L dat.vA.geometric.L gFl.geometric.L)
    (E : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))) :
    letI := derived_monoidal_structure T
    letI := (derivedSheafMonoidalClosed T).some
    letI := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
    letI := (sliceModuleRestriction_exact (ringCatSheaf R) U').1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf R) U').1.2
    letI := (sliceModuleRestriction_exact (ringCatSheaf R) U).2 a |>.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf R) U).2 a |>.2
    letI := (sliceModuleRestriction_exact (ringCatSheaf T) V).1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
    letI := (sliceModuleRestriction_exact (ringCatSheaf T) V').1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf T) V').1.2
    letI := (sliceModuleRestriction_exact (ringCatSheaf T) V).2 b |>.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf T) V).2 b |>.2
    letI : (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).Additive :=
      { map_add := by intros; rfl }
    letI : (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U').Additive :=
      { map_add := by intros; rfl }
    letI : (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).Additive :=
      { map_add := by intros; rfl }
    letI : (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V').Additive :=
      { map_add := by intros; rfl }
    letI : (SheafOfModules.overMap.{w} (ringCatSheaf R) a).Additive :=
      { map_add := by intros; rfl }
    letI : (SheafOfModules.overMap.{w} (ringCatSheaf T) b).Additive :=
      { map_add := by intros; rfl }
    letI : HasDerivedCategory.{w} (SheafOfModules.{w} ((ringCatSheaf R).over U)) :=
      inferInstanceAs (HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U))))
    letI : HasDerivedCategory.{w} (SheafOfModules.{w} ((ringCatSheaf R).over U')) :=
      inferInstanceAs (HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U'))))
    letI : HasDerivedCategory.{w} (SheafOfModules.{w} ((ringCatSheaf T).over V)) :=
      inferInstanceAs (HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))))
    letI : HasDerivedCategory.{w} (SheafOfModules.{w} ((ringCatSheaf T).over V')) :=
      inferInstanceAs (HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V'))))
    let α := chartSliceAlphaLoc R T v U V dat.rEt dat.rFl dat.vA dat.square dat.eEt dat.eFl
      dat.hStructEt dat.hStructFl
    let α' := chartSliceAlphaLoc R T v U' V' dat'.rEt dat'.rFl dat'.vA dat'.square dat'.eEt
      dat'.eFl dat'.hStructEt dat'.hStructFl
    let δ := chartSliceDeltaLoc a b R T dat.vA dat'.vA sq
    let Dglob := (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙
      (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    (derivedSliceModuleRestrictionComp (ringCatSheaf T) b).inv.app (Dglob.obj (op E)) ≫
        (SheafOfModules.overMap.{w} (ringCatSheaf T) b).mapDerivedCategory.map (α.hom.app (op E)) ≫
        δ.hom.app (op (((SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory).obj E)) =
      α'.hom.app (op E) ≫
        (chartDslice (R.over U') (T.over V') dat'.vA).map
          ((derivedSliceModuleRestrictionComp (ringCatSheaf R) a).hom.app E).op := by
  repeat' intro
  rename_i hAlpha hAlpha' hDelta hDglob
  letI := derived_monoidal_structure T
  letI := derived_symmetric_monoidal_tensor T
  letI : MonoidalClosed (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T))) :=
    (derivedSheafMonoidalClosed T).some
  letI := derived_monoidal_structure (T.over V)
  letI := derived_monoidal_structure (T.over V')
  letI := derived_symmetric_monoidal_tensor (T.over V)
  letI := derived_symmetric_monoidal_tensor (T.over V')
  letI : MonoidalClosed
      (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V)))) :=
    (derivedSheafMonoidalClosed (T.over V)).some
  letI : MonoidalClosed
      (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V')))) :=
    (derivedSheafMonoidalClosed (T.over V')).some
  letI : (Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl).Monoidal :=
    (Sheaf.pullback_symmetric_monoidal T (T.over V) dat.rFl).toMonoidal
  letI : (Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl).LaxMonoidal :=
    (Sheaf.pullback_symmetric_monoidal T (T.over V) dat.rFl).toLaxMonoidal
  letI : (Sheaf.ringedToposTotalLeftPullback T (T.over V') dat'.rFl).Monoidal :=
    (Sheaf.pullback_symmetric_monoidal T (T.over V') dat'.rFl).toMonoidal
  letI : (Sheaf.ringedToposTotalLeftPullback T (T.over V') dat'.rFl).LaxMonoidal :=
    (Sheaf.pullback_symmetric_monoidal T (T.over V') dat'.rFl).toLaxMonoidal
  letI : (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V')
      (sliceMapRingedMorphism T b)).Monoidal :=
    (Sheaf.pullback_symmetric_monoidal (T.over V) (T.over V')
      (sliceMapRingedMorphism T b)).toMonoidal
  letI : (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V')
      (sliceMapRingedMorphism T b)).LaxMonoidal :=
    (Sheaf.pullback_symmetric_monoidal (T.over V) (T.over V')
      (sliceMapRingedMorphism T b)).toLaxMonoidal
  letI := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
  letI := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
  letI := (sliceModuleRestriction_exact (ringCatSheaf R) U').1.1
  letI := (sliceModuleRestriction_exact (ringCatSheaf R) U').1.2
  letI := (sliceModuleRestriction_exact (ringCatSheaf R) U).2 a |>.1
  letI := (sliceModuleRestriction_exact (ringCatSheaf R) U).2 a |>.2
  letI := (sliceModuleRestriction_exact (ringCatSheaf T) V).1.1
  letI := (sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
  letI := (sliceModuleRestriction_exact (ringCatSheaf T) V').1.1
  letI := (sliceModuleRestriction_exact (ringCatSheaf T) V').1.2
  letI := (sliceModuleRestriction_exact (ringCatSheaf T) V).2 b |>.1
  letI := (sliceModuleRestriction_exact (ringCatSheaf T) V).2 b |>.2
  letI : (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).Additive :=
    { map_add := by intros; rfl }
  letI : (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U').Additive :=
    { map_add := by intros; rfl }
  letI : (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).Additive :=
    { map_add := by intros; rfl }
  letI : (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V').Additive :=
    { map_add := by intros; rfl }
  letI : (SheafOfModules.overMap.{w} (ringCatSheaf R) a).Additive :=
    { map_add := by intros; rfl }
  letI : (SheafOfModules.overMap.{w} (ringCatSheaf T) b).Additive :=
    { map_add := by intros; rfl }
  letI : HasDerivedCategory.{w} (SheafOfModules.{w} ((ringCatSheaf R).over U)) :=
    inferInstanceAs (HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U))))
  letI : HasDerivedCategory.{w} (SheafOfModules.{w} ((ringCatSheaf R).over U')) :=
    inferInstanceAs (HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U'))))
  letI : HasDerivedCategory.{w} (SheafOfModules.{w} ((ringCatSheaf T).over V)) :=
    inferInstanceAs (HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))))
  letI : HasDerivedCategory.{w} (SheafOfModules.{w} ((ringCatSheaf T).over V')) :=
    inferInstanceAs (HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V'))))
  -- Expand the named isomorphisms in explicit `ihom` and `pre` form.
  rw [chartSliceAlphaLoc_hom_app, chartSliceAlphaLoc_hom_app, chartSliceDeltaLoc_hom_app]
  simp only [chartDslice, Functor.comp_obj, Functor.comp_map, Functor.flip_obj_obj,
    Functor.flip_obj_map, Functor.flip_map_app, Functor.op_map, MonoidalClosed.internalHom_obj,
    MonoidalClosed.internalHom_map, Quiver.Hom.unop_op]
  simp only [Category.assoc]
  set aFl := totalLeftPullback_exactIso T (T.over V) dat.rFl
    (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)
    (sliceProj_modulePullbackIso T V dat.rFl dat.eFl dat.hStructFl) with haFl
  set aFl' := totalLeftPullback_exactIso T (T.over V') dat'.rFl
    (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V')
    (sliceProj_modulePullbackIso T V' dat'.rFl dat'.eFl dat'.hStructFl) with haFl'
  set aEt := totalLeftPullback_exactIso R (R.over U) dat.rEt
    (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)
    (sliceProj_modulePullbackIso R U dat.rEt dat.eEt dat.hStructEt) with haEt
  set aEt' := totalLeftPullback_exactIso R (R.over U') dat'.rEt
    (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U')
    (sliceProj_modulePullbackIso R U' dat'.rEt dat'.eEt dat'.hStructEt) with haEt'
  set aGFl := totalLeftPullback_exactIso (T.over V) (T.over V')
    (sliceMapRingedMorphism T b) (SheafOfModules.overMap.{w} (ringCatSheaf T) b)
    (sliceMapRingedMorphism_modulePullbackIso T b) with haGFl
  set aGEt := totalLeftPullback_exactIso (R.over U) (R.over U')
    (sliceMapRingedMorphism R a) (SheafOfModules.overMap.{w} (ringCatSheaf R) a)
    (sliceMapRingedMorphism_modulePullbackIso R a) with haGEt
  set b1 := ringedToposDerivedPullbackSquareIso dat.rEt dat.rFl v dat.vA dat.square with hb1
  set qb1 : (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) dat.vA).obj ((Sheaf.ringedToposTotalLeftPullback R (R.over U) dat.rEt).obj E) ⟶ (Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl).obj ((Sheaf.ringedToposTotalLeftPullback R T v).obj E) := b1.inv.app E with hqb1
  set b1' := ringedToposDerivedPullbackSquareIso dat'.rEt dat'.rFl v dat'.vA dat'.square with hb1'
  set bSq := ringedToposDerivedPullbackSquareIso (sliceMapRingedMorphism R a)
    (sliceMapRingedMorphism T b) dat.vA dat'.vA sq with hbSq
  set cFl := derivedSliceModuleRestrictionComp (ringCatSheaf T) b with hcFl
  set cEt := derivedSliceModuleRestrictionComp (ringCatSheaf R) a with hcEt
  set projFlD := projDerivedIso dat.rFl (sliceMapRingedMorphism T b) dat'.rFl
    (sliceProjTwoIso T b dat.rFl dat'.rFl dat.eFl dat'.eFl dat.hStructFl dat'.hStructFl)
    with hprojFlD
  -- split the outer map of the chart comparison
  rw [Functor.map_comp_assoc, Functor.map_comp_assoc, Functor.map_comp_assoc]
  -- move `aGFl.inv` left across the comparison factors
  erw [NatTrans.naturality_assoc aGFl.inv
    ((MonoidalClosed.pre ((Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) dat.vA).map (aEt.inv.app E))).app
      (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V))))))]
  erw [NatTrans.naturality_assoc aGFl.inv
    ((MonoidalClosed.pre (qb1)).app
      (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V))))))]
  erw [NatTrans.naturality_assoc aGFl.inv
    (monoidalInternalDualComparison
      (Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl)
      ((Sheaf.ringedToposTotalLeftPullback R T v).obj E))]
  rw [NatTrans.naturality_assoc aGFl.inv (aFl.inv.app ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T))))))]
  -- combine the two restricted map terms
  have hcombine : ∀ {Z : DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V')))}
      (h : (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b)).obj ((ihom ((Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) dat.vA).obj ((SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory.obj E))).obj
        (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V)))))) ⟶ Z),
      (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b)).map ((MonoidalClosed.pre (qb1)).app
          (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V)))))) ≫
        (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b)).map ((MonoidalClosed.pre ((Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) dat.vA).map (aEt.inv.app E))).app
          (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V)))))) ≫ h =
      (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b)).map ((MonoidalClosed.pre
          ((Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) dat.vA).map (aEt.inv.app E) ≫ qb1)).app
          (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V)))))) ≫ h := by
    intro Z h
    rw [← Category.assoc, ← Functor.map_comp, Stacks.CategoryTheory.MonoidalClosed.pre_app_comp]
  rw [hcombine]
  -- naturality of the dual comparison along `(Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b))`
  haveI hReflG : NatTrans.IsMonoidal
      (Iso.refl (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V')
        (sliceMapRingedMorphism T b))).hom := by
    change NatTrans.IsMonoidal (𝟙 _)
    infer_instance
  have hdual_nat := (HodgeAtoms.monoidalInternalDualCoherence
      (F := (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b))) (G := (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b)))
      (H := 𝟭 (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V')))))
      (P := (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) dat.vA).obj ((SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory.obj E)) (Q := (Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl).obj ((Sheaf.ringedToposTotalLeftPullback R T v).obj E))
      (f := (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) dat.vA).map (aEt.inv.app E) ≫ qb1)
      (a := Iso.refl (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b)))).1
  have hdual_chain : ∀ {Z : DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V')))}
      (h : (ihom ((Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b)).obj ((Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) dat.vA).obj ((SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory.obj E)))).obj
        (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V'))))) ⟶ Z),
      (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b)).map ((MonoidalClosed.pre
          ((Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) dat.vA).map (aEt.inv.app E) ≫ qb1)).app
          (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V)))))) ≫
        monoidalInternalDualComparison (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b)) ((Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) dat.vA).obj ((SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory.obj E)) ≫ h =
      monoidalInternalDualComparison (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b)) ((Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl).obj ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)) ≫
        (MonoidalClosed.pre
          ((Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b)).map ((Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) dat.vA).map (aEt.inv.app E) ≫ qb1))).app
          (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V'))))) ≫ h := by
    intro Z h
    rw [← Category.assoc, hdual_nat, Category.assoc]
  rw [hdual_chain]
  -- composition coherence of the dual comparison
  haveI hReflFl : NatTrans.IsMonoidal
      (Iso.refl (Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl)).hom := by
    change NatTrans.IsMonoidal (𝟙 _)
    infer_instance
  have hcomp_eq := (HodgeAtoms.monoidalInternalDualCoherence
      (F := (Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl)) (G := (Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl)) (H := (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b)))
      (P := (Sheaf.ringedToposTotalLeftPullback R T v).obj E) (Q := (Sheaf.ringedToposTotalLeftPullback R T v).obj E) (f := 𝟙 ((Sheaf.ringedToposTotalLeftPullback R T v).obj E))
      (a := Iso.refl (Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl))).2.2.1
  have hcomp_chain : ∀ {Z : DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V')))}
      (h : (ihom ((Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b)).obj ((Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl).obj ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)))).obj
        (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V'))))) ⟶ Z),
      (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b)).map (monoidalInternalDualComparison (Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl) ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)) ≫
        monoidalInternalDualComparison (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b)) ((Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl).obj ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)) ≫ h =
      monoidalInternalDualComparison ((Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl) ⋙ (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b))) ((Sheaf.ringedToposTotalLeftPullback R T v).obj E) ≫ h := by
    intro Z h
    rw [← Category.assoc, ← hcomp_eq]
  rw [hcomp_chain]
  -- combine the three comparison maps on the left
  have h3 :
      (MonoidalClosed.pre ((Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b)).map
          ((Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) dat.vA).map (aEt.inv.app E) ≫ qb1))).app
          (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V'))))) ≫
        (MonoidalClosed.pre (bSq.inv.app ((SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory.obj E))).app
          (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V'))))) ≫
        (MonoidalClosed.pre ((Sheaf.ringedToposTotalLeftPullback (R.over U') (T.over V') dat'.vA).map (aGEt.inv.app ((SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory.obj E)))).app
          (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V'))))) =
      (MonoidalClosed.pre
        ((Sheaf.ringedToposTotalLeftPullback (R.over U') (T.over V') dat'.vA).map (aGEt.inv.app ((SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory.obj E)) ≫
          bSq.inv.app ((SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory.obj E) ≫
          (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b)).map ((Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) dat.vA).map (aEt.inv.app E) ≫ qb1))).app
          (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V'))))) := by
    rw [← Category.assoc, Stacks.CategoryTheory.MonoidalClosed.pre_app_comp, Stacks.CategoryTheory.MonoidalClosed.pre_app_comp]
  rw [h3]
  -- combine the comparison maps on the right
  have hR3 :
      (MonoidalClosed.pre (b1'.inv.app E)).app
          (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V'))))) ≫
        (MonoidalClosed.pre ((Sheaf.ringedToposTotalLeftPullback (R.over U') (T.over V') dat'.vA).map (aEt'.inv.app E))).app
          (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V'))))) ≫
        (MonoidalClosed.pre ((Sheaf.ringedToposTotalLeftPullback (R.over U') (T.over V') dat'.vA).map (cEt.hom.app E))).app
          (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V'))))) =
      (MonoidalClosed.pre
        ((Sheaf.ringedToposTotalLeftPullback (R.over U') (T.over V') dat'.vA).map (cEt.hom.app E) ≫
          (Sheaf.ringedToposTotalLeftPullback (R.over U') (T.over V') dat'.vA).map (aEt'.inv.app E) ≫ b1'.inv.app E)).app
          (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V'))))) := by
    rw [← Category.assoc, Stacks.CategoryTheory.MonoidalClosed.pre_app_comp, Stacks.CategoryTheory.MonoidalClosed.pre_app_comp]
  erw [hR3]
  -- compatibility of the slice projection comparison with the module restriction comparison
  have hcompatFl :
      Functor.isoWhiskerLeft (Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl) aGFl ≪≫
          Functor.isoWhiskerRight aFl (SheafOfModules.overMap.{w} (ringCatSheaf T) b).mapDerivedCategory ≪≫ cFl =
        projFlD ≪≫ aFl' :=
    sliceProjDerived_compat_derivedModuleRestriction (T := T) (b := b)
      (rFl := dat.rFl) (rFl' := dat'.rFl)
      (eFl := dat.eFl) (eFl' := dat'.eFl)
      (hStructFl := dat.hStructFl) (hStructFl' := dat'.hStructFl)
  have hnat_inv_chain : ∀ {Z : DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V')))}
      (h : (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b)).obj ((Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl).obj ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T)))))) ⟶ Z),
      aGFl.inv.app ((SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).mapDerivedCategory.obj ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T)))))) ≫ (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b)).map (aFl.inv.app ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T)))))) ≫ h =
        (SheafOfModules.overMap.{w} (ringCatSheaf T) b).mapDerivedCategory.map (aFl.inv.app ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T)))))) ≫ aGFl.inv.app ((Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl).obj ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T)))))) ≫ h := by
    intro Z h
    rw [← Category.assoc, ← NatTrans.naturality aGFl.inv (aFl.inv.app ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T)))))), Category.assoc]
  rw [hnat_inv_chain]
  have hpref0 :
      cFl.inv.app ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T))))) ≫
          (SheafOfModules.overMap.{w} (ringCatSheaf T) b).mapDerivedCategory.map
            (aFl.inv.app ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T)))))) ≫
          aGFl.inv.app
            ((Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl).obj ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T)))))) =
        aFl'.inv.app ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T))))) ≫ projFlD.symm.hom.app ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T))))) := by
    have h := congrArg (fun e => e.hom.app ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T)))))) (congrArg Iso.symm hcompatFl)
    simpa only [Iso.trans_symm, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.symm_symm_eq,
      Category.assoc]
      using h
  have hpref : ∀ {Z : DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V')))}
      (h : (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V')
        (sliceMapRingedMorphism T b)).obj
          ((Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl).obj ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T)))))) ⟶ Z),
      cFl.inv.app ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T))))) ≫
          (SheafOfModules.overMap.{w} (ringCatSheaf T) b).mapDerivedCategory.map
            (aFl.inv.app ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T)))))) ≫
          aGFl.inv.app
            ((Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl).obj ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T)))))) ≫ h =
        aFl'.inv.app ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T))))) ≫ projFlD.symm.hom.app ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T))))) ≫ h := by
    intro Z h
    have hh := congrArg (fun t => t ≫ h) hpref0
    simpa only [Category.assoc] using hh
  have hpref_raw : ∀ {Z : DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V')))}
      (h : (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V')
        (sliceMapRingedMorphism T b)).obj
          ((Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl).obj ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T)))))) ⟶ Z),
      cFl.inv.app (hDglob.obj (op E)) ≫
          (SheafOfModules.overMap.{w} (ringCatSheaf T) b).mapDerivedCategory.map
            (aFl.inv.app ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T)))))) ≫
          aGFl.inv.app
            ((Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl).obj ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T)))))) ≫ h =
        aFl'.inv.app ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T))))) ≫ projFlD.symm.hom.app ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T))))) ≫ h := by
    intro Z h
    exact hpref h
  rw [hpref_raw]
  -- cancel the common prefix
  rw [cancel_epi (aFl'.inv.app ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T))))))]
  -- monoidal dual coherence across the restriction projection comparison
  haveI hProjFlMonoidal : NatTrans.IsMonoidal projFlD.hom :=
    projDerivedIso_isMonoidal dat.rFl (sliceMapRingedMorphism T b) dat'.rFl
      (sliceProjTwoIso T b dat.rFl dat'.rFl dat.eFl dat'.eFl dat.hStructFl dat'.hStructFl)
  have hchange2 := HodgeAtoms.monoidalInternalDualComparison_comp_iso
    (F := (Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl))
    (G := (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V')
      (sliceMapRingedMorphism T b)))
    (H := (Sheaf.ringedToposTotalLeftPullback T (T.over V') dat'.rFl))
    (a := projFlD) ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)
  have hchange2_chain : ∀ {Z : DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V')))}
      (h : (ihom (((Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl) ⋙
            (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V')
              (sliceMapRingedMorphism T b))).obj
          ((Sheaf.ringedToposTotalLeftPullback R T v).obj E))).obj
        (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V'))))) ⟶ Z),
      projFlD.symm.hom.app ((ihom ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)).obj (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T))))) ≫
          monoidalInternalDualComparison ((Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl) ⋙ (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b))) ((Sheaf.ringedToposTotalLeftPullback R T v).obj E) ≫ h =
        monoidalInternalDualComparison (Sheaf.ringedToposTotalLeftPullback T (T.over V') dat'.rFl) ((Sheaf.ringedToposTotalLeftPullback R T v).obj E) ≫
          (MonoidalClosed.pre (projFlD.hom.app ((Sheaf.ringedToposTotalLeftPullback R T v).obj E))).app
            (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf (T.over V'))))) ≫ h := by
    intro Z h
    rw [← Category.assoc, hchange2, Category.assoc]
  rw [hchange2_chain]
  -- cancel the common dual comparison and rewrite by the big square
  haveI hIsoFl' : IsIso (monoidalInternalDualComparison
      (Sheaf.ringedToposTotalLeftPullback T (T.over V') dat'.rFl)
      ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)) :=
    isIso_monoidalInternalDualComparison_changeClosed
      (derivedSheafMonoidalClosedData T)
      ((derivedSheafMonoidalClosed T).some)
      (derivedSheafMonoidalClosedData (T.over V'))
      ((derivedSheafMonoidalClosed (T.over V')).some)
      (Sheaf.ringedToposTotalLeftPullback T (T.over V') dat'.rFl)
      ((Sheaf.ringedToposTotalLeftPullback R T v).obj E)
      (HodgeAtoms.derivedSliceDualComparison_isIso V' T dat'.rFl dat'.eFl dat'.hStructFl
        ((Sheaf.ringedToposTotalLeftPullback R T v).obj E))
  rw [cancel_epi (monoidalInternalDualComparison (Sheaf.ringedToposTotalLeftPullback T (T.over V') dat'.rFl) ((Sheaf.ringedToposTotalLeftPullback R T v).obj E))]
  rw [Stacks.CategoryTheory.MonoidalClosed.pre_app_comp]
  have hBigComp :
      (Sheaf.ringedToposTotalLeftPullback (R.over U') (T.over V') dat'.vA).map (aGEt.inv.app ((SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory.obj E)) ≫
          bSq.inv.app ((SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory.obj E) ≫
          (Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') (sliceMapRingedMorphism T b)).map ((Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) dat.vA).map (aEt.inv.app E) ≫ qb1) ≫
          projFlD.hom.app ((Sheaf.ringedToposTotalLeftPullback R T v).obj E) =
        (Sheaf.ringedToposTotalLeftPullback (R.over U') (T.over V') dat'.vA).map (cEt.hom.app E) ≫
          (Sheaf.ringedToposTotalLeftPullback (R.over U') (T.over V') dat'.vA).map (aEt'.inv.app E) ≫ b1'.inv.app E :=
    chartSlice_square_paste (R := R) (T := T) (v := v) (a := a) (b := b)
      (chartMap := chartMap) (chartMap' := chartMap')
      (dat := dat) (dat' := dat') (sq := sq) (hPaste := hPaste) (E := E)
  simp only [Category.assoc]
  rw [hBigComp]

end HodgeAtoms.Stack
