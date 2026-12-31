module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1_helpers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.derived_pullback_square_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ringed_topos_cotangent_augmentation_cube

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

attribute [local instance] _root_.Child1

theorem chartSlice_square_paste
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
    let L := Sheaf.ringedToposTotalLeftPullback R T v
    let resFl := Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl
    let resFl' := Sheaf.ringedToposTotalLeftPullback T (T.over V') dat'.rFl
    let resEt := Sheaf.ringedToposTotalLeftPullback R (R.over U) dat.rEt
    let resEt' := Sheaf.ringedToposTotalLeftPullback R (R.over U') dat'.rEt
    let gFlD := Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V')
      (sliceMapRingedMorphism T b)
    let vAD := Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) dat.vA
    let vA'D := Sheaf.ringedToposTotalLeftPullback (R.over U') (T.over V') dat'.vA
    let rU := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
    let oR := (SheafOfModules.overMap.{w} (ringCatSheaf R) a).mapDerivedCategory
    let aEt := totalLeftPullback_exactIso R (R.over U) dat.rEt
      (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)
      (sliceProj_modulePullbackIso R U dat.rEt dat.eEt dat.hStructEt)
    let aEt' := totalLeftPullback_exactIso R (R.over U') dat'.rEt
      (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U')
      (sliceProj_modulePullbackIso R U' dat'.rEt dat'.eEt dat'.hStructEt)
    let aGEt := totalLeftPullback_exactIso (R.over U) (R.over U')
      (sliceMapRingedMorphism R a) (SheafOfModules.overMap.{w} (ringCatSheaf R) a)
      (sliceMapRingedMorphism_modulePullbackIso R a)
    let b1 := ringedToposDerivedPullbackSquareIso dat.rEt dat.rFl v dat.vA dat.square
    let b1' := ringedToposDerivedPullbackSquareIso dat'.rEt dat'.rFl v dat'.vA dat'.square
    let bSq := ringedToposDerivedPullbackSquareIso (sliceMapRingedMorphism R a)
      (sliceMapRingedMorphism T b) dat.vA dat'.vA sq
    let cEt := derivedSliceModuleRestrictionComp (ringCatSheaf R) a
    let projFlD := projDerivedIso dat.rFl (sliceMapRingedMorphism T b) dat'.rFl
      (sliceProjTwoIso T b dat.rFl dat'.rFl dat.eFl dat'.eFl dat.hStructFl dat'.hStructFl)
    vA'D.map (aGEt.inv.app (rU.obj E)) ≫
        bSq.inv.app (rU.obj E) ≫
        gFlD.map (vAD.map (aEt.inv.app E) ≫ b1.inv.app E) ≫
        projFlD.hom.app (L.obj E) =
      vA'D.map (cEt.hom.app E) ≫
        vA'D.map (aEt'.inv.app E) ≫ b1'.inv.app E := by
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
  have hcrEt := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := R) (S := R.over U) dat.rEt
  letI := hcrEt.choose; letI := hcrEt.choose_spec
  have hcrEt' := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := R) (S := R.over U') dat'.rEt
  letI := hcrEt'.choose; letI := hcrEt'.choose_spec
  have hcrFl := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := T) (S := T.over V) dat.rFl
  letI := hcrFl.choose; letI := hcrFl.choose_spec
  have hcrFl' := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := T) (S := T.over V') dat'.rFl
  letI := hcrFl'.choose; letI := hcrFl'.choose_spec
  let gEt := sliceMapRingedMorphism R a
  let gFl := sliceMapRingedMorphism T b
  have hcgEt := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := R.over U) (S := R.over U') gEt
  letI := hcgEt.choose; letI := hcgEt.choose_spec
  have hcgFl := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := T.over V) (S := T.over V') gFl
  letI := hcgFl.choose; letI := hcgFl.choose_spec
  have hcrEtgEt := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := R) (S := R.over U') (dat.rEt.comp gEt)
  letI := hcrEtgEt.choose; letI := hcrEtgEt.choose_spec
  have hcrEtvA := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := R) (S := T.over V) (dat.rEt.comp dat.vA)
  letI := hcrEtvA.choose; letI := hcrEtvA.choose_spec
  have hcvrFl := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := R) (S := T.over V) (v.comp dat.rFl)
  letI := hcvrFl.choose; letI := hcvrFl.choose_spec
  have hcrEt'vA' := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := R) (S := T.over V') (dat'.rEt.comp dat'.vA)
  letI := hcrEt'vA'.choose; letI := hcrEt'vA'.choose_spec
  have hcvrFl' := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := R) (S := T.over V') (v.comp dat'.rFl)
  letI := hcvrFl'.choose; letI := hcvrFl'.choose_spec
  have hcgEtvA' := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := R.over U) (S := T.over V') (gEt.comp dat'.vA)
  letI := hcgEtvA'.choose; letI := hcgEtvA'.choose_spec
  have hcvAgFl := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := R.over U) (S := T.over V') (dat.vA.comp gFl)
  letI := hcvAgFl.choose; letI := hcvAgFl.choose_spec
  have hcrFlgFl := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := T) (S := T.over V') (dat.rFl.comp gFl)
  letI := hcrFlgFl.choose; letI := hcrFlgFl.choose_spec

  let projEt := sliceProjTwoIso R a dat.rEt dat'.rEt dat.eEt dat'.eEt dat.hStructEt dat'.hStructEt
  let projFl := sliceProjTwoIso T b dat.rFl dat'.rFl dat.eFl dat'.eFl dat.hStructFl dat'.hStructFl
  let eπ := ringedToposIsoSymm dat.square
  let eℓ := ringedToposIsoSymm sq
  let σ := ringedToposIsoSymm projFl
  let α := ringedToposIsoSymm projEt
  let en := ringedToposIsoSymm dat'.square
  let b1 := ringedToposDerivedPullbackSquareIso dat.rEt dat.rFl v dat.vA dat.square
  let b1' := ringedToposDerivedPullbackSquareIso dat'.rEt dat'.rFl v dat'.vA dat'.square
  let bSq := ringedToposDerivedPullbackSquareIso gEt gFl dat.vA dat'.vA sq
  let projEtD := projDerivedIso dat.rEt gEt dat'.rEt projEt
  let projFlD := projDerivedIso dat.rFl gFl dat'.rFl projFl
  let resEt := Sheaf.ringedToposTotalLeftPullback R (R.over U) dat.rEt
  let resEt' := Sheaf.ringedToposTotalLeftPullback R (R.over U') dat'.rEt
  let resFl := Sheaf.ringedToposTotalLeftPullback T (T.over V) dat.rFl
  let resFl' := Sheaf.ringedToposTotalLeftPullback T (T.over V') dat'.rFl
  let gEtD := Sheaf.ringedToposTotalLeftPullback (R.over U) (R.over U') gEt
  let gFlD := Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') gFl
  let vAD := Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) dat.vA
  let vA'D := Sheaf.ringedToposTotalLeftPullback (R.over U') (T.over V') dat'.vA
  let L := Sheaf.ringedToposTotalLeftPullback R T v
  let rU := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
  let oR := (SheafOfModules.overMap.{w} (ringCatSheaf R) a).mapDerivedCategory
  let aEt := totalLeftPullback_exactIso R (R.over U) dat.rEt
    (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)
    (sliceProj_modulePullbackIso R U dat.rEt dat.eEt dat.hStructEt)
  let aEt' := totalLeftPullback_exactIso R (R.over U') dat'.rEt
    (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U')
    (sliceProj_modulePullbackIso R U' dat'.rEt dat'.eEt dat'.hStructEt)
  let aGEt := totalLeftPullback_exactIso (R.over U) (R.over U')
    gEt (SheafOfModules.overMap.{w} (ringCatSheaf R) a)
    (sliceMapRingedMorphism_modulePullbackIso R a)
  let cEt := derivedSliceModuleRestrictionComp (ringCatSheaf R) a

  have hTwoSymm_projEt : Sheaf.totalPullbackTwoMorphismComparison (ringedToposIsoSymm projEt) =
      (Sheaf.totalPullbackTwoMorphismComparison projEt).symm := by
    apply Iso.ext
    simpa only [Iso.symm_hom] using totalPullbackTwoMorphismComparison_symm projEt
  have hTwoSymm_projFl : Sheaf.totalPullbackTwoMorphismComparison (ringedToposIsoSymm projFl) =
      (Sheaf.totalPullbackTwoMorphismComparison projFl).symm := by
    apply Iso.ext
    simpa only [Iso.symm_hom] using totalPullbackTwoMorphismComparison_symm projFl
  have hTwoSymm_sq : Sheaf.totalPullbackTwoMorphismComparison (ringedToposIsoSymm sq) =
      (Sheaf.totalPullbackTwoMorphismComparison sq).symm := by
    apply Iso.ext
    simpa only [Iso.symm_hom] using totalPullbackTwoMorphismComparison_symm sq
  have hTwoSymm_ds : Sheaf.totalPullbackTwoMorphismComparison (ringedToposIsoSymm dat.square) =
      (Sheaf.totalPullbackTwoMorphismComparison dat.square).symm := by
    apply Iso.ext
    simpa only [Iso.symm_hom] using totalPullbackTwoMorphismComparison_symm dat.square
  have hTwoSymm_ds' : Sheaf.totalPullbackTwoMorphismComparison (ringedToposIsoSymm dat'.square) =
      (Sheaf.totalPullbackTwoMorphismComparison dat'.square).symm := by
    apply Iso.ext
    simpa only [Iso.symm_hom] using totalPullbackTwoMorphismComparison_symm dat'.square

  have hbSqSymm : ringedToposDerivedPullbackSquareIso dat.vA dat'.vA gEt gFl eℓ = bSq.symm := by
    dsimp only [eℓ, bSq, ringedToposDerivedPullbackSquareIso]
    simp only [hTwoSymm_sq, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]
  have hb1Symm : ringedToposDerivedPullbackSquareIso v dat.vA dat.rEt dat.rFl eπ = b1.symm := by
    dsimp only [eπ, b1, ringedToposDerivedPullbackSquareIso]
    simp only [hTwoSymm_ds, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]
  have hb1'Symm : ringedToposDerivedPullbackSquareIso v dat'.vA dat'.rEt dat'.rFl en = b1'.symm := by
    dsimp only [en, b1', ringedToposDerivedPullbackSquareIso]
    simp only [hTwoSymm_ds', Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]

  have hprojFlDef : projFlD =
      (Sheaf.totalPullbackCompositionComparison dat.rFl gFl).symm ≪≫
        Sheaf.totalPullbackTwoMorphismComparison projFl := by
    dsimp only [projFlD]
    exact projDerivedIso_def (f := dat.rFl) (g := gFl) (h := dat'.rFl) (e := projFl)
  have hProjFl : ringedToposPastedPullbackComp dat.rFl gFl dat'.rFl σ = projFlD := by
    apply Iso.ext
    apply NatTrans.ext
    funext X
    have hcomp : (ringedToposPastedPullbackComp dat.rFl gFl dat'.rFl σ).inv.app X =
        projFlD.inv.app X := by
      rw [ringedToposPastedPullbackComp_inv dat.rFl gFl dat'.rFl σ]
      simp only [NatTrans.comp_app]
      have hσ : Sheaf.totalPullbackTwoMorphismComparison σ =
          (Sheaf.totalPullbackTwoMorphismComparison projFl).symm := hTwoSymm_projFl
      rw [hσ, hprojFlDef]
      simp only [Iso.trans_inv, Iso.symm_inv]
      rfl
    rw [← NatIso.inv_inv_app (ringedToposPastedPullbackComp dat.rFl gFl dat'.rFl σ) X,
      ← NatIso.inv_inv_app projFlD X]
    simpa only [hcomp]
  have hen : en.toGeometricIso.alpha =
      Functor.isoWhiskerLeft v.geometric.L σ.toGeometricIso.alpha ≪≫
        (Functor.associator v.geometric.L dat.rFl.geometric.L gFl.geometric.L).symm ≪≫
        Functor.isoWhiskerRight eπ.toGeometricIso.alpha gFl.geometric.L ≪≫
        Functor.associator dat.rEt.geometric.L dat.vA.geometric.L gFl.geometric.L ≪≫
        Functor.isoWhiskerLeft dat.rEt.geometric.L eℓ.toGeometricIso.alpha ≪≫
        (Functor.associator dat.rEt.geometric.L gEt.geometric.L dat'.vA.geometric.L).symm ≪≫
        Functor.isoWhiskerRight α.toGeometricIso.alpha.symm dat'.vA.geometric.L := by
    simp only [en, σ, eπ, eℓ, α, ringedToposIsoSymm_alpha, Iso.symm_symm_eq]
    have hLsym : Functor.isoWhiskerLeft dat.rEt.geometric.L sq.toGeometricIso.alpha.symm =
        (Functor.isoWhiskerLeft dat.rEt.geometric.L sq.toGeometricIso.alpha).symm :=
      (Functor.isoWhiskerLeft_symm dat.rEt.geometric.L sq.toGeometricIso.alpha).symm
    rw [hLsym]
    have hPaste' := hPaste
    dsimp only [gEt, gFl, projEt, projFl] at hPaste' ⊢
    rw [hPaste']
    simp only [Iso.trans_assoc, Iso.trans_symm, Iso.symm_symm_eq,
      Iso.self_symm_id_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl]
  have hDPS := derivedPullbackSquarePaste.{w}
    (ε := v) (a := dat.rEt) (εm := dat.vA) (π := dat.rFl)
    (pℓ := gFl) (q := dat'.rFl) (ε' := dat'.vA) (η := gEt) (η₀ := dat'.rEt)
    eπ eℓ σ α en hen
  have hprojEtDef : projEtD =
      (Sheaf.totalPullbackCompositionComparison dat.rEt gEt).symm ≪≫
        Sheaf.totalPullbackTwoMorphismComparison projEt := by
    dsimp only [projEtD]
    exact projDerivedIso_def (f := dat.rEt) (g := gEt) (h := dat'.rEt) (e := projEt)
  have hfirst :
      (Sheaf.totalPullbackTwoMorphismComparison α ≪≫
        Sheaf.totalPullbackCompositionComparison dat.rEt gEt) = projEtD.symm := by
    change (Sheaf.totalPullbackTwoMorphismComparison (ringedToposIsoSymm projEt) ≪≫
        Sheaf.totalPullbackCompositionComparison dat.rEt gEt) = projEtD.symm
    rw [hTwoSymm_projEt, hprojEtDef]
    simp only [Iso.trans_symm, Iso.symm_symm_eq]
  have hDPS' :
      b1'.symm =
        Functor.isoWhiskerRight projEtD.symm vA'D ≪≫
          Functor.isoWhiskerLeft resEt bSq.symm ≪≫
          Functor.isoWhiskerRight b1.symm gFlD ≪≫
          Functor.isoWhiskerLeft L projFlD := by
    have hD := hDPS
    rw [hb1'Symm] at hD
    rw [hfirst] at hD
    rw [hbSqSymm, hb1Symm, hProjFl] at hD
    refine hD.trans ?_
    apply Iso.ext
    apply NatTrans.ext
    funext X
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Iso.symm_hom, Functor.associator_hom_app, Functor.associator_inv_app,
      CategoryTheory.Functor.comp_obj, Category.id_comp, Category.comp_id, Category.assoc]
    erw [Category.id_comp]

  have hHD : b1'.inv.app E =
      vA'D.map (projEtD.inv.app E) ≫
        bSq.inv.app (resEt.obj E) ≫ gFlD.map (b1.inv.app E) ≫
        projFlD.hom.app (L.obj E) := by
    have h := congrArg (fun η => η.hom.app E) hDPS'
    simpa only [Iso.symm_hom, Iso.trans_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app] using h

  have hER := sliceProjDerived_compat_derivedModuleRestriction
    (D := C) (K := J) (T := R) (V := U) (V' := U') (b := a)
    (rFl := dat.rEt) (rFl' := dat'.rEt)
    (eFl := dat.eEt) (eFl' := dat'.eEt)
    (hStructFl := dat.hStructEt) (hStructFl' := dat'.hStructEt)
  have hER_E :
      aGEt.hom.app (resEt.obj E) ≫ oR.map (aEt.hom.app E) ≫
          cEt.hom.app E = projEtD.hom.app E ≫ aEt'.hom.app E := by
    have h := congrArg (fun η => η.hom.app E) hER
    simpa only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app]
      using h

  have hA_C :
      (aGEt.inv.app (rU.obj E) ≫ gEtD.map (aEt.inv.app E)) ≫
          (aGEt.hom.app (resEt.obj E) ≫ oR.map (aEt.hom.app E)) = 𝟙 _ := by
    have hnat := aGEt.hom.naturality (aEt.inv.app E)
    calc
      (aGEt.inv.app (rU.obj E) ≫ gEtD.map (aEt.inv.app E)) ≫
          (aGEt.hom.app (resEt.obj E) ≫ oR.map (aEt.hom.app E))
          = aGEt.inv.app (rU.obj E) ≫
              (gEtD.map (aEt.inv.app E) ≫ aGEt.hom.app (resEt.obj E)) ≫
              oR.map (aEt.hom.app E) := by
                simp only [Category.assoc]
      _ = aGEt.inv.app (rU.obj E) ≫
              (aGEt.hom.app (rU.obj E) ≫ oR.map (aEt.inv.app E)) ≫
              oR.map (aEt.hom.app E) := by rw [hnat]
      _ = (aGEt.inv.app (rU.obj E) ≫ aGEt.hom.app (rU.obj E)) ≫
              (oR.map (aEt.inv.app E) ≫ oR.map (aEt.hom.app E)) := by
                simp only [Category.assoc]
      _ = 𝟙 _ := by
            rw [Iso.inv_hom_id_app aGEt (rU.obj E),
              ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app aEt E,
              CategoryTheory.Functor.map_id]
            exact Category.id_comp _

  have hcancel :
      projEtD.hom.app E ≫ aEt'.hom.app E ≫ aEt'.inv.app E ≫
          projEtD.inv.app E = 𝟙 _ := by
    rw [← Category.assoc (f := aEt'.hom.app E) (g := aEt'.inv.app E)
      (h := projEtD.inv.app E)]
    rw [Iso.hom_inv_id_app aEt' E, Category.id_comp]
    rw [Iso.hom_inv_id_app projEtD E]

  have hS :
      aGEt.inv.app (rU.obj E) ≫ gEtD.map (aEt.inv.app E) =
        cEt.hom.app E ≫ aEt'.inv.app E ≫ projEtD.inv.app E := by
    have hc : cEt.hom.app E =
        (aGEt.inv.app (rU.obj E) ≫ gEtD.map (aEt.inv.app E)) ≫
          projEtD.hom.app E ≫ aEt'.hom.app E := by
      calc
        cEt.hom.app E = 𝟙 _ ≫ cEt.hom.app E := (Category.id_comp _).symm
        _ = ((aGEt.inv.app (rU.obj E) ≫ gEtD.map (aEt.inv.app E)) ≫
              (aGEt.hom.app (resEt.obj E) ≫ oR.map (aEt.hom.app E))) ≫
              cEt.hom.app E := by
                rw [hA_C]
                rfl
        _ = (aGEt.inv.app (rU.obj E) ≫ gEtD.map (aEt.inv.app E)) ≫
              ((aGEt.hom.app (resEt.obj E) ≫ oR.map (aEt.hom.app E)) ≫
                cEt.hom.app E) := by simp only [Category.assoc]
        _ = (aGEt.inv.app (rU.obj E) ≫ gEtD.map (aEt.inv.app E)) ≫
              (aGEt.hom.app (resEt.obj E) ≫ oR.map (aEt.hom.app E) ≫
                cEt.hom.app E) := by simp only [Category.assoc]
        _ = (aGEt.inv.app (rU.obj E) ≫ gEtD.map (aEt.inv.app E)) ≫
              (projEtD.hom.app E ≫ aEt'.hom.app E) := by rw [hER_E]
        _ = (aGEt.inv.app (rU.obj E) ≫ gEtD.map (aEt.inv.app E)) ≫
              projEtD.hom.app E ≫ aEt'.hom.app E := rfl
    calc
      aGEt.inv.app (rU.obj E) ≫ gEtD.map (aEt.inv.app E)
          = (aGEt.inv.app (rU.obj E) ≫ gEtD.map (aEt.inv.app E)) ≫ 𝟙 _ :=
              (Category.comp_id _).symm
      _ = (aGEt.inv.app (rU.obj E) ≫ gEtD.map (aEt.inv.app E)) ≫
            (projEtD.hom.app E ≫ aEt'.hom.app E ≫
              aEt'.inv.app E ≫ projEtD.inv.app E) := by
            rw [hcancel]
            rfl
      _ = ((aGEt.inv.app (rU.obj E) ≫ gEtD.map (aEt.inv.app E)) ≫
            projEtD.hom.app E ≫ aEt'.hom.app E) ≫
              aEt'.inv.app E ≫ projEtD.inv.app E := by
            simp only [Category.assoc]
      _ = cEt.hom.app E ≫ aEt'.inv.app E ≫ projEtD.inv.app E := by
            rw [← hc]

  have hbSq_nat :
      bSq.inv.app (rU.obj E) ≫ gFlD.map (vAD.map (aEt.inv.app E)) =
        vA'D.map (gEtD.map (aEt.inv.app E)) ≫
          bSq.inv.app (resEt.obj E) := by
    simpa only [Functor.comp_map] using
      (bSq.inv.naturality (aEt.inv.app E)).symm

  have hstepL :
      vA'D.map (aGEt.inv.app (rU.obj E)) ≫
          bSq.inv.app (rU.obj E) ≫
          gFlD.map (vAD.map (aEt.inv.app E) ≫ b1.inv.app E) ≫
          projFlD.hom.app (L.obj E) =
        vA'D.map (aGEt.inv.app (rU.obj E) ≫
            gEtD.map (aEt.inv.app E)) ≫
          bSq.inv.app (resEt.obj E) ≫ gFlD.map (b1.inv.app E) ≫
          projFlD.hom.app (L.obj E) := by
    calc
      vA'D.map (aGEt.inv.app (rU.obj E)) ≫
          bSq.inv.app (rU.obj E) ≫
          gFlD.map (vAD.map (aEt.inv.app E) ≫ b1.inv.app E) ≫
          projFlD.hom.app (L.obj E)
          = vA'D.map (aGEt.inv.app (rU.obj E)) ≫
              (bSq.inv.app (rU.obj E) ≫
                gFlD.map (vAD.map (aEt.inv.app E))) ≫
              gFlD.map (b1.inv.app E) ≫ projFlD.hom.app (L.obj E) := by
                simp only [Functor.map_comp, Category.assoc]
      _ = vA'D.map (aGEt.inv.app (rU.obj E)) ≫
              (vA'D.map (gEtD.map (aEt.inv.app E)) ≫
                bSq.inv.app (resEt.obj E)) ≫
              gFlD.map (b1.inv.app E) ≫ projFlD.hom.app (L.obj E) := by
                rw [hbSq_nat]
      _ = vA'D.map (aGEt.inv.app (rU.obj E) ≫
              gEtD.map (aEt.inv.app E)) ≫
              bSq.inv.app (resEt.obj E) ≫ gFlD.map (b1.inv.app E) ≫
              projFlD.hom.app (L.obj E) := by
                simp only [Functor.map_comp, Category.assoc]

  have hfin :
      vA'D.map (aGEt.inv.app (rU.obj E)) ≫
          bSq.inv.app (rU.obj E) ≫
          gFlD.map (vAD.map (aEt.inv.app E) ≫ b1.inv.app E) ≫
          projFlD.hom.app (L.obj E) =
        vA'D.map (cEt.hom.app E) ≫
          vA'D.map (aEt'.inv.app E) ≫ b1'.inv.app E := by
    calc
      vA'D.map (aGEt.inv.app (rU.obj E)) ≫
          bSq.inv.app (rU.obj E) ≫
          gFlD.map (vAD.map (aEt.inv.app E) ≫ b1.inv.app E) ≫
          projFlD.hom.app (L.obj E)
          = vA'D.map (aGEt.inv.app (rU.obj E) ≫
              gEtD.map (aEt.inv.app E)) ≫
              bSq.inv.app (resEt.obj E) ≫ gFlD.map (b1.inv.app E) ≫
              projFlD.hom.app (L.obj E) := hstepL
      _ = vA'D.map (cEt.hom.app E ≫ aEt'.inv.app E ≫ projEtD.inv.app E) ≫
              bSq.inv.app (resEt.obj E) ≫ gFlD.map (b1.inv.app E) ≫
              projFlD.hom.app (L.obj E) := by rw [hS]
      _ = vA'D.map (cEt.hom.app E) ≫
              vA'D.map (aEt'.inv.app E) ≫ b1'.inv.app E := by
            rw [hHD]
            simp only [Functor.map_comp, Category.assoc]
  simpa only [b1, b1', bSq, projFlD, resEt, resEt', resFl, resFl', gEtD, gFlD,
    vAD, vA'D, L, rU, oR, aEt, aEt', aGEt, cEt, gEt, gFl, projEt, projFl] using hfin

end HodgeAtoms.Stack
