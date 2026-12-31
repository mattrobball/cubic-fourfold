module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.chart_slice_square1_loc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.alphaUnique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartDualPaste

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack.CotangentLocal

universe w

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The transpose square on a pair of compatible charts gives the comparison
after normalized base change from the global derived dual. -/
theorem chartDualPaste_of_baseChange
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
    (ρ : Sheaf.modulePullback R (R.over U) dat.rEt ≅ SheafOfModules.overFunctor (ringCatSheaf R) U)
    (σ : Sheaf.modulePullback T (T.over V) dat.rFl ≅ SheafOfModules.overFunctor (ringCatSheaf T) V)
    (hρ : isNormalizedSliceRestriction R U dat.rEt dat.eEt ρ)
    (hσ : isNormalizedSliceRestriction T V dat.rFl dat.eFl σ)
    (ρ' : Sheaf.modulePullback R (R.over U') dat'.rEt ≅ SheafOfModules.overFunctor (ringCatSheaf R) U')
    (σ' : Sheaf.modulePullback T (T.over V') dat'.rFl ≅ SheafOfModules.overFunctor (ringCatSheaf T) V')
    (hρ' : isNormalizedSliceRestriction R U' dat'.rEt dat'.eEt ρ')
    (hσ' : isNormalizedSliceRestriction T V' dat'.rFl dat'.eFl σ')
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
    letI := derived_monoidal_structure (T.over V)
    letI := derived_monoidal_structure (T.over V')
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    letI := (derivedSheafMonoidalClosed (T.over V')).some
    let M := ((Sheaf.ringedToposTotalLeftPullback R T v).op ⋙
      internalHom.flip.obj (𝟙_ _)).obj (op E)
    let gEt := sliceMapRingedMorphism R a
    let gFl := sliceMapRingedMorphism T b
    let L := Sheaf.ringedToposTotalLeftPullback _ _ gFl
    letI : L.Monoidal := (Sheaf.pullback_symmetric_monoidal _ _ gFl).toMonoidal
    let W := (SheafOfModules.overMap.{w} (ringCatSheaf T) b).mapDerivedCategory
    let Φ := totalLeftPullback_exactIso _ _ gFl _ (sliceMapRingedMorphism_modulePullbackIso T b)
    let Ψ := totalLeftPullback_exactIso _ _ gEt _ (sliceMapRingedMorphism_modulePullbackIso R a)
    let Z := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory.obj E
    let Z' := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U').mapDerivedCategory.obj E
    let N := Sheaf.ringedToposTotalLeftPullback _ _ dat.vA
    let N' := Sheaf.ringedToposTotalLeftPullback _ _ dat'.vA
    let D₁ := N.op ⋙ internalHom.flip.obj (𝟙_ _)
    let D₂ := N'.op ⋙ internalHom.flip.obj (𝟙_ _)
    let d := (derivedSliceModuleRestrictionComp (ringCatSheaf R) a).app E
    let k := (ringedToposDerivedPullbackSquareIso gEt gFl dat.vA dat'.vA sq).hom.app Z ≫
      N'.map (Ψ.hom.app Z ≫ d.hom)
    ∀ (α : D₁.obj (op Z) ≅ (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).mapDerivedCategory.obj M)
      (β : D₂.obj (op Z') ≅ (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V').mapDerivedCategory.obj M),
    isDerivedDualBaseChangeIso U V R T v dat.rEt dat.rFl dat.vA dat.square ρ σ E α →
    isDerivedDualBaseChangeIso U' V' R T v dat'.rEt dat'.rFl dat'.vA dat'.square ρ' σ' E β →
    ∀ {P : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))}
      {Q : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V')))}
      (u : Q ⟶ W.obj P) (f : P ⟶ D₁.obj (op Z)) (g : Q ⟶ D₂.obj (op Z')),
    u ≫ W.map f ≫ Φ.inv.app _ ≫ monoidalInternalDualComparison L (N.obj Z) =
      g ≫ (pre k).app (𝟙_ _) →
    u ≫ W.map (f ≫ α.hom) ≫ (derivedSliceModuleRestrictionComp (ringCatSheaf T) b).hom.app M =
      g ≫ β.hom := by
  refine fun α β hα hβ {_ _} u f g ht => ?_
  have eα := isDerivedDualBaseChangeIso_eq_chartSliceAlphaLoc R T v dat.rEt dat.rFl dat.vA
    dat.square dat.eEt dat.eFl dat.hStructEt dat.hStructFl ρ σ hρ hσ E α hα
  have eβ := isDerivedDualBaseChangeIso_eq_chartSliceAlphaLoc R T v dat'.rEt dat'.rFl dat'.vA
    dat'.square dat'.eEt dat'.eFl dat'.hStructEt dat'.hStructFl ρ' σ' hρ' hσ' E β hβ
  let := derived_monoidal_structure T
  let := (derivedSheafMonoidalClosed T).some
  let := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
  let := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
  let := (sliceModuleRestriction_exact (ringCatSheaf R) U').1.1
  let := (sliceModuleRestriction_exact (ringCatSheaf R) U').1.2
  let := (sliceModuleRestriction_exact (ringCatSheaf R) U).2 a |>.1
  let := (sliceModuleRestriction_exact (ringCatSheaf R) U).2 a |>.2
  let := (sliceModuleRestriction_exact (ringCatSheaf T) V).1.1
  let := (sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
  let := (sliceModuleRestriction_exact (ringCatSheaf T) V').1.1
  let := (sliceModuleRestriction_exact (ringCatSheaf T) V').1.2
  let := (sliceModuleRestriction_exact (ringCatSheaf T) V).2 b |>.1
  let := (sliceModuleRestriction_exact (ringCatSheaf T) V).2 b |>.2
  let : (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).Additive :=
    { map_add := by intros; rfl }
  let : (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U').Additive :=
    { map_add := by intros; rfl }
  let : (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).Additive :=
    { map_add := by intros; rfl }
  let : (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V').Additive :=
    { map_add := by intros; rfl }
  let : (SheafOfModules.overMap.{w} (ringCatSheaf R) a).Additive :=
    { map_add := by intros; rfl }
  let : (SheafOfModules.overMap.{w} (ringCatSheaf T) b).Additive :=
    { map_add := by intros; rfl }
  let : HasDerivedCategory.{w} (SheafOfModules.{w} ((ringCatSheaf R).over U)) :=
    inferInstanceAs (HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U))))
  let : HasDerivedCategory.{w} (SheafOfModules.{w} ((ringCatSheaf R).over U')) :=
    inferInstanceAs (HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U'))))
  let : HasDerivedCategory.{w} (SheafOfModules.{w} ((ringCatSheaf T).over V)) :=
    inferInstanceAs (HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))))
  let : HasDerivedCategory.{w} (SheafOfModules.{w} ((ringCatSheaf T).over V')) :=
    inferInstanceAs (HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V'))))
  let := derived_monoidal_structure (T.over V)
  let := derived_monoidal_structure (T.over V')
  let := (derivedSheafMonoidalClosed (T.over V)).some
  let := (derivedSheafMonoidalClosed (T.over V')).some
  let M := ((Sheaf.ringedToposTotalLeftPullback R T v).op ⋙
    internalHom.flip.obj (𝟙_ _)).obj (op E)
  let gEt := sliceMapRingedMorphism R a
  let gFl := sliceMapRingedMorphism T b
  let L := Sheaf.ringedToposTotalLeftPullback _ _ gFl
  let : L.Monoidal := (Sheaf.pullback_symmetric_monoidal _ _ gFl).toMonoidal
  let W := (SheafOfModules.overMap.{w} (ringCatSheaf T) b).mapDerivedCategory
  let Φ := totalLeftPullback_exactIso _ _ gFl _ (sliceMapRingedMorphism_modulePullbackIso T b)
  let Ψ := totalLeftPullback_exactIso _ _ gEt _ (sliceMapRingedMorphism_modulePullbackIso R a)
  let Z := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory.obj E
  let N := Sheaf.ringedToposTotalLeftPullback _ _ dat.vA
  let N' := Sheaf.ringedToposTotalLeftPullback _ _ dat'.vA
  let d := (derivedSliceModuleRestrictionComp (ringCatSheaf R) a).app E
  have ha := chartSlice_square1_loc R T v a b dat dat' sq hPaste E
  have hd := chartSliceDeltaLoc_hom_app a b R T dat.vA dat'.vA sq Z
  subst α β
  let dual := internalHom.flip.obj (𝟙_ (DerivedCategory.{w}
    (SheafOfModules.{w} (ringCatSheaf (T.over V')))))
  exact chartDualPaste W N' dual u f g
    ((chartSliceAlphaLoc R T v U V dat.rEt dat.rFl dat.vA dat.square dat.eEt dat.eFl
      dat.hStructEt dat.hStructFl).app (op E))
    ((chartSliceAlphaLoc R T v U' V' dat'.rEt dat'.rFl dat'.vA dat'.square dat'.eEt dat'.eFl
      dat'.hStructEt dat'.hStructFl).app (op E))
    ((derivedSliceModuleRestrictionComp (ringCatSheaf T) b).app M)
    ((chartSliceDeltaLoc a b R T dat.vA dat'.vA sq).app (op Z))
    d (Ψ.app Z) ((ringedToposDerivedPullbackSquareIso gEt gFl dat.vA dat'.vA sq).app Z)
    (Φ.inv.app _) (monoidalInternalDualComparison L (N.obj Z)) ha hd ht

end HodgeAtoms.Stack.CotangentLocal
