module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_module_direct_image_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_transition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.chart_slice_transition_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.ringed_square_counit_mate

public section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

/-- Composing with the canonical map between equal objects turns a heterogeneous equality into an
equality. -/
theorem comp_eq_of_heq {𝒞 : Type*} [Category* 𝒞] {P Q Q' : 𝒞} {f : P ⟶ Q} {g : P ⟶ Q'}
    (hQ : Q = Q') (hfg : HEq f g) {t : Q ⟶ Q'} (ht : t = eqToHom hQ) : f ≫ t = g := by
  subst hQ
  subst ht
  simpa using eq_of_heq hfg

/-- A map which is heterogeneously equal to `η` on underlying objects becomes equal to `η` after
the canonical identifications of functors. -/
theorem underlying_transpose_of_heq {A A' a a' : Type*} [Category* A] [Category* A']
    [Category* a] [Category* a'] {sE : A ⥤ A'} {gE_ : A' ⥤ A} {U : A ⥤ a} {U' : A' ⥤ a'}
    {GE : a ⥤ a'} {GE_ : a' ⥤ a} (hk : gE_ ⋙ U = U' ⋙ GE_) (hl : sE ⋙ U' = U ⋙ GE) {X : A}
    {m : X ⟶ gE_.obj (sE.obj X)} {η : U.obj X ⟶ GE_.obj (GE.obj (U.obj X))}
    (h : HEq (U.map m) η) :
    U.map m ≫ (eqToIso hk).hom.app (sE.obj X) ≫ GE_.map ((eqToIso hl).hom.app X) = η := by
  refine comp_eq_of_heq ((congrArg (fun F : A' ⥤ a => F.obj (sE.obj X)) hk).trans
    (congrArg GE_.obj (congrArg (fun F : A ⥤ a' => F.obj X) hl))) h ?_
  rw [eqToIso.hom, eqToIso.hom, eqToHom_app, eqToHom_app, eqToHom_map]
  exact eqToHom_trans _ _

/-- The identification of module pullback along a slice morphism with restriction, transposed
and read on underlying sheaves of sets, is the unit of the slice morphism. -/
theorem sliceMap_transpose_underlying
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{w}) {U U' : C} (a : U' ⟶ U)
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    (hl : SheafOfModules.overMap.{w} (ringCatSheaf R) a ⋙
        (SheafOfModules.toSheaf (ringCatSheaf (R.over U')) ⋙
          sheafCompose (J.over U') (forget AddCommGrpCat.{w})) =
      (SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
          sheafCompose (J.over U) (forget AddCommGrpCat.{w})) ⋙
        (sliceMapRingedMorphism R a).geometric.L)
    (M : SheafOfModules.{w} (ringCatSheaf (R.over U))) :
    (SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
      sheafCompose (J.over U) (forget AddCommGrpCat.{w})).map ((Sheaf.modulePullbackDirectImageAdjunction (R.over U) (R.over U') (sliceMapRingedMorphism R a)).homEquiv _ _
        ((sliceMapRingedMorphism_modulePullbackIso R a).hom.app M)) ≫
      (eqToIso (Sheaf.moduleDirectImage_comp_underlying (sliceMapRingedMorphism R a))).hom.app
        ((SheafOfModules.overMap.{w} (ringCatSheaf R) a).obj M) ≫
      (sliceMapRingedMorphism R a).geometric.R.map ((eqToIso hl).hom.app M) = (sliceMapRingedMorphism R a).geometric.adj.unit.app ((SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
      sheafCompose (J.over U) (forget AddCommGrpCat.{w})).obj M) :=
  underlying_transpose_of_heq (sE := SheafOfModules.overMap.{w} (ringCatSheaf R) a)
    (gE_ := Sheaf.moduleDirectImage (sliceMapRingedMorphism R a))
    (U := (SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
      sheafCompose (J.over U) (forget AddCommGrpCat.{w}))) (U' := (SheafOfModules.toSheaf (ringCatSheaf (R.over U')) ⋙
      sheafCompose (J.over U') (forget AddCommGrpCat.{w})))
    (GE := (sliceMapRingedMorphism R a).geometric.L) (GE_ := (sliceMapRingedMorphism R a).geometric.R)
    (Sheaf.moduleDirectImage_comp_underlying (sliceMapRingedMorphism R a)) hl (X := M)
    (sliceMapRingedMorphism_modulePullbackIso_mate R a M)

/-- Changing functors along equalities in the transpose of a base change map. -/
theorem transpose_of_transported {a a' b b' : Type*} [Category* a] [Category* a'] [Category* b]
    [Category* b'] {GE GE₀ : a ⥤ a'} (hE : GE = GE₀) {GF GF₀ : b ⥤ b'} (hF : GF = GF₀)
    {V : a ⥤ b} {V_ : b ⥤ a} (aV : V ⊣ V_) {V' : a' ⥤ b'} {V'_ : b' ⥤ a'} (aV' : V' ⊣ V'_)
    (α : GE ⋙ V' ⟶ V ⋙ GF) (ν : GE₀ ⋙ V' ⟶ V ⋙ GF₀)
    (hα : α = Functor.whiskerRight (eqToHom hE) V' ≫ ν ≫ Functor.whiskerLeft V (eqToHom hF.symm))
    (Y : b) {X : a} (κ : X ⟶ V_.obj Y) :
    GE.map κ ≫ aV'.homEquiv _ _ (α.app (V_.obj Y) ≫ GF.map (aV.counit.app Y)) =
      (eqToHom hE).app X ≫ GE₀.map κ ≫
        aV'.homEquiv _ _ (ν.app (V_.obj Y) ≫ GF₀.map (aV.counit.app Y)) ≫
          V'_.map ((eqToHom hF.symm).app Y) := by
  subst hE
  subst hF
  subst hα
  simp

/-- Removing identities from a composite. -/
theorem glue_identities {𝒞 : Type*} [Category* 𝒞] {P P₁ Q S : 𝒞} {m B : P ⟶ Q} (hB : m = B)
    {i : Q ⟶ Q} (hi : i = 𝟙 Q) {s s' : Q ⟶ S} (hs : s = s') {x₁ : P ⟶ P₁} {x₂ : P₁ ⟶ P}
    (hx : x₁ ≫ x₂ = 𝟙 P) {x₃ : P ⟶ P} (h₃ : x₃ = 𝟙 P) :
    m ≫ i ≫ s = x₁ ≫ x₂ ≫ x₃ ≫ B ≫ s' := by
  subst hB hi hs h₃
  rw [reassoc_of% hx]
  simp

/-- The base change of module direct images along a chart-slice morphism, read on underlying
sheaves of sets, is the transpose of the comparison of inverse images. -/
theorem chartSlice_baseChange_underlying
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J (Type w)] [HasSheafify K (Type w)]
    {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
    (v : Sheaf.RingedToposMorphism R T)
    {U U' : C} {V V' : D}
    (a : U' ⟶ U) (b : V' ⟶ V)
    (chartMap : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V))
    (chartMap' : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U')) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V'))
    [IsIso chartMap] [IsIso chartMap']
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V').WEqualsLocallyBijective AddCommGrpCat.{w}]
    (dat : ChartSliceData R T v U V chartMap)
    (dat' : ChartSliceData R T v U' V' chartMap')
    (hnat : v.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map a)) ≫
        chartMap = chartMap' ≫
        (presheafToSheaf K (Type w)).map (yoneda.map b))
    (hlE : SheafOfModules.overMap.{w} (ringCatSheaf R) a ⋙
        (SheafOfModules.toSheaf (ringCatSheaf (R.over U')) ⋙
          sheafCompose (J.over U') (forget AddCommGrpCat.{w})) =
      (SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
          sheafCompose (J.over U) (forget AddCommGrpCat.{w})) ⋙
        (sliceMapRingedMorphism R a).geometric.L)
    (hlF : SheafOfModules.overMap.{w} (ringCatSheaf T) b ⋙
        (SheafOfModules.toSheaf (ringCatSheaf (T.over V')) ⋙
          sheafCompose (K.over V') (forget AddCommGrpCat.{w})) =
      (SheafOfModules.toSheaf (ringCatSheaf (T.over V)) ⋙
          sheafCompose (K.over V) (forget AddCommGrpCat.{w})) ⋙
        (sliceMapRingedMorphism T b).geometric.L)
    (M : SheafOfModules.{w} (ringCatSheaf (T.over V))) :
    let gFl := sliceMapRingedMorphism T b
    let sq := chartSliceTransitionSquare v a b chartMap chartMap' dat dat' hnat
    let WU' := SheafOfModules.toSheaf (ringCatSheaf (R.over U')) ⋙
      sheafCompose (J.over U') (forget AddCommGrpCat.{w})
    let WV := SheafOfModules.toSheaf (ringCatSheaf (T.over V)) ⋙
      sheafCompose (K.over V) (forget AddCommGrpCat.{w})
    WU'.map ((chartSliceModuleDirectImageBaseChangeIso v a b chartMap chartMap' dat dat'
          hnat).inv.app M) ≫
        (eqToIso (Sheaf.moduleDirectImage_comp_underlying dat'.vA)).hom.app
          ((SheafOfModules.overMap.{w} (ringCatSheaf T) b).obj M) ≫
        dat'.vA.geometric.R.map ((eqToIso hlF).hom.app M) =
      (eqToIso hlE).hom.app ((Sheaf.moduleDirectImage dat.vA).obj M) ≫
        (sliceMapRingedMorphism R a).geometric.L.map
          ((eqToIso (Sheaf.moduleDirectImage_comp_underlying dat.vA)).hom.app M) ≫
        dat'.vA.geometric.adj.homEquiv _ _
          (sq.toGeometricIso.alpha.hom.app (dat.vA.geometric.R.obj (WV.obj M)) ≫
            gFl.geometric.L.map (dat.vA.geometric.adj.counit.app (WV.obj M))) := by
  intro gFl sq WU' WV
  let WU := SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
    sheafCompose (J.over U) (forget AddCommGrpCat.{w})
  let X := (Sheaf.moduleDirectImage dat.vA).obj M
  obtain ⟨ν, hA, hB⟩ := chartSliceModuleDirectImageBaseChangeIso_spec v a b chartMap chartMap'
    dat dat' hnat
  have hα := chartSliceTransitionSquare_alpha_app v a b chartMap chartMap' dat dat' hnat ν hA
  have hE := sliceMapRingedMorphism_geometric_L R a
  have hF := sliceMapRingedMorphism_geometric_L T b
  have key := transpose_of_transported hE hF dat.vA.geometric.adj dat'.vA.geometric.adj
    sq.toGeometricIso.alpha.hom ν hα (WV.obj M)
    ((eqToIso (Sheaf.moduleDirectImage_comp_underlying dat.vA)).hom.app M)
  refine Eq.trans ?_ (congrArg (fun m => (eqToIso hlE).hom.app X ≫ m) key).symm
  have i1 : (eqToIso hlE).hom.app X ≫ (eqToHom hE).app (WU.obj X) = 𝟙 (WU'.obj
      ((SheafOfModules.overMap.{w} (ringCatSheaf R) a).obj X)) := by
    rw [eqToIso.hom, eqToHom_app, eqToHom_app]
    exact eqToHom_trans _ _
  have i0 : (eqToIso (Sheaf.moduleDirectImage_comp_underlying dat.vA)).hom.app M =
      𝟙 (WU.obj X) := by
    ext V x
    rfl
  have i2 : ((Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U)).map
      ((eqToIso (Sheaf.moduleDirectImage_comp_underlying dat.vA)).hom.app M) = 𝟙 _ :=
    (congrArg _ i0).trans (CategoryTheory.Functor.map_id _ _)
  have i3 : (eqToIso (Sheaf.moduleDirectImage_comp_underlying dat'.vA)).hom.app
      ((SheafOfModules.overMap.{w} (ringCatSheaf T) b).obj M) = 𝟙 _ := by
    ext V x
    rfl
  have i4 : (eqToIso hlF).hom.app M = (eqToHom hF.symm).app (WV.obj M) := by
    rw [eqToIso.hom, eqToHom_app, eqToHom_app]
  exact glue_identities (hB M) i3 (congrArg dat'.vA.geometric.R.map i4) i1 i2

/-- The base change of module direct images along a chart-slice morphism is the mate of the
module pullback square of the transition square. -/
theorem chartSlice_counit_mate
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J (Type w)] [HasSheafify K (Type w)]
    {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
    (v : Sheaf.RingedToposMorphism R T)
    {U U' : C} {V V' : D}
    (a : U' ⟶ U) (b : V' ⟶ V)
    (chartMap : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V))
    (chartMap' : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U')) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V'))
    [IsIso chartMap] [IsIso chartMap']
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V').WEqualsLocallyBijective AddCommGrpCat.{w}]
    (dat : ChartSliceData R T v U V chartMap)
    (dat' : ChartSliceData R T v U' V' chartMap')
    (hnat : v.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map a)) ≫
        chartMap = chartMap' ≫
        (presheafToSheaf K (Type w)).map (yoneda.map b))
    (M : SheafOfModules.{w} (ringCatSheaf (T.over V))) :
    let gEt := sliceMapRingedMorphism R a
    let gFl := sliceMapRingedMorphism T b
    let sq := chartSliceTransitionSquare v a b chartMap chartMap' dat dat' hnat
    let X := (Sheaf.moduleDirectImage dat.vA).obj M
    (Sheaf.modulePullback (R.over U') (T.over V') dat'.vA).map
        ((chartSliceModuleDirectImageBaseChangeIso v a b chartMap chartMap' dat dat' hnat).inv.app M) ≫
      (Sheaf.modulePullbackDirectImageAdjunction (R.over U') (T.over V') dat'.vA).counit.app
        ((SheafOfModules.overMap.{w} (ringCatSheaf T) b).obj M) =
    (Sheaf.modulePullback (R.over U') (T.over V') dat'.vA).map
        ((sliceMapRingedMorphism_modulePullbackIso R a).inv.app X) ≫
      ((Sheaf.modulePullbackCompIso gEt dat'.vA).inv.app X ≫
        (Sheaf.modulePullbackTwoIso sq).hom.app X ≫
        (Sheaf.modulePullbackCompIso dat.vA gFl).hom.app X) ≫
      (sliceMapRingedMorphism_modulePullbackIso T b).hom.app
        ((Sheaf.modulePullback (R.over U) (T.over V) dat.vA).obj X) ≫
      (SheafOfModules.overMap.{w} (ringCatSheaf T) b).map
        ((Sheaf.modulePullbackDirectImageAdjunction (R.over U) (T.over V) dat.vA).counit.app M) := by
  intro gEt gFl sq X
  have hlE : SheafOfModules.overMap.{w} (ringCatSheaf R) a ⋙
      (SheafOfModules.toSheaf (ringCatSheaf (R.over U')) ⋙
        sheafCompose (J.over U') (forget AddCommGrpCat.{w})) =
      (SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
        sheafCompose (J.over U) (forget AddCommGrpCat.{w})) ⋙
      (sliceMapRingedMorphism R a).geometric.L := by
    rw [sliceMapRingedMorphism_geometric_L R a]
    rfl
  have hlF : SheafOfModules.overMap.{w} (ringCatSheaf T) b ⋙
      (SheafOfModules.toSheaf (ringCatSheaf (T.over V')) ⋙
        sheafCompose (K.over V') (forget AddCommGrpCat.{w})) =
      (SheafOfModules.toSheaf (ringCatSheaf (T.over V)) ⋙
        sheafCompose (K.over V) (forget AddCommGrpCat.{w})) ⋙
      (sliceMapRingedMorphism T b).geometric.L := by
    rw [sliceMapRingedMorphism_geometric_L T b]
    rfl
  exact ringedSquare_counit_mate (sliceMapRingedMorphism R a) dat'.vA dat.vA
    (sliceMapRingedMorphism T b)
    (chartSliceTransitionSquare v a b chartMap chartMap' dat dat' hnat)
    (sliceMapRingedMorphism_modulePullbackIso R a) (sliceMapRingedMorphism_modulePullbackIso T b)
    hlE hlF (sliceMap_transpose_underlying R a hlE) (sliceMap_transpose_underlying T b hlF) M
    ((chartSliceModuleDirectImageBaseChangeIso v a b chartMap chartMap' dat dat' hnat).inv.app M)
    (chartSlice_baseChange_underlying v a b chartMap chartMap' dat dat' hnat hlE hlF M)

end HodgeAtoms.Stack
