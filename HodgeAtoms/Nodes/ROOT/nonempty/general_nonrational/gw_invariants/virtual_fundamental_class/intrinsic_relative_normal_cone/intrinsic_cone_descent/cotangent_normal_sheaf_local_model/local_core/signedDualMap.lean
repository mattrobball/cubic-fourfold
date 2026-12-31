module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.signedDualChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.chart_slice_counit_mate
public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack.CotangentLocal

universe w
open CategoryTheory.Sheaf

set_option hygiene false in
set_option quotPrecheck false in
local notation "Fl(" q ")" => SheafOfModules.{w} (ringCatSheaf (T.over q))
set_option hygiene false in
set_option quotPrecheck false in
local notation "Et(" q ")" => SheafOfModules.{w} (ringCatSheaf (R.over q))
set_option hygiene false in
set_option quotPrecheck false in
local notation "Q(" q ")" => (DerivedCategory.Q (C := Fl(q)))



set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of signed duals for compatible chart maps, with the
transition square and the direct image comparison induced by the charts. -/
theorem signedDual_of_chartMap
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
    [IsIso chartMap] [IsIso chartMap']
    (dat : ChartSliceData R T v U V chartMap)
    (dat' : ChartSliceData R T v U' V' chartMap')
    (hnat : v.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map a)) ≫
        chartMap = chartMap' ≫
        (presheafToSheaf K (Type w)).map (yoneda.map b))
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
    let globalDual := ((Sheaf.ringedToposTotalLeftPullback R T v).op ⋙
      internalHom.flip.obj (𝟙_ _)).obj (op E)
    let gFl := sliceMapRingedMorphism T b
    let W := (SheafOfModules.overMap.{w} (ringCatSheaf T) b).mapDerivedCategory
    let Z := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory (C₂ := Et(U)) |>.obj E
    let Z' := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U').mapDerivedCategory (C₂ := Et(U')) |>.obj E
    let N := Sheaf.ringedToposTotalLeftPullback _ _ dat.vA
    let N' := Sheaf.ringedToposTotalLeftPullback _ _ dat'.vA
    let D₁ := N.op ⋙ internalHom.flip.obj (𝟙_ _)
    let D₂ := N'.op ⋙ internalHom.flip.obj (𝟙_ _)
    let δ := (derivedSliceModuleRestrictionComp (ringCatSheaf R) a).app E
    let P : Et(U) ⥤ Et(U') := SheafOfModules.overMap.{w} (ringCatSheaf R) a
    let O : Fl(V) ⥤ Fl(V') := SheafOfModules.overMap.{w} (ringCatSheaf T) b
    let e := sliceMapRingedMorphism_modulePullbackIso T b
    let v₁ := dat.vA
    let v₂ := dat'.vA
    let f := gFl
    let H := chartSliceModuleDirectImageBaseChangeIso v a b chartMap chartMap' dat dat' hnat
    ∀ {M G : Fl(V)} {M' G' : Fl(V')} (d : M ⟶ G) (d' : M' ⟶ G')
    (s : O.mapArrow.obj (Arrow.mk d) ⟶ Arrow.mk d'),
    let X₁ := (cochainDoubleFunctor Et(U) (-1)).obj (Arrow.mk ((moduleDirectImage v₁).map d))
    let X₂ := (cochainDoubleFunctor Et(U') (-1)).obj (Arrow.mk ((moduleDirectImage v₂).map d'))
    ∀ (c₁ : Z ⟶ DerivedCategory.Q.obj X₁) (c₂ : Z' ⟶ DerivedCategory.Q.obj X₂),
    (∀ (β : P.mapArrow.obj (Arrow.mk ((moduleDirectImage v₁).map d)) ⟶
      Arrow.mk ((moduleDirectImage v₂).map d')),
    β.left = H.inv.app M ≫ (moduleDirectImage v₂).map s.left →
    β.right = H.inv.app G ≫ (moduleDirectImage v₂).map s.right →
    let z := (derivedTwoTermRestrictionIso P (-1)
      (a := Arrow.mk ((moduleDirectImage v₁).map d)) (Iso.refl _)).inv ≫
      (cochainDoubleFunctor Et(U') (-1) ⋙ DerivedCategory.Q).map β
    P.mapDerivedCategory.map c₁ ≫ z = δ.hom ≫ c₂) →
    let A := Arrow.mk ((pre (Arrow.mk d).hom).app (SheafOfModules.unit (ringCatSheaf (T.over V))))
    let B := Arrow.mk ((pre (Arrow.mk d').hom).app (SheafOfModules.unit (ringCatSheaf (T.over V'))))
    let F := modulePullback (T.over V) (T.over V') f
    letI : F.Monoidal := modulePullbackMonoidal _ _ f
    ∀ (α₁ : D₁.obj (op Z) ≅ (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).mapDerivedCategory.obj
        globalDual)
      (θ₁ : Q(V).obj ((cochainDoubleFunctor Fl(V) 0).obj A) ⟶ D₁.obj (op (DerivedCategory.Q.obj X₁))),
    isDerivedDualBaseChangeIso U V R T v dat.rEt dat.rFl v₁ dat.square ρ σ E α₁ →
    isSignedTwoTermDualMap U V R T v₁ d θ₁ →
    let y₁ := θ₁ ≫ D₁.map c₁.op ≫ α₁.hom
    ∀ (α₂ : D₂.obj (op Z') ≅ (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V').mapDerivedCategory.obj
        globalDual)
      (θ₂ : Q(V').obj ((cochainDoubleFunctor Fl(V') 0).obj B) ⟶ D₂.obj (op (DerivedCategory.Q.obj X₂))),
    isDerivedDualBaseChangeIso U' V' R T v dat'.rEt dat'.rFl v₂ dat'.square ρ' σ' E α₂ →
    isSignedTwoTermDualMap U' V' R T v₂ d' θ₂ →
    let y₂ := θ₂ ≫ D₂.map c₂.op ≫ α₂.hom
    ∀ (t₀ : B ⟶ O.mapArrow.obj A),
    (t₀.left ≫ e.inv.app A.left) ≫ monoidalInternalDualComparison F (Arrow.mk d).right =
      (pre (e.hom.app G ≫ s.right)).app (𝟙_ _) →
    (t₀.right ≫ e.inv.app A.right) ≫ monoidalInternalDualComparison F (Arrow.mk d).left =
      (pre (e.hom.app M ≫ s.left)).app (𝟙_ _) →
    (Q(V').map ((cochainDoubleFunctor Fl(V') 0).map t₀) ≫
      (derivedTwoTermRestrictionIso O 0 (a := A) (Iso.refl _)).hom) ≫
      W.map y₁ ≫ (derivedSliceModuleRestrictionComp (ringCatSheaf T) b).hom.app globalDual = y₂ := by
  refine fun {M G M' G'} d d' s c₁ c₂ hc => ?_
  let O : Fl(V) ⥤ Fl(V') := SheafOfModules.overMap.{w} (ringCatSheaf T) b
  let P : Et(U) ⥤ Et(U') := SheafOfModules.overMap.{w} (ringCatSheaf R) a
  let H := chartSliceModuleDirectImageBaseChangeIso v a b chartMap chartMap' dat dat' hnat
  let W := moduleDirectImage dat'.vA
  let β : P.mapArrow.obj (Arrow.mk ((moduleDirectImage dat.vA).map d)) ⟶
      Arrow.mk (W.map d') :=
    Arrow.homMk (H.inv.app M ≫ W.map s.left) (H.inv.app G ≫ W.map s.right) (by
      have hs : s.left ≫ d' = O.map d ≫ s.right := s.w
      have hn : P.map ((moduleDirectImage dat.vA).map d) ≫ H.inv.app G =
          H.inv.app M ≫ W.map (O.map d) := H.inv.naturality d
      change (_ ≫ _) ≫ W.map d' = P.map ((moduleDirectImage dat.vA).map d) ≫ _ ≫ _
      rw [Category.assoc, ← W.map_comp, hs, W.map_comp, ← Category.assoc, ← hn, Category.assoc])
  exact signedDual_chartSlice_natural R T v a b dat dat'
    (chartSliceTransitionSquare v a b chartMap chartMap' dat dat' hnat)
    (chartSliceTransitionSquare_spec v a b chartMap chartMap' dat dat' hnat)
    ρ σ hρ hσ ρ' σ' hρ' hσ' E H
    (chartSlice_counit_mate v a b chartMap chartMap' dat dat' hnat)
    d d' s β rfl rfl c₁ c₂ (hc β rfl rfl)

end HodgeAtoms.Stack.CotangentLocal
