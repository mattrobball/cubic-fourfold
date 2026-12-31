module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartDualBase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.signedConormalForward

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback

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
/-- Signed conormal duals paired with normalized base change commute with
restriction along a map of compatible ringed slice charts. -/
theorem signedDual_chartSlice_natural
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
    let globalDual := ((Sheaf.ringedToposTotalLeftPullback R T v).op ⋙
      internalHom.flip.obj (𝟙_ _)).obj (op E)
    let gEt := sliceMapRingedMorphism R a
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
    let bE := sliceMapRingedMorphism_modulePullbackIso R a
    let e := sliceMapRingedMorphism_modulePullbackIso T b
    let v₁ := dat.vA
    let v₂ := dat'.vA
    let r := gEt
    let f := gFl
    ∀ (H : O ⋙ moduleDirectImage v₂ ≅ moduleDirectImage v₁ ⋙ P),
    (∀ M : Fl(V),
      (modulePullback (R.over U') (T.over V') v₂).map (H.inv.app M) ≫
          (modulePullbackDirectImageCounit _ _ v₂).app (O.obj M) =
        (modulePullback (R.over U') (T.over V') v₂).map (bE.inv.app ((moduleDirectImage v₁).obj M)) ≫
          ((modulePullbackCompIso r v₂).inv.app ((moduleDirectImage v₁).obj M) ≫
            (modulePullbackTwoIso sq).hom.app ((moduleDirectImage v₁).obj M) ≫
              (modulePullbackCompIso v₁ f).hom.app ((moduleDirectImage v₁).obj M)) ≫
            e.hom.app ((modulePullback _ _ v₁).obj ((moduleDirectImage v₁).obj M)) ≫
              O.map ((modulePullbackDirectImageCounit _ _ v₁).app M)) →
    ∀ {M G : Fl(V)} {M' G' : Fl(V')} (d : M ⟶ G) (d' : M' ⟶ G')
    (s : O.mapArrow.obj (Arrow.mk d) ⟶ Arrow.mk d')
    (β : P.mapArrow.obj (Arrow.mk ((moduleDirectImage v₁).map d)) ⟶
      Arrow.mk ((moduleDirectImage v₂).map d')),
    β.left = H.inv.app M ≫ (moduleDirectImage v₂).map s.left →
    β.right = H.inv.app G ≫ (moduleDirectImage v₂).map s.right →
    let X₁ := (cochainDoubleFunctor Et(U) (-1)).obj (Arrow.mk ((moduleDirectImage v₁).map d))
    let X₂ := (cochainDoubleFunctor Et(U') (-1)).obj (Arrow.mk ((moduleDirectImage v₂).map d'))
    ∀ (c₁ : Z ⟶ DerivedCategory.Q.obj X₁) (c₂ : Z' ⟶ DerivedCategory.Q.obj X₂),
    let z := (derivedTwoTermRestrictionIso P (-1)
      (a := Arrow.mk ((moduleDirectImage v₁).map d)) (Iso.refl _)).inv ≫
      (cochainDoubleFunctor Et(U') (-1) ⋙ DerivedCategory.Q).map β
    P.mapDerivedCategory.map c₁ ≫ z = δ.hom ≫ c₂ →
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
  refine fun H hH {M G M' G'} d d' s β hl hr c₁ c₂ hc α₁ θ₁ hα₁ hθ₁ α₂ θ₂ hα₂ hθ₂ t₀ ht₁ ht₂ => ?_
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
  let P : Et(U) ⥤ Et(U') := SheafOfModules.overMap.{w} (ringCatSheaf R) a
  let O : Fl(V) ⥤ Fl(V') := SheafOfModules.overMap.{w} (ringCatSheaf T) b
  have := modulePullback_additive _ _ dat.vA
  have := modulePullback_additive _ _ dat'.vA
  have := modulePullback_additive _ _ (sliceMapRingedMorphism R a)
  have := modulePullback_additive _ _ (sliceMapRingedMorphism T b)
  let Z := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory (C₂ := Et(U)) |>.obj E
  let Z' := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U').mapDerivedCategory (C₂ := Et(U')) |>.obj E
  let δ : P.mapDerivedCategory.obj Z ≅ Z' :=
    (derivedSliceModuleRestrictionComp (ringCatSheaf R) a).app E
  let D₁ := (ringedToposTotalLeftPullback _ _ dat.vA).op ⋙ internalHom.flip.obj (𝟙_ _)
  let D₂ := (ringedToposTotalLeftPullback _ _ dat'.vA).op ⋙ internalHom.flip.obj (𝟙_ _)
  have key := signedDual_conormal_forward U U' V V' R T dat.vA dat'.vA
    (sliceMapRingedMorphism R a) P (sliceMapRingedMorphism_modulePullbackIso R a)
    (sliceMapRingedMorphism T b) O (sliceMapRingedMorphism_modulePullbackIso T b)
  have ht := key
    sq H hH d d' s β hl hr t₀ ht₁ ht₂ Z c₁ θ₁ hθ₁ Z' c₂ θ₂ hθ₂ δ hc
  have hp := chartDualPaste_of_baseChange R T v a b dat dat' sq hPaste ρ σ hρ hσ ρ' σ' hρ' hσ' E
    α₁ α₂ hα₁ hα₂ _ (θ₁ ≫ D₁.map c₁.op) (θ₂ ≫ D₂.map c₂.op) ht
  have assoc {A B : Type _} [Category.{_} A] [Category.{_} B] (W : A ⥤ B)
      {X Y Z I : A} {Q R S J : B} (u : Q ⟶ W.obj X) (p : X ⟶ Y) (q : Y ⟶ Z) (r : Z ⟶ I)
      (m : W.obj I ⟶ J) (p' : Q ⟶ R) (q' : R ⟶ S) (r' : S ⟶ J)
      (h : u ≫ W.map ((p ≫ q) ≫ r) ≫ m = (p' ≫ q') ≫ r') :
      u ≫ W.map (p ≫ q ≫ r) ≫ m = p' ≫ q' ≫ r' := by
    rw [Category.assoc p, Category.assoc p'] at h
    exact h
  exact assoc O.mapDerivedCategory _ θ₁ _ _ _ θ₂ _ _ hp

end HodgeAtoms.Stack.CotangentLocal
