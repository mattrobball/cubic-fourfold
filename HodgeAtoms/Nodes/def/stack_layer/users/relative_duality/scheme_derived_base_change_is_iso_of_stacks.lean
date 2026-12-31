module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.GlobalBaseChange
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.BaseChangeMap
import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp.api
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_ringed_pullback_cochain_left_derived
import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.DerivedBaseChangeGlobal
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.CompositionComplexLevel
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.BaseChangeMapUnderived
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.BaseChangeDegreewise
import StacksFrontier.CategoryTheory.Adjunction.ConjugateCompTransfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDeriv

public section

open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
local notation "B[" f "]" =>
  Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
    (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f))
local notation "β[" f "]" =>
  Stacks.AlgebraicGeometry.StandardModel.derivedPullbackComplexComparison
    (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f))
local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

/-- The canonical comparison of scheme derived pullback with ringed-space derived pullback. -/
@[blueprint "HodgeAtoms.schemeDerivedPullbackIsoRingedSpace"]
noncomputable def schemeDerivedPullbackIsoRingedSpace
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    letI := (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
    L[f] ≅ B[f] := by
  letI : HasDerivedCategory.{u + 1} Y.Modules := HasDerivedCategory.standard Y.Modules
  letI : HasDerivedCategory.{u + 1} X.Modules := HasDerivedCategory.standard X.Modules
  let W := HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)
  let loc := DerivedCategory.instIsLocalizationCochainComplexIntQQuasiIsoUp
    (C := Y.Modules)
  let Q := DerivedCategory.Q (C := Y.Modules)
  let A := (Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q (C := X.Modules)
  let has := (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
  let Lf := @Functor.totalLeftDerived _ _ _ _ _ _ A Q W loc has
  let αf := @Functor.totalLeftDerivedCounit _ _ _ _ _ _ A Q W loc has
  have hL := @Functor.instIsLeftDerivedFunctorTotalLeftDerivedTotalLeftDerivedCounit
    _ _ _ _ _ _ A Q W loc has
  have hB := HodgeAtoms.SchemeEtaleZariski.nativeDerivedPullbackIsLeftDerived f
  exact @Functor.leftDerivedUnique _ _ _ _ _ _ B[f] Lf A Q αf β[f] W loc hL hB

private theorem schemeDerivedPullbackIsoRingedSpace_fac
    {X Y : Scheme.{u}} (f : X ⟶ Y) (K : CochainComplex Y.Modules ℤ) :
    (schemeDerivedPullbackIsoRingedSpace f).hom.app (DerivedCategory.Q.obj K) ≫
        β[f].app K = α[f].app K := by
  letI : HasDerivedCategory.{u + 1} Y.Modules := HasDerivedCategory.standard Y.Modules
  letI : HasDerivedCategory.{u + 1} X.Modules := HasDerivedCategory.standard X.Modules
  let W := HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)
  let loc := DerivedCategory.instIsLocalizationCochainComplexIntQQuasiIsoUp
    (C := Y.Modules)
  let Q := DerivedCategory.Q (C := Y.Modules)
  let A := (Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q (C := X.Modules)
  let has := (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
  let Lf := @Functor.totalLeftDerived _ _ _ _ _ _ A Q W loc has
  let αf := @Functor.totalLeftDerivedCounit _ _ _ _ _ _ A Q W loc has
  have hB := HodgeAtoms.SchemeEtaleZariski.nativeDerivedPullbackIsLeftDerived f
  simpa only [NatTrans.id_app, Category.comp_id] using!
    @Functor.leftDerivedNatTrans_app _ _ _ _ _ _ Lf B[f] A A Q αf β[f] W loc hB
      (𝟙 A) K

@[blueprint "HodgeAtoms.schemeDerivedPullbackIsoRingedSpace_comp"]
theorem schemeDerivedPullbackIsoRingedSpace_comp
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := (Scheme.Modules.hasAbsoluteLeftDerivedPullback g).choose
    ((Functor.isoWhiskerLeft (L[g]) (schemeDerivedPullbackIsoRingedSpace f) ≪≫
      Functor.isoWhiskerRight (schemeDerivedPullbackIsoRingedSpace g) (B[f])) ≪≫
      Stacks.Cohomology.DerivedBaseChange.derivedPullbackCompIsoS
        (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f))
        (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom g))).hom =
    (Scheme.Modules.derivedPullbackComp f g).hom ≫
      (schemeDerivedPullbackIsoRingedSpace (f ≫ g)).hom := by
  let φ := f.toLRSHom.toShHom
  let ψ := g.toLRSHom.toShHom
  let c := Stacks.Cohomology.DerivedBaseChange.derivedPullbackCompIsoS φ ψ
  let m := Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp f g)
    (ComplexShape.up ℤ)
  let Pg := (Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)
  have hB := SchemeEtaleZariski.nativeDerivedPullbackIsLeftDerived (f ≫ g)
  let W := HomologicalComplex.quasiIso Z.Modules (ComplexShape.up ℤ)
  let loc := DerivedCategory.instIsLocalizationCochainComplexIntQQuasiIsoUp (C := Z.Modules)
  apply @Functor.leftDerived_ext _ _ _ _ _ _ B[f ≫ g] _ _ β[f ≫ g] W loc hB
  ext K
  have hc : c.hom.app (DerivedCategory.Q.obj K) ≫ β[f ≫ g].app K =
      B[f].map (β[g].app K) ≫ β[f].app (Pg.obj K) ≫ DerivedCategory.Q.map (m.hom.app K) := by
    apply (cancel_mono (DerivedCategory.Q.map (m.inv.app K))).mp
    rw [Category.assoc, Category.assoc, Category.assoc,
      ← DerivedCategory.Q.map_comp, Iso.hom_inv_id_app]
    erw [(DerivedCategory.Q (C := X.Modules)).map_id,
      Category.comp_id]
    have ht := Stacks.AlgebraicGeometry.StandardModel.derivedPullbackComplexComparison_comp_compIsoCanonical
      φ ψ K
    have hm : Scheme.Modules.pullbackComp f g =
        Stacks.DerivedPullback.Composition.modulePullbackComp φ ψ :=
      Stacks.Scheme.Modules.pullbackComp_eq_modulePullbackComp f g
    dsimp only [m]
    rw [hm]
    erw [ht]
    exact Iso.hom_inv_id_app_assoc c _ _
  simp only [NatTrans.comp_app, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Category.assoc]
  erw [schemeDerivedPullbackIsoRingedSpace_fac (f ≫ g) K,
    Scheme.Modules.derivedPullbackComp_hom_app_counit f g K, hc,
    ← B[f].map_comp_assoc, schemeDerivedPullbackIsoRingedSpace_fac g K,
    ← (schemeDerivedPullbackIsoRingedSpace f).hom.naturality_assoc (α[g].app K),
    reassoc_of% (schemeDerivedPullbackIsoRingedSpace_fac f (Pg.obj K))]

private theorem comparePullbackPaths {C : Type*} [Category C]
    {A B P Q A' B' P' Q' : C}
    (c : A ≅ P) (d : B ≅ Q) (w : P ≅ Q)
    (c' : A' ≅ P') (d' : B' ≅ Q') (w' : P' ≅ Q')
    (ea : A ≅ A') (eb : B ≅ B') (ep : P ≅ P') (eq : Q ≅ Q')
    (hc : ea.hom ≫ c'.hom = c.hom ≫ ep.hom)
    (hd : eb.hom ≫ d'.hom = d.hom ≫ eq.hom)
    (hw : ep.hom ≫ w'.hom = w.hom ≫ eq.hom) :
    c'.hom ≫ w'.hom ≫ d'.inv =
      ea.inv ≫ (c.hom ≫ w.hom ≫ d.inv) ≫ eb.hom := by
  apply (cancel_epi ea.hom).mp
  apply (cancel_mono d'.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.hom_inv_id_assoc, hd, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, hc, Category.assoc, hw]

/-- Compare the two paths of functors, using naturality to put the second
pair of whiskerings in the order required by conjugation of mates. -/
private theorem compareWhiskeredPullbackPaths
    {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    {G G' : A ⥤ B} {U U' : B ⥤ D} {F F' : A ⥤ C} {H H' : C ⥤ D}
    {P P' Q Q' : A ⥤ D} (eG : G ≅ G') (eU : U ≅ U') (eF : F ≅ F') (eH : H ≅ H')
    (c : G ⋙ U ≅ P) (d : F ⋙ H ≅ Q) (p : P = Q)
    (c' : G' ⋙ U' ≅ P') (d' : F' ⋙ H' ≅ Q') (p' : P' = Q')
    (ep : P ≅ P') (eq : Q ≅ Q')
    (hc : ((Functor.isoWhiskerLeft G eU ≪≫ Functor.isoWhiskerRight eG U') ≪≫ c').hom =
      c.hom ≫ ep.hom)
    (hd : ((Functor.isoWhiskerLeft F eH ≪≫ Functor.isoWhiskerRight eF H') ≪≫ d').hom =
      d.hom ≫ eq.hom)
    (i : G ⋙ U ≅ F ⋙ H) (hi : i = c ≪≫ eqToIso p ≪≫ d.symm)
    (j : TwoSquare G' F' U' H')
    (hj : j = TwoSquare.mk G' F' U' H' ((c' ≪≫ eqToIso p').hom ≫ d'.inv))
    (a : A) (hp : HEq ep eq) :
    j.app a =
      U'.map (eG.inv.app a) ≫ eU.inv.app (G.obj a) ≫
        i.hom.app a ≫ H.map (eF.hom.app a) ≫ eH.hom.app (F'.obj a) := by
  subst i j
  have hw : ep.hom.app a ≫ (eqToIso p').hom.app a =
      (eqToIso p).hom.app a ≫ eq.hom.app a := by
    subst Q Q'
    cases hp
    simp
  let ea := (Functor.isoWhiskerLeft G eU ≪≫ Functor.isoWhiskerRight eG U').app a
  let eb := (Functor.isoWhiskerRight eF H ≪≫ Functor.isoWhiskerLeft F' eH).app a
  have hd' : eb.hom ≫ d'.hom.app a = d.hom.app a ≫ eq.hom.app a := by
    change (H.map (eF.hom.app a) ≫ eH.hom.app (F'.obj a)) ≫ _ = _
    rw [eH.hom.naturality]
    exact NatTrans.congr_app hd a
  have h := comparePullbackPaths (c.app a) (d.app a) ((eqToIso p).app a) (c'.app a) (d'.app a)
    ((eqToIso p').app a) ea eb (ep.app a) (eq.app a) (NatTrans.congr_app hc a) hd' hw
  change (c'.hom.app a ≫ (eqToIso p').hom.app a) ≫ d'.inv.app a = _
  simpa only [ea, eb, Iso.app_hom, Iso.app_inv, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.assoc] using h

private theorem schemeDerivedPullbackIsoRingedSpace_path
    {X Y : Scheme.{u}} {i j : X ⟶ Y} (h : i = j) :
    HEq (schemeDerivedPullbackIsoRingedSpace i) (schemeDerivedPullbackIsoRingedSpace j) := by
  subst j
  rfl

open Stacks.Cohomology.DerivedBaseChange in
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces in
private theorem ringedSpaceDerivedSquare_eq_mk
    {X' X S' S : RingedSpace.{u, u}} (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S)
    (g : S' ⟶ S) (w : g' ≫ f = f' ≫ g) :
    derivedPullbackSquare g' f' f g w =
      TwoSquare.mk (derivedPullback g) (derivedPullback f) (derivedPullback f')
        (derivedPullback g')
        ((derivedPullbackCompIsoS f' g ≪≫
          eqToIso (congrArg (fun v : X' ⟶ S => derivedPullback v) w.symm)).hom ≫
            (derivedPullbackCompIsoS g' f).inv) := by
  rfl

private theorem schemeDerivedPullbackSquare_conj
    {S C S' C' : Scheme.{u}} (f : C ⟶ S) (g : S' ⟶ S)
    (g' : C' ⟶ C) (f' : C' ⟶ S') (w : g' ≫ f = f' ≫ g)
    (a : DerivedCategory S.Modules) :
    let eLg := schemeDerivedPullbackIsoRingedSpace g
    let eLg' := schemeDerivedPullbackIsoRingedSpace g'
    let eLf := schemeDerivedPullbackIsoRingedSpace f
    let eLf' := schemeDerivedPullbackIsoRingedSpace f'
    let sq := Stacks.AlgebraicGeometry.comp_toShHom_of_comm w
    (Stacks.Cohomology.DerivedBaseChange.derivedPullbackSquare g'.toLRSHom.toShHom
        f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom sq).app a =
      (B[f']).map (eLg.inv.app a) ≫ eLf'.inv.app (L[g].obj a) ≫
        (Scheme.Modules.derivedPullbackSquareIso f f' g g' ⟨w⟩).hom.app a ≫
          (L[g']).map (eLf.hom.app a) ≫ eLg'.hom.app (B[f].obj a) := by
  exact @compareWhiskeredPullbackPaths
    (DerivedCategory S.Modules) (DerivedCategory S'.Modules)
    (DerivedCategory C.Modules) (DerivedCategory C'.Modules) _ _ _ _
    L[g] B[g] L[f'] B[f'] L[f] B[f] L[g'] B[g']
    L[f' ≫ g] (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        (f'.toLRSHom.toShHom ≫ g.toLRSHom.toShHom))
    L[g' ≫ f] (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        (g'.toLRSHom.toShHom ≫ f.toLRSHom.toShHom))
    (schemeDerivedPullbackIsoRingedSpace g) (schemeDerivedPullbackIsoRingedSpace f')
    (schemeDerivedPullbackIsoRingedSpace f) (schemeDerivedPullbackIsoRingedSpace g')
    (Scheme.Modules.derivedPullbackComp f' g) (Scheme.Modules.derivedPullbackComp g' f)
    (congrArg (fun j : C' ⟶ S => L[j]) w.symm)
    (Stacks.Cohomology.DerivedBaseChange.derivedPullbackCompIsoS
      f'.toLRSHom.toShHom g.toLRSHom.toShHom)
    (Stacks.Cohomology.DerivedBaseChange.derivedPullbackCompIsoS
      g'.toLRSHom.toShHom f.toLRSHom.toShHom)
    (congrArg (fun j : C'.toRingedSpace ⟶ S.toRingedSpace =>
      Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback j)
        (Stacks.AlgebraicGeometry.comp_toShHom_of_comm w).symm)
    (schemeDerivedPullbackIsoRingedSpace (f' ≫ g)) (schemeDerivedPullbackIsoRingedSpace (g' ≫ f))
    (schemeDerivedPullbackIsoRingedSpace_comp f' g)
    (schemeDerivedPullbackIsoRingedSpace_comp g' f)
    (Scheme.Modules.derivedPullbackSquareIso f f' g g' ⟨w⟩)
    (Scheme.Modules.derivedPullbackSquareIso_eq_comp f f' g g' ⟨w⟩)
    (Stacks.Cohomology.DerivedBaseChange.derivedPullbackSquare g'.toLRSHom.toShHom
      f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom
      (Stacks.AlgebraicGeometry.comp_toShHom_of_comm w))
    (ringedSpaceDerivedSquare_eq_mk g'.toLRSHom.toShHom f'.toLRSHom.toShHom
      f.toLRSHom.toShHom g.toLRSHom.toShHom (Stacks.AlgebraicGeometry.comp_toShHom_of_comm w))
    a (schemeDerivedPullbackIsoRingedSpace_path w.symm)

private theorem isIsoOfConjugateMate
    {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    {F F' : A ⥤ C} {U U' : B ⥤ D} {G G' : A ⥤ B} {H H' : C ⥤ D}
    {R R' : C ⥤ A} {T T' : D ⥤ B}
    (adjf : F ⊣ R) (adjf' : U ⊣ T) (stf : F' ⊣ R') (stf' : U' ⊣ T')
    (eLf : F ≅ F') (eLf' : U ≅ U') (eLg : G ≅ G') (eLg' : H ≅ H')
    (α : TwoSquare G F U H) (α' : TwoSquare G' F' U' H')
    (hα : ∀ a : A, α'.app a =
      U'.map (eLg.inv.app a) ≫ eLf'.inv.app (G.obj a) ≫
        α.app a ≫ H.map (eLf.hom.app a) ≫ eLg'.hom.app (F'.obj a))
    (θ : TwoSquare R H G T) (θ' : TwoSquare R' H' G' T')
    (hθ : θ = mateEquiv adjf adjf' α) (hθ' : θ' = mateEquiv stf stf' α')
    (M : C) (hbase : IsIso (θ'.app M)) :
    IsIso (θ.app M) := by
  subst θ θ'
  let u_f := Adjunction.rightAdjointUniq (adjf.ofNatIsoLeft eLf) stf
  let u_f' := Adjunction.rightAdjointUniq (adjf'.ofNatIsoLeft eLf') stf'
  let d_f := u_f.symm
  let d_f' := u_f'.symm
  have hAdjf : stf = (adjf.ofNatIsoLeft eLf).ofNatIsoRight d_f.symm := by
    exact Stacks.CategoryTheory.eq_ofNatIsoRight_rightAdjointUniq
      (adjf.ofNatIsoLeft eLf) stf
  have hAdjf' : stf' = (adjf'.ofNatIsoLeft eLf').ofNatIsoRight d_f'.symm := by
    exact Stacks.CategoryTheory.eq_ofNatIsoRight_rightAdjointUniq
      (adjf'.ofNatIsoLeft eLf') stf'
  let sourceComparison :=
    (Functor.isoWhiskerRight d_f.symm G ≪≫
      Functor.isoWhiskerLeft R' eLg).app M
  let targetComparison :=
    (Functor.isoWhiskerRight eLg' T ≪≫
      Functor.isoWhiskerLeft H' d_f'.symm).app M
  have hmate := Stacks.CategoryTheory.mateEquiv_conj adjf adjf' eLf eLf' d_f d_f'
    eLg eLg' α α' hα
  rw [← hAdjf, ← hAdjf'] at hmate
  have hcomm : (mateEquiv adjf adjf' α).app M ≫ targetComparison.hom =
      sourceComparison.hom ≫ (mateEquiv stf stf' α').app M := by
    have h := NatTrans.congr_app hmate M
    dsimp only [NatTrans.comp_app] at h
    rw [show sourceComparison.hom =
      G.map (u_f.hom.app M) ≫ eLg.hom.app (R'.obj M) from rfl, Category.assoc]
    exact h
  have hfinal := (Iso.eq_comp_inv targetComparison).mpr hcomm
  rw [hfinal]
  infer_instance

open Stacks.Cohomology.DerivedBaseChange in
private theorem isIsoOfRingedBaseChangeMap
    {X' X S' S : RingedSpace.{u, u}} (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S)
    (g : S' ⟶ S) (w : g' ≫ f = f' ≫ g)
    (M : DerivedCategory (SheafOfModules.{u} (Stacks.structureSheafRing X)))
    (h : IsIso (derivedBaseChangeMap g' f' f g w M)) :
    IsIso ((derivedBaseChangeSquare g' f' f g w).app M) := by
  rw [← derivedBaseChangeMap_eq_derivedBaseChangeSquare_app]
  exact h

/-- Invertibility of the ringed-space base change map implies invertibility
of the scheme base change map for the same square and complex. -/
@[blueprint "scheme_derived_base_change_is_iso_of_stacks"]
theorem schemeDerivedPushforwardBaseChange_isIso_of_stacks
    {S C S' C' : Scheme.{u}} (f : C ⟶ S) (g : S' ⟶ S)
    (g' : C' ⟶ C) (f' : C' ⟶ S') (w : g' ≫ f = f' ≫ g)
    (M : DerivedCategory C.Modules)
    (hbase : IsIso (Stacks.Cohomology.DerivedBaseChange.derivedBaseChangeMap
        g'.toLRSHom.toShHom f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom
        (Stacks.AlgebraicGeometry.comp_toShHom_of_comm w) M)) :
    IsIso ((Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨w⟩).app M) := by
  let adjf := Scheme.Modules.derivedAdjunction f
  let adjf' := Scheme.Modules.derivedAdjunction f'
  let stf := Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction
    f.toLRSHom.toShHom
  let stf' := Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction
    f'.toLRSHom.toShHom
  let eLg := schemeDerivedPullbackIsoRingedSpace g
  let eLg' := schemeDerivedPullbackIsoRingedSpace g'
  let eLf := schemeDerivedPullbackIsoRingedSpace f
  let eLf' := schemeDerivedPullbackIsoRingedSpace f'
  let projectSquare := Scheme.Modules.derivedPullbackSquareIso f f' g g' ⟨w⟩
  let stacksSquare := Stacks.Cohomology.DerivedBaseChange.derivedPullbackSquare
    g'.toLRSHom.toShHom f'.toLRSHom.toShHom f.toLRSHom.toShHom g.toLRSHom.toShHom
    (Stacks.AlgebraicGeometry.comp_toShHom_of_comm w)
  let φ := g'.toLRSHom.toShHom
  let ψ := f'.toLRSHom.toShHom
  let ρ := f.toLRSHom.toShHom
  let σ := g.toLRSHom.toShHom
  let sq := Stacks.AlgebraicGeometry.comp_toShHom_of_comm w
  exact isIsoOfConjugateMate adjf adjf' stf stf' eLf eLf' eLg eLg'
    projectSquare.hom stacksSquare (schemeDerivedPullbackSquare_conj f g g' f' w)
    (Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨w⟩)
    (Stacks.Cohomology.DerivedBaseChange.derivedBaseChangeSquare φ ψ ρ σ sq)
    (Scheme.Modules.derivedPushforwardBaseChange_eq_mate f f' g g' ⟨w⟩)
    (Stacks.Cohomology.DerivedBaseChange.derivedBaseChangeSquare_eq_mateEquiv φ ψ ρ σ sq)
    M (isIsoOfRingedBaseChangeMap φ ψ ρ σ sq M hbase)

end HodgeAtoms
