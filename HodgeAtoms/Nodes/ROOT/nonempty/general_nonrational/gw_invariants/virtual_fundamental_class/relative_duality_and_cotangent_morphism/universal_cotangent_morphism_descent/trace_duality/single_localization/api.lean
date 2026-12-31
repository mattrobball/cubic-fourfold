module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pullback_summands
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.ringedSiteDerivedSingleDual_isIso.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.map_dual_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.flat_pairing
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.ringedSiteDerivedSingleDual_isIso.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_single_dual

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.ringedToposUnitSquare
import TauCeti.Algebra.Homology.Bifunctor.Basic

public section
open CategoryTheory.MonoidalClosed

open CategoryTheory MonoidalCategory CategoryTheory.Sheaf HomologicalComplex
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe w
section

local notation "c₀" => ComplexShape.up ℤ
local notation "s₀[" A "]" => single A c₀ 0
local notation "u₀[" M "]" => Iso.hom (singleObjXSelf c₀ 0 M)
set_option quotPrecheck false in
local notation "row[" A "," M "," N "]" =>
  (((curriedTensor A).mapBifunctorSingleRowZeroNatIso M).hom.app ((s₀[A]).obj N) ≫
    (singleMapHomologicalComplex (tensorLeft M) c₀ 0).hom.app N)

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (g : RingedToposMorphism R S)

/-- The degree-zero summand of the single-complex pairing recovers the module pairing. -/
theorem singlePairing_zero {M N : (SheafOfModules.{w} (ringCatSheaf R))} (e : M ⊗ N ⟶ 𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) :
    ιTensorObj ((s₀[(SheafOfModules.{w} (ringCatSheaf R))]).obj M) ((s₀[(SheafOfModules.{w} (ringCatSheaf R))]).obj N) 0 0 0 rfl ≫
        (row[(SheafOfModules.{w} (ringCatSheaf R)),M,N] ≫ (s₀[(SheafOfModules.{w} (ringCatSheaf R))]).map e).f 0 ≫ u₀[𝟙_ (SheafOfModules.{w} (ringCatSheaf R))] =
      (u₀[M] ⊗ₘ u₀[N]) ≫ e := by
  simp only [HomologicalComplex.comp_f, single_map_f_self,
    singleMapHomologicalComplex_hom_app_self, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, Functor.ι_mapBifunctorSingleRowZeroNatIso_hom_app_f,
    MonoidalCategory.tensorHom_def, Category.assoc]
  rfl

variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))] [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

/-- The pullback of a pairing of flat modules in degree zero is computed
by pulling back the original pairing, including the two comparison maps. -/
theorem singlePairing_pullback [hadd : (modulePullback R S g).Additive]
    {M N : (SheafOfModules.{w} (ringCatSheaf R))} {M' N' : (SheafOfModules.{w} (ringCatSheaf S))} (hM : _root_.Flat R M) (hN : _root_.Flat R N)
    (a : (modulePullback R S g).obj M ⟶ M') (b : (modulePullback R S g).obj N ⟶ N')
    (e : M ⊗ N ⟶ 𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) (e' : M' ⊗ N' ⟶ 𝟙_ (SheafOfModules.{w} (ringCatSheaf S))) :
    let G := modulePullback R S g
    letI : G.Monoidal := modulePullbackMonoidal R S g
    let P := (SchemeFlatCochain.sourceData R).flatKFlat
    let Q := (SchemeFlatCochain.sourceData S).flatKFlat
    letI : P.IsMonoidal := flat_kflat_monoidal_closure R
    letI : Q.IsMonoidal := flat_kflat_monoidal_closure S
    let F := flatKFlatCochainPullback R S g
    letI : F.Monoidal := flatKFlatCochainPullbackMonoidal R S g
    let x : P.FullSubcategory := ⟨(s₀[(SheafOfModules.{w} (ringCatSheaf R))]).obj M, ringedSiteSingleIsFlatKFlat R M 0 hM⟩
    let y : P.FullSubcategory := ⟨(s₀[(SheafOfModules.{w} (ringCatSheaf R))]).obj N, ringedSiteSingleIsFlatKFlat R N 0 hN⟩
    let l := (singleMapHomologicalComplex G c₀ 0).hom.app M ≫ (s₀[(SheafOfModules.{w} (ringCatSheaf S))]).map a
    let r := (singleMapHomologicalComplex G c₀ 0).hom.app N ≫ (s₀[(SheafOfModules.{w} (ringCatSheaf S))]).map b
    μ G M N ≫ G.map e ≫ η G = (a ⊗ₘ b) ≫ e' →
    μ F x y ≫ F.map (P.homMk (row[(SheafOfModules.{w} (ringCatSheaf R)),M,N] ≫ (s₀[(SheafOfModules.{w} (ringCatSheaf R))]).map e) : x ⊗ y ⟶ 𝟙_ _) ≫ η F =
      (Q.homMk (HomologicalComplex.tensorHom l r ≫ row[(SheafOfModules.{w} (ringCatSheaf S)),M',N'] ≫ (s₀[(SheafOfModules.{w} (ringCatSheaf S))]).map e') :
        F.obj x ⊗ F.obj y ⟶ 𝟙_ _) := by
  intro G P Q F x y l r he
  let : P.IsMonoidal := flat_kflat_monoidal_closure R
  let : Q.IsMonoidal := flat_kflat_monoidal_closure S
  let : F.Monoidal := flatKFlatCochainPullbackMonoidal R S g
  let : G.Monoidal := modulePullbackMonoidal R S g
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.to_single_hom_ext
  rw [← cancel_mono u₀[𝟙_ (SheafOfModules.{w} (ringCatSheaf S))]]
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  change i + j = 0 at hij
  by_cases hi : i = 0
  · subst i
    obtain rfl : j = 0 := by omega
    let v := row[(SheafOfModules.{w} (ringCatSheaf R)),M,N] ≫ (s₀[(SheafOfModules.{w} (ringCatSheaf R))]).map e
    let v' := row[(SheafOfModules.{w} (ringCatSheaf S)),M',N'] ≫ (s₀[(SheafOfModules.{w} (ringCatSheaf S))]).map e'
    have hl : l.f 0 ≫ u₀[M'] = G.map u₀[M] ≫ a := by
      simp only [l, HomologicalComplex.comp_f, singleMapHomologicalComplex_hom_app_self,
        single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    have hr : r.f 0 ≫ u₀[N'] = G.map u₀[N] ≫ b := by
      simp only [r, HomologicalComplex.comp_f, singleMapHomologicalComplex_hom_app_self,
        single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    have hμ := flatKFlatCochainPullback_ι_μ R S g x y 0 0 0 rfl
    have hη := flatKFlatCochainPullback_η_f R S g
    change ιTensorObj (F.obj x).obj (F.obj y).obj 0 0 0 rfl ≫
        ((μ F x y).hom.f 0 ≫ G.map (v.f 0) ≫ (η F).hom.f 0) ≫ u₀[𝟙_ (SheafOfModules.{w} (ringCatSheaf S))] =
      ιTensorObj (F.obj x).obj (F.obj y).obj 0 0 0 rfl ≫
        ((HomologicalComplex.tensorHom l r).f 0 ≫ v'.f 0) ≫ u₀[𝟙_ (SheafOfModules.{w} (ringCatSheaf S))]
    simp only [Category.assoc]
    rw [reassoc_of% hμ, hη, ← G.map_comp_assoc, ← G.map_comp_assoc]
    have hv : ιTensorObj x.obj y.obj 0 0 0 rfl ≫ v.f 0 ≫ u₀[𝟙_ (SheafOfModules.{w} (ringCatSheaf R))] =
        (u₀[M] ⊗ₘ u₀[N]) ≫ e := singlePairing_zero R e
    rw [Category.assoc (ιTensorObj x.obj y.obj _ _ _ _), hv, G.map_comp, Category.assoc,
      ← μ_natural_assoc, he]
    have ht : ιTensorObj (F.obj x).obj (F.obj y).obj 0 0 0 rfl ≫
        (HomologicalComplex.tensorHom l r).f 0 =
        (l.f 0 ⊗ₘ r.f 0) ≫ ιTensorObj ((s₀[(SheafOfModules.{w} (ringCatSheaf S))]).obj M')
          ((s₀[(SheafOfModules.{w} (ringCatSheaf S))]).obj N') 0 0 0 rfl :=
      HomologicalComplex.ι_tensorHom l r 0 0 0 rfl
    dsimp only [v']
    rw [reassoc_of% ht, singlePairing_zero S e',
      MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, hl, hr]
  · let := TauCeti.SheafOfModules.monoidalPreadditive S
    have hz := G.map_isZero (isZero_single_obj_X c₀ 0 M i hi)
    exact ((tensorRight ((F.obj y).obj.X j)).map_isZero hz).eq_of_src _ _

end

section
local notation "c₀" => ComplexShape.up ℤ
local notation "s₀[" A "]" => single A c₀ 0
local notation "u₀[" M "]" => Iso.hom (singleObjXSelf c₀ 0 M)
set_option quotPrecheck false in
local notation "row[" A "," M "," N "]" =>
  (((curriedTensor A).mapBifunctorSingleRowZeroNatIso M).hom.app ((s₀[A]).obj N) ≫
    (singleMapHomologicalComplex (tensorLeft M) c₀ 0).hom.app N)


variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]

local notation "D₀[" A "]" => DerivedCategory.singleFunctor A 0

/-- Uncurrying a map to an ordinary dual after passage to singles and
comparison with the derived dual gives the original degree-zero pairing. -/
theorem uncurry_singleDual_map {M N : (SheafOfModules.{w} (ringCatSheaf R))} (hM : _root_.Flat R M)
    (hN : _root_.Flat R N) (hD : _root_.Flat R ((ihom M).obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))))
    (b : N ⟶ (ihom M).obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))) :
    letI := derived_monoidal_structure R
    letI := derivedSheafMonoidalClosedData R
    uncurry ((D₀[(SheafOfModules.{w} (ringCatSheaf R))]).map b ≫ ringedSiteDerivedSingleDual R M hM hD) =
      (ringedSiteDerivedSingleTensorIso R M N 0 hM hN).hom ≫
        (D₀[(SheafOfModules.{w} (ringCatSheaf R))]).map (uncurry b) ≫ (ringedSiteDerivedTensorUnitIso R).inv := by
  let := derived_monoidal_structure R
  letI := derivedSheafMonoidalClosedData R
  have hd : ringedSiteDerivedSingleDual R M hM hD =
      curry ((ringedSiteDerivedSingleTensorIso R M _ 0 hM hD).hom ≫
        (D₀[(SheafOfModules.{w} (ringCatSheaf R))]).map ((ihom.ev M).app (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))) ≫ (ringedSiteDerivedTensorUnitIso R).inv) := rfl
  have hn := ringedSiteDerivedSingleTensorIso_naturality R 0 (𝟙 M) b hM hN hM hD
  rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at hn
  rw [hd, uncurry_natural_left, uncurry_curry, reassoc_of% hn,
    uncurry_eq, Functor.map_comp, Category.assoc]

/-- For maps from flat K-flat complexes into two single complexes, evaluating
after localization agrees with localizing the induced pairing of complexes. -/
theorem singleDual_localized_pairing {M N : (SheafOfModules.{w} (ringCatSheaf R))} (hM : _root_.Flat R M)
    (hN : _root_.Flat R N) (hD : _root_.Flat R ((ihom M).obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))))
    (b : N ⟶ (ihom M).obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))) :
    letI := derived_monoidal_structure R
    letI := derivedSheafMonoidalClosedData R
    let P := (SchemeFlatCochain.sourceData R).flatKFlat
    letI := (SchemeFlatCochain.sourceData R).monoidal
    letI : P.IsMonoidal := flat_kflat_monoidal_closure R
    let q : P.FullSubcategory ⥤ DerivedCategory (SheafOfModules.{w} (ringCatSheaf R)) := P.ι ⋙ DerivedCategory.Q
    letI : q.Monoidal := SchemeFlatCochain.quotientMonoidal R
    ∀ (x y : P.FullSubcategory) (l : x.obj ⟶ (s₀[(SheafOfModules.{w} (ringCatSheaf R))]).obj M) (r : y.obj ⟶ (s₀[(SheafOfModules.{w} (ringCatSheaf R))]).obj N),
    (DerivedCategory.Q.map l ⊗ₘ DerivedCategory.Q.map r) ≫
        uncurry ((D₀[(SheafOfModules.{w} (ringCatSheaf R))]).map b ≫ ringedSiteDerivedSingleDual R M hM hD) =
      μ q x y ≫ q.map (P.homMk (HomologicalComplex.tensorHom l r ≫ row[(SheafOfModules.{w} (ringCatSheaf R)),M,N] ≫
        (s₀[(SheafOfModules.{w} (ringCatSheaf R))]).map (uncurry b)) : x ⊗ y ⟶ 𝟙_ _) ≫ η q := by
  intro P q x y l r
  letI := derived_monoidal_structure R
  letI := derivedSheafMonoidalClosedData R
  letI := (SchemeFlatCochain.sourceData R).monoidal
  let : P.IsMonoidal := flat_kflat_monoidal_closure R
  letI : q.Monoidal := SchemeFlatCochain.quotientMonoidal R
  have hu : (ringedSiteDerivedTensorUnitIso R).inv = η q :=
    congrArg Iso.inv (Iso.ext (ringedSiteDerivedTensorUnitIso_hom_eq R))
  let m : P.FullSubcategory := ⟨(s₀[(SheafOfModules.{w} (ringCatSheaf R))]).obj M, ringedSiteSingleIsFlatKFlat R M 0 hM⟩
  let n : P.FullSubcategory := ⟨(s₀[(SheafOfModules.{w} (ringCatSheaf R))]).obj N, ringedSiteSingleIsFlatKFlat R N 0 hN⟩
  let L : x ⟶ m := P.homMk l
  let H : y ⟶ n := P.homMk r
  let v : m ⊗ n ⟶ 𝟙_ P.FullSubcategory := P.homMk (row[(SheafOfModules.{w} (ringCatSheaf R)),M,N] ≫ (s₀[(SheafOfModules.{w} (ringCatSheaf R))]).map (uncurry b))
  rw [uncurry_singleDual_map R hM hN hD b, hu]
  have ht : (ringedSiteDerivedSingleTensorIso R M N 0 hM hN).hom =
      μ q m n ≫ DerivedCategory.Q.map row[(SheafOfModules.{w} (ringCatSheaf R)),M,N] := rfl
  rw [ht, Category.assoc]
  have hv : DerivedCategory.Q.map row[(SheafOfModules.{w} (ringCatSheaf R)),M,N] ≫ (D₀[(SheafOfModules.{w} (ringCatSheaf R))]).map (uncurry b) = q.map v :=
    (DerivedCategory.Q.map_comp _ _).symm
  rw [reassoc_of% hv]
  change (q.map L ⊗ₘ q.map H) ≫ μ q m n ≫ q.map v ≫ η q =
    μ q x y ≫ q.map ((L ⊗ₘ H) ≫ v) ≫ η q
  rw [μ_natural_assoc, q.map_comp, Category.assoc]

end

section
local notation "c₀" => ComplexShape.up ℤ
local notation "s₀[" A "]" => single A c₀ 0
variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (g : RingedToposMorphism R S)

variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))] [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

local notation "D₀[" A "]" => DerivedCategory.singleFunctor A 0
open MonoidalClosed

/-- A square comparing two module pairings under pullback lifts to the
corresponding square for their derived degree-zero dual comparisons. -/
theorem singleDual_pullback_of_pairing
    {M N : (SheafOfModules.{w} (ringCatSheaf R))} {M' N' : (SheafOfModules.{w} (ringCatSheaf S))} (hM : _root_.Flat R M) (hN : _root_.Flat R N)
    (hM' : _root_.Flat S M') (hN' : _root_.Flat S N')
    (hD : _root_.Flat R ((ihom M).obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))))
    (hD' : _root_.Flat S ((ihom M').obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))))
    (a : (modulePullback R S g).obj M ⟶ M') (b : (modulePullback R S g).obj N ⟶ N')
    (u : N ⟶ (ihom M).obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))) (v : N' ⟶ (ihom M').obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))) :
    let G := modulePullback R S g
    letI : G.Monoidal := modulePullbackMonoidal R S g
    letI := derived_monoidal_structure R
    letI := derived_monoidal_structure S
    letI := derivedSheafMonoidalClosedData R
    letI := derivedSheafMonoidalClosedData S
    let L := ringedToposTotalLeftPullback R S g
    letI : L.Monoidal := (pullback_symmetric_monoidal R S g).toMonoidal
    let p := ringedToposSinglePullbackComparison g 0 M ≫ (D₀[(SheafOfModules.{w} (ringCatSheaf S))]).map a
    let q := ringedToposSinglePullbackComparison g 0 N ≫ (D₀[(SheafOfModules.{w} (ringCatSheaf S))]).map b
    b ≫ v ≫ (pre a).app (𝟙_ (SheafOfModules.{w} (ringCatSheaf S))) = G.map u ≫ monoidalInternalDualComparison G M →
    q ≫ ((D₀[(SheafOfModules.{w} (ringCatSheaf S))]).map v ≫ ringedSiteDerivedSingleDual S M' hM' hD') ≫
      (pre p).app (𝟙_ _) =
    L.map ((D₀[(SheafOfModules.{w} (ringCatSheaf R))]).map u ≫ ringedSiteDerivedSingleDual R M hM hD) ≫
      monoidalInternalDualComparison L ((D₀[(SheafOfModules.{w} (ringCatSheaf R))]).obj M) := by
  intro G L p q h
  letI : G.Monoidal := modulePullbackMonoidal R S g
  letI : G.Additive := (modulePullback_preserves_kflat_and_quasi_iso R S g).choose
  letI := derived_monoidal_structure R
  letI := derived_monoidal_structure S
  letI := derivedSheafMonoidalClosedData R
  letI := derivedSheafMonoidalClosedData S
  letI : L.Monoidal := (pullback_symmetric_monoidal R S g).toMonoidal
  let P := (SchemeFlatCochain.sourceData R).flatKFlat
  let Q := (SchemeFlatCochain.sourceData S).flatKFlat
  letI := (SchemeFlatCochain.sourceData R).monoidal
  letI := (SchemeFlatCochain.sourceData S).monoidal
  letI : P.IsMonoidal := flat_kflat_monoidal_closure R
  letI : Q.IsMonoidal := flat_kflat_monoidal_closure S
  let F := flatKFlatCochainPullback R S g
  letI : F.Monoidal := flatKFlatCochainPullbackMonoidal R S g
  let qR : P.FullSubcategory ⥤ DerivedCategory (SheafOfModules.{w} (ringCatSheaf R)) := P.ι ⋙ DerivedCategory.Q
  let qS : Q.FullSubcategory ⥤ DerivedCategory (SheafOfModules.{w} (ringCatSheaf S)) := Q.ι ⋙ DerivedCategory.Q
  letI : qR.Monoidal := SchemeFlatCochain.quotientMonoidal R
  letI : qS.Monoidal := SchemeFlatCochain.quotientMonoidal S
  let x : P.FullSubcategory := ⟨(s₀[(SheafOfModules.{w} (ringCatSheaf R))]).obj M, ringedSiteSingleIsFlatKFlat R M 0 hM⟩
  let y : P.FullSubcategory := ⟨(s₀[(SheafOfModules.{w} (ringCatSheaf R))]).obj N, ringedSiteSingleIsFlatKFlat R N 0 hN⟩
  let l := (singleMapHomologicalComplex G c₀ 0).hom.app M ≫ (s₀[(SheafOfModules.{w} (ringCatSheaf S))]).map a
  let r := (singleMapHomologicalComplex G c₀ 0).hom.app N ≫ (s₀[(SheafOfModules.{w} (ringCatSheaf S))]).map b
  let c := ringedToposPullbackCochainComparison R S g
  have he := congrArg MonoidalClosed.uncurry h.symm
  rw [uncurry_map_comp_monoidalInternalDualComparison, uncurry_comp_pre_app_unit] at he
  have hv := singlePairing_pullback R S g hM hN a b (uncurry u) (uncurry v) he
  have hp : L.map (𝟙 (qR.obj x)) ≫ p = c.app x.obj ≫ DerivedCategory.Q.map l := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    dsimp only [p, l]
    rw [ringedToposSinglePullbackComparison_eq_comp, Functor.map_comp, Category.assoc]
    rfl
  have hq : L.map (𝟙 (qR.obj y)) ≫ q = c.app y.obj ≫ DerivedCategory.Q.map r := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    dsimp only [q, r]
    rw [ringedToposSinglePullbackComparison_eq_comp, Functor.map_comp, Category.assoc]
    rfl
  have h₁ := singleDual_localized_pairing R hM hN hD u x y (𝟙 _) (𝟙 _)
  have h₂ := singleDual_localized_pairing S hM' hN' hD' v (F.obj x) (F.obj y) l r
  have hi : HomologicalComplex.tensorHom (𝟙 x.obj) (𝟙 y.obj) = 𝟙 _ :=
    HomologicalComplex.mapBifunctorMap_id _ _ _ _
  simp only [CategoryTheory.Functor.map_id, hi] at h₁
  symm
  refine map_dualEvaluation_eq qR qS F L (fun z => c.app z.obj) (fun f => c.naturality f.hom)
    (ringedToposTotalLeftPullback_μ_flatKFlat R S g)
    (ringedToposTotalLeftPullback_η_flatKFlat R S g) (P₀ := x) (D₀ := y)
    (𝟙 _) (𝟙 _) (DerivedCategory.Q.map l) (DerivedCategory.Q.map r) p q hp hq _ _ hv _ _ ?_ h₂
  exact h₁

end

end HodgeAtoms.Stack


