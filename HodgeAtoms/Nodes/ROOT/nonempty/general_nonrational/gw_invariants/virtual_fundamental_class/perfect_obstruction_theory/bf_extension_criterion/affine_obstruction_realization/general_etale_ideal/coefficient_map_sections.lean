module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleCoefficientMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentStructureKernelSquareZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleQuotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.conormal_transport.normalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_map_cycle_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartHomEquivComponent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.ringedIsoOfEq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.coefficient_map_sections_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.coefficient_map_sections_helpers
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "schemeMapToEtaleRingedTopos" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "EtaleRing" T:max =>
  ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)

set_option quotPrecheck false in
local notation "EtaleStructureMap" i:max => (schemeMapToEtaleRingedTopos i).structureMap

/-- In the derived category of an abelian category, for an isomorphism `f : A ≅ B` and
a map `g : A ⟶ C`, the inverse of the degree-`-1` homology map of the single complex
of `f`, followed by that of `g`, is, under the canonical homology-single comparison
`singleFunctorCompHomologyFunctorIso`, the map `f⁻¹ ≫ g` in the abelian category. -/
theorem inv_homology_single_map_comp
    {D : Type*} [Category D] [Abelian D] [HasDerivedCategory D]
    {A B C : D} (f : A ≅ B) (g : A ⟶ C) :
    let S := DerivedCategory.singleFunctor D (-1)
    let H := DerivedCategory.homologyFunctor D (-1)
    let β := DerivedCategory.singleFunctorCompHomologyFunctorIso D (-1)
    β.inv.app B ≫ (H.mapIso (S.mapIso f)).inv ≫ H.map (S.map g) ≫ β.hom.app C =
      f.inv ≫ g := by
  intro S H β
  have hnat_f : H.map (S.map f.hom) ≫ β.hom.app B = β.hom.app A ≫ f.hom := by
    simpa [Functor.comp_map] using β.hom.naturality f.hom
  have hnat_g : H.map (S.map g) ≫ β.hom.app C = β.hom.app A ≫ g := by
    simpa [Functor.comp_map] using β.hom.naturality g
  have hSf : H.map (S.map f.hom) = β.hom.app A ≫ f.hom ≫ β.inv.app B := by
    calc
      H.map (S.map f.hom)
          = (H.map (S.map f.hom) ≫ β.hom.app B) ≫ β.inv.app B := by
              rw [Category.assoc, Iso.hom_inv_id_app]
              exact (Category.comp_id (H.map (S.map f.hom))).symm
      _ = (β.hom.app A ≫ f.hom) ≫ β.inv.app B := by rw [hnat_f]
      _ = β.hom.app A ≫ f.hom ≫ β.inv.app B := by rw [Category.assoc]
  have hSf_inv : (H.mapIso (S.mapIso f)).inv = β.hom.app B ≫ f.inv ≫ β.inv.app A := by
    have hhom : (H.mapIso (S.mapIso f)).hom = H.map (S.map f.hom) := rfl
    have hcomp :
        (H.mapIso (S.mapIso f)).hom ≫ (β.hom.app B ≫ f.inv ≫ β.inv.app A) =
          𝟙 (H.obj (S.obj A)) := by
      rw [hhom, hSf]
      simp only [Category.assoc, Functor.comp_obj, Functor.id_obj,
        Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_app,
        Category.comp_id]
      rfl
    have := (Iso.eq_inv_comp (H.mapIso (S.mapIso f)) (f := 𝟙 (H.obj (S.obj A)))
      (g := β.hom.app B ≫ f.inv ≫ β.inv.app A)).mpr hcomp
    simpa using this.symm
  have hSg : H.map (S.map g) = β.hom.app A ≫ g ≫ β.inv.app C := by
    calc
      H.map (S.map g)
          = (H.map (S.map g) ≫ β.hom.app C) ≫ β.inv.app C := by
              rw [Category.assoc, Iso.hom_inv_id_app]
              exact (Category.comp_id (H.map (S.map g))).symm
      _ = (β.hom.app A ≫ g) ≫ β.inv.app C := by rw [hnat_g]
      _ = β.hom.app A ≫ g ≫ β.inv.app C := by rw [Category.assoc]
  rw [hSf_inv, hSg]
  simp only [Category.assoc, Functor.comp_obj, Functor.id_obj,
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- The value of `squareZeroEtaleCoefficientMap` on a pulled-back section of the
quotient-ring conormal kernel: the image of a class represented by a function in
the ideal is the class represented by its pull-back along the square of thickenings. -/
theorem squareZeroEtaleCoefficientMap_sections
    {T T' U U' : Scheme.{u}}
    {i : T ⟶ T'} {j : U ⟶ U'}
    (hi : IsSquareZeroThickening i) (hj : IsSquareZeroThickening j)
    {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing T))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing U))] :
    let φi := EtaleStructureMap i
    let φj := EtaleStructureMap j
    let Ji := cotangentKernelInQuotientRing.{u + 1} φi
    let Jj := cotangentKernelInQuotientRing.{u + 1} φj
    let mi := (cotangentSquareZeroKernel_existsUnique φi
      (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose
    let mj := (cotangentSquareZeroKernel_existsUnique φj
      (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).exists.choose
    let sq := CategoryTheory.Sheaf.RingedToposMorphism.squareBaseRingMap
      (schemeMapToEtaleRingedTopos i) (schemeMapToEtaleRingedTopos j)
      (schemeMapToEtaleRingedTopos b) (schemeMapToEtaleRingedTopos a)
      (squareZeroSchemeEtaleSquare_exists w).choose
    let c := squareZeroEtaleCoefficientMap hi hj w
    ∀ (V : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject (schemeStack U).toSchPseudofunctor)
      (p : ((schemeMapToEtaleRingedTopos a).geometric.L.obj
            ((presheafToSheaf (etaleTopology (schemeStack T).toSchPseudofunctor)
              (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op W))
      (x : Ji.val.obj (op V)),
      (mj.val.app (op W)).hom
          ((c.val.app (op W)).hom
            (modulePullbackPointValue (schemeMapToEtaleRingedTopos a) Ji p x)) =
        cotangentPulledBackRingSections (schemeMapToEtaleRingedTopos a).geometric sq.1 p
          ((mi.val.app (op V)).hom x) := by
  dsimp only
  intro V W p x
  let φi := EtaleStructureMap i
  let φj := EtaleStructureMap j
  let Ji := cotangentKernelInQuotientRing.{u + 1} φi
  let Jj := cotangentKernelInQuotientRing.{u + 1} φj
  let hsurji := (squareZeroEtaleQuotient i hi).1
  let hsqi := (squareZeroEtaleQuotient i hi).2
  let hsurjj := (squareZeroEtaleQuotient j hj).1
  let hsqq := (squareZeroEtaleQuotient j hj).2
  let mi := (cotangentSquareZeroKernel_existsUnique φi hsurji hsqi).exists.choose
  let hmi := (cotangentSquareZeroKernel_existsUnique φi hsurji hsqi).exists.choose_spec
  let mj := (cotangentSquareZeroKernel_existsUnique φj hsurjj hsqq).exists.choose
  let hmj := (cotangentSquareZeroKernel_existsUnique φj hsurjj hsqq).exists.choose_spec
  let f := schemeMapToEtaleRingedTopos i
  let f' := schemeMapToEtaleRingedTopos j
  let g := schemeMapToEtaleRingedTopos a
  let h := schemeMapToEtaleRingedTopos b
  let e := (squareZeroSchemeEtaleSquare_exists w).choose
  let sq := RingedToposMorphism.squareBaseRingMap f f' h g e
  let c := squareZeroEtaleCoefficientMap hi hj w
  let ψi := (sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
      (forget₂ CommRingCat RingCat.{u + 1})).map φi ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1}
      (etaleTopology (schemeStack T).toSchPseudofunctor)).inv.app (EtaleRing T)
  let ψj := (sheafCompose (etaleTopology (schemeStack U).toSchPseudofunctor)
      (forget₂ CommRingCat RingCat.{u + 1})).map φj ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1}
      (etaleTopology (schemeStack U).toSchPseudofunctor)).inv.app (EtaleRing U)
  let Ki := cotangentCochainComplexOfSheafMap.{u + 1} φi
  let Kj := cotangentCochainComplexOfSheafMap.{u + 1} φj
  let Li : DerivedCategory (SheafOfModules.{u + 1} (EtaleRing T)) :=
    DerivedCategory.Q.obj Ki
  let Lj : DerivedCategory (SheafOfModules.{u + 1} (EtaleRing U)) :=
    DerivedCategory.Q.obj Kj
  let trunc_i := cotangentSquareZeroQuotientTruncation φi hsurji hsqi
  let trunc_j := cotangentSquareZeroQuotientTruncation φj hsurjj hsqq
  have hLi : Li.IsLE (-1) := cotangentSquareZeroQuotient_isLE_neg_one φi hsurji hsqi
  have hLj : Lj.IsLE (-1) := cotangentSquareZeroQuotient_isLE_neg_one φj hsurjj hsqq
  let F := Sheaf.ringedToposTotalLeftPullback
    (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
    (structureSheafCommRing (schemeStack U).toSchPseudofunctor) g
  have hFK : (F.obj Li).IsLE (-1) := by
    have hS := Sheaf.ringedToposTotalLeftPullback_structures
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack U).toSchPseudofunctor) g
    exact hS.2.1 (-1) Li hLi
  let G := Sheaf.modulePullback
    (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
    (structureSheafCommRing (schemeStack U).toSchPseudofunctor) g
  let ST := DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (EtaleRing T)) (-1)
  let SU := DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (EtaleRing U)) (-1)
  let H := DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (EtaleRing T)) (-1)
  let HU := DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (EtaleRing U)) (-1)
  let βU := DerivedCategory.singleFunctorCompHomologyFunctorIso
    (SheafOfModules.{u + 1} (EtaleRing U)) (-1)
  let qi : Li ⟶ ST.obj Ji :=
    (DerivedCategory.TStructure.t.truncGEπ (-1)).app Li ≫
      trunc_i.hom ≫
      ((DerivedCategory.singleFunctors (SheafOfModules.{u + 1} (EtaleRing T))).shiftIso 1 (-1) 0 (by simp)).hom.app Ji
  let qj : Lj ⟶ SU.obj Jj :=
    (DerivedCategory.TStructure.t.truncGEπ (-1)).app Lj ≫
      trunc_j.hom ≫
      ((DerivedCategory.singleFunctors (SheafOfModules.{u + 1} (EtaleRing U))).shiftIso 1 (-1) 0 (by simp)).hom.app Jj
  let θi : H.obj Li ⟶ Ji := homologyToSingleAddEquiv Li (-1) hLi Ji qi
  let θj : HU.obj Lj ⟶ Jj := homologyToSingleAddEquiv Lj (-1) hLj Jj qj
  let u : F.obj Li ⟶ SU.obj (G.obj Ji) :=
    F.map qi ≫ ringedToposSinglePullbackComparison g (-1) Ji
  let Base : F.obj Li ⟶ Lj := ringedToposCotangentBaseChange f f' h g e
  let d : F.obj Li ⟶ SU.obj Jj := Base ≫ qj
  have hc : u ≫ SU.map c = d := by
    have h0 := squareZeroEtaleCoefficientMap_eq (T := T) (T' := T') (U := U) (U' := U')
      (i := i) (j := j) hi hj (a := a) (b := b) w
    dsimp only at h0
    rw [show u = F.map qi ≫ ringedToposSinglePullbackComparison g (-1) Ji from rfl]
    rw [Category.assoc]
    rw [show d = ringedToposCotangentBaseChange f f' h g e ≫ qj from rfl]
    simpa only [qi, qj, Li, Lj, F, SU, f, f', g, h, e, sq, trunc_i, trunc_j,
      Ki, Kj, φi, φj, hsurji, hsqi, hsurjj, hsqq, Ji, Jj,
      Functor.id_obj, dmEtaleCotangentComplex, ringedToposCotangentComplex] using h0
  have hβc : HU.map (SU.map c) ≫ βU.hom.app Jj = βU.hom.app (G.obj Ji) ≫ c := by
    simpa [Functor.comp_map] using βU.hom.naturality c
  have hmap := congrArg (fun k => HU.map k) hc
  have heq1 : HU.map u ≫ βU.hom.app (G.obj Ji) ≫ c = HU.map d ≫ βU.hom.app Jj := by
    calc
      HU.map u ≫ βU.hom.app (G.obj Ji) ≫ c
          = HU.map u ≫ (βU.hom.app (G.obj Ji) ≫ c) := rfl
      _ = HU.map u ≫ (HU.map (SU.map c) ≫ βU.hom.app Jj) := by rw [← hβc]
      _ = (HU.map u ≫ HU.map (SU.map c)) ≫ βU.hom.app Jj := by rw [← Category.assoc]
      _ = HU.map (u ≫ SU.map c) ≫ βU.hom.app Jj := by rw [← Functor.map_comp]
      _ = HU.map d ≫ βU.hom.app Jj := by rw [hmap]
  let IsoF := derivedPullbackTopHomologyIso g Li (-1) hLi
  have hu_eq : HU.map u ≫ βU.hom.app (G.obj Ji) = IsoF.hom ≫ G.map θi := by
    have h := homologyToSingleAddEquiv_pullback (f := g) (L := Li) (-1) hLi hFK (N := Ji) (d := qi)
    simp only [homologyToSingleAddEquiv_apply] at h
    simpa only [u, IsoF, θi, homologyToSingleAddEquiv_apply] using h
  have heq2 : IsoF.hom ≫ G.map θi ≫ c = HU.map Base ≫ θj := by
    calc
      IsoF.hom ≫ G.map θi ≫ c
          = (IsoF.hom ≫ G.map θi) ≫ c := by rw [← Category.assoc]
      _ = (HU.map u ≫ βU.hom.app (G.obj Ji)) ≫ c := by rw [← hu_eq]
      _ = HU.map u ≫ βU.hom.app (G.obj Ji) ≫ c := by rw [Category.assoc]
      _ = HU.map d ≫ βU.hom.app Jj := heq1
      _ = HU.map (Base ≫ qj) ≫ βU.hom.app Jj := by dsimp only [d]
      _ = (HU.map Base ≫ HU.map qj) ≫ βU.hom.app Jj := by rw [Functor.map_comp]
      _ = HU.map Base ≫ HU.map qj ≫ βU.hom.app Jj := by rw [Category.assoc]
      _ = HU.map Base ≫ θj := by
            simp only [θj, homologyToSingleAddEquiv_apply, HU, βU]
  let y := (mi.val.app (op V)).hom x
  have hy_ker : φi.hom.app (op V) y = 0 :=
    (hmi.2.2.1 V y).mpr ⟨x, rfl⟩
  let y' := cotangentPulledBackRingSections g.geometric sq.1 p y
  have hy'_ker : φj.hom.app (op W) y' = 0 := by
    have hsq := cotangentPulledBackRingSections_square
      (g := g.geometric) (φ := φi) (φ' := φj)
      (a := sq.1) (b := g.structureMap) (comm := sq.2) (V := V) (U := W) p
    have hval : φj.hom.app (op W) (cotangentPulledBackRingSections g.geometric sq.1 p y) =
        cotangentPulledBackRingSections g.geometric g.structureMap p (φi.hom.app (op V) y) := by
      convert congrArg (fun f => f y) hsq using 2 <;> rfl
    change φj.hom.app (op W) y' = 0
    rw [hval, hy_ker, map_zero]
  obtain ⟨x', hx'⟩ := (hmj.2.2.1 W y').mp hy'_ker
  have hx'' : (mj.val.app (op W)).hom x' = y' := hx'
  obtain ⟨s_i, hs_i_eta, hs_i_kernel⟩ :=
    exists_cotangentKernelInSourceRing_lift φi hsurji hsqi V x
  obtain ⟨s_j, hs_j_eta, hs_j_kernel⟩ :=
    exists_cotangentKernelInSourceRing_lift φj hsurjj hsqq W x'
  let HFi := (DerivedCategory.homologyFunctorFactors (SheafOfModules.{u + 1} (EtaleRing T)) (-1)).app Ki
  obtain ⟨z, hz_i_cycle_kernel, hz_i_theta⟩ :=
    exists_cycle_cotangentSquareZeroQuotientTruncation φi hsurji hsqi hLi V s_i
  let κi : (H.obj Li).val.obj (op V) :=
    ((Ki.homologyπ (-1) ≫ HFi.inv).val.app (op V)) z
  have hz_i_cycle' : (Ki.iCycles (-1)).val.app (op V) z = cotangentConormalCycleValue φi V y := by
    rw [hz_i_cycle_kernel]
    rw [show (kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 _) ψi)).val.app (op V) s_i = y from hs_i_kernel]
  have hκi : (θi.val.app (op V)).hom κi = x := by
    exact hz_i_theta.trans hs_i_eta
  let HFj := (DerivedCategory.homologyFunctorFactors (SheafOfModules.{u + 1} (EtaleRing U)) (-1)).app Kj
  obtain ⟨z', hz_j_cycle_kernel, hz_j_theta⟩ :=
    exists_cycle_cotangentSquareZeroQuotientTruncation φj hsurjj hsqq hLj W s_j
  have hz_j_cycle' : (Kj.iCycles (-1)).val.app (op W) z' = cotangentConormalCycleValue φj W y' := by
    rw [hz_j_cycle_kernel]
    have hsk : (kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 _) ψj)).val.app (op W) s_j = y' := by
      rw [hs_j_kernel]
      exact hx''
    rw [hsk]
  have hcycle := ringedToposCotangentMap_value_on_cycle
    (φ := φi) (φ' := φj) (g := g) (a := sq.1) (comm := sq.2)
    (hK := hLi) (V := V) (U := W) (p := p) (y := y) (z := z)
    (hz := hz_i_cycle') (z' := z') (hz' := hz_j_cycle')
  let pullκ : (G.obj (H.obj Li)).val.obj (op W) :=
    modulePullbackPointValue g (H.obj Li) p κi
  let α : (HU.obj (F.obj Li)).val.obj (op W) :=
    (IsoF.inv.val.app (op W)).hom pullκ
  have iso_eval_hom_inv : ∀ {X Y : SheafOfModules.{u + 1} (EtaleRing U)}
      (e : X ≅ Y) (Z : AlgebraicSpaceEtaleObject (schemeStack U).toSchPseudofunctor)
      (x : Y.val.obj (op Z)),
      (e.hom.val.app (op Z)).hom ((e.inv.val.app (op Z)).hom x) = x := by
    intro X Y e Z x
    have h := congrArg (fun m : Y ⟶ Y => (m.val.app (op Z)).hom x) e.inv_hom_id
    simp only [Stacks.SheafOfModules.comp_val_app_hom_apply, SheafOfModules.id_val,
      PresheafOfModules.id_app, ModuleCat.hom_id, LinearMap.id_apply] at h
    exact h
  have hα : (IsoF.hom.val.app (op W)).hom α = pullκ := by
    exact iso_eval_hom_inv IsoF W pullκ
  let βcls : (HU.obj Lj).val.obj (op W) :=
    ((HU.map Base).val.app (op W)).hom α
  have hBase : Base = ringedToposCotangentMap φi φj g sq.1 sq.2 := by
    dsimp only [Base, sq, φi, φj, f, f']
    rw [ringedToposCotangentBaseChange_def]
  have hHF_hom : (HFj.hom.val.app (op W)).hom βcls =
      ((Kj.homologyπ (-1)).val.app (op W)).hom z' := by
    have hcomp :
        ((IsoF.inv ≫ HU.map Base ≫ HFj.hom).val.app (op W)).hom pullκ =
          (HFj.hom.val.app (op W)).hom βcls := by
      simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
        ModuleCat.hom_comp, LinearMap.comp_apply]
      rfl
    rw [← hcomp, hBase]
    simp only [IsoF, HFj, pullκ, κi, Li, Ki, Kj, H, HU, Iso.app_hom]
    exact hcycle
  have hmj_theta : (mj.val.app (op W)).hom ((θj.val.app (op W)).hom βcls) = y' := by
    have hinvhom :
        (HFj.inv.val.app (op W)).hom ((HFj.hom.val.app (op W)).hom βcls) = βcls :=
      iso_eval_hom_inv HFj.symm W βcls
    have hβeq : βcls = (HFj.inv.val.app (op W)).hom
        (((Kj.homologyπ (-1)).val.app (op W)).hom z') := by
      rw [← hinvhom, hHF_hom]
    have hstep := congrArg (fun t => (mj.val.app (op W)).hom t) hz_j_theta
    have hker : (kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 _) ψj)).val.app (op W) s_j = y' := by
      rw [hs_j_kernel]
      exact hx''
    exact (congrArg (fun t => (mj.val.app (op W)).hom ((θj.val.app (op W)).hom t)) hβeq).trans
      (hstep.trans ((hmj.1 W s_j).trans hker))
  have hleft : ((IsoF.hom ≫ G.map θi ≫ c).val.app (op W)).hom α =
      (c.val.app (op W)).hom (modulePullbackPointValue g Ji p x) := by
    have hstep1 : ((IsoF.hom ≫ G.map θi ≫ c).val.app (op W)).hom α =
        (c.val.app (op W)).hom (((G.map θi).val.app (op W)).hom
          ((IsoF.hom.val.app (op W)).hom α)) := by
      simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
        ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [hstep1, hα]
    have hnatθ := modulePullbackPointValue_naturality g θi p κi
    have harg : ((G.map θi).val.app (op W)).hom pullκ =
        modulePullbackPointValue g Ji p x := by
      exact hnatθ.trans (congrArg (fun z => modulePullbackPointValue g Ji p z) hκi)
    rw [harg]
  have hright : ((IsoF.hom ≫ G.map θi ≫ c).val.app (op W)).hom α =
      (θj.val.app (op W)).hom βcls := by
    have heval := congrArg (fun m => (m.val.app (op W)).hom α) heq2
    simpa [βcls, SheafOfModules.comp_val, PresheafOfModules.comp_app,
      ModuleCat.hom_comp, LinearMap.comp_apply] using heval
  change (mj.val.app (op W)).hom
      ((c.val.app (op W)).hom (modulePullbackPointValue g Ji p x)) = y'
  exact (congrArg (fun z => (mj.val.app (op W)).hom z) (hleft.symm.trans hright)).trans
    hmj_theta

end HodgeAtoms.Stack
