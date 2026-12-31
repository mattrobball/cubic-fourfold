module

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_coker_pull
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_quotient_generators
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.differential_degree_derivation
public import HodgeAtoms.Nodes.Concepts.cech_cotangent_cochain_split
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.degree_pullback_iso_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.sectionPairRingEvaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SectionsComponents

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open SimplicialSpaceEtaleSite

universe u



local notation "Level" X:arg => StackInGroupoids.toSchPseudofunctor (ofAlgSpace X)
local notation "Chart" X:arg => AlgebraicSpaceEtaleObject (Level X)
local notation "Ring" X:arg => structureSheafCommRing (Level X)
local notation "Incl" D:arg n:arg => SimplicialSpaceEtaleSite.degreeInclusion D n
local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)
local notation "EtMap" X:arg Y:arg f:arg =>
  inducedEtaleRingedToposMorphism (SpaceMap f)
    (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford X)


local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)





local notation "Tot" X:arg => SimplicialSpaceEtaleSite.structureSheaf X
local notation "Top" X:arg => SimplicialSpaceEtaleSite.topology X

set_option backward.isDefEq.respectTransparency false in
private lemma degreeRestriction_choose_inv_level_diff
    {D E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (l : D ⟶ E) (k : SemiSimplexCategoryᵒᵖ)
    (V : Chart (D.obj k)) (b : (Ring (D.obj k)).obj.obj (op V)) :
    let M := (sheafDifferentialPair (Ringed l).structureMap).1
    let d := (sheafDifferentialPair (Ringed l).structureMap).2
    let s := simplicialDegreeStructureSheafIso (X := D) k
    let en := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D k)).app M
    (degreeRestriction_sheafDifferentialPair_iso_derivation l k).choose.inv.val.app (op V)
      ((sheafDifferentialPair (EtMap (D.obj k) (E.obj k) (l.app k)).structureMap).2.d b) =
    en.inv.val.app (op V) (d.d (s.hom.app (op V) b)) := by
  intro M d s en
  let zT := (degreeRestriction_sheafDifferentialPair_iso_derivation l k).choose
  have hz := (degreeRestriction_sheafDifferentialPair_iso_derivation l k).choose_spec (op V)
    (s.hom.app (op V) b)
  have hinv : s.inv.app (op V) (s.hom.app (op V) b) = b :=
    Iso.hom_inv_id_app_apply s (op V) b
  rw [hinv] at hz
  have hcancel : ∀ y : ((degreeModuleRestriction D k).obj M).val.obj (op V),
      y = zT.inv.val.app (op V) (zT.hom.val.app (op V) y) := by
    intro y
    exact congrArg (fun m => m.val.app (op V) y) zT.hom_inv_id.symm
  change zT.inv.val.app (op V)
      ((sheafDifferentialPair (EtMap (D.obj k) (E.obj k) (l.app k)).structureMap).2.d b) =
    en.inv.val.app (op V) (d.d (s.hom.app (op V) b))
  exact ((hcancel (en.inv.val.app (op V) (d.d (s.hom.app (op V) b)))).trans
    (congrArg (fun m => zT.inv.val.app (op V) m) hz)).symm

set_option backward.isDefEq.respectTransparency false in
private lemma degreeModuleRestriction_eq_iso_naturality_apply
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (k : SemiSimplexCategoryᵒᵖ)
    {X Y : SheafOfModules.{u + 1} (ringCatSheaf (Tot D))} (f : X ⟶ Y)
    (Z : Chart (D.obj k)) (y : X.val.obj (op ((Incl D k).obj Z))) :
    ((degreeModuleRestriction D k).map f).val.app (op Z)
      (((eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D k)).app X).inv.val.app
        (op Z) y) =
      (((eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D k)).app Y).inv.val.app
        (op Z) (f.val.app (op ((Incl D k).obj Z)) y)) := by
  let eW := eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D k)
  have hnat := eW.inv.naturality f
  have h := congrArg (fun m => (m.val.app (op Z)).hom y) hnat.symm
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
    LinearMap.comp_apply] at h
  simp only [Stacks.SectionsComponents.pushforward_map_val_app] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private lemma total_ring_identity
    {W U : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (p : W ⟶ U) (k : SemiSimplexCategoryᵒᵖ)
    (V : Chart (U.obj k)) (Z : Chart (W.obj k))
    (b : (Ring (U.obj k)).obj.obj (op V))
    (c : (Ring (W.obj k)).obj.obj (op Z))
    (h : (Incl W k).obj Z ⟶ (pullbackFunctor p).obj ((Incl U k).obj V))
    (s0 : globalFunctions V.V.obj)
    (hbU : (simplicialDegreeStructureSheafIso (X := U) k).hom.app (op V) b =
      (toSheafify (Top U)
        (SimplicialSpaceEtaleSite.structurePresheaf U ⋙ commRingUniverseLift.{0, u + 1})).app
          (op ((Incl U k).obj V)) (ULift.up s0))
    (hRHS : (simplicialDegreeStructureSheafIso (X := W) k).hom.app (op Z) c =
      (toSheafify (Top W)
        (SimplicialSpaceEtaleSite.structurePresheaf W ⋙ commRingUniverseLift.{0, u + 1})).app
          (op ((Incl W k).obj Z)) (ULift.up (globalFunctionsMap
            (h.hom.left.hom ≫ pullback.snd (p.app ((Incl U k).obj V).obj.right).hom
              ((Incl U k).obj V).obj.hom.hom) s0))) :
    let g := Ringed p
    let Vtot := (Incl U k).obj V
    let Ztot := (Incl W k).obj Z
    let bU := (simplicialDegreeStructureSheafIso (X := U) k).hom.app (op V) b
    let Gtot := (presheafToSheaf (Top U) (Type (u + 1))).obj (yoneda.obj Vtot)
    let u0 := ((sheafificationAdjunction (Top U) (Type (u + 1))).unit.app
      (yoneda.obj Vtot)).app (op Vtot) (𝟙 _)
    let A0 := ((g.geometric.adj.unit.app Gtot).hom.app (op Vtot)) u0
    let Ah := (g.geometric.L.obj Gtot).obj.map h.op A0
    cotangentPulledBackRingSections g.geometric g.structureMap Ah bU =
      (simplicialDegreeStructureSheafIso (X := W) k).hom.app (op Z) c := by
  intro g Vtot Ztot bU Gtot u0 A0 Ah
  let UE := sheafCompose (Top U) (forget CommRingCat.{u + 1})
  let UD := sheafCompose (Top W) (forget CommRingCat.{u + 1})
  let fTot := UD.map g.structureMap
  let PV := (pullbackFunctor p).obj Vtot
  let UnitSec := ((g.geometric.adj.unit.app (UE.obj (Tot U))).hom.app (op Vtot)) bU
  let lv := ((sheafificationAdjunction (Top U) (Type (u + 1))).homEquiv
      (yoneda.obj Vtot) (UE.obj (Tot U))).symm (yonedaEquiv.symm bU)
  let Tr := ((g.geometric.adj.homEquiv (UE.obj (Tot U)) (UD.obj (Tot W)) fTot).hom.app
      (op Vtot)) bU
  haveI hcont : (pullbackFunctor p).IsContinuous (Top U) (Top W) :=
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
  haveI hflat : RepresentablyFlat (pullbackFunctor p) :=
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).2
  have hRmap : ∀ {X Y : Sheaf (Top W) (Type (u + 1))} (m : X ⟶ Y)
      (x : (g.geometric.R.obj X).obj.obj (op Vtot)),
      (g.geometric.R.map m).hom.app (op Vtot) x = m.hom.app (op PV) x := by
    intro X Y m x
    let F := (pullbackFunctor p).sheafPushforwardContinuous (Type (u + 1)) (Top U) (Top W)
    change (ConcreteCategory.hom ((F.map m).hom.app (op Vtot))) x =
      (ConcreteCategory.hom (m.hom.app (op ((pullbackFunctor p).obj Vtot)))) x
    have h := CategoryTheory.Functor.sheafPushforwardContinuous_map_hom_app
      (pullbackFunctor p) (Type (u + 1)) (Top U) (Top W) m (op Vtot)
    have h' := congrArg (fun (k : (F.obj X).obj.obj (op Vtot) ⟶ (F.obj Y).obj.obj (op Vtot)) =>
      (ConcreteCategory.hom k) x) h
    exact h'
  have hlv_u0 : lv.hom.app (op Vtot) u0 = bU := by
    have hhom := ((sheafificationAdjunction (Top U) (Type (u + 1))).homEquiv
      (yoneda.obj Vtot) (UE.obj (Tot U))).apply_symm_apply (yonedaEquiv.symm bU)
    calc lv.hom.app (op Vtot) u0
        = yonedaEquiv (((sheafificationAdjunction (Top U) (Type (u + 1))).homEquiv
            (yoneda.obj Vtot) (UE.obj (Tot U))) lv) := by
          rw [Adjunction.homEquiv_apply]
          rfl
      _ = yonedaEquiv (yonedaEquiv.symm bU) := by rw [hhom]
      _ = bU := by simp
  have hLmap_A0 : (g.geometric.L.map lv).hom.app (op PV) A0 = UnitSec := by
    have hnat := (g.geometric.adj.unit.naturality lv)
    have hval := congrArg (fun m => m.hom.app (op Vtot) u0) hnat
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply, CategoryTheory.Functor.id_map,
      CategoryTheory.Functor.comp_map] at hval
    have hleft : ((g.geometric.adj.unit.app (UE.obj (Tot U))).hom.app (op Vtot))
        ((lv.hom.app (op Vtot)) u0) = UnitSec :=
      congrArg (fun z => ((g.geometric.adj.unit.app (UE.obj (Tot U))).hom.app (op Vtot)) z)
        hlv_u0
    have hval' : UnitSec =
        (g.geometric.R.map (g.geometric.L.map lv)).hom.app (op Vtot) A0 := by
      refine (hleft.symm.trans hval).trans ?_
      rfl
    rw [← hRmap (g.geometric.L.map lv) A0]
    exact hval'.symm
  have hunit : evaluateDirectImageSection
      (F := g.geometric.L.obj (UE.obj (Tot U))) g.geometric A0 UnitSec =
      (g.geometric.L.map lv).hom.app (op PV) A0 := by
    dsimp only [UnitSec, lv]
    have h := evaluateDirectImageSection_transpose g.geometric
      (𝟙 (g.geometric.L.obj (UE.obj (Tot U)))) A0 bU
    rw [Adjunction.homEquiv_id] at h
    refine h.trans ?_
    rw [Category.comp_id]
  have hTr_formula : Tr = (g.geometric.R.map fTot).hom.app (op Vtot) UnitSec := by
    dsimp only [Tr, UnitSec]
    rw [Adjunction.homEquiv_apply (g.geometric.adj) (UE.obj (Tot U)) (UD.obj (Tot W)) fTot]
    rfl
  have hTr_eval : evaluateDirectImageSection g.geometric A0 Tr = Tr := by
    rw [hTr_formula]
    rw [evaluateDirectImageSection_map g.geometric fTot A0 UnitSec]
    rw [hunit, hLmap_A0, hRmap fTot UnitSec]
  have hinner : fTot.hom.app (op PV) ((g.geometric.L.map lv).hom.app (op PV) A0) = Tr := by
    rw [hLmap_A0]
    exact (hTr_formula.trans (hRmap fTot UnitSec)).symm
  have hcot_Ah : cotangentPulledBackRingSections g.geometric g.structureMap Ah bU =
      ((g.geometric.L.map lv) ≫ fTot).hom.app (op Ztot) Ah := by
    exact (pulledBackRingSections_eval g.geometric g.structureMap Ah bU).symm
  have hcot_restrict : cotangentPulledBackRingSections g.geometric g.structureMap Ah bU =
      (Tot W).obj.map h.op Tr := by
    have hcomp : ((g.geometric.L.map lv) ≫ fTot).hom.app (op Ztot) Ah =
        fTot.hom.app (op Ztot) ((g.geometric.L.map lv).hom.app (op Ztot) Ah) := by
      rfl
    have h1 := NatTrans.naturality_apply (g.geometric.L.map lv).hom h.op A0
    have h2 := NatTrans.naturality_apply fTot.hom h.op
      ((g.geometric.L.map lv).hom.app (op PV) A0)
    calc cotangentPulledBackRingSections g.geometric g.structureMap Ah bU
        = ((g.geometric.L.map lv) ≫ fTot).hom.app (op Ztot) Ah := hcot_Ah
      _ = fTot.hom.app (op Ztot) ((g.geometric.L.map lv).hom.app (op Ztot) Ah) := hcomp
      _ = fTot.hom.app (op Ztot)
          ((g.geometric.L.obj (UE.obj (Tot U))).obj.map h.op
            ((g.geometric.L.map lv).hom.app (op PV) A0)) := by
          dsimp only [Ah] at h1 ⊢
          rw [h1]
      _ = (UD.obj (Tot W)).obj.map h.op
          (fTot.hom.app (op PV) ((g.geometric.L.map lv).hom.app (op PV) A0)) := h2
      _ = (UD.obj (Tot W)).obj.map h.op Tr := by rw [hinner]
      _ = (Tot W).obj.map h.op Tr := rfl
  have htrans : (Tot W).obj.map h.op Tr =
      (toSheafify (Top W)
        (SimplicialSpaceEtaleSite.structurePresheaf W ⋙ commRingUniverseLift.{0, u + 1})).app
          (op Ztot) (ULift.up (globalFunctionsMap
            (h.hom.left.hom ≫ pullback.snd (p.app Vtot.obj.right).hom Vtot.obj.hom.hom) s0)) := by
    have h := SimplicialSpaceEtaleSite.ringedToposMorphism_transpose_restrict p Vtot Ztot h s0
    dsimp only [Tr, fTot, UE, UD] at h ⊢
    rwa [← hbU] at h
  rw [hcot_restrict, htrans]
  exact hRHS.symm

/-- A generator formula on total sites restricts to the corresponding
formula on small étale sites in each degree. -/
theorem simplicialFace_degree_generator
    {W U S Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (t : U ⟶ S) (p₁ : W ⟶ Y) (p₂ : W ⟶ U) (k : SemiSimplexCategoryᵒᵖ) :
    let g := Ringed p₂
    let M := (sheafDifferentialPair (Ringed t).structureMap).1
    let N := (sheafDifferentialPair (Ringed p₁).structureMap).1
    let L := modulePullback (Tot U) (Tot W) g
    ∀ (f : L.obj M ⟶ N),
      (∀ (V : SimplicialSpaceEtaleSite U) (Z : SimplicialSpaceEtaleSite W)
        (a : (g.geometric.L.obj ((presheafToSheaf (Top U) (Type (u+1))).obj
          (yoneda.obj V))).obj.obj (op Z)) (b : (Tot U).obj.obj (op V)),
        f.val.app (op Z) (modulePullbackPointValue g M a
          ((sheafDifferentialPair (Ringed t).structureMap).2.d b)) =
        (sheafDifferentialPair (Ringed p₁).structureMap).2.d
          (cotangentPulledBackRingSections g.geometric g.structureMap a b)) →
    let r := EtMap (W.obj k) (U.obj k) (p₂.app k)
    let x := (fun (V : Chart (U.obj k)) (b : (Ring (U.obj k)).obj.obj (op V)) =>
      (degreeRestriction_sheafDifferentialPair_iso_derivation t k).choose.inv.val.app (op V)
        ((sheafDifferentialPair (EtMap (U.obj k) (S.obj k) (t.app k)).structureMap).2.d b))
    let y := (fun (V : Chart (W.obj k)) (b : (Ring (W.obj k)).obj.obj (op V)) =>
      (degreeRestriction_sheafDifferentialPair_iso_derivation p₁ k).choose.inv.val.app (op V)
        ((sheafDifferentialPair (EtMap (W.obj k) (Y.obj k) (p₁.app k)).structureMap).2.d b))
    let F := (exists_degreePullbackIso_pointValue p₂ k).choose.hom.app M ≫
      (degreeModuleRestriction W k).map f
    ∀ (V : Chart (U.obj k)) (Z : Chart (W.obj k))
      (a : (r.geometric.L.obj ((presheafToSheaf (etaleTopology (Level (U.obj k))) (Type (u+1))).obj
        (yoneda.obj V))).obj.obj (op Z)) (b : (Ring (U.obj k)).obj.obj (op V)),
      F.val.app (op Z) (modulePullbackPointValue r _ a (x V b)) =
        y Z (cotangentPulledBackRingSections r.geometric r.structureMap a b) := by
  intro g M N L f hf r x y F V Z a b
  let dM := (sheafDifferentialPair (Ringed t).structureMap).2
  let dN := (sheafDifferentialPair (Ringed p₁).structureMap).2
  let sU := simplicialDegreeStructureSheafIso (X := U) k
  let sW := simplicialDegreeStructureSheafIso (X := W) k
  let enU := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq U k)).app M
  let enW := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq W k)).app N
  let enL := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq W k)).app (L.obj M)
  have hx_formula (V : Chart (U.obj k)) (b : (Ring (U.obj k)).obj.obj (op V)) :
      x V b = enU.inv.val.app (op V) (dM.d (sU.hom.app (op V) b)) := by
    exact degreeRestriction_choose_inv_level_diff t k V b
  have hy_formula (Z : Chart (W.obj k)) (c : (Ring (W.obj k)).obj.obj (op Z)) :
      y Z c = enW.inv.val.app (op Z) (dN.d (sW.hom.app (op Z) c)) := by
    exact degreeRestriction_choose_inv_level_diff p₁ k Z c
  rw [hx_formula V b]
  let σ := sectionPairsToEtaleInverseImage (X := ofAlgSpace (U.obj k))
    (X' := ofAlgSpace (W.obj k))
    (algebraicSpace_isDeligneMumford (U.obj k))
    (algebraicSpace_isDeligneMumford (W.obj k)) (SpaceMap (p₂.app k)) V
  haveI : IsIso σ := relativeCechSquareAugmentation_sectionPairs_isIso _ _ _ _
  have hi : IsIso (σ.hom.app (op Z)) := by infer_instance
  obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (σ.hom.app (op Z))).surjective a
  obtain ⟨h, hh_right, hh_left, hh_val⟩ :=
    (exists_degreePullbackIso_pointValue p₂ k).choose_spec V Z s
  let Vtot := (Incl U k).obj V
  let Ztot := (Incl W k).obj Z
  let bU := sU.hom.app (op V) b
  let Gtot := (presheafToSheaf (Top U) (Type (u + 1))).obj (yoneda.obj Vtot)
  let u0 := ((sheafificationAdjunction (Top U) (Type (u + 1))).unit.app (yoneda.obj Vtot)).app
      (op Vtot) (𝟙 _)
  let A0 := ((g.geometric.adj.unit.app Gtot).hom.app (op Vtot)) u0
  let Ah := (((Ringed p₂).geometric.L.obj
      ((presheafToSheaf (Top U) (Type (u + 1))).obj (yoneda.obj ((Incl U k).obj V)))).obj.map h.op
    (((Ringed p₂).geometric.adj.unit.app
      ((presheafToSheaf (Top U) (Type (u + 1))).obj (yoneda.obj ((Incl U k).obj V)))).hom.app
      (op ((Incl U k).obj V))
      (((sheafificationAdjunction (Top U) (Type (u + 1))).unit.app
        (yoneda.obj ((Incl U k).obj V))).app (op ((Incl U k).obj V)) (𝟙 _))))
  have hdeg : Presheaf.IsSheaf (etaleTopology (Level (U.obj k)))
      (structurePresheaf (Level (U.obj k))) :=
    EtaleDiffLF.structurePresheaf_isSheaf_commRing (ofAlgSpace (U.obj k))
      (algebraicSpace_isDeligneMumford _)
  haveI : IsIso (toSheafify (etaleTopology (Level (U.obj k)))
      (structurePresheaf (Level (U.obj k)))) :=
    isIso_toSheafify _ hdeg
  obtain ⟨s0, hs0⟩ : ∃ s0 : globalFunctions V.V.obj,
      (toSheafify (etaleTopology (Level (U.obj k)))
        (structurePresheaf (Level (U.obj k)))).app (op V) s0 = b :=
    ⟨inv ((toSheafify (etaleTopology (Level (U.obj k)))
        (structurePresheaf (Level (U.obj k)))).app (op V)) b,
      ConcreteCategory.congr_hom (IsIso.inv_hom_id ((toSheafify (etaleTopology (Level (U.obj k)))
        (structurePresheaf (Level (U.obj k)))).app (op V))) b⟩
  have hbU : bU = (toSheafify (Top U)
      (SimplicialSpaceEtaleSite.structurePresheaf U ⋙ commRingUniverseLift.{0, u + 1})).app
        (op Vtot) (ULift.up s0) := by
    dsimp only [bU]
    rw [← hs0]
    exact simplicialDegreeStructureSheafIso_hom_toSheafify U k V s0
  have hsec := (sectionPairRingEvaluation (X := ofAlgSpace (U.obj k))
      (X' := ofAlgSpace (W.obj k)) (SpaceMap (p₂.app k))
      (algebraicSpace_isDeligneMumford (U.obj k))
      (algebraicSpace_isDeligneMumford (W.obj k))).2 V Z s s0
  have hRHS : sW.hom.app (op Z)
      (cotangentPulledBackRingSections r.geometric r.structureMap (σ.hom.app (op Z) s) b) =
      (toSheafify (Top W)
        (SimplicialSpaceEtaleSite.structurePresheaf W ⋙ commRingUniverseLift.{0, u + 1})).app
          (op Ztot) (ULift.up (globalFunctionsMap s.1.hom s0)) := by
    have hsec' : cotangentPulledBackRingSections r.geometric r.structureMap
        (σ.hom.app (op Z) s) b =
        (toSheafify (etaleTopology (Level (W.obj k)))
          (structurePresheaf (Level (W.obj k)))).app (op Z)
            (globalFunctionsMap s.1.hom s0) := by
      rw [← hs0]
      exact hsec
    rw [hsec']
    exact simplicialDegreeStructureSheafIso_hom_toSheafify W k Z (globalFunctionsMap s.1.hom s0)
  have hfun : globalFunctionsMap
      (h.hom.left.hom ≫ pullback.snd (p₂.app k).hom ((Incl U k).obj V).obj.hom.hom) s0 =
      globalFunctionsMap s.1.hom s0 :=
    congrArg (fun l => globalFunctionsMap l s0) (eq_of_heq hh_left)
  have hRHS' : sW.hom.app (op Z)
      (cotangentPulledBackRingSections r.geometric r.structureMap (σ.hom.app (op Z) s) b) =
      (toSheafify (Top W)
        (SimplicialSpaceEtaleSite.structurePresheaf W ⋙ commRingUniverseLift.{0, u + 1})).app
          (op Ztot) (ULift.up (globalFunctionsMap
            (h.hom.left.hom ≫ pullback.snd (p₂.app k).hom ((Incl U k).obj V).obj.hom.hom) s0)) := by
    rw [hRHS, ← hfun]
  have hring : cotangentPulledBackRingSections g.geometric g.structureMap Ah bU =
      sW.hom.app (op Z)
        (cotangentPulledBackRingSections r.geometric r.structureMap (σ.hom.app (op Z) s) b) := by
    exact total_ring_identity p₂ k V Z b
      (cotangentPulledBackRingSections r.geometric r.structureMap (σ.hom.app (op Z) s) b)
      h s0 hbU hRHS'
  have hFapp : F.val.app (op Z)
      (modulePullbackPointValue r ((degreeModuleRestriction U k).obj M)
        (σ.hom.app (op Z) s) (enU.inv.val.app (op V) (dM.d bU))) =
      ((degreeModuleRestriction W k).map f).val.app (op Z)
        (((exists_degreePullbackIso_pointValue p₂ k).choose.hom.app M).val.app (op Z)
          (modulePullbackPointValue r ((degreeModuleRestriction U k).obj M)
            (σ.hom.app (op Z) s) (enU.inv.val.app (op V) (dM.d bU)))) := by
    dsimp only [F]
    simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
      LinearMap.comp_apply]
  have hθval : ((exists_degreePullbackIso_pointValue p₂ k).choose.hom.app M).val.app (op Z)
      (modulePullbackPointValue r ((degreeModuleRestriction U k).obj M)
        (σ.hom.app (op Z) s) (enU.inv.val.app (op V) (dM.d bU))) =
      enL.inv.val.app (op Z) (modulePullbackPointValue g M Ah (dM.d bU)) := by
    exact hh_val M (dM.d bU)
  have hnat_sec : ((degreeModuleRestriction W k).map f).val.app (op Z)
      (enL.inv.val.app (op Z) (modulePullbackPointValue g M Ah (dM.d bU))) =
      enW.inv.val.app (op Z)
        (f.val.app (op Ztot) (modulePullbackPointValue g M Ah (dM.d bU))) := by
    exact degreeModuleRestriction_eq_iso_naturality_apply k f Z
      (modulePullbackPointValue g M Ah (dM.d bU))
  rw [hy_formula Z (cotangentPulledBackRingSections r.geometric r.structureMap
      (σ.hom.app (op Z) s) b)]
  rw [← hring]
  rw [hFapp, hθval, hnat_sec]
  rw [hf Vtot Ztot Ah bU]

end HodgeAtoms.Stack
