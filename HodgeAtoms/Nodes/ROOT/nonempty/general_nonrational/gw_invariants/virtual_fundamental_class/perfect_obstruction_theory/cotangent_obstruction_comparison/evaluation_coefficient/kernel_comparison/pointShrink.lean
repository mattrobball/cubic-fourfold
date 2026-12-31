module
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.kernel_comparison.pointRange
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseShortExact
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.affine_etale_object_is_scheme_etale_obj
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.geometric_morphism.api
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.direct_image_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.kernel_comparison.shrink
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.square_zero_etale_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.scheme_chart_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.chart_ring_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.face_section_pairs
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.OpenImmersion
/-!
# The étale kernel of a square-zero thickening
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Represent a vanishing point value on a smaller chart where the function vanishes on the full closed fibre. -/
theorem chartAmbientIdeal_shrink_point {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i] :
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)
    let A := (Sheaf.ringedInverseImage g.geometric).obj (EtaleRing P)
    ∀ (V : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject (schemeStack U).toSchPseudofunctor)
      (_hV : IsAffineEtaleObject V) (_hW : IsAffineEtaleObject W)
      (p : (g.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack P).toSchPseudofunctor) (Type (u+1))).obj
        (yoneda.obj V))).obj.obj (op W))
      (x : (EtaleRing P).obj.obj (op V)),
      cotangentPulledBackRingSections g.geometric g.structureMap p x = 0 →
        ∃ (T : Scheme.{u}) (t : T ⟶ P) (_ : Etale t) (y : Γ(T, ⊤))
          (q : (g.geometric.L.obj ((presheafToSheaf
            (etaleTopology (schemeStack P).toSchPseudofunctor) (Type (u+1))).obj
            (yoneda.obj (schemeEtaleObj P t)))).obj.obj (op W)),
          (pullback.snd i t).appTop y = 0 ∧
          cotangentPulledBackRingSections g.geometric (𝟙 A) q (schemeEtaleRingEquiv P t y) =
            cotangentPulledBackRingSections g.geometric (𝟙 A) p x := by
  classical
  intro g A V W hV hW p x hx
  obtain ⟨VS, hVS, v, hv, ⟨eV⟩⟩ :=
    exists_schemeEtaleObj_iso_of_isAffineEtaleObject V hV
  obtain ⟨WS, hWS, w, hw, ⟨eW⟩⟩ :=
    exists_schemeEtaleObj_iso_of_isAffineEtaleObject W hW
  letI : Etale v := hv
  letI : Etale w := hw
  let L := g.geometric.L
  let shP := presheafToSheaf (etaleTopology (schemeStack P).toSchPseudofunctor) (Type (u + 1))
  let Vc : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor := schemeEtaleObj P v
  let Wc : AlgebraicSpaceEtaleObject (schemeStack U).toSchPseudofunctor := schemeEtaleObj U w
  let pVWc : (L.obj (shP.obj (yoneda.obj V))).obj.obj (op Wc) :=
    (L.obj (shP.obj (yoneda.obj V))).obj.map eW.inv.op p
  let p_c : (L.obj (shP.obj (yoneda.obj Vc))).obj.obj (op Wc) :=
    (L.map (shP.map (yoneda.map eV.hom))).hom.app (op Wc) pVWc
  let x_c : (EtaleRing P).obj.obj (op Vc) :=
    ((EtaleRing P).obj.map eV.inv.op).hom x
  have hyoneda_comp : yoneda.map eV.hom ≫ yoneda.map eV.inv = 𝟙 (yoneda.obj V) := by
    rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  have hcomp_sh : shP.map (yoneda.map eV.hom) ≫ shP.map (yoneda.map eV.inv) =
      𝟙 (shP.obj (yoneda.obj V)) := by
    rw [← CategoryTheory.Functor.map_comp, hyoneda_comp, CategoryTheory.Functor.map_id]
  have hcomp_L : L.map (shP.map (yoneda.map eV.hom)) ≫
      L.map (shP.map (yoneda.map eV.inv)) = 𝟙 (L.obj (shP.obj (yoneda.obj V))) := by
    rw [← CategoryTheory.Functor.map_comp, hcomp_sh, CategoryTheory.Functor.map_id]
  have hp_restrict : pVWc =
      (L.map (shP.map (yoneda.map eV.inv))).hom.app (op Wc) p_c := by
    have h := congrArg (fun m : L.obj (shP.obj (yoneda.obj V)) ⟶
        L.obj (shP.obj (yoneda.obj V)) => m.hom.app (op Wc) pVWc) hcomp_L
    change pVWc = (L.map (shP.map (yoneda.map eV.inv))).hom.app (op Wc)
      ((L.map (shP.map (yoneda.map eV.hom))).hom.app (op Wc) pVWc)
    exact h.symm
  have hrestrict :
      ((A.obj.map eW.inv.op).hom)
        (cotangentPulledBackRingSections g.geometric (𝟙 A) p x) =
      cotangentPulledBackRingSections g.geometric (𝟙 A) p_c x_c :=
    cotangentPulledBackRingSections_id_map_restrict g.geometric
      (A := EtaleRing P) eW.inv eV.inv p p_c hp_restrict x
  have hsec := (ringedInverseImage_sections_locally_pulledBack g.geometric (EtaleRing P)).2
    (A' := EtaleRing U)
  have hxW : g.structureMap.hom.app (op W)
      (cotangentPulledBackRingSections g.geometric (𝟙 A) p x) = 0 := by
    exact (hsec g.structureMap p x).symm.trans hx
  have hnatStruct :
      g.structureMap.hom.app (op Wc)
        ((A.obj.map eW.inv.op).hom (cotangentPulledBackRingSections g.geometric (𝟙 A) p x)) = 0 := by
    have hn := congrArg (fun t => t (cotangentPulledBackRingSections g.geometric (𝟙 A) p x))
      (g.structureMap.hom.naturality eW.inv.op)
    change g.structureMap.hom.app (op Wc)
        (A.obj.map eW.inv.op (cotangentPulledBackRingSections g.geometric (𝟙 A) p x)) =
      (EtaleRing U).obj.map eW.inv.op
        (g.structureMap.hom.app (op W) (cotangentPulledBackRingSections g.geometric (𝟙 A) p x)) at hn
    rw [hxW] at hn
    simpa using hn
  have hx_c : cotangentPulledBackRingSections g.geometric g.structureMap p_c x_c = 0 := by
    rw [hsec g.structureMap p_c x_c]
    rw [← hrestrict]
    exact hnatStruct
  obtain ⟨ι, hι_eval, hι_inv⟩ :=
    exists_sheafifiedRepresentableIso_inducedEtale (schemeStackMap i) (SDM P) (SDM U)
  let s : ((sectionPairFunctor (schemeStackMap i) (SDM P) (SDM U)).obj Vc).obj.obj (op Wc) :=
    (ι.hom.app Vc).hom.app (op Wc) p_c
  have hιV : ι.inv.app Vc =
      sectionPairsToEtaleInverseImage (SDM P) (SDM U) (schemeStackMap i) Vc :=
    (hι_inv Vc).trans (sectionPairsToEtaleInverseImage_eq (SDM P) (SDM U)
      (schemeStackMap i) Vc).symm
  have hs_toL : (sectionPairsToEtaleInverseImage (SDM P) (SDM U)
      (schemeStackMap i) Vc).hom.app (op Wc) s = p_c := by
    have h' : (ι.inv.app Vc).hom.app (op Wc) s = p_c :=
      congrArg (fun m => m.hom.app (op Wc) p_c) (ι.hom_inv_id_app Vc)
    rw [hιV] at h'
    exact h'
  let c : WS ⟶ VS := AlgSpace.ofScheme.preimage s.1
  have hc_s1 : s.1 = AlgSpace.ofScheme.map c :=
    (AlgSpace.ofScheme.map_preimage s.1).symm
  let xpt : Wc.V.obj.obj (op WS) := 𝟙 WS
  let tU : WS ⟶ U := pt (yoneda.obj U) (T := WS)
    ((Wc.v.app ⟨op WS⟩).toFunctor.obj (ULift.up (Discrete.mk xpt)))
  let bV : WS ⟶ VS := s.1.hom.app (op WS) xpt
  have hcov0 : bV ≫ v = tU ≫ i :=
    hom_eq (yoneda.obj P) (T := WS)
      ((s.2.hom.as.app ⟨op WS⟩).toNatTrans.app (ULift.up (Discrete.mk xpt)))
  have hbV : bV = c := by
    simp [bV, xpt, hc_s1, AlgSpace.ofScheme_map_hom]
  have htU : tU = w := by
    simp only [tU, xpt, Wc, schemeEtaleObj, schemeEtaleComparisonFunctor,
      HodgeAtoms.Stack.ofPresheafHom, pt]
    rw [CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
    change (𝟙 WS : WS ⟶ WS) ≫ w = w
    simp
  have hcov : c ≫ v = w ≫ i := by
    simpa [hbV, htU] using hcov0
  obtain ⟨e, he_bij, he_apply, he_nat, he_struct⟩ := exists_chartFunctions
  let x0 : Γ(VS, ⊤) := (schemeEtaleRingEquiv P v).symm x_c
  have hx0 : schemeEtaleRingEquiv P v x0 = x_c :=
    (schemeEtaleRingEquiv P v).apply_symm_apply x_c
  have heV : e (schemeStack P) VS (schemeEtaleObj P v).v
      (schemeEtaleObj P v).isEtale x0 = schemeEtaleRingEquiv P v x0 := by
    rw [he_apply, schemeEtaleRingEquiv_apply]
    rfl
  have heW : e (schemeStack U) WS (schemeEtaleObj U w).v
      (schemeEtaleObj U w).isEtale (c.appTop x0) =
      schemeEtaleRingEquiv U w (c.appTop x0) := by
    rw [he_apply, schemeEtaleRingEquiv_apply]
    rfl
  have hstruct := he_struct (schemeStack P) (schemeStack U)
    (schemeStackMap i) (SDM P) (SDM U) VS WS
    (schemeEtaleObj P v).v (schemeEtaleObj P v).isEtale
    (schemeEtaleObj U w).v (schemeEtaleObj U w).isEtale
    s c hc_s1 x0
  have hLHS0 :
      cotangentPulledBackRingSections g.geometric g.structureMap
        ((sectionPairsToEtaleInverseImage (SDM P) (SDM U) (schemeStackMap i)
          (schemeEtaleObj P v)).hom.app (op (schemeEtaleObj U w)) s)
        (e (schemeStack P) VS (schemeEtaleObj P v).v
          (schemeEtaleObj P v).isEtale x0) = 0 := by
    rw [hs_toL, heV, hx0]
    exact hx_c
  have hzeroRHS : e (schemeStack U) WS (schemeEtaleObj U w).v
      (schemeEtaleObj U w).isEtale (c.appTop x0) = 0 :=
    hstruct.symm.trans hLHS0
  have hschemeW : schemeEtaleRingEquiv U w (c.appTop x0) = 0 :=
    heW.symm.trans hzeroRHS
  have hcx : c.appTop x0 = 0 :=
    (schemeEtaleRingEquiv U w).injective (by simpa using hschemeW)
  haveI hjci : IsClosedImmersion (pullback.snd i v) :=
    CategoryTheory.MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback i v) (inferInstance : IsClosedImmersion i)
  let eZ : WS ⟶ pullback i v := pullback.lift w c hcov.symm
  have heZ_snd : eZ ≫ pullback.snd i v = c := pullback.lift_snd w c hcov.symm
  have heZ_fst : eZ ≫ pullback.fst i v = w := pullback.lift_fst w c hcov.symm
  haveI hfst_et : Etale (pullback.fst i v) := inferInstance
  haveI hcomp_et : Etale (eZ ≫ pullback.fst i v) := by
    rw [heZ_fst]
    exact hw
  haveI hfst_flat : Flat (pullback.fst i v) :=
    (AlgebraicGeometry.Etale.iff_flat_and_formallyUnramified.mp hfst_et).1
  haveI hfst_fu : FormallyUnramified (pullback.fst i v) :=
    (AlgebraicGeometry.Etale.iff_flat_and_formallyUnramified.mp hfst_et).2.1
  haveI hfst_lfp : LocallyOfFinitePresentation (pullback.fst i v) :=
    (AlgebraicGeometry.Etale.iff_flat_and_formallyUnramified.mp hfst_et).2.2
  haveI : LocallyOfFiniteType (pullback.fst i v) := inferInstance
  have heZ_etale : Etale eZ :=
    AlgebraicGeometry.Etale.of_comp (f := eZ) (pullback.fst i v)
  haveI heZ_flat : Flat eZ :=
    (AlgebraicGeometry.Etale.iff_flat_and_formallyUnramified.mp heZ_etale).1
  haveI heZ_lfp : LocallyOfFinitePresentation eZ :=
    (AlgebraicGeometry.Etale.iff_flat_and_formallyUnramified.mp heZ_etale).2.2
  haveI : UniversallyOpen eZ := AlgebraicGeometry.UniversallyOpen.of_flat eZ
  have heZ_open : IsOpenMap eZ := AlgebraicGeometry.Scheme.Hom.isOpenMap eZ
  obtain ⟨O, hOcover, hvanish⟩ :=
    etale_shrink_vanishing (j := pullback.snd i v) eZ heZ_open x0
      (by rw [heZ_snd]; exact hcx)
  have hc_mem : ∀ y : WS, c y ∈ O := by
    intro y
    have hy := hOcover y
    have hEq : c y = pullback.snd i v (eZ y) := by
      rw [← heZ_snd]
      rfl
    rw [hEq]
    exact hy
  have hrange : Set.range c ⊆ Set.range O.ι := by
    rintro y ⟨x, rfl⟩
    rw [AlgebraicGeometry.Scheme.Opens.range_ι]
    exact hc_mem x
  let cO : WS ⟶ O.toScheme := IsOpenImmersion.lift O.ι c hrange
  have hcO_fac : cO ≫ O.ι = c := IsOpenImmersion.lift_fac O.ι c hrange
  let t : O.toScheme ⟶ P := O.ι ≫ v
  have ht_et : Etale t := inferInstance
  letI : Etale t := ht_et
  let y : Γ(O.toScheme, ⊤) := O.ι.appTop x0
  have ha_cond : pullback.fst i t ≫ i = (pullback.snd i t ≫ O.ι) ≫ v := by
    rw [pullback.condition]
    change pullback.snd i t ≫ (O.ι ≫ v) = (pullback.snd i t ≫ O.ι) ≫ v
    rw [Category.assoc]
  let aZ : pullback i t ⟶ pullback i v :=
    pullback.lift (pullback.fst i t) (pullback.snd i t ≫ O.ι) ha_cond
  have ha_snd : aZ ≫ pullback.snd i v = pullback.snd i t ≫ O.ι :=
    pullback.lift_snd (pullback.fst i t) (pullback.snd i t ≫ O.ι) ha_cond
  let ZO : (pullback i v).Opens := (pullback.snd i v) ⁻¹ᵁ O
  have hrange_a : Set.range aZ ⊆ Set.range ZO.ι := by
    rintro z ⟨q, rfl⟩
    rw [AlgebraicGeometry.Scheme.Opens.range_ι]
    have hmemO : O.ι (pullback.snd i t q) ∈ (O : Set VS) := by
      rw [← AlgebraicGeometry.Scheme.Opens.range_ι (U := O)]
      exact ⟨_, rfl⟩
    have hEq : pullback.snd i v (aZ q) = O.ι (pullback.snd i t q) := by
      have h := congrArg (fun f : pullback i t ⟶ VS => f q) ha_snd
      simpa using h
    change pullback.snd i v (aZ q) ∈ (O : Set VS)
    rw [hEq]
    exact hmemO
  let bZ : pullback i t ⟶ ZO.toScheme := IsOpenImmersion.lift ZO.ι aZ hrange_a
  have hbZ_fac : bZ ≫ ZO.ι = aZ := IsOpenImmersion.lift_fac ZO.ι aZ hrange_a
  have hb_eq : bZ ≫ (pullback.snd i v ∣_ O) = pullback.snd i t := by
    rw [← cancel_mono O.ι]
    calc
      (bZ ≫ (pullback.snd i v ∣_ O)) ≫ O.ι
          = bZ ≫ ((pullback.snd i v ∣_ O) ≫ O.ι) := by rw [Category.assoc]
      _ = bZ ≫ (ZO.ι ≫ pullback.snd i v) := by rw [morphismRestrict_ι]
      _ = (bZ ≫ ZO.ι) ≫ pullback.snd i v := by rw [Category.assoc]
      _ = aZ ≫ pullback.snd i v := by rw [hbZ_fac]
      _ = pullback.snd i t ≫ O.ι := ha_snd
  have hyvanish : (pullback.snd i t).appTop y = 0 := by
    change (pullback.snd i t).appTop (O.ι.appTop x0) = 0
    rw [← hb_eq]
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hvanish]
    exact map_zero _
  have hcO_t : cO ≫ t = w ≫ i := by
    calc
      cO ≫ t = cO ≫ (O.ι ≫ v) := rfl
      _ = (cO ≫ O.ι) ≫ v := by rw [Category.assoc]
      _ = c ≫ v := by rw [hcO_fac]
      _ = w ≫ i := hcov
  obtain ⟨pO, hpO⟩ := exists_sectionPair_of_scheme i
    (Scheme.Etale.mk w) (Scheme.Etale.mk t) cO hcO_t
  let kE : Scheme.Etale.mk t ⟶ Scheme.Etale.mk v :=
    MorphismProperty.Over.homMk O.ι rfl
  let mE : Scheme.Etale.mk w ⟶ Scheme.Etale.mk w := 𝟙 _
  have hk_left : kE.left = O.ι := rfl
  have hmE_left : mE.left = 𝟙 WS := rfl
  have hmk : mE.left ≫ c = cO ≫ kE.left := by
    rw [hmE_left, hk_left, hcO_fac]
    exact Category.id_comp c
  have hrestrict_sp := sectionPair_restrict_eq_map i mE kE hmk pO hpO s hc_s1
  let aChart : schemeEtaleObj P t ⟶ schemeEtaleObj P v :=
    ((inducedFunctor (fun Q : SchemeChartEtaleObjectData
        (schemeStack P).toSchPseudofunctor => Q.object)).map
      ((schemeEtaleComparisonFunctor P).map kE))
  have hsp : ((sectionPairFunctor (schemeStackMap i) (SDM P) (SDM U)).map aChart).hom.app
      (op Wc) pO = s := by
    have hmapE :
        ((inducedFunctor (fun Q : SchemeChartEtaleObjectData
          (schemeStack U).toSchPseudofunctor => Q.object)).map
          ((schemeEtaleComparisonFunctor U).map mE)) = 𝟙 Wc := by
      rw [show mE = 𝟙 (Scheme.Etale.mk w) from rfl,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      rfl
    have h := hrestrict_sp
    rw [hmapE] at h
    have hleft_map :
        ((sectionPairPresheaf (schemeStackMap i)
          ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk v)).object
          (SDM P) (SDM U)).map (𝟙 Wc).op) s = s := by
      change ((sectionPairPresheaf (schemeStackMap i)
        ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk v)).object
        (SDM P) (SDM U)).map (𝟙 (op Wc))) s = s
      rw [CategoryTheory.Functor.map_id]
      rfl
    exact h.symm.trans hleft_map
  let q_c : (L.obj (shP.obj (yoneda.obj (schemeEtaleObj P t)))).obj.obj (op Wc) :=
    (sectionPairsToEtaleInverseImage (SDM P) (SDM U) (schemeStackMap i)
      (schemeEtaleObj P t)).hom.app (op Wc) pO
  have hnat := congrArg (fun m :
      (sectionPairFunctor (schemeStackMap i) (SDM P) (SDM U)).obj (schemeEtaleObj P t) ⟶
      L.obj (shP.obj (yoneda.obj (schemeEtaleObj P v))) =>
        m.hom.app (op Wc) pO)
    (sectionPairsToEtaleInverseImage_natural (schemeStackMap i) (SDM P) (SDM U) aChart)
  have hnat_apply : p_c =
      (L.map (shP.map (yoneda.map aChart))).hom.app (op Wc) q_c := by
    have h' : (sectionPairsToEtaleInverseImage (SDM P) (SDM U) (schemeStackMap i)
          (schemeEtaleObj P v)).hom.app (op Wc)
          (((sectionPairFunctor (schemeStackMap i) (SDM P) (SDM U)).map aChart).hom.app
            (op Wc) pO) =
        (L.map (shP.map (yoneda.map aChart))).hom.app (op Wc)
          ((sectionPairsToEtaleInverseImage (SDM P) (SDM U) (schemeStackMap i)
            (schemeEtaleObj P t)).hom.app (op Wc) pO) := hnat
    rw [hsp, hs_toL] at h'
    exact h'
  have haChart : aChart.φ = AlgSpace.ofScheme.map O.ι := by
    rw [schemeEtaleComparisonFunctor_map_φ]
    rfl
  have hxRestrict : (EtaleRing P).obj.map aChart.op x_c =
      schemeEtaleRingEquiv P t y := by
    rw [← hx0]
    exact schemeEtaleRingEquiv_restrict aChart O.ι haChart x0
  have hp_id :
      ((L.obj (shP.obj (yoneda.obj (schemeEtaleObj P v)))).obj.map (𝟙 Wc).op) p_c =
      (L.map (shP.map (yoneda.map aChart))).hom.app (op Wc) q_c := by
    have hleft : ((L.obj (shP.obj (yoneda.obj (schemeEtaleObj P v)))).obj.map
        (𝟙 Wc).op) p_c = p_c := by
      rw [op_id, CategoryTheory.Functor.map_id]
      rfl
    rw [hleft]
    exact hnat_apply
  have hid := cotangentPulledBackRingSections_id_map_restrict g.geometric
    (A := EtaleRing P) (𝟙 Wc) aChart p_c q_c hp_id x_c
  have hchart_eq : cotangentPulledBackRingSections g.geometric (𝟙 A) q_c
      (schemeEtaleRingEquiv P t y) =
      cotangentPulledBackRingSections g.geometric (𝟙 A) p_c x_c := by
    have hleft : ((A.obj.map (𝟙 Wc).op).hom)
        (cotangentPulledBackRingSections g.geometric (𝟙 A) p_c x_c) =
        cotangentPulledBackRingSections g.geometric (𝟙 A) p_c x_c := by
      rw [op_id, CategoryTheory.Functor.map_id]
      rfl
    rw [hxRestrict] at hid
    rw [hleft] at hid
    exact hid.symm
  let q : (L.obj (shP.obj (yoneda.obj (schemeEtaleObj P t)))).obj.obj (op W) :=
    (L.obj (shP.obj (yoneda.obj (schemeEtaleObj P t)))).obj.map eW.hom.op q_c
  have hq_cancel :
      ((L.obj (shP.obj (yoneda.obj (schemeEtaleObj P t)))).obj.map eW.inv.op) q = q_c := by
    have hcomp : eW.hom.op ≫ eW.inv.op = 𝟙 (op Wc) := by
      rw [← op_comp, Iso.inv_hom_id, op_id]
    have hmap : ((L.obj (shP.obj (yoneda.obj (schemeEtaleObj P t)))).obj.map eW.hom.op) ≫
        ((L.obj (shP.obj (yoneda.obj (schemeEtaleObj P t)))).obj.map eW.inv.op) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, hcomp, CategoryTheory.Functor.map_id]
    exact congrArg (fun m => m q_c) hmap
  have hp_final :
      ((L.obj (shP.obj (yoneda.obj (schemeEtaleObj P t)))).obj.map eW.inv.op) q =
      (L.map (shP.map (yoneda.map (𝟙 (schemeEtaleObj P t))))).hom.app (op Wc) q_c := by
    rw [hq_cancel]
    simp only [CategoryTheory.Functor.map_id]
    rfl
  have hq_restrict := cotangentPulledBackRingSections_id_map_restrict g.geometric
    (A := EtaleRing P) eW.inv (𝟙 (schemeEtaleObj P t)) q q_c hp_final
    (schemeEtaleRingEquiv P t y)
  have hq_restrict' :
      ((A.obj.map eW.inv.op).hom)
        (cotangentPulledBackRingSections g.geometric (𝟙 A) q
          (schemeEtaleRingEquiv P t y)) =
      cotangentPulledBackRingSections g.geometric (𝟙 A) q_c
        (schemeEtaleRingEquiv P t y) := by
    have hmapT : ((EtaleRing P).obj.map (𝟙 (schemeEtaleObj P t)).op)
        (schemeEtaleRingEquiv P t y) = schemeEtaleRingEquiv P t y := by
      rw [CategoryTheory.op_id, CategoryTheory.Functor.map_id]
      rfl
    rw [hmapT] at hq_restrict
    exact hq_restrict
  haveI hmap_iso : IsIso (A.obj.map eW.inv.op) := by
    haveI : IsIso eW.inv.op := inferInstance
    exact CategoryTheory.Functor.map_isIso A.obj (eW.inv.op)
  have hinj : Function.Injective (fun z : A.obj.obj (op W) =>
      (A.obj.map eW.inv.op).hom z) :=
    (ConcreteCategory.bijective_of_isIso (A.obj.map eW.inv.op)).1
  have hfinal_map :
      (A.obj.map eW.inv.op).hom
        (cotangentPulledBackRingSections g.geometric (𝟙 A) q
          (schemeEtaleRingEquiv P t y)) =
      (A.obj.map eW.inv.op).hom
        (cotangentPulledBackRingSections g.geometric (𝟙 A) p x) := by
    calc
      (A.obj.map eW.inv.op).hom
          (cotangentPulledBackRingSections g.geometric (𝟙 A) q
            (schemeEtaleRingEquiv P t y))
          = cotangentPulledBackRingSections g.geometric (𝟙 A) q_c
              (schemeEtaleRingEquiv P t y) := hq_restrict'
      _ = cotangentPulledBackRingSections g.geometric (𝟙 A) p_c x_c := hchart_eq
      _ = (A.obj.map eW.inv.op).hom
            (cotangentPulledBackRingSections g.geometric (𝟙 A) p x) := hrestrict.symm
  have hfinal_eq :
      cotangentPulledBackRingSections g.geometric (𝟙 A) q
        (schemeEtaleRingEquiv P t y) =
      cotangentPulledBackRingSections g.geometric (𝟙 A) p x :=
    hinj hfinal_map
  exact ⟨O.toScheme, t, ht_et, y, q, hyvanish, hfinal_eq⟩

end HodgeAtoms.Stack
