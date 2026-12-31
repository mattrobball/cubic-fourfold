module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.kernel_comparison.pointRange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SealedSheafification
public import StacksFrontier.CategoryTheory.Sites.Continuous.PullbackOfRepresentable
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The unit comparison of the realization is the scalar extension of the sheafification
unit isomorphism followed by the oplax monoidal unit comparison of the pullback. -/
theorem chartRealizationUnitIso_hom_eq (T : Scheme.{u}) :
    let R := (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} T).1
    let S := structureSheafCommRing
      (StackInGroupoids.toSchPseudofunctor (schemeStack T))
    let ε := HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism T
    letI := CategoryTheory.Sheaf.modulePullbackMonoidal R S ε
    (chartRealizationUnitIso T).hom =
      (CategoryTheory.Sheaf.modulePullback R S ε).map
          (TauCeti.SheafOfModules.sheafificationUnitIso R).hom ≫
        Functor.OplaxMonoidal.η (CategoryTheory.Sheaf.modulePullback R S ε) := by
  intro R S ε
  let := CategoryTheory.Sheaf.modulePullbackMonoidal R S ε
  dsimp only [R, S, ε]
  unfold chartRealizationUnitIso
  simp only [Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom,
    Functor.Monoidal.εIso_inv]

/-- The realization map on the ideal inclusion is the pullback of the ideal section map
followed by the oplax monoidal unit comparison. -/
theorem chartRealizationUnitIso_map_eq (T : Scheme.{u}) (M : T.Modules)
    (a : M ⟶ SheafOfModules.unit T.ringCatSheaf) :
    let R := (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} T).1
    let S := structureSheafCommRing
      (StackInGroupoids.toSchPseudofunctor (schemeStack T))
    let ε := HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism T
    letI := CategoryTheory.Sheaf.modulePullbackMonoidal R S ε
    (normalChartEtaleModule T).map a ≫ (chartRealizationUnitIso T).hom =
      (CategoryTheory.Sheaf.modulePullback R S ε).map
          ((nativeZariskiModuleLift T).map a ≫
            (TauCeti.SheafOfModules.sheafificationUnitIso R).hom) ≫
        Functor.OplaxMonoidal.η (CategoryTheory.Sheaf.modulePullback R S ε) := by
  intro R S ε
  let := CategoryTheory.Sheaf.modulePullbackMonoidal R S ε
  dsimp only [normalChartEtaleModule, R, S, ε]
  rw [chartRealizationUnitIso_hom_eq]
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc]

/-- Evaluating the realized inclusion on a generalized point value agrees with pulling back
the underlying ring section along the ringed topos structure map. -/
theorem chartRealizationUnitIso_point_eval (T : Scheme.{u}) (M : T.Modules)
    (a : M ⟶ SheafOfModules.unit T.ringCatSheaf)
    {V : AsSmall.{u + 1} T.Opens}
    {W : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor}
    (p : ((etaleZariskiRingedToposMorphism T).geometric.L.obj
      ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op W))
    (x : ((nativeZariskiModuleLift T).obj M).val.obj (op V)) :
    (((normalChartEtaleModule T).map a ≫ (chartRealizationUnitIso T).hom).val.app (op W))
      (modulePullbackPointValue (etaleZariskiRingedToposMorphism T)
        ((nativeZariskiModuleLift T).obj M) p x) =
      cotangentPulledBackRingSections (etaleZariskiRingedToposMorphism T).geometric
        (etaleZariskiRingedToposMorphism T).structureMap p
        (((nativeZariskiModuleLift T).map a ≫
          (TauCeti.SheafOfModules.sheafificationUnitIso
            (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).hom).val.app (op V) x) := by
  let R := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let S := structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor (schemeStack T))
  let ε := etaleZariskiRingedToposMorphism T
  let := Sheaf.modulePullbackMonoidal R S ε
  have hmap := chartRealizationUnitIso_map_eq T M a
  dsimp only at hmap
  have h1 : (((normalChartEtaleModule T).map a ≫ (chartRealizationUnitIso T).hom).val.app (op W))
      (modulePullbackPointValue ε ((nativeZariskiModuleLift T).obj M) p x) =
      (((Sheaf.modulePullback R S ε).map
          ((nativeZariskiModuleLift T).map a ≫
            (TauCeti.SheafOfModules.sheafificationUnitIso R).hom) ≫
        Functor.OplaxMonoidal.η (Sheaf.modulePullback R S ε)).val.app (op W)).hom
        (modulePullbackPointValue ε ((nativeZariskiModuleLift T).obj M) p x) :=
    congrArg (fun φ => (φ.val.app (op W)).hom
      (modulePullbackPointValue ε ((nativeZariskiModuleLift T).obj M) p x)) hmap
  exact h1.trans (modulePullback_toUnit_point (R := R) (S := S) ε
    ((nativeZariskiModuleLift T).map a ≫
      (TauCeti.SheafOfModules.sheafificationUnitIso R).hom) p x)

/-- At the canonical point of the sheafified representable, evaluation of a direct image
section is the section itself. -/
theorem chartCanonicalPoint_eval (T : Scheme.{u}) :
    let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
    let Y : SchPseudofunctor.{u} := (schemeStack T).toSchPseudofunctor
    let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
    let G := zariskiRestrictionSiteFunctor Y T chart.v chart.isEtale
    let J₀ := Opens.grothendieckTopology T
    let J := e.inverse.inducedTopology J₀
    let K := etaleTopology Y
    let F : AsSmall.{u + 1} T.Opens ⥤ AlgebraicSpaceEtaleObject Y := e.inverse ⋙ G
    let W : AsSmall.{u + 1} T.Opens := e.functor.obj (⊤ : T.Opens)
    let eps := etaleZariskiRingedToposMorphism T
    letI : G.IsContinuous J₀ K :=
      openRestriction_isContinuous Y T G
        (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))
    letI : F.IsContinuous J K :=
      Functor.isContinuous_comp e.inverse G J J₀ K
    ∀ (Fs : Sheaf K (Type (u + 1)))
      (x : (eps.geometric.R.obj Fs).obj.obj (op W)),
      evaluateDirectImageSection (g := eps.geometric) (F := Fs)
        ((Stacks.sheafPullbackSheafifyYonedaIso F J K W).inv.hom.app (op (F.obj W))
          ((CategoryTheory.toSheafify K (yoneda.obj (F.obj W))).app
            (op (F.obj W)) (𝟙 (F.obj W)))) x = x := by
  intro e Y chart G J₀ J K F W eps
  let : G.IsContinuous J₀ K :=
    openRestriction_isContinuous Y T G
      (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))
  let : F.IsContinuous J K :=
    Functor.isContinuous_comp e.inverse G J J₀ K
  intro Fs x
  let p : (eps.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W))).obj.obj
      (op (F.obj W)) :=
    (Stacks.sheafPullbackSheafifyYonedaIso F J K W).inv.hom.app (op (F.obj W))
      ((CategoryTheory.toSheafify K (yoneda.obj (F.obj W))).app
        (op (F.obj W)) (𝟙 (F.obj W)))
  change evaluateDirectImageSection (g := eps.geometric) (F := Fs) p x = x
  let f_x : (F.sheafPullback (Type (u + 1)) J K).obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W)) ⟶ Fs :=
    ((F.sheafAdjunctionContinuous (Type (u + 1)) J K).homEquiv
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W)) Fs).symm
      (((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj W)
        ((F.sheafPushforwardContinuous (Type (u + 1)) J K).obj Fs)).symm
        (yonedaEquiv.symm x))
  have hfx_def : evaluateDirectImageSection (g := eps.geometric) (F := Fs) p x =
      f_x.hom.app (op (F.obj W)) p := by
    rfl
  have hlhs : Stacks.lhsEquiv F J K W Fs f_x = x := by
    dsimp only [Stacks.lhsEquiv, f_x]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact yonedaEquiv.apply_symm_apply x
  let Φ := Stacks.sheafPullbackSheafifyYonedaIso F J K W
  let g_x : (presheafToSheaf K (Type (u + 1))).obj
      (yoneda.obj (F.obj W)) ⟶ Fs :=
    (Stacks.rhsEquiv F K W Fs).symm x
  have hcomp : Stacks.lhsEquiv F J K W Fs (Φ.hom ≫ g_x) = x := by
    rw [Stacks.sheafPullbackSheafifyYonedaIso_hom_comp]
    exact (Stacks.rhsEquiv F K W Fs).apply_symm_apply x
  have hfx_eq : f_x = Φ.hom ≫ g_x :=
    (Stacks.lhsEquiv F J K W Fs).injective (hlhs.trans hcomp.symm)
  let s0 : ((presheafToSheaf K (Type (u + 1))).obj
        (yoneda.obj (F.obj W))).obj.obj (op (F.obj W)) :=
    (CategoryTheory.toSheafify K (yoneda.obj (F.obj W))).app
      (op (F.obj W)) (𝟙 (F.obj W))
  have hp : p = Φ.inv.hom.app (op (F.obj W)) s0 := rfl
  have hcancel : Φ.hom.hom.app (op (F.obj W)) p = s0 := by
    have hid := congrArg (fun k => k.hom.app (op (F.obj W)) s0) Φ.inv_hom_id
    have hcomp_app : (Φ.inv ≫ Φ.hom).hom.app (op (F.obj W)) s0 =
        Φ.hom.hom.app (op (F.obj W)) (Φ.inv.hom.app (op (F.obj W)) s0) := rfl
    rw [hcomp_app] at hid
    simpa [hp] using hid
  have hgx : g_x.hom.app (op (F.obj W)) s0 = x := by
    let aK := sheafificationAdjunction K (Type (u + 1))
    have h := (aK.homEquiv (yoneda.obj (F.obj W)) Fs).apply_symm_apply
      (yonedaEquiv.symm x)
    rw [Adjunction.homEquiv_unit] at h
    have h2 := congrArg (fun k => k.app (op (F.obj W)) (𝟙 (F.obj W))) h
    rw [CategoryTheory.sheafificationAdjunction_unit_app] at h2
    let Fpres := (sheafToPresheaf K (Type (u + 1))).obj Fs
    let yEq := CategoryTheory.yonedaEquiv
      (C := AlgebraicSpaceEtaleObject Y) (F := Fpres) (X := F.obj W)
    have hR : (ConcreteCategory.hom ((yEq.symm x).app (op (F.obj W))))
          (𝟙 (F.obj W)) = x := by
      change yEq (yEq.symm x) = x
      exact yEq.apply_symm_apply x
    rw [hR] at h2
    simpa [s0, g_x, Stacks.rhsEquiv] using h2
  calc
    evaluateDirectImageSection (g := eps.geometric) (F := Fs) p x
        = f_x.hom.app (op (F.obj W)) p := hfx_def
    _ = (Φ.hom ≫ g_x).hom.app (op (F.obj W)) p :=
          congrArg (fun k => k.hom.app (op (F.obj W)) p) hfx_eq
    _ = g_x.hom.app (op (F.obj W)) (Φ.hom.hom.app (op (F.obj W)) p) := rfl
    _ = g_x.hom.app (op (F.obj W)) s0 := by rw [hcancel]
    _ = x := hgx

/-- Evaluating the ringed topos structure map pullback at the canonical point of the top open
gives the étale ring section attached to the restricted global function. -/
theorem chartCanonicalPoint_structure_eval (T : Scheme.{u}) (y : Γ(T, ⊤)) :
    let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
    let Y : SchPseudofunctor.{u} := (schemeStack T).toSchPseudofunctor
    let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
    let G := zariskiRestrictionSiteFunctor Y T chart.v chart.isEtale
    let J₀ := Opens.grothendieckTopology T
    let J := e.inverse.inducedTopology J₀
    let K := etaleTopology Y
    let F : AsSmall.{u + 1} T.Opens ⥤ AlgebraicSpaceEtaleObject Y := e.inverse ⋙ G
    let W : AsSmall.{u + 1} T.Opens := e.functor.obj (⊤ : T.Opens)
    let eps := etaleZariskiRingedToposMorphism T
    letI : G.IsContinuous J₀ K :=
      openRestriction_isContinuous Y T G
        (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))
    letI : F.IsContinuous J K :=
      Functor.isContinuous_comp e.inverse G J J₀ K
    let p : (eps.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W))).obj.obj
      (op (F.obj W)) :=
      (Stacks.sheafPullbackSheafifyYonedaIso F J K W).inv.hom.app (op (F.obj W))
        ((CategoryTheory.toSheafify K (yoneda.obj (F.obj W))).app
          (op (F.obj W)) (𝟙 (F.obj W)))
    cotangentPulledBackRingSections eps.geometric eps.structureMap p (ULift.up y) =
      (toSheafify K (structurePresheaf Y)).app (op (G.obj ⊤))
        ((representedGlobalSectionsEvaluation (⊤ : T.Opens).toScheme).symm
          (T.restrictFunctorΓ.inv.app (op (⊤ : T.Opens)) y)) := by
  intro e Y chart G J₀ J K F W eps
  let : G.IsContinuous J₀ K :=
    openRestriction_isContinuous Y T G
      (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))
  let : F.IsContinuous J K :=
    Functor.isContinuous_comp e.inverse G J J₀ K
  intro p
  let R := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let S := structureSheafCommRing Y
  let Gs := (sheafCompose K (forget CommRingCat)).obj S
  rw [← evaluateDirectImageSection_ring (A := R) (T := S) eps.geometric eps.structureMap p
    (ULift.up y)]
  rw [chartCanonicalPoint_eval T Gs]
  have hstruct := etaleZariskiStructureMapOnOpens T (⊤ : T.Opens) y
  dsimp only at hstruct
  exact hstruct

/-- Evaluating the lifted module map composed with the sheafification unit isomorphism on the
sheafification image of a global section recovers the lifted target section. -/
theorem nativeZariskiModuleLift_unit_eval (T : Scheme.{u}) (M : T.Modules)
    (a : M ⟶ SheafOfModules.unit T.ringCatSheaf) (s : M.val.obj (op (⊤ : T.Opens))) :
    let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
    let W : AsSmall.{u + 1} T.Opens := e.functor.obj (⊤ : T.Opens)
    let R := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
    let uSh := PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)
    let P0 := (nativeZariskiPresheafLift T).obj M
    let m0 : P0.obj (op W) := ULift.up s
    let m : ((nativeZariskiModuleLift T).obj M).val.obj (op W) :=
      (uSh.unit.app P0).app (op W) m0
    ((nativeZariskiModuleLift T).map a ≫
      (TauCeti.SheafOfModules.sheafificationUnitIso R).hom).val.app (op W) m =
      ULift.up (Scheme.Modules.Hom.app a (⊤ : T.Opens) s) := by
  intro e W R uSh P0 m0 m
  let P1 := (nativeZariskiPresheafLift T).obj (SheafOfModules.unit T.ringCatSheaf)
  let liftUnit := TauCeti.SheafOfModules.sheafificationUnitIso R
  let f : P0 ⟶ P1 := (nativeZariskiPresheafLift T).map a
  have hf_apply : f.app (op W) m0 = ULift.up (Scheme.Modules.Hom.app a (⊤ : T.Opens) s) := rfl
  have h1 : ((nativeZariskiModuleLift T).map a).val.app (op W) m =
      (uSh.unit.app P1).app (op W) (f.app (op W) m0) := by
    have h := Stacks.PresheafOfModules.unit_naturality_apply
      (α := 𝟙 (ringCatSheaf R).obj) f (op W) m0
    have hmap : (nativeZariskiModuleLift T).map a =
        (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map f :=
      nativeZariskiModuleLift_map_eq T a
    rw [hmap]
    dsimp only [m, f, R, uSh, P0, P1] at h ⊢
    simpa only [nativeZariskiModuleLift, Functor.comp_obj] using h
  have hcancel_unit : ∀ x : P1.obj (op W),
      liftUnit.hom.val.app (op W) ((uSh.unit.app P1).app (op W) x) = x := by
    intro x
    let Ysh := SheafOfModules.unit (ringCatSheaf R)
    let Rsh := SheafOfModules.forget (ringCatSheaf R) ⋙
      PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)
    have hlh : liftUnit.hom = uSh.counit.app Ysh := by
      simpa [liftUnit, uSh, Ysh] using
        TauCeti.SheafOfModules.sheafificationUnitIso_hom R
    have htri := uSh.right_triangle_components Ysh
    have hval2 : PresheafOfModules.Hom.app (Rsh.map (uSh.counit.app Ysh)) (op W)
          (PresheafOfModules.Hom.app (uSh.unit.app (Rsh.obj Ysh)) (op W) x) =
        (uSh.counit.app Ysh).val.app (op W)
          (PresheafOfModules.Hom.app (uSh.unit.app (Rsh.obj Ysh)) (op W) x) := by
      dsimp only [Rsh]
      simp only [Functor.comp_map, SheafOfModules.forget_map,
        PresheafOfModules.restrictScalars_map_app]
      rfl
    have hrhs : PresheafOfModules.Hom.app (𝟙 (Rsh.obj Ysh)) (op W) x = x := rfl
    have hx : PresheafOfModules.Hom.app (Rsh.map (uSh.counit.app Ysh)) (op W)
          (PresheafOfModules.Hom.app (uSh.unit.app (Rsh.obj Ysh)) (op W) x) = x := by
      have h := congrArg (fun g => PresheafOfModules.Hom.app g (op W) x) htri
      rw [Stacks.PresheafOfModules.comp_app_apply] at h
      exact h.trans hrhs
    have hy := hval2.symm.trans hx
    rw [hlh]
    exact hy
  have hstep : ((nativeZariskiModuleLift T).map a ≫ liftUnit.hom).val.app (op W) m =
      liftUnit.hom.val.app (op W)
        (((nativeZariskiModuleLift T).map a).val.app (op W) m) := by
    rw [SheafOfModules.comp_val, PresheafOfModules.comp_app]
    rfl
  rw [hstep, h1, hf_apply]
  exact hcancel_unit _

end HodgeAtoms.Stack
