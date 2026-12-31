module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iso_p_hom_induced_pull_incl_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.single_side_scaling

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones CategoricalPullback
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

local notation "Act" m:arg v:arg c:arg => Limits.prod.lift v c ≫ m
set_option quotPrecheck false in
local notation "RelativeLine" X:arg => Over.mk (𝔸(PUnit.{1}; X) ↘ X)

namespace ConeQuotientSetup

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

attribute [local instance] Q_locallySmall

/-- The graded scaling action on `schemeStack S.H.left`. -/
def coneScaling :
    { A : PointedContractingA1Action (schemeStack X) (schemeStack S.H.left)
        (schemeStackMap S.H.hom) (schemeStackMap (𝟙 X)) //
      A.zeroSection = schemeStackMap S.zero.left ∧
      ∀ (T : Over X) (r : Γ(T.left, ⊤)) (c : T ⟶ S.H),
        (A.m T.left r).obj (show (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T.left⟩ from ⟨⟨c.left⟩⟩) =
          ⟨⟨(Act S.scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
            (AffineSpace.homOfVector_over _ _)) c).left⟩⟩ } :=
  schemeGradedScaling S.H S.zero S.scale S.scale_one S.scale_zero S.scale_mul

/-- Scaling of a trivial quotient object:
`(S.scaleQ T r).obj (trivialQuotObj T c) ≅ trivialQuotObj T (r • c)`. -/
def trivialQuotObjScaleIso (T : Over X) (r : Γ(T.left, ⊤)) (c : T ⟶ S.H) :
    (S.scaleQ T r).obj (S.trivialQuotObj T c) ≅
      S.trivialQuotObj T
        (Act S.scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
          (AffineSpace.homOfVector_over _ _)) c) := by
  let J := Scheme.fppfTopology.over X
  let G := (abelianSheafToGrpSheaf (J.over T)).obj (S.A.over T)
  let φ := (abelianSheafToGrpSheaf (J.over T)).map (S.scaleA T r)
  let c' := Act S.scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
    (AffineSpace.homOfVector_over _ _)) c
  let x := (S.trivialQuotObj T c).obj
  let y := (S.trivialQuotObj T c').obj
  let uTriv : (Sheaf.Torsor.trivial G).sheaf ⟶ (Sheaf.Torsor.trivial G).sheaf :=
    ObjectProperty.homMk
      { app := fun W => ↾fun g => φ.hom.app W g
        naturality := fun {W₁ W₂} f => by
          ext g
          exact NatTrans.naturality_apply φ.hom f g }
  let u : x.torsor.sheaf ⟶ y.torsor.sheaf :=
    (S.trivialQuotObjTriv T c).iso.inv.hom ≫ uTriv ≫ (S.trivialQuotObjTriv T c').iso.hom.hom
  have hu (W : (Over T)ᵒᵖ) (a : G.obj.obj W) (p : x.torsor.sheaf.obj.obj W) :
      u.hom.app W (a • p) = φ.hom.app W a • u.hom.app W p := by
    change (S.trivialQuotObjTriv T c').iso.hom.hom.hom.app W
        (φ.hom.app W ((S.trivialQuotObjTriv T c).iso.inv.hom.hom.app W (a • p))) =
      φ.hom.app W a • (S.trivialQuotObjTriv T c').iso.hom.hom.hom.app W
        (φ.hom.app W ((S.trivialQuotObjTriv T c).iso.inv.hom.hom.app W p))
    refine (congrArg (fun z => (S.trivialQuotObjTriv T c').iso.hom.hom.hom.app W (φ.hom.app W z))
      ((S.trivialQuotObjTriv T c).iso.inv.map_smul W a p)).trans ?_
    let pg : G.obj.obj W := (S.trivialQuotObjTriv T c).iso.inv.hom.hom.app W p
    change (S.trivialQuotObjTriv T c').iso.hom.hom.hom.app W
        (φ.hom.app W (a * pg)) = _
    refine (congrArg ((S.trivialQuotObjTriv T c').iso.hom.hom.hom.app W)
      (map_mul (φ.hom.app W).hom a pg)).trans ?_
    exact (S.trivialQuotObjTriv T c').iso.hom.map_smul W (φ.hom.app W a) _
  let fwd : ((S.scalePush T r).obj x).torsor ⟶ y.torsor :=
    x.torsor.mapLift (φ := φ) u hu
  have hsend (W : Over T) (p : x.torsor.sheaf.obj.obj (op W)) :
      fwd.hom.hom.app (op W) ((x.torsor.toMap φ).hom.app (op W) p) = u.hom.app (op W) p :=
    congrArg (fun k => k.hom.app (op W) p) (Sheaf.Torsor.toMap_mapLift u hu)
  have hcompat (W : Over T) (q : ((S.scalePush T r).obj x).torsor.sheaf.obj.obj (op W)) :
      y.toB W (fwd.hom.hom.app (op W) q) = ((S.scalePush T r).obj x).toB W q := by
    refine Eq.trans ?_ (QuotientObject.pushforwardToB_def (S.scaleA T r) (S.scaleB T r)
      (S.scaleComm T r) x W q).symm
    apply (Classical.choose_spec (x.exists_unique_pushforward_toB (S.scaleA T r) (S.scaleB T r)
      (S.scaleComm T r) W q)).2
    intro Y f p a hq
    have hstep1 : (S.B.over T).obj.map f.op (y.toB W (fwd.hom.hom.app (op W) q)) =
        y.toB Y (fwd.hom.hom.app (op Y) (((S.scalePush T r).obj x).torsor.sheaf.obj.map f.op q)) :=
      (y.toB_natural f (fwd.hom.hom.app (op W) q)).trans
        (congrArg (y.toB Y) (NatTrans.naturality_apply fwd.hom.hom f.op q).symm)
    have hstep2 : y.toB Y (fwd.hom.hom.app (op Y)
          (((S.scalePush T r).obj x).torsor.sheaf.obj.map f.op q)) =
        ((J.overPullback AddCommGrpCat T).map S.δ).hom.app (op Y) a + y.toB Y (u.hom.app (op Y) p) := by
      refine (congrArg (fun z => y.toB Y (fwd.hom.hom.app (op Y) z)) hq).trans ?_
      refine (congrArg (y.toB Y) ((fwd.map_smul (op Y) _ _).trans
        (congrArg (_ • ·) (hsend Y p)))).trans ?_
      exact y.equivariant Y a (u.hom.app (op Y) p)
    refine (hstep1.trans hstep2).trans ?_
    rw [add_comm]
    congr 1
    let g0 : G.obj.obj (op Y) := (S.trivialQuotObjTriv T c).iso.inv.hom.hom.app (op Y) p
    obtain ⟨m, hm⟩ := (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op Y)).surjective g0
    have hp : p = (S.trivialQuotObjTriv T c).iso.hom.hom.hom.app (op Y)
        (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op Y) m) := by
      rw [hm]
      exact (congrArg (fun k => k.hom.hom.app (op Y) p) (S.trivialQuotObjTriv T c).iso.inv_hom_id).symm
    have hu_p : u.hom.app (op Y) p = (S.trivialQuotObjTriv T c').iso.hom.hom.hom.app (op Y)
        (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op Y)
          (Multiplicative.ofAdd ((S.scaleA T r).hom.app (op Y) m.toAdd))) := by
      change (S.trivialQuotObjTriv T c').iso.hom.hom.hom.app (op Y)
          (φ.hom.app (op Y) ((S.trivialQuotObjTriv T c).iso.inv.hom.hom.app (op Y) p)) = _
      refine (congrArg (fun z => (S.trivialQuotObjTriv T c').iso.hom.hom.hom.app (op Y)
        (φ.hom.app (op Y) z)) hm.symm).trans ?_
      exact congrArg ((S.trivialQuotObjTriv T c').iso.hom.hom.hom.app (op Y))
        (abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv (S.scaleA T r) (op Y) m)
    let jc' : (S.B.over T).obj.obj (op Y) := S.jB Y.left (Y.hom ≫ c')
    let jc : (S.B.over T).obj.obj (op Y) := S.jB Y.left (Y.hom ≫ c)
    have hy_toB : y.toB Y (u.hom.app (op Y) p) =
        ((J.overPullback AddCommGrpCat T).map S.δ).hom.app (op Y) ((S.scaleA T r).hom.app (op Y) m.toAdd) +
          jc' := by
      rw [hu_p]
      refine ((S.trivialQuotObjTriv T c').toB_eq Y ((S.scaleA T r).hom.app (op Y) m.toAdd)).trans ?_
      congr 1
      exact (S.jB_comp Y.hom c').symm
    have hx_toB : x.toB Y p =
        ((J.overPullback AddCommGrpCat T).map S.δ).hom.app (op Y) m.toAdd +
          jc := by
      rw [hp]
      refine ((S.trivialQuotObjTriv T c).toB_eq Y m.toAdd).trans ?_
      congr 1
      exact (S.jB_comp Y.hom c).symm
    rw [hy_toB, hx_toB, map_add]
    congr 1
    · exact (congrArg (fun k => k.hom.app (op Y) m.toAdd) (S.scaleComm T r)).symm
    · have hline : Y.hom ≫ (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
            (AffineSpace.homOfVector_over _ _) : T ⟶ RelativeLine X) =
          (Over.homMk (AffineSpace.homOfVector Y.left.hom
            (fun _ : PUnit.{1} => Y.hom.left.appTop r))
            (AffineSpace.homOfVector_over _ _) : Y.left ⟶ RelativeLine X) := by
        ext1
        change Y.hom.left ≫ AffineSpace.homOfVector T.hom _ = AffineSpace.homOfVector Y.left.hom _
        rw [AffineSpace.comp_homOfVector]
        have hw : Y.hom.left ≫ T.hom = Y.left.hom := Over.w Y.hom
        rw [hw]; rfl
      have hc' : Y.hom ≫ c' =
          Act S.scale (Over.homMk (AffineSpace.homOfVector Y.left.hom
            (fun _ : PUnit.{1} => Y.hom.left.appTop r)) (AffineSpace.homOfVector_over _ _))
            (Y.hom ≫ c) := by
        dsimp only [c']
        rw [Limits.prod.comp_lift_assoc, hline]
      change S.jB Y.left (Y.hom ≫ c') = (S.scaleB T r).hom.app (op Y) (S.jB Y.left (Y.hom ≫ c))
      rw [hc', S.jB_scale]
      apply (S.eB.app (op Y.left)).toEquiv.injective
      let vb : (Scheme.Modules.pullback Y.left.hom).obj S.I ⟶
          (Scheme.Modules.pullback Y.left.hom).obj (𝟙_ (Scheme.Modules X)) :=
        S.eB.hom.app (op Y.left) (S.jB Y.left (Y.hom ≫ c))
      have h1 := linearFormsSliceScale_eval S.eB S.addB Y.left (Y.hom.left.appTop r)
        (Over.mk (𝟙 Y.left)) (S.jB Y.left (Y.hom ≫ c))
      have h2 := linearFormsSliceScale_eval S.eB S.addB T r Y (S.jB Y.left (Y.hom ≫ c))
      have hr : (Over.mk (𝟙 Y.left)).hom.left.appTop (Y.hom.left.appTop r) = Y.hom.left.appTop r := by
        change Scheme.Hom.appTop (𝟙 Y.left.left) (Y.hom.left.appTop r) = Y.hom.left.appTop r
        rw [Scheme.Hom.id_appTop]; rfl
      exact h1.trans ((congrArg (fun s =>
        vb ≫ Scheme.Modules.globalSectionsSmul
          ((Scheme.Modules.pullback Y.left.hom).obj (𝟙_ (Scheme.Modules X))) s) hr).trans h2.symm)
  let qIso : (S.scalePush T r).obj x ≅ y := (Groupoid.isoEquivHom _ _).symm ⟨asIso fwd, hcompat⟩
  exact {
    hom := ObjectProperty.homMk qIso.hom
    inv := ObjectProperty.homMk qIso.inv
    hom_inv_id := congrArg ObjectProperty.homMk qIso.hom_inv_id
    inv_hom_id := congrArg ObjectProperty.homMk qIso.inv_hom_id }

lemma trivialQuotObjScaleIso_hom_gen (T : Over X) (r : Γ(T.left, ⊤)) (c : T ⟶ S.H)
    (W : Over T)
    (g : ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).obj (S.A.over T)).obj.obj (op W)) :
    (S.trivialQuotObjScaleIso T r c).hom.hom.toIso.hom.hom.hom.app (op W)
        ((((S.trivialQuotObj T c).obj.torsor.toMap
          ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map (S.scaleA T r))).hom.app
            (op W)) ((S.trivialQuotObjTriv T c).iso.hom.hom.hom.app (op W) g)) =
      (S.trivialQuotObjTriv T _).iso.hom.hom.hom.app (op W)
        (((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map (S.scaleA T r)).hom.app
          (op W) g) := by
  let J := Scheme.fppfTopology.over X
  let G := (abelianSheafToGrpSheaf (J.over T)).obj (S.A.over T)
  let φ := (abelianSheafToGrpSheaf (J.over T)).map (S.scaleA T r)
  let c' := Act S.scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
    (AffineSpace.homOfVector_over _ _)) c
  let x := (S.trivialQuotObj T c).obj
  let y := (S.trivialQuotObj T c').obj
  let uTriv : (Sheaf.Torsor.trivial G).sheaf ⟶ (Sheaf.Torsor.trivial G).sheaf :=
    ObjectProperty.homMk
      { app := fun V => ↾fun h => φ.hom.app V h
        naturality := fun {V₁ V₂} f => by ext h; exact NatTrans.naturality_apply φ.hom f h }
  let u : x.torsor.sheaf ⟶ y.torsor.sheaf :=
    (S.trivialQuotObjTriv T c).iso.inv.hom ≫ uTriv ≫ (S.trivialQuotObjTriv T c').iso.hom.hom
  have hu (V : (Over T)ᵒᵖ) (a : G.obj.obj V) (p : x.torsor.sheaf.obj.obj V) :
      u.hom.app V (a • p) = φ.hom.app V a • u.hom.app V p := by
    change (S.trivialQuotObjTriv T c').iso.hom.hom.hom.app V
        (φ.hom.app V ((S.trivialQuotObjTriv T c).iso.inv.hom.hom.app V (a • p))) =
      φ.hom.app V a • (S.trivialQuotObjTriv T c').iso.hom.hom.hom.app V
        (φ.hom.app V ((S.trivialQuotObjTriv T c).iso.inv.hom.hom.app V p))
    refine (congrArg (fun z => (S.trivialQuotObjTriv T c').iso.hom.hom.hom.app V (φ.hom.app V z))
      ((S.trivialQuotObjTriv T c).iso.inv.map_smul V a p)).trans ?_
    let pg : G.obj.obj V := (S.trivialQuotObjTriv T c).iso.inv.hom.hom.app V p
    change (S.trivialQuotObjTriv T c').iso.hom.hom.hom.app V
        (φ.hom.app V (a * pg)) = _
    refine (congrArg ((S.trivialQuotObjTriv T c').iso.hom.hom.hom.app V)
      (map_mul (φ.hom.app V).hom a pg)).trans ?_
    exact (S.trivialQuotObjTriv T c').iso.hom.map_smul V (φ.hom.app V a) _
  exact (toMap_mapLift_app (P := x.torsor) (φ := φ) (R := y.torsor) u hu (op W)
      ((S.trivialQuotObjTriv T c).iso.hom.hom.hom.app (op W) g)).trans
    (congrArg (fun z => (S.trivialQuotObjTriv T c').iso.hom.hom.hom.app (op W) (φ.hom.app (op W) z))
      (congrArg (fun k => k.hom.hom.app (op W) g) (S.trivialQuotObjTriv T c).iso.hom_inv_id))

lemma trivialQuotObjScaleIso_unit (T : Over X) (c : T ⟶ S.H) :
    (S.scaleQUnitIso T).hom.app (S.trivialQuotObj T c) ≫
        (S.trivialQuotObjScaleIso T 1 c).hom =
      eqToHom (congrArg (S.trivialQuotObj T) (S.scale_one T c).symm) := by
  apply ((normalConeObjectProperty (Scheme.fppfTopology.over X) S.A S.B S.δ
    (yoneda.obj S.H) S.jB).prop ⟨op T⟩).fullyFaithfulι.map_injective
  apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.hom_ext
  ext ⟨W⟩ p
  let g := (S.trivialQuotObjTriv T c).iso.inv.hom.hom.app (op W) p
  have hp : p = (S.trivialQuotObjTriv T c).iso.hom.hom.hom.app (op W) g :=
    (congrArg (fun k => k.hom.hom.app (op W) p) (S.trivialQuotObjTriv T c).iso.inv_hom_id).symm
  have h1 := S.scaleQUnitIso_hom_gen T (S.trivialQuotObj T c) W p
  have h2 := S.trivialQuotObjScaleIso_hom_gen T 1 c W g
  have hscale1 : S.scaleA T 1 = 𝟙 (S.A.over T) := linearFormsSliceScale_one S.eA S.addA T
  have hgrp1 : ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map
      (S.scaleA T 1)).hom.app (op W) g = g := by
    rw [hscale1, CategoryTheory.Functor.map_id]; rfl
  have htriv_eq : ∀ {c₁ c₂ : T ⟶ S.H} (hc : c₁ = c₂) (q : _),
      (eqToHom (congrArg (S.trivialQuotObj T) hc)).hom.toIso.hom.hom.hom.app (op W)
        ((S.trivialQuotObjTriv T c₁).iso.hom.hom.hom.app (op W) q) =
      (S.trivialQuotObjTriv T c₂).iso.hom.hom.hom.app (op W) q := by
    rintro c₁ _ rfl q; rfl
  have hLHS : (S.trivialQuotObjScaleIso T 1 c).hom.hom.toIso.hom.hom.hom.app (op W)
      (((S.scaleQUnitIso T).hom.app (S.trivialQuotObj T c)).hom.toIso.hom.hom.hom.app (op W) p) =
      (S.trivialQuotObjTriv T _).iso.hom.hom.hom.app (op W) g := by
    refine (congrArg ((S.trivialQuotObjScaleIso T 1 c).hom.hom.toIso.hom.hom.hom.app (op W)) h1).trans ?_
    refine (congrArg (fun z => (S.trivialQuotObjScaleIso T 1 c).hom.hom.toIso.hom.hom.hom.app (op W)
      ((((S.trivialQuotObj T c).obj.torsor.toMap _).hom.app (op W)) z)) hp).trans ?_
    exact h2.trans (congrArg ((S.trivialQuotObjTriv T _).iso.hom.hom.hom.app (op W)) hgrp1)
  have hRHS : (eqToHom (congrArg (S.trivialQuotObj T) (S.scale_one T c).symm)).hom.toIso.hom.hom.hom.app (op W) p =
      (S.trivialQuotObjTriv T _).iso.hom.hom.hom.app (op W) g :=
    (congrArg ((eqToHom (congrArg (S.trivialQuotObj T) (S.scale_one T c).symm)).hom.toIso.hom.hom.hom.app (op W)) hp).trans
      (htriv_eq (S.scale_one T c).symm g)
  exact hLHS.trans hRHS.symm

lemma trivialQuotObjScaleIso_zero (T : Over X) (c : T ⟶ S.H) :
    (S.trivialQuotObjScaleIso T 0 c).hom =
      (S.scaleQZeroIso T).hom.app (S.trivialQuotObj T c) ≫
        eqToHom (congrArg (S.trivialQuotObj T) (S.scale_zero T c).symm) := by
  apply ((normalConeObjectProperty (Scheme.fppfTopology.over X) S.A S.B S.δ
    (yoneda.obj S.H) S.jB).prop ⟨op T⟩).fullyFaithfulι.map_injective
  apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.map_hom_ext
  ext ⟨W⟩ p
  let grp0 := (abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map (S.scaleA T 0)
  let g := (S.trivialQuotObjTriv T c).iso.inv.hom.hom.app (op W) p
  have hp : p = (S.trivialQuotObjTriv T c).iso.hom.hom.hom.app (op W) g :=
    (congrArg (fun k => k.hom.hom.app (op W) p) (S.trivialQuotObjTriv T c).iso.inv_hom_id).symm
  have h0 : S.scaleA T 0 = 0 := linearFormsSliceScale_zero S.eA S.addA T
  have hL : grp0.hom.app (op W) g =
      abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W) (Multiplicative.ofAdd 0) := by
    obtain ⟨m, hmg⟩ := (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W)).surjective g
    refine (congrArg (grp0.hom.app (op W)) hmg.symm).trans ?_
    have hm : (S.scaleA T 0).hom.app (op W) m.toAdd = 0 := by rw [h0]; rfl
    exact (abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv (S.scaleA T 0)
      (op W) m).trans (congrArg (fun z => abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W)
        (Multiplicative.ofAdd z)) hm)
  have h1 := S.trivialQuotObjScaleIso_hom_gen T 0 c W g
  have h2 := S.scaleQZeroIso_hom_gen T (S.trivialQuotObj T c) W p
  have htriv_eq : ∀ {c₁ c₂ : T ⟶ S.H} (hc : c₁ = c₂) (q : _),
      (eqToHom (congrArg (S.trivialQuotObj T) hc)).hom.toIso.hom.hom.hom.app (op W)
        ((S.trivialQuotObjTriv T c₁).iso.hom.hom.hom.app (op W) q) =
      (S.trivialQuotObjTriv T c₂).iso.hom.hom.hom.app (op W) q := by
    rintro c₁ _ rfl q; rfl
  have hLHS : (S.trivialQuotObjScaleIso T 0 c).hom.hom.toIso.hom.hom.hom.app (op W)
      (((S.trivialQuotObj T c).obj.torsor.toMap grp0).hom.app (op W) p) =
      (S.trivialQuotObjTriv T _).iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W) (Multiplicative.ofAdd 0)) :=
    ((congrArg (fun z => (S.trivialQuotObjScaleIso T 0 c).hom.hom.toIso.hom.hom.hom.app (op W)
        (((S.trivialQuotObj T c).obj.torsor.toMap grp0).hom.app (op W) z)) hp).trans h1).trans
      (congrArg ((S.trivialQuotObjTriv T _).iso.hom.hom.hom.app (op W)) hL)
  have hRHS : (eqToHom (congrArg (S.trivialQuotObj T) (S.scale_zero T c).symm)).hom.toIso.hom.hom.hom.app (op W)
      (((S.scaleQZeroIso T).hom.app (S.trivialQuotObj T c)).hom.toIso.hom.hom.hom.app (op W)
        (((S.trivialQuotObj T c).obj.torsor.toMap grp0).hom.app (op W) p)) =
      (S.trivialQuotObjTriv T _).iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W) (Multiplicative.ofAdd 0)) :=
    (congrArg _ h2).trans (htriv_eq (S.scale_zero T c).symm _)
  exact hLHS.trans hRHS.symm

/-- The point `r • c` of the cone. -/
private abbrev smulPt (T : Over X) (r : Γ(T.left, ⊤)) (c : T ⟶ S.H) : T ⟶ S.H :=
  Act S.scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
    (AffineSpace.homOfVector_over _ _)) c

/-- The map of group sheaves underlying a map of the linear sheaf `S.A` over `T`. -/
private abbrev grpA (T : Over X) (a : S.A.over T ⟶ S.A.over T) :=
  (abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map a

private lemma scaleIso_mul_lhs (T : Over X) (r t : Γ(T.left, ⊤)) (c : T ⟶ S.H) (W : Over T)
    (p : (S.trivialQuotObj T c).obj.torsor.sheaf.obj.obj (op W)) :
   (S.trivialQuotObjScaleIso T r (S.smulPt T t c)).hom.hom.toIso.hom.hom.hom.app (op W)
      (((S.scaleQ T r).map (S.trivialQuotObjScaleIso T t c).hom).hom.toIso.hom.hom.hom.app (op W)
        (((S.scaleQMulIso T r t).hom.app (S.trivialQuotObj T c)).hom.toIso.hom.hom.hom.app (op W)
          (((S.trivialQuotObj T c).obj.torsor.toMap (S.grpA T (S.scaleA T (r * t)))).hom.app (op W) p))) =
      (S.trivialQuotObjTriv T (S.smulPt T r (S.smulPt T t c))).iso.hom.hom.hom.app (op W) ((S.grpA T (S.scaleA T (r * t))).hom.app (op W) ((S.trivialQuotObjTriv T c).iso.inv.hom.hom.app (op W) p)) := by
  let grp (a : S.A.over T ⟶ S.A.over T) :=
    (abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map a
  let g := (S.trivialQuotObjTriv T c).iso.inv.hom.hom.app (op W) p
  have hp : p = (S.trivialQuotObjTriv T c).iso.hom.hom.hom.app (op W) g :=
    (congrArg (fun k => k.hom.hom.app (op W) p) (S.trivialQuotObjTriv T c).iso.inv_hom_id).symm
  let qt := ((S.trivialQuotObj T c).obj.torsor.toMap (grp (S.scaleA T t))).hom.app (op W) p
  have h1 := S.scaleQMulIso_hom_gen T r t (S.trivialQuotObj T c) W p
  have hpush : ((S.scaleQ T r).map (S.trivialQuotObjScaleIso T t c).hom).hom.toIso.hom.hom.hom.app (op W)
      ((((S.scalePush T t).obj (S.trivialQuotObj T c).obj).torsor.toMap (grp (S.scaleA T r))).hom.app (op W) qt) =
      (((S.trivialQuotObj T (S.smulPt T t c)).obj.torsor.toMap (grp (S.scaleA T r))).hom.app (op W)
        ((S.trivialQuotObjScaleIso T t c).hom.hom.toIso.hom.hom.hom.app (op W) qt)) :=
    congrArg (fun k => k.hom.app (op W) qt)
      (QuotientIso.pushforwardCarrierMap_toMap (S.scaleA T r) (S.trivialQuotObjScaleIso T t c).hom.hom)
  have h2 := S.trivialQuotObjScaleIso_hom_gen T t c W g
  have h3 := S.trivialQuotObjScaleIso_hom_gen T r (S.smulPt T t c) W ((grp (S.scaleA T t)).hom.app (op W) g)
  have h4 := S.trivialQuotObjScaleIso_hom_gen T (r * t) c W g
  have hmul : S.scaleA T (r * t) = S.scaleA T t ≫ S.scaleA T r :=
    linearFormsSliceScale_mul S.eA S.addA T r t
  have hL : (grp (S.scaleA T r)).hom.app (op W) ((grp (S.scaleA T t)).hom.app (op W) g) =
      (grp (S.scaleA T (r * t))).hom.app (op W) g := by
    rw [hmul]
    exact (congrArg (fun k => k.hom.app (op W) g)
      ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).map_comp
        (S.scaleA T t) (S.scaleA T r))).symm
  refine (congrArg ((S.trivialQuotObjScaleIso T r (S.smulPt T t c)).hom.hom.toIso.hom.hom.hom.app (op W))
    ((congrArg _ h1).trans hpush)).trans ?_
  refine (congrArg (fun z => (S.trivialQuotObjScaleIso T r (S.smulPt T t c)).hom.hom.toIso.hom.hom.hom.app (op W)
    (((S.trivialQuotObj T (S.smulPt T t c)).obj.torsor.toMap (grp (S.scaleA T r))).hom.app (op W) z))
    ((congrArg (fun z => (S.trivialQuotObjScaleIso T t c).hom.hom.toIso.hom.hom.hom.app (op W)
      (((S.trivialQuotObj T c).obj.torsor.toMap (grp (S.scaleA T t))).hom.app (op W) z)) hp).trans h2)).trans ?_
  exact h3.trans (congrArg ((S.trivialQuotObjTriv T (S.smulPt T r (S.smulPt T t c))).iso.hom.hom.hom.app (op W)) hL)

private lemma eqToHom_triv (T : Over X) {c₁ c₂ : T ⟶ S.H} (hc : c₁ = c₂) (W : Over T)
    (q : ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).obj
      (S.A.over T)).obj.obj (op W)) :
    (eqToHom (congrArg (S.trivialQuotObj T) hc)).hom.toIso.hom.hom.hom.app (op W)
        ((S.trivialQuotObjTriv T c₁).iso.hom.hom.hom.app (op W) q) =
      (S.trivialQuotObjTriv T c₂).iso.hom.hom.hom.app (op W) q := by
  subst hc; rfl

/-- `trivialQuotObjScaleIso` followed by a change of the point, for one scalar `s` and any
name `c'` of the scaled point: the kernel never sees a product of scalars. -/
private lemma scaleIso_eqToHom (T : Over X) (s : Γ(T.left, ⊤)) (c c' : T ⟶ S.H)
    (hc : S.smulPt T s c = c') (W : Over T)
    (p : (S.trivialQuotObj T c).obj.torsor.sheaf.obj.obj (op W)) :
    (eqToHom (congrArg (S.trivialQuotObj T) hc)).hom.toIso.hom.hom.hom.app (op W)
      ((S.trivialQuotObjScaleIso T s c).hom.hom.toIso.hom.hom.hom.app (op W)
        (((S.trivialQuotObj T c).obj.torsor.toMap (S.grpA T (S.scaleA T s))).hom.app (op W) p)) =
      (S.trivialQuotObjTriv T c').iso.hom.hom.hom.app (op W)
        ((S.grpA T (S.scaleA T s)).hom.app (op W)
          ((S.trivialQuotObjTriv T c).iso.inv.hom.hom.app (op W) p)) := by
  have hp : p = (S.trivialQuotObjTriv T c).iso.hom.hom.hom.app (op W)
      ((S.trivialQuotObjTriv T c).iso.inv.hom.hom.app (op W) p) :=
    (congrArg (fun k => k.hom.hom.app (op W) p) (S.trivialQuotObjTriv T c).iso.inv_hom_id).symm
  have h4 := S.trivialQuotObjScaleIso_hom_gen T s c W
    ((S.trivialQuotObjTriv T c).iso.inv.hom.hom.app (op W) p)
  have h5 := (congrArg (fun z => (S.trivialQuotObjScaleIso T s c).hom.hom.toIso.hom.hom.hom.app
      (op W) (((S.trivialQuotObj T c).obj.torsor.toMap
        (S.grpA T (S.scaleA T s))).hom.app (op W) z)) hp).trans h4
  exact (congrArg ((eqToHom (congrArg (S.trivialQuotObj T) hc)).hom.toIso.hom.hom.hom.app (op W))
    h5).trans (S.eqToHom_triv T hc W _)

/-- Two composites in `S.Q(T)` agree when they agree on sections; for arbitrary objects, so
that no scalar is ever unfolded. -/
private lemma quot_comp_ext (T : Over X) (s : Γ(T.left, ⊤)) {x y z w y' : S.Q.obj ⟨op T⟩}
    (u : (S.scaleQ T s).obj x ⟶ y) (v : y ⟶ z)
    (k : z ⟶ w) (u' : (S.scaleQ T s).obj x ⟶ y') (v' : y' ⟶ w)
    (h : ∀ (W : Over T) (p : x.obj.torsor.sheaf.obj.obj (op W)),
      k.hom.toIso.hom.hom.hom.app (op W) (v.hom.toIso.hom.hom.hom.app (op W)
        (u.hom.toIso.hom.hom.hom.app (op W)
          ((x.obj.torsor.toMap (S.grpA T (S.scaleA T s))).hom.app (op W) p))) =
      v'.hom.toIso.hom.hom.hom.app (op W) (u'.hom.toIso.hom.hom.hom.app (op W)
        ((x.obj.torsor.toMap (S.grpA T (S.scaleA T s))).hom.app (op W) p))) :
    u ≫ v ≫ k = u' ≫ v' := by
  apply ((normalConeObjectProperty (Scheme.fppfTopology.over X) S.A S.B S.δ
    (yoneda.obj S.H) S.jB).prop ⟨op T⟩).fullyFaithfulι.map_injective
  apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.map_hom_ext
  ext ⟨W⟩ p
  exact h W p

private lemma scale_mul_core (T : Over X) (s : Γ(T.left, ⊤)) (c c' : T ⟶ S.H)
    (hc : S.smulPt T s c = c') {y z : S.Q.obj ⟨op T⟩}
    (u : (S.scaleQ T s).obj (S.trivialQuotObj T c) ⟶ y) (v : y ⟶ z) (k : z ⟶ S.trivialQuotObj T c')
    (h : ∀ (W : Over T) (p : (S.trivialQuotObj T c).obj.torsor.sheaf.obj.obj (op W)),
      k.hom.toIso.hom.hom.hom.app (op W) (v.hom.toIso.hom.hom.hom.app (op W)
        (u.hom.toIso.hom.hom.hom.app (op W)
          (((S.trivialQuotObj T c).obj.torsor.toMap (S.grpA T (S.scaleA T s))).hom.app (op W) p))) =
      (S.trivialQuotObjTriv T c').iso.hom.hom.hom.app (op W)
        ((S.grpA T (S.scaleA T s)).hom.app (op W)
          ((S.trivialQuotObjTriv T c).iso.inv.hom.hom.app (op W) p))) :
    u ≫ v ≫ k = (S.trivialQuotObjScaleIso T s c).hom ≫
      eqToHom (congrArg (S.trivialQuotObj T) hc) :=
  S.quot_comp_ext T s _ _ _ _ _ fun W p => (h W p).trans (S.scaleIso_eqToHom T s c c' hc W p).symm

lemma trivialQuotObjScaleIso_mul (T : Over X) (r t : Γ(T.left, ⊤)) (c : T ⟶ S.H) :
    (S.scaleQMulIso T r t).hom.app (S.trivialQuotObj T c) ≫
        (S.scaleQ T r).map (S.trivialQuotObjScaleIso T t c).hom ≫
        (S.trivialQuotObjScaleIso T r _).hom =
      (S.trivialQuotObjScaleIso T (r * t) c).hom ≫
        eqToHom (congrArg (S.trivialQuotObj T) (S.scale_mul T r t c)) :=
  S.scale_mul_core T (r * t) c (S.smulPt T r (S.smulPt T t c)) (S.scale_mul T r t c) _ _ _
    (S.scaleIso_mul_lhs T r t c)

lemma trivialQuotObjScaleIso_restrict {T T' : Over X} (f : T' ⟶ T) (r : Γ(T.left, ⊤)) (c : T ⟶ S.H) :
    have hline : f ≫ Act S.scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
          (AffineSpace.homOfVector_over _ _)) c =
        Act S.scale (Over.homMk (AffineSpace.homOfVector T'.hom (fun _ : PUnit.{1} => f.left.appTop r))
          (AffineSpace.homOfVector_over _ _)) (f ≫ c) := by
      rw [Limits.prod.comp_lift_assoc]
      congr 2
      ext1
      change f.left ≫ AffineSpace.homOfVector T.hom _ = AffineSpace.homOfVector T'.hom _
      rw [AffineSpace.comp_homOfVector, Over.w f]
      rfl
    (S.scaleQ T' (f.left.appTop r)).map (S.trivialQuotObjPullIso f c).inv ≫
        (S.scaleQRestrictIso f r).hom.app (S.trivialQuotObj T c) ≫
        (S.Q.map f.op.toLoc).toFunctor.map (S.trivialQuotObjScaleIso T r c).hom ≫
        (S.trivialQuotObjPullIso f _).hom =
      (S.trivialQuotObjScaleIso T' (f.left.appTop r) (f ≫ c)).hom ≫
        eqToHom (congrArg (S.trivialQuotObj T') hline.symm) := by
  intro hline
  apply ((normalConeObjectProperty (Scheme.fppfTopology.over X) S.A S.B S.δ
    (yoneda.obj S.H) S.jB).prop ⟨op T'⟩).fullyFaithfulι.map_injective
  apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.map_hom_ext
  ext ⟨W⟩ p
  let J := Scheme.fppfTopology.over X
  let grpT := (abelianSheafToGrpSheaf (J.over T)).map (S.scaleA T r)
  let grpT' := (abelianSheafToGrpSheaf (J.over T')).map (S.scaleA T' (f.left.appTop r))
  let g := (S.trivialQuotObjTriv T' (f ≫ c)).iso.inv.hom.hom.app (op W) p
  obtain ⟨m, hm⟩ := (abelianSheafToGrpSheafObjEquiv (S.A.over T') (op W)).surjective g
  have hp : p = (S.trivialQuotObjTriv T' (f ≫ c)).iso.hom.hom.hom.app (op W)
      (abelianSheafToGrpSheafObjEquiv (S.A.over T') (op W) m) := by
    rw [hm]
    exact (congrArg (fun k => k.hom.hom.app (op W) p)
      (S.trivialQuotObjTriv T' (f ≫ c)).iso.inv_hom_id).symm
  let pT := (S.trivialQuotObjTriv T c).iso.hom.hom.hom.app (op ((Over.map f).obj W))
    (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op ((Over.map f).obj W)) m)
  have hpull_inv : (S.trivialQuotObjPullIso f c).inv.hom.toIso.hom.hom.hom.app (op W)
      ((S.trivialQuotObjTriv T' (f ≫ c)).iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (S.A.over T') (op W) m)) = pT :=
    (congrArg ((S.trivialQuotObjPullIso f c).inv.hom.toIso.hom.hom.hom.app (op W))
      (S.trivialQuotObjPullIso_hom_apply f c W m).symm).trans
      (congrArg (fun k => k.hom.toIso.hom.hom.hom.app (op W) pT)
        (S.trivialQuotObjPullIso f c).hom_inv_id)
  have h1 : ((S.scaleQ T' (f.left.appTop r)).map (S.trivialQuotObjPullIso f c).inv).hom.toIso.hom.hom.hom.app (op W)
      (((S.trivialQuotObj T' (f ≫ c)).obj.torsor.toMap grpT').hom.app (op W) p) =
      (((S.Q.map f.op.toLoc).toFunctor.obj (S.trivialQuotObj T c)).obj.torsor.toMap grpT').hom.app (op W)
        ((S.trivialQuotObjTriv T c).iso.hom.hom.hom.app (op ((Over.map f).obj W))
          (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op ((Over.map f).obj W)) m)) :=
    (congrArg (fun k => k.hom.app (op W) p)
      (QuotientIso.pushforwardCarrierMap_toMap (S.scaleA T' (f.left.appTop r))
        (S.trivialQuotObjPullIso f c).inv.hom)).trans
      (congrArg ((((S.Q.map f.op.toLoc).toFunctor.obj (S.trivialQuotObj T c)).obj.torsor.toMap grpT').hom.app (op W))
        ((congrArg ((S.trivialQuotObjPullIso f c).inv.hom.toIso.hom.hom.hom.app (op W)) hp).trans hpull_inv))
  have h2 := S.scaleQRestrictIso_hom_gen f r (S.trivialQuotObj T c) W
    ((S.trivialQuotObjTriv T c).iso.hom.hom.hom.app (op ((Over.map f).obj W))
      (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op ((Over.map f).obj W)) m))
  have h3 := S.trivialQuotObjScaleIso_hom_gen T r c ((Over.map f).obj W)
    (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op ((Over.map f).obj W)) m)
  have h3' : grpT.hom.app (op ((Over.map f).obj W))
        (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op ((Over.map f).obj W)) m) =
      abelianSheafToGrpSheafObjEquiv (S.A.over T) (op ((Over.map f).obj W))
        (Multiplicative.ofAdd ((S.scaleA T r).hom.app (op ((Over.map f).obj W)) m.toAdd)) :=
    abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv (S.scaleA T r)
      (op ((Over.map f).obj W)) m
  have h4 := S.trivialQuotObjPullIso_hom_apply f (S.smulPt T r c) W
    (Multiplicative.ofAdd ((S.scaleA T r).hom.app (op ((Over.map f).obj W)) m.toAdd))
  have hR1 := S.trivialQuotObjScaleIso_hom_gen T' (f.left.appTop r) (f ≫ c) W
    (abelianSheafToGrpSheafObjEquiv (S.A.over T') (op W) m)
  have hR1' : grpT'.hom.app (op W) (abelianSheafToGrpSheafObjEquiv (S.A.over T') (op W) m) =
      abelianSheafToGrpSheafObjEquiv (S.A.over T') (op W)
        (Multiplicative.ofAdd ((S.scaleA T' (f.left.appTop r)).hom.app (op W) m.toAdd)) :=
    abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv (S.scaleA T' (f.left.appTop r))
      (op W) m
  have hA : (S.scaleA T' (f.left.appTop r)).hom.app (op W) m.toAdd =
      (S.scaleA T r).hom.app (op ((Over.map f).obj W)) m.toAdd :=
    congrArg (fun k => k m.toAdd) (linearFormsSliceScale_pull_app S.eA S.addA f r W)
  have htriv_eq : ∀ {c₁ c₂ : T' ⟶ S.H} (hc : c₁ = c₂) (q : _),
      (eqToHom (congrArg (S.trivialQuotObj T') hc)).hom.toIso.hom.hom.hom.app (op W)
        ((S.trivialQuotObjTriv T' c₁).iso.hom.hom.hom.app (op W) q) =
      (S.trivialQuotObjTriv T' c₂).iso.hom.hom.hom.app (op W) q := by
    rintro c₁ _ rfl q; rfl
  have hLHS : (S.trivialQuotObjPullIso f (S.smulPt T r c)).hom.hom.toIso.hom.hom.hom.app (op W)
      ((S.trivialQuotObjScaleIso T r c).hom.hom.toIso.hom.hom.hom.app (op ((Over.map f).obj W))
        (((S.scaleQRestrictIso f r).hom.app (S.trivialQuotObj T c)).hom.toIso.hom.hom.hom.app (op W)
          (((S.scaleQ T' (f.left.appTop r)).map (S.trivialQuotObjPullIso f c).inv).hom.toIso.hom.hom.hom.app (op W)
            (((S.trivialQuotObj T' (f ≫ c)).obj.torsor.toMap grpT').hom.app (op W) p)))) =
      (S.trivialQuotObjTriv T' (f ≫ S.smulPt T r c)).iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (S.A.over T') (op W)
          (Multiplicative.ofAdd ((S.scaleA T r).hom.app (op ((Over.map f).obj W)) m.toAdd))) :=
    (congrArg ((S.trivialQuotObjPullIso f (S.smulPt T r c)).hom.hom.toIso.hom.hom.hom.app (op W))
      (((congrArg _ ((congrArg _ h1).trans h2)).trans h3).trans
        (congrArg ((S.trivialQuotObjTriv T (S.smulPt T r c)).iso.hom.hom.hom.app (op ((Over.map f).obj W))) h3'))).trans h4
  have hRHS : (eqToHom (congrArg (S.trivialQuotObj T') hline.symm)).hom.toIso.hom.hom.hom.app (op W)
      ((S.trivialQuotObjScaleIso T' (f.left.appTop r) (f ≫ c)).hom.hom.toIso.hom.hom.hom.app (op W)
        (((S.trivialQuotObj T' (f ≫ c)).obj.torsor.toMap grpT').hom.app (op W) p)) =
      (S.trivialQuotObjTriv T' (f ≫ S.smulPt T r c)).iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (S.A.over T') (op W)
          (Multiplicative.ofAdd ((S.scaleA T r).hom.app (op ((Over.map f).obj W)) m.toAdd))) :=
    (congrArg _ (((congrArg (fun z => (S.trivialQuotObjScaleIso T' (f.left.appTop r) (f ≫ c)).hom.hom.toIso.hom.hom.hom.app (op W)
      (((S.trivialQuotObj T' (f ≫ c)).obj.torsor.toMap grpT').hom.app (op W) z)) hp).trans hR1).trans
      (congrArg ((S.trivialQuotObjTriv T' (S.smulPt T' (f.left.appTop r) (f ≫ c))).iso.hom.hom.hom.app (op W))
        (hR1'.trans (congrArg (fun x => abelianSheafToGrpSheafObjEquiv (S.A.over T') (op W) (Multiplicative.ofAdd x)) hA))))).trans
      (htriv_eq hline.symm _)
  exact hLHS.trans hRHS.symm

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient

end
