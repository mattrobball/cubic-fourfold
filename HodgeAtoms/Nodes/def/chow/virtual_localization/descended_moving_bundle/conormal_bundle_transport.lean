module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.conormal_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.is_representable_with_postcomp_of_equivalence_data

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

variable {F₁ X₁ F₂ X₂ : StackInGroupoids.{u}}
variable {f₁ : StackInGroupoids.Hom F₁ X₁} {f₂ : StackInGroupoids.Hom F₂ X₂}
variable (ΨF : StackInGroupoids.Hom F₁ F₂) (hΨF : ΨF.IsFiberwiseEquiv)
variable (ΨX : StackInGroupoids.Hom X₁ X₂) (hΨX : ΨX.IsFiberwiseEquiv)
variable (sq : (ΨF ≫ f₂ : F₁.toSchPseudofunctor ⟶ X₂.toSchPseudofunctor) ≅ f₁ ≫ ΨX)

/-- The scheme point classified by a composite is the image of the scheme point. -/
noncomputable def schemePointObjectMapIso {T : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) X₁) :
    (Pseudofunctor.CoGrothendieck.map ΨX).obj (schemePointObject t) ≅
      schemePointObject (t.vcomp ΨX) :=
  eqToIso rfl

/-- The square induces an isomorphism of the composite functors on total categories. -/
noncomputable def chartSourceNatIso :
    (Pseudofunctor.CoGrothendieck.map ΨF ⋙ Pseudofunctor.CoGrothendieck.map f₂) ≅
      (Pseudofunctor.CoGrothendieck.map f₁ ⋙ Pseudofunctor.CoGrothendieck.map ΨX) :=
  (Pseudofunctor.CoGrothendieck.map_comp_eq ΨF f₂) ▸
    (Pseudofunctor.CoGrothendieck.map_comp_eq f₁ ΨX) ▸ coGrothendieckMapIso sq

/-- The source of a transported chart arrow, identified through the square. -/
noncomputable def chartSourceIso (u : Pseudofunctor.CoGrothendieck F₁.toSchPseudofunctor) :
    (Pseudofunctor.CoGrothendieck.map f₂).obj ((Pseudofunctor.CoGrothendieck.map ΨF).obj u) ≅
      (Pseudofunctor.CoGrothendieck.map ΨX).obj ((Pseudofunctor.CoGrothendieck.map f₁).obj u) :=
  (chartSourceNatIso ΨF ΨX sq).app u

/-- The chart source identification is natural in the chart object. -/
theorem chartSourceIso_naturality {d d' : Pseudofunctor.CoGrothendieck F₁.toSchPseudofunctor}
    (a : d ⟶ d') :
    (Pseudofunctor.CoGrothendieck.map f₂).map ((Pseudofunctor.CoGrothendieck.map ΨF).map a) ≫
        (chartSourceIso ΨF ΨX sq d').hom =
      (chartSourceIso ΨF ΨX sq d).hom ≫
        (Pseudofunctor.CoGrothendieck.map ΨX).map ((Pseudofunctor.CoGrothendieck.map f₁).map a) := by
  simp only [chartSourceIso, Iso.app_hom]
  exact (chartSourceNatIso ΨF ΨX sq).hom.naturality a

/-- The arrow of a transported chart: through the square, then the original arrow. -/
noncomputable abbrev transportedChartArrow (A : ClosedBaseChangeChart f₁) :
    (Pseudofunctor.CoGrothendieck.map f₂).obj ((Pseudofunctor.CoGrothendieck.map ΨF).obj A.u) ⟶
      schemePointObject (A.t.vcomp ΨX) :=
  (chartSourceIso ΨF ΨX sq A.u).hom ≫ (Pseudofunctor.CoGrothendieck.map ΨX).map A.arrow ≫
    (schemePointObjectMapIso ΨX A.t).hom

theorem transportedChartArrow_eq (A : ClosedBaseChangeChart f₁) :
    transportedChartArrow ΨF ΨX sq A =
      (chartSourceIso ΨF ΨX sq A.u).hom ≫ (Pseudofunctor.CoGrothendieck.map ΨX).map A.arrow ≫
        (schemePointObjectMapIso ΨX A.t).hom := by
  simp only [transportedChartArrow]

theorem transportedChartArrow_base (A : ClosedBaseChangeChart f₁) :
    (transportedChartArrow ΨF ΨX sq A).base = A.arrow.base := by
  have key : ∀ {F F' G G' : Pseudofunctor.CoGrothendieck F₁.toSchPseudofunctor ⥤
        Pseudofunctor.CoGrothendieck X₂.toSchPseudofunctor}
      (e1 : F = F') (e2 : G = G') (θ : F ≅ G)
      (u : Pseudofunctor.CoGrothendieck F₁.toSchPseudofunctor),
      ((e1 ▸ e2 ▸ θ : F' ≅ G').hom.app u) =
        eqToHom (Functor.congr_obj e1.symm u) ≫ θ.hom.app u ≫
          eqToHom (Functor.congr_obj e2 u) := by
    intro F F' G G' e1 e2 θ u
    cases e1
    cases e2
    simp
  have hsrc : (chartSourceIso ΨF ΨX sq A.u).hom.base = 𝟙 A.u.base := by
    simp only [chartSourceIso, chartSourceNatIso, Iso.app_hom]
    rw [key (Pseudofunctor.CoGrothendieck.map_comp_eq ΨF f₂)
      (Pseudofunctor.CoGrothendieck.map_comp_eq f₁ ΨX) (coGrothendieckMapIso sq) A.u]
    show (eqToHom (Functor.congr_obj
        (Pseudofunctor.CoGrothendieck.map_comp_eq ΨF f₂).symm A.u)).base ≫
        ((coGrothendieckMapIso sq).hom.app A.u).base ≫
        (eqToHom (Functor.congr_obj
          (Pseudofunctor.CoGrothendieck.map_comp_eq f₁ ΨX) A.u)).base = 𝟙 A.u.base
    rw [coGrothendieckMapIso_hom_app, Pseudofunctor.CoGrothendieck.ι_map_base]
    change (𝟙 A.u.base ≫ 𝟙 A.u.base ≫ 𝟙 A.u.base) = 𝟙 A.u.base
    simp
  change (chartSourceIso ΨF ΨX sq A.u).hom.base ≫
      ((Pseudofunctor.CoGrothendieck.map ΨX).map A.arrow).base ≫
      (schemePointObjectMapIso ΨX A.t).hom.base = A.arrow.base
  rw [hsrc,
    show ((Pseudofunctor.CoGrothendieck.map ΨX).map A.arrow).base = A.arrow.base from rfl,
    show (schemePointObjectMapIso ΨX A.t).hom.base = 𝟙 A.T from rfl]
  change (𝟙 A.u.base ≫ A.arrow.base ≫ 𝟙 A.T) = A.arrow.base
  rw [Category.id_comp]
  exact Category.comp_id A.arrow.base

/-- A closed base change chart transported along fiberwise equivalences of stacks. -/
noncomputable abbrev transportedChart (A : ClosedBaseChangeChart f₁) : ClosedBaseChangeChart f₂ where
  T := A.T
  t := A.t.vcomp ΨX
  u := (Pseudofunctor.CoGrothendieck.map ΨF).obj A.u
  arrow := transportedChartArrow ΨF ΨX sq A
  closed := by
    rw [transportedChartArrow_base]
    exact A.closed
  cartesian := by
    obtain ⟨hterm⟩ := A.cartesian
    haveI : (Pseudofunctor.CoGrothendieck.map ΨF).IsEquivalence :=
      coGrothendieckMap_isEquivalence ΨF
        (fun a => (StackInGroupoids.Hom.isFiberwiseEquiv_iff ΨF).mp hΨF a.as.unop)
    haveI : (Pseudofunctor.CoGrothendieck.map ΨX).IsEquivalence :=
      coGrothendieckMap_isEquivalence ΨX
        (fun a => (StackInGroupoids.Hom.isFiberwiseEquiv_iff ΨX).mp hΨX a.as.unop)
    let EF := (Pseudofunctor.CoGrothendieck.map ΨF).asEquivalence
    let EX := (Pseudofunctor.CoGrothendieck.map ΨX).asEquivalence
    refine ⟨IsTerminal.ofUniqueHom (fun Y => ?_) (fun Y m => ?_)⟩
    · let d0 := EF.inverse.obj Y.left
      let isoSrc : (Pseudofunctor.CoGrothendieck.map f₂).obj Y.left ≅
          (Pseudofunctor.CoGrothendieck.map ΨX).obj
            ((Pseudofunctor.CoGrothendieck.map f₁).obj d0) :=
        (Pseudofunctor.CoGrothendieck.map f₂).mapIso (EF.counitIso.app Y.left).symm ≪≫
          chartSourceIso ΨF ΨX sq d0
      let φ1' : (Pseudofunctor.CoGrothendieck.map ΨX).obj
            ((Pseudofunctor.CoGrothendieck.map f₁).obj d0) ⟶
          (Pseudofunctor.CoGrothendieck.map ΨX).obj (schemePointObject A.t) :=
        isoSrc.inv ≫ Y.hom ≫ (schemePointObjectMapIso ΨX A.t).inv
      let φ1 := EX.functor.preimage φ1'
      have hφ1 : (Pseudofunctor.CoGrothendieck.map ΨX).map φ1 = φ1' := Functor.map_preimage _ _
      let a0m := hterm.lift (asEmptyCone (CostructuredArrow.mk φ1))
      let a0 : d0 ⟶ A.u := a0m.left
      have hw : (Pseudofunctor.CoGrothendieck.map f₁).map a0 ≫ A.arrow = φ1 := a0m.w
      refine CostructuredArrow.homMk ((EF.counitIso.app Y.left).inv ≫ (Pseudofunctor.CoGrothendieck.map ΨF).map a0) ?_
      calc (Pseudofunctor.CoGrothendieck.map f₂).map
            ((EF.counitIso.app Y.left).inv ≫ (Pseudofunctor.CoGrothendieck.map ΨF).map a0) ≫
            transportedChartArrow ΨF ΨX sq A
          = (Pseudofunctor.CoGrothendieck.map f₂).map (EF.counitIso.app Y.left).inv ≫
              ((Pseudofunctor.CoGrothendieck.map f₂).map ((Pseudofunctor.CoGrothendieck.map ΨF).map a0) ≫
                (chartSourceIso ΨF ΨX sq A.u).hom) ≫
              (Pseudofunctor.CoGrothendieck.map ΨX).map A.arrow ≫
              (schemePointObjectMapIso ΨX A.t).hom := by
            rw [transportedChartArrow_eq, Functor.map_comp]
            simp [Category.assoc]
        _ = isoSrc.hom ≫ ((Pseudofunctor.CoGrothendieck.map ΨX).map
              ((Pseudofunctor.CoGrothendieck.map f₁).map a0) ≫
              (Pseudofunctor.CoGrothendieck.map ΨX).map A.arrow) ≫
              (schemePointObjectMapIso ΨX A.t).hom := by
            rw [chartSourceIso_naturality ΨF ΨX sq a0]
            simp only [isoSrc, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
        _ = isoSrc.hom ≫ (Pseudofunctor.CoGrothendieck.map ΨX).map φ1 ≫
              (schemePointObjectMapIso ΨX A.t).hom := by
            rw [← Functor.map_comp, hw]
        _ = Y.hom := by
            rw [hφ1]
            simp [φ1', Category.assoc]
    · dsimp only
      let d0 := EF.inverse.obj Y.left
      let isoSrc : (Pseudofunctor.CoGrothendieck.map f₂).obj Y.left ≅
          (Pseudofunctor.CoGrothendieck.map ΨX).obj
            ((Pseudofunctor.CoGrothendieck.map f₁).obj d0) :=
        (Pseudofunctor.CoGrothendieck.map f₂).mapIso (EF.counitIso.app Y.left).symm ≪≫
          chartSourceIso ΨF ΨX sq d0
      let φ1' : (Pseudofunctor.CoGrothendieck.map ΨX).obj
            ((Pseudofunctor.CoGrothendieck.map f₁).obj d0) ⟶
          (Pseudofunctor.CoGrothendieck.map ΨX).obj (schemePointObject A.t) :=
        isoSrc.inv ≫ Y.hom ≫ (schemePointObjectMapIso ΨX A.t).inv
      let φ1 := EX.functor.preimage φ1'
      have hφ1 : (Pseudofunctor.CoGrothendieck.map ΨX).map φ1 = φ1' := Functor.map_preimage _ _
      let a0m := hterm.lift (asEmptyCone (CostructuredArrow.mk φ1))
      let a0 : d0 ⟶ A.u := a0m.left
      have hw : (Pseudofunctor.CoGrothendieck.map f₁).map a0 ≫ A.arrow = φ1 := a0m.w
      let b0 : d0 ⟶ A.u := EF.unit.app d0 ≫ EF.inverse.map (EF.counit.app Y.left ≫ m.left) ≫ EF.unitInv.app A.u
      have hfb0 : (Pseudofunctor.CoGrothendieck.map ΨF).map b0 =
          EF.counitIso.hom.app Y.left ≫ m.left := by
        have hci : EF.counitInv.app ((Pseudofunctor.CoGrothendieck.map ΨF).obj A.u) ≫
            EF.functor.map (EF.unitInv.app A.u) = 𝟙 _ := by
          rw [← EF.counit_app_functor]
          exact EF.counitIso.inv_hom_id_app _
        show EF.functor.map (EF.unit.app d0 ≫
            EF.inverse.map (EF.counit.app Y.left ≫ m.left) ≫ EF.unitInv.app A.u) = _
        simp [Category.assoc, EF.counit_app_functor, hci]
        rw [Category.id_comp]
      have hb0eq : (Pseudofunctor.CoGrothendieck.map f₁).map b0 ≫ A.arrow = φ1 := by
        apply (Pseudofunctor.CoGrothendieck.map ΨX).map_injective
        rw [Functor.map_comp, hφ1]
        have hclaim : (Pseudofunctor.CoGrothendieck.map ΨX).map
              ((Pseudofunctor.CoGrothendieck.map f₁).map b0) =
            isoSrc.inv ≫ (Pseudofunctor.CoGrothendieck.map f₂).map m.left ≫
              (chartSourceIso ΨF ΨX sq A.u).hom := by
          apply (cancel_epi (chartSourceIso ΨF ΨX sq d0).hom).mp
          rw [← chartSourceIso_naturality ΨF ΨX sq b0, hfb0]
          simp [isoSrc, Category.assoc]
        rw [hclaim]
        have hmw : (Pseudofunctor.CoGrothendieck.map f₂).map m.left ≫
            ((chartSourceIso ΨF ΨX sq A.u).hom ≫
              (Pseudofunctor.CoGrothendieck.map ΨX).map A.arrow ≫
              (schemePointObjectMapIso ΨX A.t).hom) = Y.hom := by
          rw [← transportedChartArrow_eq ΨF ΨX sq A]
          exact m.w
        calc (isoSrc.inv ≫ (Pseudofunctor.CoGrothendieck.map f₂).map m.left ≫
                (chartSourceIso ΨF ΨX sq A.u).hom) ≫
              (Pseudofunctor.CoGrothendieck.map ΨX).map A.arrow
            = isoSrc.inv ≫ ((Pseudofunctor.CoGrothendieck.map f₂).map m.left ≫
                ((chartSourceIso ΨF ΨX sq A.u).hom ≫
                  (Pseudofunctor.CoGrothendieck.map ΨX).map A.arrow ≫
                  (schemePointObjectMapIso ΨX A.t).hom)) ≫
                (schemePointObjectMapIso ΨX A.t).inv := by
              simp [Category.assoc]
          _ = isoSrc.inv ≫ Y.hom ≫ (schemePointObjectMapIso ΨX A.t).inv :=
              congrArg (fun x => isoSrc.inv ≫ x ≫ (schemePointObjectMapIso ΨX A.t).inv) hmw
      have hb0a0 : b0 = a0 := by
        have h1 : (CostructuredArrow.homMk b0 hb0eq :
              CostructuredArrow.mk φ1 ⟶ CostructuredArrow.mk A.arrow) =
            (CostructuredArrow.homMk a0 hw :
              CostructuredArrow.mk φ1 ⟶ CostructuredArrow.mk A.arrow) :=
          (hterm.uniq (asEmptyCone (CostructuredArrow.mk φ1))
            (CostructuredArrow.homMk b0 hb0eq :
              CostructuredArrow.mk φ1 ⟶ CostructuredArrow.mk A.arrow) (by simp)).trans
            (hterm.uniq (asEmptyCone (CostructuredArrow.mk φ1))
              (CostructuredArrow.homMk a0 hw :
                CostructuredArrow.mk φ1 ⟶ CostructuredArrow.mk A.arrow) (by simp)).symm
        exact congrArg CostructuredArrow.Hom.left h1
      obtain ⟨ml, mw⟩ := m
      congr 1
      show ml = (EF.counitIso.app Y.left).inv ≫ EF.functor.map a0
      calc ml = (EF.counitIso.app Y.left).inv ≫ EF.counitIso.hom.app Y.left ≫ ml := by
            simp
        _ = (EF.counitIso.app Y.left).inv ≫ EF.functor.map b0 := by
            rw [← hfb0]
            rfl
        _ = (EF.counitIso.app Y.left).inv ≫ EF.functor.map a0 := by
            rw [hb0a0]

/-- The scheme morphism classifying a transported chart. -/
theorem transportedChart_t_heq (A : ClosedBaseChangeChart f₁) :
    HEq (transportedChart ΨF hΨF ΨX hΨX sq A).t (A.t.vcomp ΨX) :=
  HEq.rfl

/-- The closed immersion of a transported chart is the original closed immersion. -/
theorem transportedChart_immersion_heq (A : ClosedBaseChangeChart f₁) :
    HEq (transportedChart ΨF hΨF ΨX hΨX sq A).immersion A.immersion := by
  show HEq (transportedChartArrow ΨF ΨX sq A).base A.arrow.base
  exact transportedChartArrow_base ΨF ΨX sq A ▸ HEq.rfl

/-- The conormal sheaf object of a transported chart is the original one. -/
theorem transportedChart_conormalObj_heq (A : ClosedBaseChangeChart f₁) :
    HEq (transportedChart ΨF hΨF ΨX hΨX sq A).immersion.conormal.obj
      A.immersion.conormal.obj := by
  haveI : AlgebraicGeometry.IsClosedImmersion (transportedChartArrow ΨF ΨX sq A).base :=
    (transportedChart ΨF hΨF ΨX hΨX sq A).closed
  haveI : AlgebraicGeometry.IsClosedImmersion A.arrow.base := A.closed
  show HEq (transportedChartArrow ΨF ΨX sq A).base.conormal.obj A.arrow.base.conormal.obj
  congr 1
  simp only [transportedChartArrow_base ΨF ΨX sq A]
/-- Smooth representability of a transported chart. -/
theorem transportedChart_smooth (A : ClosedBaseChangeChart f₁)
    (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t) :
    IsRepresentableWith (HoldsViaSome @Smooth)
      (transportedChart ΨF hΨF ΨX hΨX sq A).t := by
  haveI : ∀ a, ((ΨX.app a).toFunctor).IsEquivalence :=
    fun a => (StackInGroupoids.Hom.isFiberwiseEquiv_iff ΨX).mp hΨX a.as.unop
  let eX := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence ΨX
  show IsRepresentableWith (HoldsViaSome @Smooth) (A.t.vcomp ΨX)
  exact isRepresentableWith_postcomp_of_equivalenceData hA ΨX eX.inv
    eX.unit.symm eX.counit

attribute [local irreducible] HodgeAtoms.Stack.conormalCartesianMap

instance transportedChart_immersion_closed (A : ClosedBaseChangeChart f₁) :
    AlgebraicGeometry.IsClosedImmersion
      (transportedChart ΨF hΨF ΨX hΨX sq A).immersion :=
  (transportedChart ΨF hΨF ΨX hΨX sq A).closed

/-- Equal closed immersions have equal conormal objects. -/
theorem conormalObj_eq_of_eq {U P : Scheme.{u}} {f₁ f₂ : U ⟶ P}
    [AlgebraicGeometry.IsClosedImmersion f₁] [AlgebraicGeometry.IsClosedImmersion f₂]
    (hf : f₁ = f₂) : f₁.conormal.obj = f₂.conormal.obj := by
  subst hf
  rfl

/-- `eqToHom` of a self-equality is the identity. -/
theorem eqToHom_eq_id_of_self_eq {C : Type*} [Category C] {Y : C} (h : Y = Y) :
    eqToHom h = 𝟙 Y := by
  cases h
  rfl

/-- Transport of the conormal cartesian map along equalities of the two immersions. -/
theorem conormalCartesianMap_transport_eq {U U' P P' : Scheme.{u}}
    {i j : U ⟶ P} [AlgebraicGeometry.IsClosedImmersion i]
    [AlgebraicGeometry.IsClosedImmersion j] (hij : i = j)
    {i' j' : U' ⟶ P'} [AlgebraicGeometry.IsClosedImmersion i']
    [AlgebraicGeometry.IsClosedImmersion j'] (hij' : i' = j')
    {g : U' ⟶ U} {r : P' ⟶ P}
    (s₁ : IsPullback i' g r i) (s₂ : IsPullback j' g r j) :
    conormalCartesianMap s₁ =
      (Scheme.Modules.pullback g).map (eqToHom (conormalObj_eq_of_eq hij)) ≫
        conormalCartesianMap s₂ ≫
        eqToHom (conormalObj_eq_of_eq hij').symm := by
  subst hij hij'
  rw [eqToHom_eq_id_of_self_eq, eqToHom_eq_id_of_self_eq]
  simp

/-- The conormal cartesian map commutes with transport of the immersions. -/
theorem conormalCartesianMap_transportedChart {A' A : ClosedBaseChangeChart f₁}
    {a : A'.u ⟶ A.u} {b : schemePointObject A'.t ⟶ schemePointObject A.t}
    (sqpull : IsPullback A'.immersion a.base b.base A.immersion)
    (sq2 : IsPullback (transportedChart ΨF hΨF ΨX hΨX sq A').immersion
      ((Pseudofunctor.CoGrothendieck.map ΨF).map a).base
      ((Pseudofunctor.CoGrothendieck.map ΨX).map b).base
      (transportedChart ΨF hΨF ΨX hΨX sq A).immersion) :
    (Scheme.Modules.pullback a.base).map
        (eqToHom (eq_of_heq (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A))) ≫
        @conormalCartesianMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed A) (ClosedBaseChangeChart.immersion_closed A') sqpull =
      @conormalCartesianMap _ _ _ _ _ _ _ _
          (transportedChart_immersion_closed ΨF hΨF ΨX hΨX sq A)
          (transportedChart_immersion_closed ΨF hΨF ΨX hΨX sq A') sq2 ≫
        eqToHom (eq_of_heq (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A')) := by
  have iA := eq_of_heq (transportedChart_immersion_heq ΨF hΨF ΨX hΨX sq A)
  have iA' := eq_of_heq (transportedChart_immersion_heq ΨF hΨF ΨX hΨX sq A')
  have sq2t : IsPullback A'.immersion
      ((Pseudofunctor.CoGrothendieck.map ΨF).map a).base
      ((Pseudofunctor.CoGrothendieck.map ΨX).map b).base A.immersion := by
    rw [← iA', ← iA]
    exact sq2
  have cartEq : @conormalCartesianMap _ _ _ _ _ _ _ _ (transportedChart_immersion_closed ΨF hΨF ΨX hΨX sq A) (transportedChart_immersion_closed ΨF hΨF ΨX hΨX sq A') sq2 =
      (Scheme.Modules.pullback a.base).map
          (eqToHom (eq_of_heq (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A))) ≫
        conormalCartesianMap sq2t ≫
        eqToHom (eq_of_heq (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A')).symm := by
    have eA : eq_of_heq (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A) =
        @conormalObj_eq_of_eq _ _ _ _
          (transportedChart_immersion_closed ΨF hΨF ΨX hΨX sq A)
          (ClosedBaseChangeChart.immersion_closed A) iA := Subsingleton.elim _ _
    have eA' : eq_of_heq (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A') =
        @conormalObj_eq_of_eq _ _ _ _
          (transportedChart_immersion_closed ΨF hΨF ΨX hΨX sq A')
          (ClosedBaseChangeChart.immersion_closed A') iA' := Subsingleton.elim _ _
    rw [eA, eA']
    exact conormalCartesianMap_transport_eq iA iA' sq2 sq2t
  calc (Scheme.Modules.pullback a.base).map
          (eqToHom (eq_of_heq (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A))) ≫
        @conormalCartesianMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed A) (ClosedBaseChangeChart.immersion_closed A') sqpull
      = (Scheme.Modules.pullback a.base).map
          (eqToHom (eq_of_heq (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A))) ≫
        conormalCartesianMap sq2t :=
      congrArg _ (congrArg conormalCartesianMap (Subsingleton.elim sqpull sq2t))
    _ = @conormalCartesianMap _ _ _ _ _ _ _ _ (transportedChart_immersion_closed ΨF hΨF ΨX hΨX sq A) (transportedChart_immersion_closed ΨF hΨF ΨX hΨX sq A') sq2 ≫
        eqToHom (eq_of_heq (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A')) := by
      rw [cartEq]
      simp [Category.assoc, eqToHom_trans, eqToHom_refl]

/-- The transported pullback square of a cartesian square of charts. -/
theorem transportedChart_isPullback {A' A : ClosedBaseChangeChart f₁}
    {a : A'.u ⟶ A.u} {b : schemePointObject A'.t ⟶ schemePointObject A.t}
    (sqpull : IsPullback A'.immersion a.base b.base A.immersion) :
    IsPullback (transportedChart ΨF hΨF ΨX hΨX sq A').immersion
      ((Pseudofunctor.CoGrothendieck.map ΨF).map a).base
      ((Pseudofunctor.CoGrothendieck.map ΨX).map b).base
      (transportedChart ΨF hΨF ΨX hΨX sq A).immersion := by
  have iA' := eq_of_heq (transportedChart_immersion_heq ΨF hΨF ΨX hΨX sq A')
  have iA := eq_of_heq (transportedChart_immersion_heq ΨF hΨF ΨX hΨX sq A)
  rw [iA', iA]
  exact sqpull

/-- Compatibility of transported chart arrows. -/
theorem transportedChartArrow_compat {A' A : ClosedBaseChangeChart f₁}
    {a : A'.u ⟶ A.u} {b : schemePointObject A'.t ⟶ schemePointObject A.t}
    (hab : (Pseudofunctor.CoGrothendieck.map f₁).map a ≫ A.arrow = A'.arrow ≫ b) :
    (Pseudofunctor.CoGrothendieck.map f₂).map
        ((Pseudofunctor.CoGrothendieck.map ΨF).map a) ≫
        (transportedChart ΨF hΨF ΨX hΨX sq A).arrow =
      (transportedChart ΨF hΨF ΨX hΨX sq A').arrow ≫
        (Pseudofunctor.CoGrothendieck.map ΨX).map b := by
  show (Pseudofunctor.CoGrothendieck.map f₂).map
        ((Pseudofunctor.CoGrothendieck.map ΨF).map a) ≫
        transportedChartArrow ΨF ΨX sq A =
      transportedChartArrow ΨF ΨX sq A' ≫
        (Pseudofunctor.CoGrothendieck.map ΨX).map b
  have isoNat : (Pseudofunctor.CoGrothendieck.map ΨX).map b ≫
        (schemePointObjectMapIso ΨX A.t).hom =
      (schemePointObjectMapIso ΨX A'.t).hom ≫
        (Pseudofunctor.CoGrothendieck.map ΨX).map b := by
    show (Pseudofunctor.CoGrothendieck.map ΨX).map b ≫ eqToHom rfl =
      eqToHom rfl ≫ (Pseudofunctor.CoGrothendieck.map ΨX).map b
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  rw [transportedChartArrow_eq, transportedChartArrow_eq,
    ← Category.assoc ((Pseudofunctor.CoGrothendieck.map f₂).map
      ((Pseudofunctor.CoGrothendieck.map ΨF).map a)) (chartSourceIso ΨF ΨX sq A.u).hom,
    chartSourceIso_naturality ΨF ΨX sq a,
    Category.assoc (chartSourceIso ΨF ΨX sq A'.u).hom,
    ← Category.assoc ((Pseudofunctor.CoGrothendieck.map ΨX).map
        ((Pseudofunctor.CoGrothendieck.map f₁).map a))
      ((Pseudofunctor.CoGrothendieck.map ΨX).map A.arrow)
      (schemePointObjectMapIso ΨX A.t).hom,
    ← Functor.map_comp, hab, Functor.map_comp]
  simp [Category.assoc, isoNat]

/-- Epimorphicity of the transported conormal surjection on a chart. -/
theorem stackConormalSurjection_pullback_equiv_epi {N₂ : StackFiniteLocallyFreeModule F₂}
    (Q : StackConormalSurjection f₂ N₂) (A : ClosedBaseChangeChart f₁)
    (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t) :
    Epi (Q.map (transportedChart ΨF hΨF ΨX hΨX sq A)
        (transportedChart_smooth ΨF hΨF ΨX hΨX sq A hA) ≫
      eqToHom (eq_of_heq (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A))) := by
  refine ⟨?_⟩
  intro Z g₁ g₂ hg
  have h1 : eqToHom (eq_of_heq
        (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A)) ≫ g₁ =
      eqToHom (eq_of_heq
        (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A)) ≫ g₂ :=
    (Q.epi (transportedChart ΨF hΨF ΨX hΨX sq A)
      (transportedChart_smooth ΨF hΨF ΨX hΨX sq A hA)).left_cancellation _ _
      ((Category.assoc _ _ _).symm.trans (hg.trans (Category.assoc _ _ _)))
  have key : ∀ g : A.immersion.conormal.obj ⟶ Z,
      eqToHom (eq_of_heq
          (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A)).symm ≫
        (eqToHom (eq_of_heq
          (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A)) ≫ g) = g := fun g =>
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans
        (Category.id_comp g))
  exact (key g₁).symm.trans ((congrArg _ h1).trans (key g₂))

/-- Naturality of the transported conormal surjection. -/
theorem stackConormalSurjection_pullback_equiv_naturality {N₂ : StackFiniteLocallyFreeModule F₂}
    (Q : StackConormalSurjection f₂ N₂) {A' A : ClosedBaseChangeChart f₁}
    (hA' : IsRepresentableWith (HoldsViaSome @Smooth) A'.t)
    (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
    {a : A'.u ⟶ A.u} {b : schemePointObject A'.t ⟶ schemePointObject A.t}
    (hab : (Pseudofunctor.CoGrothendieck.map f₁).map a ≫ A.arrow = A'.arrow ≫ b)
    (sqpull : IsPullback A'.immersion a.base b.base A.immersion) :
    (Scheme.Modules.pullback a.base).map
        (Q.map (transportedChart ΨF hΨF ΨX hΨX sq A)
          (transportedChart_smooth ΨF hΨF ΨX hΨX sq A hA) ≫
          eqToHom (eq_of_heq (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A))) ≫
        @conormalCartesianMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed A)
          (ClosedBaseChangeChart.immersion_closed A') sqpull =
      (dualPullbackIsoOfIso a.base _
        ((stackFiniteLocallyFree_pullback ΨF N₂).pullback A'.u)
        (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback ΨF N₂) a)).hom ≫
        (Q.map (transportedChart ΨF hΨF ΨX hΨX sq A')
          (transportedChart_smooth ΨF hΨF ΨX hΨX sq A' hA') ≫
          eqToHom (eq_of_heq (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A'))) := by
  have hcompat := transportedChartArrow_compat ΨF hΨF ΨX hΨX sq hab
  have hsq2 := transportedChart_isPullback ΨF hΨF ΨX hΨX sq sqpull
  rw [stackFiniteLocallyFree_trans_pullback ΨF N₂ a]
  have step1 : (Scheme.Modules.pullback a.base).map
        (Q.map (transportedChart ΨF hΨF ΨX hΨX sq A)
          (transportedChart_smooth ΨF hΨF ΨX hΨX sq A hA) ≫
          eqToHom (eq_of_heq (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A))) ≫
        @conormalCartesianMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed A) (ClosedBaseChangeChart.immersion_closed A') sqpull =
      (Scheme.Modules.pullback a.base).map
        (Q.map (transportedChart ΨF hΨF ΨX hΨX sq A)
          (transportedChart_smooth ΨF hΨF ΨX hΨX sq A hA)) ≫
        ((Scheme.Modules.pullback a.base).map
          (eqToHom (eq_of_heq (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A))) ≫
          @conormalCartesianMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed A) (ClosedBaseChangeChart.immersion_closed A') sqpull) :=
    (congrArg (· ≫ @conormalCartesianMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed A) (ClosedBaseChangeChart.immersion_closed A') sqpull) (Functor.map_comp _ _ _)).trans
      (Category.assoc _ _ _)
  have step2 : (Scheme.Modules.pullback a.base).map
        (Q.map (transportedChart ΨF hΨF ΨX hΨX sq A)
          (transportedChart_smooth ΨF hΨF ΨX hΨX sq A hA)) ≫
        ((Scheme.Modules.pullback a.base).map
          (eqToHom (eq_of_heq (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A))) ≫
          @conormalCartesianMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed A) (ClosedBaseChangeChart.immersion_closed A') sqpull) =
      (Scheme.Modules.pullback a.base).map
        (Q.map (transportedChart ΨF hΨF ΨX hΨX sq A)
          (transportedChart_smooth ΨF hΨF ΨX hΨX sq A hA)) ≫
        (@conormalCartesianMap _ _ _ _ _ _ _ _ (transportedChart_immersion_closed ΨF hΨF ΨX hΨX sq A) (transportedChart_immersion_closed ΨF hΨF ΨX hΨX sq A') hsq2 ≫
          eqToHom (eq_of_heq (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A'))) :=
    congrArg _ (conormalCartesianMap_transportedChart ΨF hΨF ΨX hΨX sq sqpull hsq2)
  have step3 : (Scheme.Modules.pullback a.base).map
        (Q.map (transportedChart ΨF hΨF ΨX hΨX sq A)
          (transportedChart_smooth ΨF hΨF ΨX hΨX sq A hA)) ≫
        (@conormalCartesianMap _ _ _ _ _ _ _ _ (transportedChart_immersion_closed ΨF hΨF ΨX hΨX sq A) (transportedChart_immersion_closed ΨF hΨF ΨX hΨX sq A') hsq2 ≫
          eqToHom (eq_of_heq (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A'))) =
      (dualPullbackIsoOfIso a.base _
        ((stackFiniteLocallyFree_pullback ΨF N₂).pullback A'.u)
        (stackFiniteLocallyFree_trans N₂
          ((Pseudofunctor.CoGrothendieck.map ΨF).map a))).hom ≫
        (Q.map (transportedChart ΨF hΨF ΨX hΨX sq A')
          (transportedChart_smooth ΨF hΨF ΨX hΨX sq A' hA') ≫
          eqToHom (eq_of_heq (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A'))) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ eqToHom (eq_of_heq
            (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A')))
          (Q.naturality (transportedChart ΨF hΨF ΨX hΨX sq A')
            (transportedChart ΨF hΨF ΨX hΨX sq A)
            (transportedChart_smooth ΨF hΨF ΨX hΨX sq A' hA')
            (transportedChart_smooth ΨF hΨF ΨX hΨX sq A hA)
            ((Pseudofunctor.CoGrothendieck.map ΨF).map a)
            ((Pseudofunctor.CoGrothendieck.map ΨX).map b) hcompat hsq2)).trans
        (Category.assoc _ _ _))
  exact step1.trans (step2.trans step3)

/-- Pulling back a conormal surjection along fiberwise equivalences of stacks. -/
noncomputable def stackConormalSurjection_pullback_equiv {N₂ : StackFiniteLocallyFreeModule F₂}
    (Q : StackConormalSurjection f₂ N₂) :
    StackConormalSurjection f₁ (stackFiniteLocallyFree_pullback ΨF N₂) where
  map A hA := Q.map (transportedChart ΨF hΨF ΨX hΨX sq A)
      (transportedChart_smooth ΨF hΨF ΨX hΨX sq A hA) ≫
    eqToHom (eq_of_heq (transportedChart_conormalObj_heq ΨF hΨF ΨX hΨX sq A))
  epi A hA := stackConormalSurjection_pullback_equiv_epi ΨF hΨF ΨX hΨX sq Q A hA
  naturality A' A hA' hA a b hab sqpull :=
    stackConormalSurjection_pullback_equiv_naturality ΨF hΨF ΨX hΨX sq Q hA' hA hab sqpull

end HodgeAtoms.Stack
