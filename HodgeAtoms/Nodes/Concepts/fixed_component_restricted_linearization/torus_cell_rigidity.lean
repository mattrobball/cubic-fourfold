module

public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.torus_rigidity
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_squares_cartesian
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.isom_pointwise_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_bridge_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.diagonal_of_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

/-!
# Rigidity of 2-cells on the product of a torus and a stack

Two 2-isomorphisms between maps from the product of a split torus and a stack to a separated
Deligne-Mumford stack are equal when they agree along the unit section.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

universe u

/-- The map of schemes underlying the map of scheme stacks of a map of schemes is that map. -/
private theorem preimage_homOfStrongTrans_map {A B : Scheme.{u}} (k : A ⟶ B) :
    yoneda.preimage (homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj B) (schemeStackMap k)) = k := by
  rw [schemeStackMap_def]
  change yoneda.preimage (yoneda.map k) = k
  exact yoneda.preimage_map k

/-- Two 2-isomorphisms between maps from the product of a split torus and a stack to a separated
Deligne-Mumford stack are equal when they agree along the unit section. -/
theorem torus_cell_eq_of_section {k : Type u} [Field k] {r : ℕ}
    {F : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom F (schemeStack (Spec (CommRingCat.of k)))}
    (w : StackInGroupoids.Hom F (groupSchemeActionProduct
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X ⟨F, toBase⟩).X)
    (wf : w.vcomp (actFst (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X)
      toBase) = toBase.vcomp (schemeStackMap (η[(splitTorusOver
        (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X]).left))
    (ws : w.vcomp (groupSchemeActionProjectionPseudofunctor
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X ⟨F, toBase⟩) =
        Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    {Z : StackOver (Spec (CommRingCat.of k))} (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    {f g : StackInGroupoids.Hom (groupSchemeActionProduct
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X ⟨F, toBase⟩).X Z.X}
    (α β : Cell((groupSchemeActionProduct
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X ⟨F, toBase⟩).X, Z.X; f, g))
    (h : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) w α =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) w β) :
    α = β := by
  classical
  refine HodgeAtoms.strongTrans_iso_ext α β ?_
  rintro ⟨⟨V⟩⟩ kobj
  let Tov : Over (Spec (CommRingCat.of k)) :=
    (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X
  let t' : V ⟶ Tov.left := kobj.fst.down.as
  let xobj := kobj.snd
  let xHom : StackInGroupoids.Hom (schemeStack V) F :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv V F).inverse.obj xobj
  let q' : V ⟶ Spec (CommRingCat.of k) :=
    ((toBase.app ⟨op V⟩).toFunctor.obj xobj).down.as
  have htq : t' ≫ Tov.hom = q' := Discrete.Hom.eq kobj.iso.hom
  have hxBase : xHom.vcomp toBase = schemeStackMap q' := by
    rw [← Stack.schemeStackMap_preimage_homOfStrongTrans (xHom.vcomp toBase)]
    congr 1
    apply Yoneda.fullyFaithful.map_injective
    rw [CategoryTheory.Functor.map_preimage]
    ext c x
    have happ := homOfStrongTrans_app (xHom.vcomp toBase) c x
    have hiso := (Cat.Hom.toNatIso (toBase.naturality x.op.toLoc)).app xobj
    have h3 := Discrete.Hom.eq hiso.hom
    have ho : (toBase.app ⟨op V⟩).toFunctor.obj xobj = StacksBridge.mapObj q' := by
      rw [StacksBridge.mapObj_eq]
      exact ULift.ext (Discrete.ext rfl)
    have hobj : ((toBase.app ⟨op V⟩ ≫ (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor.map
          x.op.toLoc).toFunctor.obj xobj) =
        StacksBridge.mapObj (x ≫ q') := by
      show ((schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor.map
          x.op.toLoc).toFunctor.obj ((toBase.app ⟨op V⟩).toFunctor.obj xobj) =
        StacksBridge.mapObj (x ≫ q')
      rw [ho]
      exact Stack.StacksBridge.schemeStack_map_toLoc_mapObj x.op q'
    rw [hobj, StacksBridge.mapObj_eq] at h3
    exact happ.trans h3
  let P : Scheme.{u} := EquivariantFixedComponentData.torusPullback k r V q'
  let π1 : P ⟶ Tov.left := pullback.fst Tov.hom q'
  let π2 : P ⟶ V := pullback.snd Tov.hom q'
  let A : StackInGroupoids.Hom (schemeStack P) (schemeStack Tov.left) := schemeStackMap π1
  let B : StackInGroupoids.Hom (schemeStack P) F := (schemeStackMap π2).vcomp xHom
  have hθ : A.vcomp (groupToBase (G := Tov)) = B.vcomp toBase := by
    show (schemeStackMap (pullback.fst Tov.hom q')).vcomp (schemeStackMap Tov.hom) =
      ((schemeStackMap (pullback.snd Tov.hom q')).vcomp xHom).vcomp toBase
    rw [← Stack.schemeStackMap_comp_eq, strongTrans_vcomp_assoc, hxBase,
      ← Stack.schemeStackMap_comp_eq, pullback.condition]
  let y : StackInGroupoids.Hom (schemeStack P)
      (groupSchemeActionProduct Tov ⟨F, toBase⟩).X :=
    Stack.twoFibreProductLift (groupToBase (G := Tov)) toBase A B (eqToIso hθ)
  let φ := Stack.strongTransIsoCompAt
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) y α)
    (StacksBridge.mapObj (𝟙 P))
  let ψ := Stack.strongTransIsoCompAt
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) y β)
    (StacksBridge.mapObj (𝟙 P))
  have hS2 : Z.str (((y.vcomp f).app (.mk (op P))).toFunctor.obj
        (StacksBridge.mapObj (𝟙 P))) =
      Z.str (((y.vcomp g).app (.mk (op P))).toFunctor.obj
        (StacksBridge.mapObj (𝟙 P))) := by
    have h2 := (Z.toBase.app ⟨op P⟩).toFunctor.mapIso φ
    have h3 := Discrete.Hom.eq h2.hom
    exact h3
  let u : V ⟶ P := EquivariantFixedComponentData.torusUnitSection r q'
  have hobjs : ∀ s : V ⟶ P, ((schemeStackMap s).app ⟨op V⟩).toFunctor.obj
        (StacksBridge.mapObj (𝟙 V)) = StacksBridge.mapObj s := by
    intro s
    rw [StacksBridge.mapObj_eq, StacksBridge.mapObj_eq]
    exact schemeStackMap_app_id s
  have key : ∀ (σ : @Iso _ Pseudofunctor.StrongTrans.homCategory f g) (s : V ⟶ P),
      StacksBridge.transpIso (α := y.vcomp f) (β := y.vcomp g) s
          (Stack.strongTransIsoCompAt
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) y σ)
            (StacksBridge.mapObj (𝟙 P))) =
        (eqToIso (congrArg (f.app ⟨op V⟩).toFunctor.obj
          (congrArg ((y.app ⟨op V⟩).toFunctor.obj)
            ((congrArg StacksBridge.mapObj (Category.comp_id s)).trans (hobjs s).symm)))) ≪≫
        Stack.strongTransIsoCompAt σ
          ((((schemeStackMap s).vcomp y).app ⟨op V⟩).toFunctor.obj
            (StacksBridge.mapObj (𝟙 V))) ≪≫
        (eqToIso (congrArg (g.app ⟨op V⟩).toFunctor.obj
          (congrArg ((y.app ⟨op V⟩).toFunctor.obj)
            ((congrArg StacksBridge.mapObj (Category.comp_id s)).trans (hobjs s).symm)))).symm := by
    intro σ s
    have eqh : ∀ {X Y : Z.X.toSchPseudofunctor.obj ⟨op V⟩} (h : X = Y),
        (eqToIso h).hom = eqToHom h := fun _ => rfl
    have eqi : ∀ {X Y : Z.X.toSchPseudofunctor.obj ⟨op V⟩} (h : X = Y),
        (eqToIso h).inv = eqToHom h.symm := fun _ => rfl
    have h1 := Stack.transpIso_strongTransIsoCompAt_self
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) y σ) s (𝟙 P)
    rw [h1, Stack.strongTransIsoCompAt_whiskerLeft]
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, eqh, eqi, Stack.strongTransIsoCompAt_hom]
    have hm1 : eqToHom (congrArg (f.app ⟨op V⟩).toFunctor.obj
          (congrArg ((y.app ⟨op V⟩).toFunctor.obj)
            ((congrArg StacksBridge.mapObj (Category.comp_id s)).trans (hobjs s).symm))) =
        (f.app ⟨op V⟩).toFunctor.map (eqToHom (congrArg ((y.app ⟨op V⟩).toFunctor.obj)
          ((congrArg StacksBridge.mapObj (Category.comp_id s)).trans (hobjs s).symm))) :=
      (eqToHom_map _ _).symm
    have hm2 : eqToHom ((congrArg (g.app ⟨op V⟩).toFunctor.obj
          (congrArg ((y.app ⟨op V⟩).toFunctor.obj)
            ((congrArg StacksBridge.mapObj (Category.comp_id s)).trans (hobjs s).symm))).symm) =
        (g.app ⟨op V⟩).toFunctor.map (eqToHom ((congrArg ((y.app ⟨op V⟩).toFunctor.obj)
          ((congrArg StacksBridge.mapObj (Category.comp_id s)).trans (hobjs s).symm)).symm)) := by
      have hgen : ∀ {a b : (groupSchemeActionProduct Tov ⟨F, toBase⟩).X.toSchPseudofunctor.obj
            ⟨op V⟩} (h : a = b),
          eqToHom ((congrArg (g.app ⟨op V⟩).toFunctor.obj h).symm) =
            (g.app ⟨op V⟩).toFunctor.map (eqToHom h.symm) := by
        intro a b h; cases h; exact (eqToHom_map _ _).symm
      exact hgen (congrArg ((y.app ⟨op V⟩).toFunctor.obj)
        ((congrArg StacksBridge.mapObj (Category.comp_id s)).trans (hobjs s).symm))
    rw [hm1, hm2]
    show (σ.hom.as.app ⟨op V⟩).toNatTrans.app
        ((y.app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (s ≫ 𝟙 P))) =
      (f.app ⟨op V⟩).toFunctor.map (eqToHom (congrArg ((y.app ⟨op V⟩).toFunctor.obj)
          ((congrArg StacksBridge.mapObj (Category.comp_id s)).trans (hobjs s).symm))) ≫
        (σ.hom.as.app ⟨op V⟩).toNatTrans.app
          ((y.app ⟨op V⟩).toFunctor.obj
            (((schemeStackMap s).app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 V)))) ≫
        (g.app ⟨op V⟩).toFunctor.map (eqToHom ((congrArg ((y.app ⟨op V⟩).toFunctor.obj)
          ((congrArg StacksBridge.mapObj (Category.comp_id s)).trans (hobjs s).symm)).symm))
    have hn := (σ.hom.as.app ⟨op V⟩).toNatTrans.naturality
      (eqToHom (congrArg ((y.app ⟨op V⟩).toFunctor.obj)
        ((congrArg StacksBridge.mapObj (Category.comp_id s)).trans (hobjs s).symm)))
    calc (σ.hom.as.app ⟨op V⟩).toNatTrans.app
          ((y.app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (s ≫ 𝟙 P)))
        = ((σ.hom.as.app ⟨op V⟩).toNatTrans.app
            ((y.app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (s ≫ 𝟙 P))) ≫
            (g.app ⟨op V⟩).toFunctor.map (eqToHom (congrArg ((y.app ⟨op V⟩).toFunctor.obj)
              ((congrArg StacksBridge.mapObj (Category.comp_id s)).trans (hobjs s).symm)))) ≫
            (g.app ⟨op V⟩).toFunctor.map (eqToHom ((congrArg ((y.app ⟨op V⟩).toFunctor.obj)
              ((congrArg StacksBridge.mapObj (Category.comp_id s)).trans (hobjs s).symm)).symm)) := by
          simp [Category.assoc, ← Functor.map_comp]
      _ = ((f.app ⟨op V⟩).toFunctor.map (eqToHom (congrArg ((y.app ⟨op V⟩).toFunctor.obj)
              ((congrArg StacksBridge.mapObj (Category.comp_id s)).trans (hobjs s).symm))) ≫
            (σ.hom.as.app ⟨op V⟩).toNatTrans.app
              ((y.app ⟨op V⟩).toFunctor.obj
                (((schemeStackMap s).app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 V))))) ≫
            (g.app ⟨op V⟩).toFunctor.map (eqToHom ((congrArg ((y.app ⟨op V⟩).toFunctor.obj)
              ((congrArg StacksBridge.mapObj (Category.comp_id s)).trans (hobjs s).symm)).symm)) :=
          congrArg (fun i => i ≫ (g.app ⟨op V⟩).toFunctor.map
            (eqToHom ((congrArg ((y.app ⟨op V⟩).toFunctor.obj)
              ((congrArg StacksBridge.mapObj (Category.comp_id s)).trans (hobjs s).symm)).symm)))
            hn.symm
      _ = (f.app ⟨op V⟩).toFunctor.map (eqToHom (congrArg ((y.app ⟨op V⟩).toFunctor.obj)
              ((congrArg StacksBridge.mapObj (Category.comp_id s)).trans (hobjs s).symm))) ≫
            (σ.hom.as.app ⟨op V⟩).toNatTrans.app
              ((y.app ⟨op V⟩).toFunctor.obj
                (((schemeStackMap s).app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 V)))) ≫
            (g.app ⟨op V⟩).toFunctor.map (eqToHom ((congrArg ((y.app ⟨op V⟩).toFunctor.obj)
              ((congrArg StacksBridge.mapObj (Category.comp_id s)).trans (hobjs s).symm)).symm)) :=
          Category.assoc ..
  have conj : ∀ (σ : @Iso _ Pseudofunctor.StrongTrans.homCategory f g)
      {o1 o2 : (groupSchemeActionProduct Tov ⟨F, toBase⟩).X.toSchPseudofunctor.obj ⟨op V⟩}
      (e : o1 ≅ o2),
      (f.app ⟨op V⟩).toFunctor.mapIso e ≪≫ Stack.strongTransIsoCompAt σ o2 =
        Stack.strongTransIsoCompAt σ o1 ≪≫ (g.app ⟨op V⟩).toFunctor.mapIso e := by
    intro σ o1 o2 e
    apply Iso.ext
    simp only [Iso.trans_hom, Functor.mapIso_hom, Stack.strongTransIsoCompAt_hom]
    exact (σ.hom.as.app ⟨op V⟩).toNatTrans.naturality e.hom
  have hc' : ((xHom.app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 V))) ≅ xobj := by
    rw [StacksBridge.mapObj_eq]
    exact (TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv V F).counitIso.app xobj
  let oU := (((schemeStackMap u).vcomp y).app ⟨op V⟩).toFunctor.obj
    (StacksBridge.mapObj (𝟙 V))
  let Uobj := (w.app ⟨op V⟩).toFunctor.obj xobj
  have hobjsU : ((schemeStackMap u).app ⟨op V⟩).toFunctor.obj
        (StacksBridge.mapObj (𝟙 V)) = StacksBridge.mapObj u := by
    rw [StacksBridge.mapObj_eq, StacksBridge.mapObj_eq]
    exact schemeStackMap_app_id u
  have hOfstU : oU.fst = StacksBridge.mapObj (q' ≫ (η[Tov]).left) := by
    calc oU.fst = ((schemeStackMap π1).app ⟨op V⟩).toFunctor.obj
          (((schemeStackMap u).app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 V))) :=
        Stack.twoFibreProductLift_app_obj_fst.{u, u+1, u, u+1} (groupToBase (G := Tov)) toBase A B (eqToIso hθ)
          ⟨op V⟩ (((schemeStackMap u).app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 V)))
      _ = ((schemeStackMap π1).app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj u) := by
          rw [hobjsU]
      _ = StacksBridge.mapObj (u ≫ π1) := by
          rw [Stack.schemeStackStrongTrans_app_mapObj,
            preimage_homOfStrongTrans_map]
      _ = StacksBridge.mapObj (q' ≫ (η[Tov]).left) :=
          congrArg StacksBridge.mapObj (EquivariantFixedComponentData.torusUnitSection_fst r q')
  have hUfst : Uobj.fst = StacksBridge.mapObj (q' ≫ (η[Tov]).left) := by
    have h1 := congrArg (fun θ : StackInGroupoids.Hom F (schemeStack Tov.left) =>
      ((θ.app ⟨op V⟩).toFunctor.obj xobj)) wf
    have hfstapp : ((actFst (G := Tov) toBase).app ⟨op V⟩).toFunctor.obj
        ((w.app ⟨op V⟩).toFunctor.obj xobj) =
        ((w.app ⟨op V⟩).toFunctor.obj xobj).fst := rfl
    calc Uobj.fst = ((actFst (G := Tov) toBase).app ⟨op V⟩).toFunctor.obj
          ((w.app ⟨op V⟩).toFunctor.obj xobj) := hfstapp.symm
      _ = ((w.vcomp (actFst (G := Tov) toBase)).app ⟨op V⟩).toFunctor.obj
          xobj := rfl
      _ = ((toBase.vcomp (schemeStackMap ((Over.forget (Spec (CommRingCat.of k))).map
            (η[Tov])))).app ⟨op V⟩).toFunctor.obj xobj := h1
      _ = StacksBridge.mapObj (q' ≫ (η[Tov]).left) := by
          rw [StacksBridge.mapObj_eq]
          apply ULift.ext
          apply Discrete.ext
          exact schemeStackMap_point_down_as _ _ _
  have hOsndU : oU.snd = ((xHom.app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 V))) := by
    calc oU.snd = ((xHom.app ⟨op V⟩).toFunctor.obj
          (((schemeStackMap π2).app ⟨op V⟩).toFunctor.obj
            (((schemeStackMap u).app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 V))))) :=
        Stack.twoFibreProductLift_app_obj_snd.{u, u+1, u, u+1} (groupToBase (G := Tov)) toBase A B (eqToIso hθ)
          ⟨op V⟩ (((schemeStackMap u).app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 V)))
      _ = ((xHom.app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (u ≫ π2))) := by
          rw [hobjsU, Stack.schemeStackStrongTrans_app_mapObj,
            preimage_homOfStrongTrans_map]
      _ = ((xHom.app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 V))) :=
          congrArg _ (congrArg StacksBridge.mapObj
            (EquivariantFixedComponentData.torusUnitSection_snd r q'))
  have hUsnd : Uobj.snd = xobj :=
    congrArg (fun θ : StackInGroupoids.Hom F F =>
      ((θ.app ⟨op V⟩).toFunctor.obj xobj)) ws
  let eU1 : oU.fst ≅ Uobj.fst := eqToIso (hOfstU.trans hUfst.symm)
  let eU2 : oU.snd ≅ Uobj.snd := (eqToIso hOsndU) ≪≫ hc' ≪≫ (eqToIso hUsnd.symm)
  let eU : oU ≅ Uobj :=
    Limits.CategoricalPullback.mkIso eU1 eU2 (schemeStack_hom_subsingleton _ _ _)
  have hαU : Stack.strongTransIsoCompAt α Uobj =
      Stack.strongTransIsoCompAt β Uobj := by
    have hh := congrArg (fun e => Stack.strongTransIsoCompAt e xobj) h
    rw [Stack.strongTransIsoCompAt_whiskerLeft, Stack.strongTransIsoCompAt_whiskerLeft] at hh
    exact hh
  have hαoU : Stack.strongTransIsoCompAt α oU = Stack.strongTransIsoCompAt β oU := by
    have e1 : Stack.strongTransIsoCompAt α oU =
        (f.app ⟨op V⟩).toFunctor.mapIso eU ≪≫ Stack.strongTransIsoCompAt α Uobj ≪≫
          ((g.app ⟨op V⟩).toFunctor.mapIso eU).symm := by
      calc Stack.strongTransIsoCompAt α oU
          = (Stack.strongTransIsoCompAt α oU ≪≫ (g.app ⟨op V⟩).toFunctor.mapIso eU) ≪≫
              ((g.app ⟨op V⟩).toFunctor.mapIso eU).symm := by simp
        _ = ((f.app ⟨op V⟩).toFunctor.mapIso eU ≪≫ Stack.strongTransIsoCompAt α Uobj) ≪≫
              ((g.app ⟨op V⟩).toFunctor.mapIso eU).symm := by rw [conj α eU]
        _ = (f.app ⟨op V⟩).toFunctor.mapIso eU ≪≫ Stack.strongTransIsoCompAt α Uobj ≪≫
              ((g.app ⟨op V⟩).toFunctor.mapIso eU).symm := Iso.trans_assoc ..
    have e2 : Stack.strongTransIsoCompAt β oU =
        (f.app ⟨op V⟩).toFunctor.mapIso eU ≪≫ Stack.strongTransIsoCompAt β Uobj ≪≫
          ((g.app ⟨op V⟩).toFunctor.mapIso eU).symm := by
      calc Stack.strongTransIsoCompAt β oU
          = (Stack.strongTransIsoCompAt β oU ≪≫ (g.app ⟨op V⟩).toFunctor.mapIso eU) ≪≫
              ((g.app ⟨op V⟩).toFunctor.mapIso eU).symm := by simp
        _ = ((f.app ⟨op V⟩).toFunctor.mapIso eU ≪≫ Stack.strongTransIsoCompAt β Uobj) ≪≫
              ((g.app ⟨op V⟩).toFunctor.mapIso eU).symm := by rw [conj β eU]
        _ = (f.app ⟨op V⟩).toFunctor.mapIso eU ≪≫ Stack.strongTransIsoCompAt β Uobj ≪≫
              ((g.app ⟨op V⟩).toFunctor.mapIso eU).symm := Iso.trans_assoc ..
    rw [e1, e2, hαU]
  have htranspU : StacksBridge.transpIso (α := y.vcomp f) (β := y.vcomp g) u φ =
      StacksBridge.transpIso (α := y.vcomp f) (β := y.vcomp g) u ψ := by
    show StacksBridge.transpIso (α := y.vcomp f) (β := y.vcomp g) u
        (Stack.strongTransIsoCompAt
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) y α)
          (StacksBridge.mapObj (𝟙 P))) =
      StacksBridge.transpIso (α := y.vcomp f) (β := y.vcomp g) u
        (Stack.strongTransIsoCompAt
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) y β)
          (StacksBridge.mapObj (𝟙 P)))
    rw [key α u, key β u]
    exact congrArg (fun i => (eqToIso (congrArg (f.app ⟨op V⟩).toFunctor.obj
        (congrArg ((y.app ⟨op V⟩).toFunctor.obj)
          ((congrArg StacksBridge.mapObj (Category.comp_id u)).trans (hobjs u).symm)))) ≪≫ i ≪≫
      (eqToIso (congrArg (g.app ⟨op V⟩).toFunctor.obj
        (congrArg ((y.app ⟨op V⟩).toFunctor.obj)
          ((congrArg StacksBridge.mapObj (Category.comp_id u)).trans (hobjs u).symm)))).symm) hαoU
  have hunit : (StacksBridge.isomPointwise (y.vcomp f) (y.vcomp g)).map u.op
        ⟨𝟙 P, φ⟩ =
      (StacksBridge.isomPointwise (y.vcomp f) (y.vcomp g)).map u.op ⟨𝟙 P, ψ⟩ := by
    rw [StacksBridge.isomPointwise_map_apply, StacksBridge.isomPointwise_map_apply]
    simp only [Opposite.unop_op]
    exact congrArg (Sigma.mk u) htranspU
  have hφψ : φ = ψ :=
    EquivariantFixedComponentData.isom_eq_of_unit_section hDM hSep V q' (y.vcomp f) (y.vcomp g)
      hS2 φ ψ hunit
  let st : V ⟶ P := pullback.lift t' (𝟙 V) (by rw [Category.id_comp]; exact htq)
  let oT := (((schemeStackMap st).vcomp y).app ⟨op V⟩).toFunctor.obj
    (StacksBridge.mapObj (𝟙 V))
  have hobjsT : ((schemeStackMap st).app ⟨op V⟩).toFunctor.obj
        (StacksBridge.mapObj (𝟙 V)) = StacksBridge.mapObj st := by
    rw [StacksBridge.mapObj_eq, StacksBridge.mapObj_eq]
    exact schemeStackMap_app_id st
  have hkfst : kobj.fst = StacksBridge.mapObj t' := by
    rw [StacksBridge.mapObj_eq]
    exact ULift.ext (Discrete.ext rfl)
  have hOfstT : oT.fst = StacksBridge.mapObj t' := by
    calc oT.fst = ((schemeStackMap π1).app ⟨op V⟩).toFunctor.obj
          (((schemeStackMap st).app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 V))) :=
        Stack.twoFibreProductLift_app_obj_fst.{u, u+1, u, u+1} (groupToBase (G := Tov)) toBase A B (eqToIso hθ)
          ⟨op V⟩ (((schemeStackMap st).app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 V)))
      _ = ((schemeStackMap π1).app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj st) := by
          rw [hobjsT]
      _ = StacksBridge.mapObj (st ≫ π1) := by
          rw [Stack.schemeStackStrongTrans_app_mapObj,
            preimage_homOfStrongTrans_map]
      _ = StacksBridge.mapObj t' :=
          congrArg StacksBridge.mapObj (pullback.lift_fst t' (𝟙 V) _)
  have hOsndT : oT.snd = ((xHom.app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 V))) := by
    calc oT.snd = ((xHom.app ⟨op V⟩).toFunctor.obj
          (((schemeStackMap π2).app ⟨op V⟩).toFunctor.obj
            (((schemeStackMap st).app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 V))))) :=
        Stack.twoFibreProductLift_app_obj_snd.{u, u+1, u, u+1} (groupToBase (G := Tov)) toBase A B (eqToIso hθ)
          ⟨op V⟩ (((schemeStackMap st).app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 V)))
      _ = ((xHom.app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (st ≫ π2))) := by
          rw [hobjsT, Stack.schemeStackStrongTrans_app_mapObj,
            preimage_homOfStrongTrans_map]
      _ = ((xHom.app ⟨op V⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 V))) :=
          congrArg _ (congrArg StacksBridge.mapObj (pullback.lift_snd t' (𝟙 V) _))
  let eT1 : oT.fst ≅ kobj.fst := eqToIso (hOfstT.trans hkfst.symm)
  let eT2 : oT.snd ≅ kobj.snd := (eqToIso hOsndT) ≪≫ hc'
  let eT : oT ≅ kobj :=
    Limits.CategoricalPullback.mkIso eT1 eT2 (schemeStack_hom_subsingleton _ _ _)
  have hcomp : Stack.strongTransIsoCompAt α kobj =
      Stack.strongTransIsoCompAt β kobj := by
    have htransp := congrArg (StacksBridge.transpIso (α := y.vcomp f) (β := y.vcomp g) st) hφψ
    have hαoT : Stack.strongTransIsoCompAt α oT = Stack.strongTransIsoCompAt β oT := by
      calc Stack.strongTransIsoCompAt α oT
          = (eqToIso (congrArg (f.app ⟨op V⟩).toFunctor.obj
              (congrArg ((y.app ⟨op V⟩).toFunctor.obj)
                ((congrArg StacksBridge.mapObj (Category.comp_id st)).trans
                  (hobjs st).symm)))).symm ≪≫
              StacksBridge.transpIso (α := y.vcomp f) (β := y.vcomp g) st
                (Stack.strongTransIsoCompAt
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) y α)
                  (StacksBridge.mapObj (𝟙 P))) ≪≫
              eqToIso (congrArg (g.app ⟨op V⟩).toFunctor.obj
                (congrArg ((y.app ⟨op V⟩).toFunctor.obj)
                  ((congrArg StacksBridge.mapObj (Category.comp_id st)).trans
                    (hobjs st).symm))) := by
            rw [key α st]
            simp [Iso.trans_assoc]
            rfl
        _ = (eqToIso (congrArg (f.app ⟨op V⟩).toFunctor.obj
              (congrArg ((y.app ⟨op V⟩).toFunctor.obj)
                ((congrArg StacksBridge.mapObj (Category.comp_id st)).trans
                  (hobjs st).symm)))).symm ≪≫
              StacksBridge.transpIso (α := y.vcomp f) (β := y.vcomp g) st
                (Stack.strongTransIsoCompAt
                  (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) y β)
                  (StacksBridge.mapObj (𝟙 P))) ≪≫
              eqToIso (congrArg (g.app ⟨op V⟩).toFunctor.obj
                (congrArg ((y.app ⟨op V⟩).toFunctor.obj)
                  ((congrArg StacksBridge.mapObj (Category.comp_id st)).trans
                    (hobjs st).symm))) := by
            exact congrArg (fun i => (eqToIso (congrArg (f.app ⟨op V⟩).toFunctor.obj
                (congrArg ((y.app ⟨op V⟩).toFunctor.obj)
                  ((congrArg StacksBridge.mapObj (Category.comp_id st)).trans
                    (hobjs st).symm)))).symm ≪≫ i ≪≫
                eqToIso (congrArg (g.app ⟨op V⟩).toFunctor.obj
                  (congrArg ((y.app ⟨op V⟩).toFunctor.obj)
                    ((congrArg StacksBridge.mapObj (Category.comp_id st)).trans
                      (hobjs st).symm)))) htransp
        _ = Stack.strongTransIsoCompAt β oT := by
            rw [key β st]
            simp [Iso.trans_assoc]
            rfl
    have hcc : (f.app ⟨op V⟩).toFunctor.mapIso eT ≪≫ Stack.strongTransIsoCompAt α kobj =
        (f.app ⟨op V⟩).toFunctor.mapIso eT ≪≫ Stack.strongTransIsoCompAt β kobj := by
      rw [conj α eT, conj β eT, hαoT]
    calc Stack.strongTransIsoCompAt α kobj
        = ((f.app ⟨op V⟩).toFunctor.mapIso eT).symm ≪≫
            ((f.app ⟨op V⟩).toFunctor.mapIso eT ≪≫ Stack.strongTransIsoCompAt α kobj) := by
          simp
      _ = ((f.app ⟨op V⟩).toFunctor.mapIso eT).symm ≪≫
            ((f.app ⟨op V⟩).toFunctor.mapIso eT ≪≫ Stack.strongTransIsoCompAt β kobj) := by
          rw [hcc]
      _ = Stack.strongTransIsoCompAt β kobj := by simp
  rw [← Stack.strongTransIsoCompAt_hom α kobj, ← Stack.strongTransIsoCompAt_hom β kobj]
  exact congrArg Iso.hom hcomp

/-- Rigidity for the unit of a given torus action. -/
theorem torus_cell_eq_of_unit {k : Type u} [Field k] {r : ℕ}
    {F : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom F (schemeStack (Spec (CommRingCat.of k)))}
    (action : DmStackGroupAction (S := Spec (CommRingCat.of k))
      (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X) F toBase)
    {Z : StackOver (Spec (CommRingCat.of k))} (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    {f g : StackInGroupoids.Hom (groupSchemeActionProduct
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X ⟨F, toBase⟩).X Z.X}
    (α β : Cell((groupSchemeActionProduct
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X ⟨F, toBase⟩).X, Z.X; f, g))
    (h : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) action.unitMap α =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) action.unitMap β) :
    α = β := by
  exact torus_cell_eq_of_section action.unitMap action.unitMap_fst action.unitMap_snd hDM hSep α β h

end HodgeAtoms
