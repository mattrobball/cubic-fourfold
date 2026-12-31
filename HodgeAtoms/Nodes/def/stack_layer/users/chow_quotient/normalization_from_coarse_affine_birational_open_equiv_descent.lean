module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.local_smallness_homs_cover_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.cover_amalgamation
import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import TauCeti.AlgebraicGeometry.Scheme.AffinePoints
import Mathlib.CategoryTheory.Sites.Descent.DescentData
import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import StacksFrontier.Deformation.Artin.RimSchlessinger.RestrictionData

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u


variable {F G H : StackInGroupoids.{u}} {f : StackInGroupoids.Hom F H}
  {g : StackInGroupoids.Hom G H} {U₀ : Scheme.{u}} {t0 : StackInGroupoids.Hom (schemeStack U₀) H}
  {k : StackInGroupoids.Hom (schemeStack U₀) G}

/-- The defining-object equality for relabelling a point of a scheme stack along a scheme map. -/
private lemma schemeStackMap_app_obj_id {S Y : Scheme.{u}} (q : Y ⟶ S) :
    (((HodgeAtoms.schemeStackMap q).app ⟨op Y⟩).toFunctor.obj
      (show (schemeStack Y).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨𝟙 Y⟩⟩)) =
      (show (schemeStack S).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨q⟩⟩) := by
  apply ULift.ext
  apply Discrete.ext
  show 𝟙 Y ≫ q = q
  exact Category.id_comp q

private lemma relabel_srcEq {S Y : Scheme.{u}} (q : Y ⟶ S)
    (t : (schemeStack S).toSchPseudofunctor ⟶ H.toSchPseudofunctor) :
    (t.app ⟨op Y⟩).toFunctor.obj (show (schemeStack S).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨q⟩⟩) =
      (((HodgeAtoms.schemeStackMap q).vcomp t).app ⟨op Y⟩).toFunctor.obj
        (show (schemeStack Y).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨𝟙 Y⟩⟩) := by
  symm
  show (t.app ⟨op Y⟩).toFunctor.obj
      (((HodgeAtoms.schemeStackMap q).app ⟨op Y⟩).toFunctor.obj ⟨⟨𝟙 Y⟩⟩) =
    (t.app ⟨op Y⟩).toFunctor.obj ⟨⟨q⟩⟩
  rw [schemeStackMap_app_obj_id]

/-- Relabel an object of a pullback over `Y` whose second component is `q : Y ⟶ S` as an object
over `Y` for the pulled-back test map, with second component `𝟙 Y`. -/
private noncomputable def relabelObj {S Y : Scheme.{u}} (q : Y ⟶ S)
    (t : (schemeStack S).toSchPseudofunctor ⟶ H.toSchPseudofunctor)
    (c : CategoricalPullback (f.app ⟨op Y⟩).toFunctor (t.app ⟨op Y⟩).toFunctor)
    (hc : c.snd = (show (schemeStack S).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨q⟩⟩)) :
    CategoricalPullback (f.app ⟨op Y⟩).toFunctor
      (((HodgeAtoms.schemeStackMap q).vcomp t).app ⟨op Y⟩).toFunctor :=
  ⟨c.fst, (show (schemeStack Y).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨𝟙 Y⟩⟩),
    c.iso ≪≫ eqToIso (by rw [hc]; exact relabel_srcEq q t)⟩

/-- Relabel a morphism between relabelled objects back to the original pullback. -/
private noncomputable def relabelInvHom {S Y : Scheme.{u}} (q : Y ⟶ S)
    (t : (schemeStack S).toSchPseudofunctor ⟶ H.toSchPseudofunctor)
    {c d : CategoricalPullback (f.app ⟨op Y⟩).toFunctor (t.app ⟨op Y⟩).toFunctor}
    (hc : c.snd = (show (schemeStack S).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨q⟩⟩))
    (hd : d.snd = (show (schemeStack S).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨q⟩⟩))
    (α : relabelObj q t c hc ⟶ relabelObj q t d hd) : c ⟶ d :=
  ⟨α.fst, eqToHom (hc.trans hd.symm), by
    have hw := α.w
    have hsnd : α.snd = 𝟙 (show (schemeStack Y).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨𝟙 Y⟩⟩) :=
      Discrete.hom_eq
    have hmap : (((HodgeAtoms.schemeStackMap q).vcomp t).app ⟨op Y⟩).toFunctor.map α.snd =
        𝟙 _ := by
      rw [hsnd]
      exact CategoryTheory.Functor.map_id _ _
    have hw2 : (f.app ⟨op Y⟩).toFunctor.map α.fst ≫ (relabelObj q t d hd).iso.hom =
        (relabelObj q t c hc).iso.hom :=
      hw.trans (by rw [hmap]; exact CategoryTheory.Category.comp_id _)
    apply (cancel_mono (eqToHom ((congrArg (t.app ⟨op Y⟩).toFunctor.obj hd).trans
      (relabel_srcEq q t)))).mp
    simp only [Category.assoc, CategoryTheory.eqToHom_map, eqToHom_trans]
    exact hw2⟩

/-- Relabel a morphism to the pulled-back test map. -/
private noncomputable def relabelHom {S Y : Scheme.{u}} (q : Y ⟶ S)
    (t : (schemeStack S).toSchPseudofunctor ⟶ H.toSchPseudofunctor)
    {c d : CategoricalPullback (f.app ⟨op Y⟩).toFunctor (t.app ⟨op Y⟩).toFunctor}
    (hc : c.snd = (show (schemeStack S).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨q⟩⟩))
    (hd : d.snd = (show (schemeStack S).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨q⟩⟩))
    (φ : c ⟶ d) : relabelObj q t c hc ⟶ relabelObj q t d hd :=
  ⟨φ.fst, 𝟙 _, by
    have hφ : (f.app ⟨op Y⟩).toFunctor.map φ.fst ≫ d.iso.hom =
        c.iso.hom ≫ (t.app ⟨op Y⟩).toFunctor.map φ.snd := φ.w
    have hsnd : φ.snd = eqToHom (hc.trans hd.symm) := Discrete.hom_eq
    exact (CategoryTheory.Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ eqToHom ((congrArg (t.app ⟨op Y⟩).toFunctor.obj hd).trans
          (relabel_srcEq q t))) hφ).trans
        ((by simp only [CategoryTheory.Category.assoc, hsnd, CategoryTheory.eqToHom_map,
            eqToHom_trans] :
          (c.iso.hom ≫ (t.app ⟨op Y⟩).toFunctor.map φ.snd) ≫
              eqToHom ((congrArg (t.app ⟨op Y⟩).toFunctor.obj hd).trans
                (relabel_srcEq q t)) =
            c.iso.hom ≫ eqToHom ((congrArg (t.app ⟨op Y⟩).toFunctor.obj hc).trans
              (relabel_srcEq q t))).trans
          ((CategoryTheory.Category.comp_id _).symm.trans
            (congrArg ((c.iso.hom ≫ eqToHom ((congrArg (t.app ⟨op Y⟩).toFunctor.obj hc).trans
              (relabel_srcEq q t))) ≫ ·)
              (CategoryTheory.Functor.map_id _ (relabelObj q t c hc).snd).symm))))⟩

private lemma relabelHom_fst {S Y : Scheme.{u}} (q : Y ⟶ S)
    (t : (schemeStack S).toSchPseudofunctor ⟶ H.toSchPseudofunctor)
    {c d : CategoricalPullback (f.app ⟨op Y⟩).toFunctor (t.app ⟨op Y⟩).toFunctor}
    (hc : c.snd = (show (schemeStack S).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨q⟩⟩))
    (hd : d.snd = (show (schemeStack S).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨q⟩⟩))
    (φ : c ⟶ d) : (relabelHom q t hc hd φ).fst = φ.fst := rfl

private lemma relabelInvHom_fst {S Y : Scheme.{u}} (q : Y ⟶ S)
    (t : (schemeStack S).toSchPseudofunctor ⟶ H.toSchPseudofunctor)
    {c d : CategoricalPullback (f.app ⟨op Y⟩).toFunctor (t.app ⟨op Y⟩).toFunctor}
    (hc : c.snd = (show (schemeStack S).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨q⟩⟩))
    (hd : d.snd = (show (schemeStack S).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨q⟩⟩))
    (α : relabelObj q t c hc ⟶ relabelObj q t d hd) : (relabelInvHom q t hc hd α).fst = α.fst := rfl

/-- Relabel an object of a pulled-back pullback over `Y` with second component `𝟙 Y` back to
an object for the original test map, with second component `q`. -/
private noncomputable def relabelInvObj {S Y : Scheme.{u}} (q : Y ⟶ S)
    (t : (schemeStack S).toSchPseudofunctor ⟶ H.toSchPseudofunctor)
    (c : CategoricalPullback (f.app ⟨op Y⟩).toFunctor
      (((HodgeAtoms.schemeStackMap q).vcomp t).app ⟨op Y⟩).toFunctor)
    (hc : c.snd = (show (schemeStack Y).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨𝟙 Y⟩⟩)) :
    CategoricalPullback (f.app ⟨op Y⟩).toFunctor (t.app ⟨op Y⟩).toFunctor :=
  ⟨c.fst, (show (schemeStack S).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨q⟩⟩),
    c.iso ≪≫ eqToIso ((congrArg
      (((HodgeAtoms.schemeStackMap q).vcomp t).app ⟨op Y⟩).toFunctor.obj hc).trans
        (relabel_srcEq q t).symm)⟩

/-- Transport a morphism between objects for a pulled-back test map back to the original test
map, between the relabelled objects. -/
private noncomputable def relabelInvHomObj {S Y : Scheme.{u}} (q : Y ⟶ S)
    (t : (schemeStack S).toSchPseudofunctor ⟶ H.toSchPseudofunctor)
    {c d : CategoricalPullback (f.app ⟨op Y⟩).toFunctor
      (((HodgeAtoms.schemeStackMap q).vcomp t).app ⟨op Y⟩).toFunctor}
    (hc : c.snd = (show (schemeStack Y).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨𝟙 Y⟩⟩))
    (hd : d.snd = (show (schemeStack Y).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨𝟙 Y⟩⟩))
    (α : c ⟶ d) : relabelInvObj q t c hc ⟶ relabelInvObj q t d hd :=
  ⟨α.fst, 𝟙 _, by
    exact (CategoryTheory.Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ eqToHom ((congrArg
        (((HodgeAtoms.schemeStackMap q).vcomp t).app ⟨op Y⟩).toFunctor.obj hd).trans
          (relabel_srcEq q t).symm)) α.w).trans (by
      have hsnd : α.snd = eqToHom (hc.trans hd.symm) := Discrete.hom_eq
      show (c.iso.hom ≫ (((HodgeAtoms.schemeStackMap q).vcomp t).app ⟨op Y⟩).toFunctor.map α.snd) ≫
          eqToHom ((congrArg
            (((HodgeAtoms.schemeStackMap q).vcomp t).app ⟨op Y⟩).toFunctor.obj hd).trans
              (relabel_srcEq q t).symm) =
        (c.iso.hom ≫ eqToHom ((congrArg
            (((HodgeAtoms.schemeStackMap q).vcomp t).app ⟨op Y⟩).toFunctor.obj hc).trans
              (relabel_srcEq q t).symm)) ≫
          (t.app ⟨op Y⟩).toFunctor.map
            (𝟙 (show (schemeStack S).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨q⟩⟩))
      simp only [CategoryTheory.Category.assoc, hsnd, CategoryTheory.eqToHom_map, eqToHom_trans]
      exact (CategoryTheory.Category.comp_id _).symm.trans
        ((CategoryTheory.Category.assoc _ _ _).trans
          (congrArg (fun z => c.iso.hom ≫ (eqToHom ((congrArg
              (((HodgeAtoms.schemeStackMap q).vcomp t).app ⟨op Y⟩).toFunctor.obj hc).trans
                (relabel_srcEq q t).symm) ≫ z))
            (CategoryTheory.Functor.map_id (t.app ⟨op Y⟩).toFunctor
              (show (schemeStack S).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨q⟩⟩)).symm))))⟩

/-- Transport a morphism between relabelled objects back to a pulled-back test map. -/
private noncomputable def relabelHomInvObj {S Y : Scheme.{u}} (q : Y ⟶ S)
    (t : (schemeStack S).toSchPseudofunctor ⟶ H.toSchPseudofunctor)
    {c d : CategoricalPullback (f.app ⟨op Y⟩).toFunctor
      (((HodgeAtoms.schemeStackMap q).vcomp t).app ⟨op Y⟩).toFunctor}
    (hc : c.snd = (show (schemeStack Y).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨𝟙 Y⟩⟩))
    (hd : d.snd = (show (schemeStack Y).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨𝟙 Y⟩⟩))
    (φ : relabelInvObj q t c hc ⟶ relabelInvObj q t d hd) : c ⟶ d :=
  ⟨φ.fst, eqToHom (hc.trans hd.symm), by
    have hw := φ.w
    have hsnd : φ.snd = 𝟙 (show (schemeStack S).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨q⟩⟩) :=
      Discrete.hom_eq
    have hmap : (t.app ⟨op Y⟩).toFunctor.map φ.snd = 𝟙 _ := by
      rw [hsnd]
      exact CategoryTheory.Functor.map_id _ _
    have hw2 : (f.app ⟨op Y⟩).toFunctor.map φ.fst ≫ (relabelInvObj q t d hd).iso.hom =
        (relabelInvObj q t c hc).iso.hom :=
      hw.trans (by rw [hmap]; exact CategoryTheory.Category.comp_id _)
    apply (cancel_mono (eqToHom ((congrArg
      (((HodgeAtoms.schemeStackMap q).vcomp t).app ⟨op Y⟩).toFunctor.obj hd).trans
        (relabel_srcEq q t).symm))).mp
    simp only [CategoryTheory.Category.assoc, CategoryTheory.eqToHom_map, eqToHom_trans]
    exact hw2⟩

private lemma relabelInvHomObj_fst {S Y : Scheme.{u}} (q : Y ⟶ S)
    (t : (schemeStack S).toSchPseudofunctor ⟶ H.toSchPseudofunctor)
    {c d : CategoricalPullback (f.app ⟨op Y⟩).toFunctor
      (((HodgeAtoms.schemeStackMap q).vcomp t).app ⟨op Y⟩).toFunctor}
    (hc : c.snd = (show (schemeStack Y).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨𝟙 Y⟩⟩))
    (hd : d.snd = (show (schemeStack Y).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨𝟙 Y⟩⟩))
    (α : c ⟶ d) : (relabelInvHomObj q t hc hd α).fst = α.fst := rfl

private lemma relabelHomInvObj_fst {S Y : Scheme.{u}} (q : Y ⟶ S)
    (t : (schemeStack S).toSchPseudofunctor ⟶ H.toSchPseudofunctor)
    {c d : CategoricalPullback (f.app ⟨op Y⟩).toFunctor
      (((HodgeAtoms.schemeStackMap q).vcomp t).app ⟨op Y⟩).toFunctor}
    (hc : c.snd = (show (schemeStack Y).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨𝟙 Y⟩⟩))
    (hd : d.snd = (show (schemeStack Y).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨𝟙 Y⟩⟩))
    (φ : relabelInvObj q t c hc ⟶ relabelInvObj q t d hd) :
    (relabelHomInvObj q t hc hd φ).fst = φ.fst := rfl

/-- Two objects of the pullback along a test map factoring through `U₀` whose representing
space has isomorphic projection are isomorphic. -/
private lemma exists_iso_of_iso_test (R : SpaceRep f t0) (hRiso : IsIso R.toBase)
    {W : Scheme.{u}} (μ : W ⟶ U₀)
    {c d : CategoricalPullback (f.app ⟨op W⟩).toFunctor (((HodgeAtoms.schemeStackMap μ).vcomp t0).app ⟨op W⟩).toFunctor}
    (hc : c.snd = (show (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ from ⟨⟨𝟙 W⟩⟩))
    (hd : d.snd = (show (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ from ⟨⟨𝟙 W⟩⟩)) :
    Nonempty (c ≅ d) := by
  let c1 := relabelInvObj μ t0 c hc
  let d1 := relabelInvObj μ t0 d hd
  have hc1 : c1.snd = (show (schemeStack U₀).toSchPseudofunctor.obj ⟨op W⟩ from ⟨⟨μ⟩⟩) := rfl
  have hd1 : d1.snd = (show (schemeStack U₀).toSchPseudofunctor.obj ⟨op W⟩ from ⟨⟨μ⟩⟩) := rfl
  haveI : (R.equiv (op W)).IsEquivalence := R.isEquivalence (op W)
  let xc := (R.equiv (op W)).asEquivalence.inverse.obj c1
  let xd := (R.equiv (op W)).asEquivalence.inverse.obj d1
  let ic := (R.equiv (op W)).asEquivalence.counitIso.app c1
  let idd := (R.equiv (op W)).asEquivalence.counitIso.app d1
  have hxc : R.toBase.app (op W) xc.down.as = μ := by
    rw [SpaceRep.toBase_app]
    have h1 : (R.objOf xc.down.as).snd = c1.snd :=
      ULift.ext (Discrete.ext (Discrete.eq_of_hom ic.hom.snd))
    rw [h1, hc1]
    rfl
  have hxd : R.toBase.app (op W) xd.down.as = μ := by
    rw [SpaceRep.toBase_app]
    have h1 : (R.objOf xd.down.as).snd = d1.snd :=
      ULift.ext (Discrete.ext (Discrete.eq_of_hom idd.hom.snd))
    rw [h1, hd1]
    rfl
  have hxx : xc.down.as = xd.down.as := by
    have hbij : Function.Bijective (R.toBase.app (op W)) := by
      have h := (NatTrans.isIso_iff_isIso_app R.toBase).1 hRiso (op W)
      rwa [CategoryTheory.isIso_iff_bijective] at h
    exact hbij.1 (hxc.trans hxd.symm)
  have hceq : xc = xd := ULift.ext (Discrete.ext hxx)
  let iso1 : c1 ≅ d1 :=
    ic.symm.trans ((eqToIso (congrArg (R.equiv (op W)).obj hceq)).trans idd)
  refine ⟨⟨relabelHomInvObj μ t0 hc hd iso1.hom, relabelHomInvObj μ t0 hd hc iso1.inv, ?_, ?_⟩⟩
  · apply CategoricalPullback.hom_ext
    · simp only [CategoricalPullback.comp_fst, CategoricalPullback.id_fst, relabelHomInvObj_fst]
      exact congrArg (fun φ : c1 ⟶ c1 => φ.fst) iso1.hom_inv_id
    · exact Discrete.hom_eq
  · apply CategoricalPullback.hom_ext
    · simp only [CategoricalPullback.comp_fst, CategoricalPullback.id_fst, relabelHomInvObj_fst]
      exact congrArg (fun φ : d1 ⟶ d1 => φ.fst) iso1.inv_hom_id
    · exact Discrete.hom_eq

/-- A factorisation cover of a point of `G` through the étale surjective chart `k`. -/
private lemma exists_factor_cover (hkEt : IsRepresentableWith (HoldsViaSome @Etale) k)
    (hkSurj : IsRepresentableWith (HoldsViaSome @Surjective) k)
    {S : Scheme.{u}} (τ : StackInGroupoids.Hom (schemeStack S) G) :
    ∃ (W : S → Scheme.{u}) (p : ∀ s, W s ⟶ S) (μ : ∀ s, W s ⟶ U₀),
      Sieve.ofArrows W p ∈ Scheme.fppfTopology S ∧
      (∀ s, Etale (p s) ∧ Nonempty
        ((show (schemeStack (W s)).toSchPseudofunctor ⟶ G.toSchPseudofunctor from
          (HodgeAtoms.schemeStackMap (p s)).vcomp τ) ≅
        (show (schemeStack (W s)).toSchPseudofunctor ⟶ G.toSchPseudofunctor from
          (HodgeAtoms.schemeStackMap (μ s)).vcomp k))) ∧
      ∀ s, s ∈ Set.range (p s) := by
  have hex : ∀ s : S, ∃ (W : Scheme.{u}) (p : W ⟶ S) (μ : W ⟶ U₀), IsAffine W ∧ Etale p ∧
      s ∈ Set.range p ∧ Nonempty
        ((show (schemeStack W).toSchPseudofunctor ⟶ G.toSchPseudofunctor from
          (HodgeAtoms.schemeStackMap p).vcomp τ) ≅
        (show (schemeStack W).toSchPseudofunctor ⟶ G.toSchPseudofunctor from
          (HodgeAtoms.schemeStackMap μ).vcomp k)) :=
    fun s => HodgeAtoms.Stack.exists_affine_etale_lift_through_atlas k hkEt hkSurj τ s
  choose W p μ hAff hEt hRange hIso using hex
  refine ⟨W, p, μ, ?_, fun s => ⟨hEt s, hIso s⟩, hRange⟩
  have hcov : Presieve.ofArrows W p ∈ Scheme.fppfPrecoverage S := by
    rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨fun s => ⟨s, hRange s⟩, fun s => ?_⟩
    have : Etale (p s) := hEt s
    exact ⟨inferInstance, inferInstance⟩
  exact Precoverage.generate_mem_toGrothendieck hcov

/-- The isomorphism of test maps over a factorisation chart, transported to `t0`. -/
private noncomputable def chartTestIso (hfactor : k.vcomp g = t0)
    {S : Scheme.{u}} {τ : StackInGroupoids.Hom (schemeStack S) G}
    {W : Scheme.{u}} {p : W ⟶ S} {μ : W ⟶ U₀}
    (e : (show (schemeStack W).toSchPseudofunctor ⟶ G.toSchPseudofunctor from
        (HodgeAtoms.schemeStackMap p).vcomp τ) ≅
      (show (schemeStack W).toSchPseudofunctor ⟶ G.toSchPseudofunctor from
        (HodgeAtoms.schemeStackMap μ).vcomp k)) :
    (show (schemeStack W).toSchPseudofunctor ⟶ H.toSchPseudofunctor from
        ((HodgeAtoms.schemeStackMap p).vcomp τ).vcomp g) ≅
      (show (schemeStack W).toSchPseudofunctor ⟶ H.toSchPseudofunctor from
        (HodgeAtoms.schemeStackMap μ).vcomp t0) :=
  (Bicategory.whiskerRightIso e g).trans
    ((Bicategory.associator _ _ _).trans
      (eqToIso (congrArg ((HodgeAtoms.schemeStackMap μ).vcomp ·) hfactor)))

/-- Thinness of the pullback along any point of `G`: morphisms over the identity point are
unique. -/
private lemma subsingleton_hom_pullback (R : SpaceRep f t0) (hRiso : IsIso R.toBase)
    (hfactor : k.vcomp g = t0)
    (hkEt : IsRepresentableWith (HoldsViaSome @Etale) k)
    (hkSurj : IsRepresentableWith (HoldsViaSome @Surjective) k)
    {S : Scheme.{u}} (τ : StackInGroupoids.Hom (schemeStack S) G)
    (c d : CategoricalPullback (f.app ⟨op S⟩).toFunctor ((τ.vcomp g).app ⟨op S⟩).toFunctor)
    (hc : c.snd = (show (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩ from ⟨⟨𝟙 S⟩⟩))
    (hd : d.snd = (show (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩ from ⟨⟨𝟙 S⟩⟩)) :
    Subsingleton (c ⟶ d) := by
  refine ⟨fun φ ψ => ?_⟩
  obtain ⟨W, p, μ, hcover, hfact, -⟩ := exists_factor_cover hkEt hkSurj τ
  have hpre : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).IsPrestack
      Scheme.fppfTopology := by
    have hstack : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).IsStack
        Scheme.fppfTopology := inferInstance
    exact hstack.toIsPrestack
  refine HodgeAtoms.Stack.hom_ext_of_cover _ Scheme.fppfTopology hpre W p hcover φ ψ (fun j => ?_)
  obtain ⟨ej⟩ := (hfact j).2
  have hcsnd : (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
        (p j).op.toLoc).toFunctor.obj c).snd =
      (show (schemeStack S).toSchPseudofunctor.obj ⟨op (W j)⟩ from ⟨⟨p j⟩⟩) := by
    rw [TauCeti.Stack.twoFiberProduct.map_obj_snd'.{u + 1, u} f (τ.vcomp g) (p j).op.toLoc c, hc]
    apply ULift.ext
    apply Discrete.ext
    show p j ≫ 𝟙 S = p j
    exact Category.comp_id _
  have hdsnd : (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
        (p j).op.toLoc).toFunctor.obj d).snd =
      (show (schemeStack S).toSchPseudofunctor.obj ⟨op (W j)⟩ from ⟨⟨p j⟩⟩) := by
    rw [TauCeti.Stack.twoFiberProduct.map_obj_snd'.{u + 1, u} f (τ.vcomp g) (p j).op.toLoc d, hd]
    apply ULift.ext
    apply Discrete.ext
    show p j ≫ 𝟙 S = p j
    exact Category.comp_id _
  let tr := Stacks.Deformation.Artin.catPullbackMap
    (Iso.refl ((f.app ⟨op (W j)⟩).toFunctor))
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (chartTestIso hfactor ej) ⟨op (W j)⟩))
  haveI : Subsingleton (relabelInvObj (μ j) t0
        (tr.obj
          (relabelObj (p j) (τ.vcomp g)
            (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
              (p j).op.toLoc).toFunctor.obj c) hcsnd)) rfl ⟶
      relabelInvObj (μ j) t0
        (tr.obj
          (relabelObj (p j) (τ.vcomp g)
            (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
              (p j).op.toLoc).toFunctor.obj d) hdsnd)) rfl) :=
    R.subsingleton_hom _ _ _
  have h := Subsingleton.elim
    (relabelInvHomObj (μ j) t0 rfl rfl
      (tr.map
        (relabelHom (p j) (τ.vcomp g) hcsnd hdsnd
          (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
            (p j).op.toLoc).toFunctor.map φ))))
    (relabelInvHomObj (μ j) t0 rfl rfl
      (tr.map
        (relabelHom (p j) (τ.vcomp g) hcsnd hdsnd
          (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
            (p j).op.toLoc).toFunctor.map ψ))))
  exact CategoricalPullback.hom_ext (congrArg (fun θ => θ.fst) h) Discrete.hom_eq

/-- Any two objects of the pullback along a point of `G` over the identity point are isomorphic. -/
private lemma exists_iso_pullback (R : SpaceRep f t0) (hRiso : IsIso R.toBase)
    (hfactor : k.vcomp g = t0)
    (hkEt : IsRepresentableWith (HoldsViaSome @Etale) k)
    (hkSurj : IsRepresentableWith (HoldsViaSome @Surjective) k)
    {S : Scheme.{u}} (τ : StackInGroupoids.Hom (schemeStack S) G)
    (c d : CategoricalPullback (f.app ⟨op S⟩).toFunctor ((τ.vcomp g).app ⟨op S⟩).toFunctor)
    (hc : c.snd = (show (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩ from ⟨⟨𝟙 S⟩⟩))
    (hd : d.snd = (show (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩ from ⟨⟨𝟙 S⟩⟩)) :
    Nonempty (c ≅ d) := by
  obtain ⟨W, p, μ, hcover, hfact, -⟩ := exists_factor_cover hkEt hkSurj τ
  have hlocal : ∀ j, Nonempty
      (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
          (p j).op.toLoc).toFunctor.obj c ≅
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
          (p j).op.toLoc).toFunctor.obj d) := by
    intro j
    obtain ⟨ej⟩ := (hfact j).2
    have hcsnd : (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
          (p j).op.toLoc).toFunctor.obj c).snd =
        (show (schemeStack S).toSchPseudofunctor.obj ⟨op (W j)⟩ from ⟨⟨p j⟩⟩) := by
      rw [TauCeti.Stack.twoFiberProduct.map_obj_snd'.{u + 1, u} f (τ.vcomp g) (p j).op.toLoc c, hc]
      apply ULift.ext
      apply Discrete.ext
      show p j ≫ 𝟙 S = p j
      exact Category.comp_id _
    have hdsnd : (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
          (p j).op.toLoc).toFunctor.obj d).snd =
        (show (schemeStack S).toSchPseudofunctor.obj ⟨op (W j)⟩ from ⟨⟨p j⟩⟩) := by
      rw [TauCeti.Stack.twoFiberProduct.map_obj_snd'.{u + 1, u} f (τ.vcomp g) (p j).op.toLoc d, hd]
      apply ULift.ext
      apply Discrete.ext
      show p j ≫ 𝟙 S = p j
      exact Category.comp_id _
    let tr := Stacks.Deformation.Artin.catPullbackMap
      (Iso.refl ((f.app ⟨op (W j)⟩).toFunctor))
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (chartTestIso hfactor ej) ⟨op (W j)⟩))
    obtain ⟨ψ⟩ := exists_iso_of_iso_test R hRiso (μ j)
      (c := tr.obj
        (relabelObj (p j) (τ.vcomp g)
          (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
            (p j).op.toLoc).toFunctor.obj c) hcsnd))
      (d := tr.obj
        (relabelObj (p j) (τ.vcomp g)
          (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
            (p j).op.toLoc).toFunctor.obj d) hdsnd)) rfl rfl
    let isoA := tr.preimageIso ψ
    refine ⟨⟨relabelInvHom (p j) (τ.vcomp g) hcsnd hdsnd isoA.hom,
      relabelInvHom (p j) (τ.vcomp g) hdsnd hcsnd isoA.inv, ?_, ?_⟩⟩
    · apply CategoricalPullback.hom_ext
      · have hc : CategoricalPullback.Hom.fst (isoA.hom ≫ isoA.inv) =
            CategoricalPullback.Hom.fst (𝟙 (relabelObj (p j) (τ.vcomp g)
              (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
                (p j).op.toLoc).toFunctor.obj c) hcsnd)) :=
          congrArg CategoricalPullback.Hom.fst isoA.hom_inv_id
        exact (rfl : CategoricalPullback.Hom.fst
            (relabelInvHom (p j) (τ.vcomp g) hcsnd hdsnd isoA.hom ≫
              relabelInvHom (p j) (τ.vcomp g) hdsnd hcsnd isoA.inv) =
            isoA.hom.fst ≫ isoA.inv.fst).trans
          ((rfl : isoA.hom.fst ≫ isoA.inv.fst =
            CategoricalPullback.Hom.fst (isoA.hom ≫ isoA.inv)).trans hc)
      · exact Discrete.hom_eq
    · apply CategoricalPullback.hom_ext
      · have hc : CategoricalPullback.Hom.fst (isoA.inv ≫ isoA.hom) =
            CategoricalPullback.Hom.fst (𝟙 (relabelObj (p j) (τ.vcomp g)
              (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
                (p j).op.toLoc).toFunctor.obj d) hdsnd)) :=
          congrArg CategoricalPullback.Hom.fst isoA.inv_hom_id
        exact (rfl : CategoricalPullback.Hom.fst
            (relabelInvHom (p j) (τ.vcomp g) hdsnd hcsnd isoA.inv ≫
              relabelInvHom (p j) (τ.vcomp g) hcsnd hdsnd isoA.hom) =
            isoA.inv.fst ≫ isoA.hom.fst).trans
          ((rfl : isoA.inv.fst ≫ isoA.hom.fst =
            CategoricalPullback.Hom.fst (isoA.inv ≫ isoA.hom)).trans hc)
      · exact Discrete.hom_eq
  have θj : ∀ j, (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
        (p j).op.toLoc).toFunctor.obj c ≅
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
        (p j).op.toLoc).toFunctor.obj d) :=
    fun j => Classical.choice (hlocal j)
  have hpre : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).IsPrestack
      Scheme.fppfTopology := by
    have hstack : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).IsStack
        Scheme.fppfTopology := inferInstance
    exact hstack.toIsPrestack
  let ψdef : ∀ ⦃Z : Scheme.{u}⦄ (a : Z ⟶ S), (Sieve.ofArrows W p).arrows a →
      (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map a.op.toLoc).toFunctor.obj c ⟶
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map a.op.toLoc).toFunctor.obj d) :=
    fun {Z} (a : Z ⟶ S) (ha : (Sieve.ofArrows W p).arrows a) =>
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).mapComp'
          (p (Sieve.ofArrows.i ha)).op.toLoc (Sieve.ofArrows.h ha).op.toLoc a.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, Sieve.ofArrows.fac ha])).hom.toNatTrans.app c ≫
        (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
          (Sieve.ofArrows.h ha).op.toLoc).toFunctor.map (θj (Sieve.ofArrows.i ha)).hom) ≫
        (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).mapComp'
          (p (Sieve.ofArrows.i ha)).op.toLoc (Sieve.ofArrows.h ha).op.toLoc a.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, Sieve.ofArrows.fac ha])).inv.toNatTrans.app d)
  obtain ⟨m, -⟩ := HodgeAtoms.Stack.exists_hom_of_prestack Scheme.fppfTopology
    (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)) c d
    (Sieve.ofArrows W p) hcover ψdef
    (by
      intro Z Z' a b ha
      have hcsnd : (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
            (b ≫ a).op.toLoc).toFunctor.obj c).snd =
          (show (schemeStack S).toSchPseudofunctor.obj ⟨op Z'⟩ from ⟨⟨b ≫ a⟩⟩) := by
        rw [TauCeti.Stack.twoFiberProduct.map_obj_snd'.{u + 1, u} f (τ.vcomp g) (b ≫ a).op.toLoc c,
          hc]
        apply ULift.ext
        apply Discrete.ext
        show (b ≫ a) ≫ 𝟙 S = b ≫ a
        exact Category.comp_id _
      have hdsnd : (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
            (b ≫ a).op.toLoc).toFunctor.obj d).snd =
          (show (schemeStack S).toSchPseudofunctor.obj ⟨op Z'⟩ from ⟨⟨b ≫ a⟩⟩) := by
        rw [TauCeti.Stack.twoFiberProduct.map_obj_snd'.{u + 1, u} f (τ.vcomp g) (b ≫ a).op.toLoc d,
          hd]
        apply ULift.ext
        apply Discrete.ext
        show (b ≫ a) ≫ 𝟙 S = b ≫ a
        exact Category.comp_id _
      haveI : Subsingleton (relabelObj (b ≫ a) (τ.vcomp g)
            (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
              (b ≫ a).op.toLoc).toFunctor.obj c) hcsnd ⟶
          relabelObj (b ≫ a) (τ.vcomp g)
            (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
              (b ≫ a).op.toLoc).toFunctor.obj d) hdsnd) :=
        subsingleton_hom_pullback R hRiso hfactor hkEt hkSurj
          ((HodgeAtoms.schemeStackMap (b ≫ a)).vcomp τ) _ _ rfl rfl
      apply CategoricalPullback.hom_ext
      · exact congrArg (fun θ => θ.fst) (Subsingleton.elim
          (relabelHom (b ≫ a) (τ.vcomp g) hcsnd hdsnd
            (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (ψdef a ha) b (b ≫ a) (b ≫ a) rfl rfl))
          (relabelHom (b ≫ a) (τ.vcomp g) hcsnd hdsnd
            (ψdef (b ≫ a) ((Sieve.ofArrows W p).downward_closed ha b))))
      · exact Discrete.hom_eq)
  exact ⟨@asIso _ _ _ _ m ((HodgeAtoms.Stack.twoFibreProduct_isGroupoid.{u, u + 1} f (τ.vcomp g)
    F.isGroupoid (schemeStack S).isGroupoid S).all_isIso m)⟩

/-- An object of the pullback over one chart, from a point of the representing space. -/
private lemma exists_obj_at_chart (R : SpaceRep f t0) (hRiso : IsIso R.toBase)
    (hfactor : k.vcomp g = t0)
    {S : Scheme.{u}} (τ : StackInGroupoids.Hom (schemeStack S) G)
    {Wc : Scheme.{u}} {p : Wc ⟶ S} {μ : Wc ⟶ U₀}
    (ej : (show (schemeStack Wc).toSchPseudofunctor ⟶ G.toSchPseudofunctor from
          (HodgeAtoms.schemeStackMap p).vcomp τ) ≅
        (show (schemeStack Wc).toSchPseudofunctor ⟶ G.toSchPseudofunctor from
          (HodgeAtoms.schemeStackMap μ).vcomp k)) :
    ∃ c : CategoricalPullback (f.app ⟨op Wc⟩).toFunctor
        ((τ.vcomp g).app ⟨op Wc⟩).toFunctor,
      c.snd = (show (schemeStack S).toSchPseudofunctor.obj ⟨op Wc⟩ from ⟨⟨p⟩⟩) := by
  obtain ⟨x, hx⟩ : ∃ x : R.space.obj (op Wc), R.toBase.app (op Wc) x = μ := by
    have hbij : Function.Bijective (R.toBase.app (op Wc)) := by
      have h := (NatTrans.isIso_iff_isIso_app R.toBase).1 hRiso (op Wc)
      rwa [CategoryTheory.isIso_iff_bijective] at h
    exact hbij.2 μ
  let c0 := (R.equiv (op Wc)).obj ⟨⟨x⟩⟩
  have hc0 : c0.snd =
      (show (schemeStack U₀).toSchPseudofunctor.obj ⟨op Wc⟩ from ⟨⟨μ⟩⟩) := by
    rw [SpaceRep.toBase_app] at hx
    apply ULift.ext
    apply Discrete.ext
    exact hx
  refine ⟨⟨c0.fst,
    (show (schemeStack S).toSchPseudofunctor.obj ⟨op Wc⟩ from ⟨⟨p⟩⟩), ?_⟩, rfl⟩
  exact c0.iso ≪≫ eqToIso (congrArg (t0.app ⟨op Wc⟩).toFunctor.obj hc0) ≪≫
    eqToIso (relabel_srcEq μ t0) ≪≫
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (chartTestIso hfactor ej).symm
      ⟨op Wc⟩)).app
      (show (schemeStack Wc).toSchPseudofunctor.obj ⟨op Wc⟩ from ⟨⟨𝟙 Wc⟩⟩) ≪≫
    eqToIso (relabel_srcEq p (τ.vcomp g)).symm

/-- Second component of a chart object pulled back to a common base. -/
private lemma pullbackMap_snd_eq {S : Scheme.{u}}
    (τ : StackInGroupoids.Hom (schemeStack S) G)
    {W : S → Scheme.{u}} {p : ∀ s, W s ⟶ S} {Y : Scheme.{u}} (q : Y ⟶ S) {i : S}
    (c : CategoricalPullback (f.app ⟨op (W i)⟩).toFunctor
      ((τ.vcomp g).app ⟨op (W i)⟩).toFunctor)
    (hc : c.snd = (show (schemeStack S).toSchPseudofunctor.obj ⟨op (W i)⟩ from ⟨⟨p i⟩⟩))
    (f₁ : Y ⟶ W i) (hf₁ : f₁ ≫ p i = q) :
    (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
        f₁.op.toLoc).toFunctor.obj c).snd =
      (show (schemeStack S).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨q⟩⟩) := by
  rw [TauCeti.Stack.twoFiberProduct.map_obj_snd'.{u + 1, u} f (τ.vcomp g) f₁.op.toLoc c, hc]
  apply ULift.ext
  apply Discrete.ext
  show f₁ ≫ p i = q
  exact hf₁

/-- Compatibility morphisms between chart objects, from a chosen isomorphism in the pullback. -/
private noncomputable def descentHomObj (R : SpaceRep f t0) (hRiso : IsIso R.toBase)
    (hfactor : k.vcomp g = t0)
    (hkEt : IsRepresentableWith (HoldsViaSome @Etale) k)
    (hkSurj : IsRepresentableWith (HoldsViaSome @Surjective) k)
    {S : Scheme.{u}} (τ : StackInGroupoids.Hom (schemeStack S) G)
    {W : S → Scheme.{u}} {p : ∀ s, W s ⟶ S}
    (d : ∀ j, CategoricalPullback (f.app ⟨op (W j)⟩).toFunctor
      ((τ.vcomp g).app ⟨op (W j)⟩).toFunctor)
    (hd : ∀ j, (d j).snd =
      (show (schemeStack S).toSchPseudofunctor.obj ⟨op (W j)⟩ from ⟨⟨p j⟩⟩)) :
    ∀ ⦃Y : Scheme.{u}⦄ (q : Y ⟶ S) ⦃i₁ i₂ : S⦄ (f₁ : Y ⟶ W i₁) (f₂ : Y ⟶ W i₂)
      (hf₁ : f₁ ≫ p i₁ = q) (hf₂ : f₂ ≫ p i₂ = q),
      (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
          f₁.op.toLoc).toFunctor.obj (d i₁) ⟶
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
          f₂.op.toLoc).toFunctor.obj (d i₂)) :=
  fun ⦃Y⦄ q ⦃i₁ i₂⦄ f₁ f₂ hf₁ hf₂ =>
    relabelInvHom q (τ.vcomp g)
      (pullbackMap_snd_eq τ q (d i₁) (hd i₁) f₁ hf₁)
      (pullbackMap_snd_eq τ q (d i₂) (hd i₂) f₂ hf₂)
      (Classical.choice (exists_iso_pullback R hRiso hfactor hkEt hkSurj
        ((HodgeAtoms.schemeStackMap q).vcomp τ) _ _ rfl rfl)).hom

/-- Two morphisms in the pullback over a common base are equal, by thinness after relabelling. -/
private lemma eq_of_relabel_subsingleton (R : SpaceRep f t0) (hRiso : IsIso R.toBase)
    (hfactor : k.vcomp g = t0)
    (hkEt : IsRepresentableWith (HoldsViaSome @Etale) k)
    (hkSurj : IsRepresentableWith (HoldsViaSome @Surjective) k)
    {S : Scheme.{u}} (τ : StackInGroupoids.Hom (schemeStack S) G)
    {Y : Scheme.{u}} (q : Y ⟶ S)
    {c d : CategoricalPullback (f.app ⟨op Y⟩).toFunctor ((τ.vcomp g).app ⟨op Y⟩).toFunctor}
    (hc : c.snd = (show (schemeStack S).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨q⟩⟩))
    (hd : d.snd = (show (schemeStack S).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨q⟩⟩))
    (φ ψ : c ⟶ d) : φ = ψ := by
  haveI : Subsingleton (relabelObj q (τ.vcomp g) c hc ⟶ relabelObj q (τ.vcomp g) d hd) :=
    subsingleton_hom_pullback R hRiso hfactor hkEt hkSurj
      ((HodgeAtoms.schemeStackMap q).vcomp τ) _ _ rfl rfl
  apply CategoricalPullback.hom_ext
  · show (relabelHom q (τ.vcomp g) hc hd φ).fst = (relabelHom q (τ.vcomp g) hc hd ψ).fst
    exact congrArg CategoricalPullback.Hom.fst (Subsingleton.elim
      (relabelHom q (τ.vcomp g) hc hd φ) (relabelHom q (τ.vcomp g) hc hd ψ))
  · exact Discrete.hom_eq

/-- Pullback compatibility of `descentHomObj`. -/
private lemma descentHomObj_pullHom_hom (R : SpaceRep f t0) (hRiso : IsIso R.toBase)
    (hfactor : k.vcomp g = t0)
    (hkEt : IsRepresentableWith (HoldsViaSome @Etale) k)
    (hkSurj : IsRepresentableWith (HoldsViaSome @Surjective) k)
    {S : Scheme.{u}} (τ : StackInGroupoids.Hom (schemeStack S) G)
    {W : S → Scheme.{u}} {p : ∀ s, W s ⟶ S}
    (d : ∀ j, CategoricalPullback (f.app ⟨op (W j)⟩).toFunctor
      ((τ.vcomp g).app ⟨op (W j)⟩).toFunctor)
    (hd : ∀ j, (d j).snd =
      (show (schemeStack S).toSchPseudofunctor.obj ⟨op (W j)⟩ from ⟨⟨p j⟩⟩)) :
    ∀ ⦃Y' Y : Scheme.{u}⦄ (gg : Y' ⟶ Y) (q : Y ⟶ S) (q' : Y' ⟶ S) (hq : gg ≫ q = q')
      ⦃i₁ i₂ : S⦄ (f₁ : Y ⟶ W i₁) (f₂ : Y ⟶ W i₂) (hf₁ : f₁ ≫ p i₁ = q)
      (hf₂ : f₂ ≫ p i₂ = q)
      (gf₁ : Y' ⟶ W i₁) (gf₂ : Y' ⟶ W i₂) (hgf₁ : gg ≫ f₁ = gf₁) (hgf₂ : gg ≫ f₂ = gf₂),
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom
          (descentHomObj R hRiso hfactor hkEt hkSurj τ d hd q f₁ f₂ hf₁ hf₂) gg gf₁ gf₂ =
        descentHomObj R hRiso hfactor hkEt hkSurj τ d hd q' gf₁ gf₂
          (by rw [← hgf₁, CategoryTheory.Category.assoc, hf₁, hq])
          (by rw [← hgf₂, CategoryTheory.Category.assoc, hf₂, hq]) := by
  intro Y' Y gg q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
  have h1 : gf₁ ≫ p i₁ = q' := by rw [← hgf₁, CategoryTheory.Category.assoc, hf₁, hq]
  have h2 : gf₂ ≫ p i₂ = q' := by rw [← hgf₂, CategoryTheory.Category.assoc, hf₂, hq]
  exact eq_of_relabel_subsingleton R hRiso hfactor hkEt hkSurj τ q'
    (pullbackMap_snd_eq τ q' (d i₁) (hd i₁) gf₁ h1)
    (pullbackMap_snd_eq τ q' (d i₂) (hd i₂) gf₂ h2) _ _

/-- `descentHomObj` at a single chart index is the identity. -/
private lemma descentHomObj_hom_self (R : SpaceRep f t0) (hRiso : IsIso R.toBase)
    (hfactor : k.vcomp g = t0)
    (hkEt : IsRepresentableWith (HoldsViaSome @Etale) k)
    (hkSurj : IsRepresentableWith (HoldsViaSome @Surjective) k)
    {S : Scheme.{u}} (τ : StackInGroupoids.Hom (schemeStack S) G)
    {W : S → Scheme.{u}} {p : ∀ s, W s ⟶ S}
    (d : ∀ j, CategoricalPullback (f.app ⟨op (W j)⟩).toFunctor
      ((τ.vcomp g).app ⟨op (W j)⟩).toFunctor)
    (hd : ∀ j, (d j).snd =
      (show (schemeStack S).toSchPseudofunctor.obj ⟨op (W j)⟩ from ⟨⟨p j⟩⟩)) :
    ∀ ⦃Y : Scheme.{u}⦄ (q : Y ⟶ S) ⦃i : S⦄ (g₀ : Y ⟶ W i) (hg₀ : g₀ ≫ p i = q),
      descentHomObj R hRiso hfactor hkEt hkSurj τ d hd q g₀ g₀ hg₀ hg₀ = 𝟙 _ := by
  intro Y q i g₀ hg₀
  exact eq_of_relabel_subsingleton R hRiso hfactor hkEt hkSurj τ q
    (pullbackMap_snd_eq τ q (d i) (hd i) g₀ hg₀)
    (pullbackMap_snd_eq τ q (d i) (hd i) g₀ hg₀) _ _

/-- Composition compatibility of `descentHomObj`. -/
private lemma descentHomObj_hom_comp (R : SpaceRep f t0) (hRiso : IsIso R.toBase)
    (hfactor : k.vcomp g = t0)
    (hkEt : IsRepresentableWith (HoldsViaSome @Etale) k)
    (hkSurj : IsRepresentableWith (HoldsViaSome @Surjective) k)
    {S : Scheme.{u}} (τ : StackInGroupoids.Hom (schemeStack S) G)
    {W : S → Scheme.{u}} {p : ∀ s, W s ⟶ S}
    (d : ∀ j, CategoricalPullback (f.app ⟨op (W j)⟩).toFunctor
      ((τ.vcomp g).app ⟨op (W j)⟩).toFunctor)
    (hd : ∀ j, (d j).snd =
      (show (schemeStack S).toSchPseudofunctor.obj ⟨op (W j)⟩ from ⟨⟨p j⟩⟩)) :
    ∀ ⦃Y : Scheme.{u}⦄ (q : Y ⟶ S) ⦃i₁ i₂ i₃ : S⦄
      (f₁ : Y ⟶ W i₁) (f₂ : Y ⟶ W i₂) (f₃ : Y ⟶ W i₃)
      (hf₁ : f₁ ≫ p i₁ = q) (hf₂ : f₂ ≫ p i₂ = q) (hf₃ : f₃ ≫ p i₃ = q),
      descentHomObj R hRiso hfactor hkEt hkSurj τ d hd q f₁ f₂ hf₁ hf₂ ≫
        descentHomObj R hRiso hfactor hkEt hkSurj τ d hd q f₂ f₃ hf₂ hf₃ =
      descentHomObj R hRiso hfactor hkEt hkSurj τ d hd q f₁ f₃ hf₁ hf₃ := by
  intro Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃
  exact eq_of_relabel_subsingleton R hRiso hfactor hkEt hkSurj τ q
    (pullbackMap_snd_eq τ q (d i₁) (hd i₁) f₁ hf₁)
    (pullbackMap_snd_eq τ q (d i₃) (hd i₃) f₃ hf₃) _ _

/-- A morphism of schemes equal to every chart projection composed with it is the identity,
when the charts are étale-valued and jointly surjective. -/
private lemma eq_id_of_forall_comp_eq {S : Scheme.{u}} {W : S → Scheme.{u}}
    {p : ∀ s, W s ⟶ S} {a : S ⟶ S}
    (hkey : ∀ s, p s ≫ a = p s) (hEt : ∀ s, Etale (p s))
    (hrange : ∀ s, s ∈ Set.range (p s)) : a = 𝟙 S := by
  haveI : ∀ s, Flat (p s) := fun s => by
    have : Etale (p s) := hEt s
    infer_instance
  haveI : Surjective (Limits.Sigma.desc p) := ⟨fun s₀ => by
    obtain ⟨w, hw⟩ := hrange s₀
    exact ⟨Limits.Sigma.ι W s₀ w, by
      simp [← Scheme.Hom.comp_apply, Limits.Sigma.ι_desc, hw]⟩⟩
  haveI : Epi (Limits.Sigma.desc p) := AlgebraicGeometry.Flat.epi_of_flat_of_surjective _
  apply (cancel_epi (Limits.Sigma.desc p)).mp
  simp only [CategoryTheory.Category.comp_id]
  apply Limits.Sigma.hom_ext
  intro s
  rw [← CategoryTheory.Category.assoc, Limits.Sigma.ι_desc]
  exact hkey s

/-- Descent data over the chart cover yields an object over the identity point. -/
private lemma exists_obj_of_descentData {S : Scheme.{u}}
    (τ : StackInGroupoids.Hom (schemeStack S) G)
    {W : S → Scheme.{u}} {p : ∀ s, W s ⟶ S}
    (d : ∀ j, CategoricalPullback (f.app ⟨op (W j)⟩).toFunctor
      ((τ.vcomp g).app ⟨op (W j)⟩).toFunctor)
    (hd : ∀ j, (d j).snd =
      (show (schemeStack S).toSchPseudofunctor.obj ⟨op (W j)⟩ from ⟨⟨p j⟩⟩))
    (hEt : ∀ s, Etale (p s)) (hrange : ∀ s, s ∈ Set.range (p s))
    (hcover : Sieve.ofArrows W p ∈ Scheme.fppfTopology S)
    (D : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).DescentData p)
    (hDobj : ∀ s, D.obj s = d s) :
    ∃ c : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).obj ⟨op S⟩,
      c.snd = (show (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩ from ⟨⟨𝟙 S⟩⟩) := by
  haveI : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).toDescentData p).IsEquivalence :=
    Pseudofunctor.isEquivalence_toDescentData _ _ hcover
  have hex : ∃ c : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).obj ⟨op S⟩,
      Nonempty (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).toDescentData p).obj c ≅ D) :=
    ⟨((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).toDescentData p).objPreimage D,
      ⟨((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).toDescentData p).objObjPreimageIso D⟩⟩
  obtain ⟨c, ⟨ic⟩⟩ := hex
  refine ⟨c, ?_⟩
  have key : ∀ s, p s ≫ c.snd.down.as = p s := by
    intro s
    have h : (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).map
          (p s).op.toLoc).toFunctor.obj c).snd.down.as = ((D.obj s).snd).down.as :=
      Discrete.eq_of_hom (ic.hom.hom s).snd
    rw [hDobj s, TauCeti.Stack.twoFiberProduct.map_obj_snd'.{u + 1, u} f (τ.vcomp g)
      (p s).op.toLoc c, hd s] at h
    exact h
  have hmc : c.snd.down.as = 𝟙 S := eq_id_of_forall_comp_eq key hEt hrange
  exact ULift.ext (Discrete.ext hmc)

/-- There is an object of the pullback along any point of `G` over the identity point. -/
private lemma exists_obj_pullback (R : SpaceRep f t0) (hRiso : IsIso R.toBase)
    (hfactor : k.vcomp g = t0)
    (hkEt : IsRepresentableWith (HoldsViaSome @Etale) k)
    (hkSurj : IsRepresentableWith (HoldsViaSome @Surjective) k)
    {S : Scheme.{u}} (τ : StackInGroupoids.Hom (schemeStack S) G) :
    ∃ c : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (τ.vcomp g)).obj ⟨op S⟩,
      c.snd = (show (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩ from ⟨⟨𝟙 S⟩⟩) := by
  obtain ⟨W, p, μ, hcover, hfact, hrange⟩ := exists_factor_cover hkEt hkSurj τ
  have hdj : ∀ j, ∃ c : CategoricalPullback (f.app ⟨op (W j)⟩).toFunctor
        ((τ.vcomp g).app ⟨op (W j)⟩).toFunctor,
      c.snd = (show (schemeStack S).toSchPseudofunctor.obj ⟨op (W j)⟩ from ⟨⟨p j⟩⟩) := by
    intro j
    obtain ⟨ej⟩ := (hfact j).2
    exact exists_obj_at_chart R hRiso hfactor τ ej
  choose d hd using hdj
  exact exists_obj_of_descentData τ d hd (fun s => (hfact s).1) hrange hcover
    { obj := d
      hom := descentHomObj R hRiso hfactor hkEt hkSurj τ d hd
      pullHom_hom := by
        intro Y' Y gg q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
        exact descentHomObj_pullHom_hom R hRiso hfactor hkEt hkSurj τ d hd
          gg q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
      hom_self := by
        intro Y q i g₀ hg₀
        exact descentHomObj_hom_self R hRiso hfactor hkEt hkSurj τ d hd q g₀ hg₀
      hom_comp := by
        intro Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃
        exact descentHomObj_hom_comp R hRiso hfactor hkEt hkSurj τ d hd
          q f₁ f₂ f₃ hf₁ hf₂ hf₃ }
    (fun s => rfl)


/-- An isomorphism of a representable morphism after an étale surjective chart descends to the
open substack covered by that chart. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_birational_open_equiv_descent"]
theorem normalization_from_coarse_affine_birational_open_equiv_descent {B : Scheme.{u}}
    [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (S : StackOver B)
    (ν : StackOver.Hom S (W.W.toStackOver X))
    (hrep : IsRepresentableWith (fun _ _ _ => True) ν.left)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor)
    (U₀ : Scheme.{u}) (ι : U₀ ⟶ U)
    (R : SpaceRep ν.left ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)).vcomp p))
    (hRiso : IsIso R.toBase)
    (V : StackOver B) (j : StackOver.Hom V (W.W.toStackOver X))
    (k : StackInGroupoids.Hom (schemeStack U₀) V.X)
    (hkEt : IsRepresentableWith (HoldsViaSome @Etale) k)
    (hkSurj : IsRepresentableWith (HoldsViaSome @Surjective) k)
    (hfactor : k.vcomp j.left =
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)).vcomp p) :
    ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left j.left).app ⟨b⟩).toFunctor.IsEquivalence := by
  intro b
  haveI : (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left j.left).app ⟨b⟩).toFunctor).Full := by
    refine ⟨fun {X Y} θ => ?_⟩
    let τd : StackInGroupoids.Hom (schemeStack b.unop) V.X :=
      Pseudofunctor.yonedaPullbackObj V.X.toSchPseudofunctor b.unop Y.snd
    let euY : ((τd).app ⟨b⟩).toFunctor.obj
        (⟨⟨𝟙 b.unop⟩⟩ : (schemeStack b.unop).toSchPseudofunctor.obj ⟨b⟩) ≅ Y.snd := by
      have h1 : ((τd).app ⟨b⟩).toFunctor.obj
          (⟨⟨𝟙 b.unop⟩⟩ : (schemeStack b.unop).toSchPseudofunctor.obj ⟨b⟩) =
          ((V.X.toSchPseudofunctor.map (𝟙 b.unop).op.toLoc).toFunctor.obj Y.snd) := rfl
      rw [h1]
      exact (Cat.Hom.toNatIso (Pseudofunctor.mapId' (V.X.toSchPseudofunctor)
        (𝟙 b.unop).op.toLoc rfl)).app Y.snd
    let d' : CategoricalPullback (ν.left.app ⟨b⟩).toFunctor ((τd.vcomp j.left).app ⟨b⟩).toFunctor :=
      ⟨Y.fst, ⟨⟨𝟙 b.unop⟩⟩, Y.iso ≪≫ (j.left.app ⟨b⟩).toFunctor.mapIso euY.symm⟩
    let c' : CategoricalPullback (ν.left.app ⟨b⟩).toFunctor ((τd.vcomp j.left).app ⟨b⟩).toFunctor :=
      ⟨X.fst, ⟨⟨𝟙 b.unop⟩⟩, X.iso ≪≫ (j.left.app ⟨b⟩).toFunctor.mapIso
        (@asIso _ _ _ _ θ ((V.X.isGroupoid b.unop).all_isIso θ)) ≪≫
        (j.left.app ⟨b⟩).toFunctor.mapIso euY.symm⟩
    obtain ⟨isoA⟩ := exists_iso_pullback R hRiso hfactor hkEt hkSurj τd c' d' rfl rfl
    refine ⟨⟨isoA.hom.fst, θ, ?_⟩, rfl⟩
    have hw := isoA.hom.w
    have hsnd : isoA.hom.snd = 𝟙 _ := Discrete.hom_eq
    rw [hsnd] at hw
    dsimp only [d', c', Iso.trans, Iso.symm, Functor.mapIso, asIso, HodgeAtoms.Stack.schemeStack,
      CategoryTheory.Category.assoc, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id, hsnd] at hw
    refine (cancel_mono ((j.left.app ⟨b⟩).toFunctor.map euY.inv)).mp ?_
    rw [CategoryTheory.Category.assoc, CategoryTheory.Category.assoc]
    exact hw.trans ((congrArg _ (CategoryTheory.Functor.map_id _ _)).trans
      (CategoryTheory.Category.comp_id _))
  haveI : (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left j.left).app ⟨b⟩).toFunctor).Faithful := by
    refine ⟨?_⟩
    intro X Y φ ψ h
    have hsnd : φ.snd = ψ.snd := h
    let τd : StackInGroupoids.Hom (schemeStack b.unop) V.X :=
      Pseudofunctor.yonedaPullbackObj V.X.toSchPseudofunctor b.unop Y.snd
    let euY : ((τd).app ⟨b⟩).toFunctor.obj
        (⟨⟨𝟙 b.unop⟩⟩ : (schemeStack b.unop).toSchPseudofunctor.obj ⟨b⟩) ≅ Y.snd := by
      have h1 : ((τd).app ⟨b⟩).toFunctor.obj
          (⟨⟨𝟙 b.unop⟩⟩ : (schemeStack b.unop).toSchPseudofunctor.obj ⟨b⟩) =
          ((V.X.toSchPseudofunctor.map (𝟙 b.unop).op.toLoc).toFunctor.obj Y.snd) := rfl
      rw [h1]
      exact (Cat.Hom.toNatIso (Pseudofunctor.mapId' (V.X.toSchPseudofunctor)
        (𝟙 b.unop).op.toLoc rfl)).app Y.snd
    let d' : CategoricalPullback (ν.left.app ⟨b⟩).toFunctor ((τd.vcomp j.left).app ⟨b⟩).toFunctor :=
      ⟨Y.fst, ⟨⟨𝟙 b.unop⟩⟩, Y.iso ≪≫ (j.left.app ⟨b⟩).toFunctor.mapIso euY.symm⟩
    let c' : CategoricalPullback (ν.left.app ⟨b⟩).toFunctor ((τd.vcomp j.left).app ⟨b⟩).toFunctor :=
      ⟨X.fst, ⟨⟨𝟙 b.unop⟩⟩, X.iso ≪≫ (j.left.app ⟨b⟩).toFunctor.mapIso
        (@asIso _ _ _ _ φ.snd ((V.X.isGroupoid b.unop).all_isIso φ.snd)) ≪≫
        (j.left.app ⟨b⟩).toFunctor.mapIso euY.symm⟩
    let hφ : c' ⟶ d' := ⟨φ.fst, 𝟙 _, by
      refine (CategoryTheory.Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ ((j.left.app ⟨b⟩).toFunctor.mapIso euY.symm).hom) φ.w).trans ?_
      simp only [d', c', Iso.trans, Iso.symm, Functor.mapIso, asIso, HodgeAtoms.Stack.schemeStack,
        CategoryTheory.Category.assoc, CategoryTheory.Functor.map_comp]
      refine (CategoryTheory.Category.comp_id _).symm.trans ?_
      refine (CategoryTheory.Category.assoc _ _ _).trans ?_
      exact congrArg (X.iso.hom ≫ ((j.left.app ⟨b⟩).toFunctor.map φ.snd ≫
          (j.left.app ⟨b⟩).toFunctor.map euY.inv) ≫ ·)
        (CategoryTheory.Functor.map_id ((τd.vcomp j.left).app ⟨b⟩).toFunctor
          (show (schemeStack b.unop).toSchPseudofunctor.obj ⟨b⟩ from
            ⟨⟨𝟙 b.unop⟩⟩)).symm⟩
    let hψ : c' ⟶ d' := ⟨ψ.fst, 𝟙 _, by
      refine (CategoryTheory.Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ ((j.left.app ⟨b⟩).toFunctor.mapIso euY.symm).hom) ψ.w).trans ?_
      simp only [d', c', Iso.trans, Iso.symm, Functor.mapIso, asIso, HodgeAtoms.Stack.schemeStack,
        CategoryTheory.Category.assoc, CategoryTheory.Functor.map_comp, hsnd]
      refine (CategoryTheory.Category.comp_id _).symm.trans ?_
      refine (CategoryTheory.Category.assoc _ _ _).trans ?_
      exact congrArg (X.iso.hom ≫ ((j.left.app ⟨b⟩).toFunctor.map ψ.snd ≫
          (j.left.app ⟨b⟩).toFunctor.map euY.inv) ≫ ·)
        (CategoryTheory.Functor.map_id ((τd.vcomp j.left).app ⟨b⟩).toFunctor
          (show (schemeStack b.unop).toSchPseudofunctor.obj ⟨b⟩ from
            ⟨⟨𝟙 b.unop⟩⟩)).symm⟩
    haveI : Subsingleton (c' ⟶ d') :=
      subsingleton_hom_pullback R hRiso hfactor hkEt hkSurj τd c' d' rfl rfl
    apply CategoricalPullback.hom_ext
    · show hφ.fst = hψ.fst
      exact congrArg CategoricalPullback.Hom.fst (Subsingleton.elim hφ hψ)
    · exact hsnd
  haveI : (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.left j.left).app ⟨b⟩).toFunctor).EssSurj := by
    refine ⟨?_⟩
    intro v
    let τv : StackInGroupoids.Hom (schemeStack b.unop) V.X :=
      Pseudofunctor.yonedaPullbackObj V.X.toSchPseudofunctor b.unop v
    let eu : ((τv).app ⟨b⟩).toFunctor.obj
        (⟨⟨𝟙 b.unop⟩⟩ : (schemeStack b.unop).toSchPseudofunctor.obj ⟨b⟩) ≅ v := by
      have h1 : ((τv).app ⟨b⟩).toFunctor.obj
          (⟨⟨𝟙 b.unop⟩⟩ : (schemeStack b.unop).toSchPseudofunctor.obj ⟨b⟩) =
          ((V.X.toSchPseudofunctor.map (𝟙 b.unop).op.toLoc).toFunctor.obj v) := rfl
      rw [h1]
      exact (Cat.Hom.toNatIso (Pseudofunctor.mapId' (V.X.toSchPseudofunctor)
        (𝟙 b.unop).op.toLoc rfl)).app v
    obtain ⟨c, hc⟩ := exists_obj_pullback R hRiso hfactor hkEt hkSurj τv
    exact Exists.intro ⟨c.fst, v, c.iso ≪≫
        eqToIso (congrArg (((τv.vcomp j.left).app ⟨b⟩).toFunctor.obj) hc) ≪≫
        (j.left.app ⟨b⟩).toFunctor.mapIso eu⟩
      (Nonempty.intro (Iso.refl v))
  exact {}

end HodgeAtoms.Stack.IntegralSubstack

