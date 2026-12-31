module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology

import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.factor_through
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An equivalence over an open persists over any scheme chart whose point image
is contained in the corresponding open of the point space. -/
@[blueprint "coarse_chart_projection_equivalence"]
theorem coarseChart_projection_equivalence {S Y V : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom S Y) (v : StackInGroupoids.Hom V Y)
    (hv : representableOpenImmersion Y.toSchPseudofunctor V.toSchPseudofunctor v)
    (hp : StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := twoFibreProductStack p v) (Y := V)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v))
    {N : AlgSpace.{u}} (q : StackInGroupoids.Hom Y (ofAlgSpace N))
    (e : @Homeomorph (dmFiniteTypeProperStacks.points Y) (Points N.obj)
      (dmFiniteTypeProperStacks.pointsTopology Y) inferInstance)
    (he : ∀ a : StackFieldPoint Y.toSchPseudofunctor,
      e (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
        (Points.mk ⟨a.S, a.isSpecOfField,
          pt N.obj ((q.app ⟨op a.S⟩).toFunctor.obj a.x)⟩ : Points N.obj))
    (i : dmFiniteTypeProperStacks.points V → dmFiniteTypeProperStacks.points Y)
    (hi : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V) (s : T),
      i (dmFiniteTypeProperStacks.pointOfScheme V T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (t.vcomp v) s)
    {U : Scheme.{u}} (j : yoneda.obj U ⟶ N.obj)
    (hj : ∀ x : U, Points.map j (schemePoint U x) ∈ e '' Set.range i) :
    ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q
          (HodgeAtoms.Stack.ofPresheafHom j))).app ⟨b⟩).toFunctor.IsEquivalence := by
  rintro ⟨T⟩
  let Q := (q.app ⟨op T⟩).toFunctor
  let J : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩ ⥤
      (ofAlgSpace N).toSchPseudofunctor.obj ⟨op T⟩ :=
    ((HodgeAtoms.Stack.ofPresheafHom j).app ⟨op T⟩).toFunctor
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Y) :=
    dmFiniteTypeProperStacks.pointsTopology Y
  let R := CategoricalPullback.π₁ Q J
  let F := (p.app ⟨op T⟩).toFunctor
  let G := (v.app ⟨op T⟩).toFunctor
  have hp' : (CategoricalPullback.π₂ F G).IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff
      (X := twoFibreProductStack p v) (Y := V) _).mp hp T
  -- Every object over the chart lifts to the open, by testing its scheme of definition.
  have lift (z : CategoricalPullback Q J) : ∃ w, Nonempty (R.obj z ≅ G.obj w) := by
    obtain ⟨t₀, ⟨ht⟩⟩ := Functor.EssSurj.mem_essImage
      (StackInGroupoids.yonedaEquiv T Y).functor z.fst
    let t : StackInGroupoids.Hom (schemeStack T) Y := t₀
    let idT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨𝟙 T⟩⟩
    let y := (t.app ⟨op T⟩).toFunctor.obj idT
    have et : y ≅ z.fst := ht
    let f : T ⟶ U := pt (yoneda.obj U) z.snd
    have hq : pt N.obj (Q.obj y) = j.app (op T) f :=
      hom_eq N.obj (Q.map et.hom ≫ z.iso.hom)
    have hpoint (s : T) :
        e (dmFiniteTypeProperStacks.pointOfScheme Y T t s) =
          Points.map j (schemePoint U (f s)) := by
      let r := T.fromSpecResidueField s
      let a : StackFieldPoint Y.toSchPseudofunctor :=
        ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (Y.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj y⟩
      have hy := (dmFiniteTypeProperStacks_pointOfScheme t s).trans
        ((StackPoints.ofScheme_eq_ofObj t s).trans (StackPoints.ofObj_eq_quot_mk (X := Y) y s))
      refine (congrArg e hy).trans ((he a).trans ?_)
      rw [← schemePoint_map f s, schemePoint_eq, Points.map_mk, Points.map_mk]
      have hn := hom_eq N.obj
        (((Cat.Hom.toNatIso (q.naturality r.op.toLoc)).app y).hom)
      have hh : pt N.obj ((q.app ⟨op a.S⟩).toFunctor.obj a.x) =
          j.app (op a.S) (r ≫ f) := by
        calc
          _ = pt N.obj (((ofAlgSpace N).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
              (Q.obj y)) := hn
          _ = N.obj.map r.op (pt N.obj (Q.obj y)) :=
              pt_map (F := N.obj) (g := r) (M := Q.obj y)
          _ = _ := by rw [hq]; exact (j.naturality_apply r.op f).symm
      exact congrArg (fun x : N.obj.obj (op a.S) =>
        (Points.mk ⟨a.S, a.isSpecOfField, x⟩ : Points N.obj)) hh
    have hO : ((⊤ : T.Opens) : Set T) =
        {x | ∃ w, i w = dmFiniteTypeProperStacks.pointOfScheme Y T t x} := by
      ext s
      refine ⟨fun _ => ?_, fun _ => Set.mem_univ _⟩
      obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hj (f s)
      exact ⟨w, e.injective (hw.trans (hpoint s).symm)⟩
    obtain ⟨tV, ⟨m⟩⟩ :=
      IntegralSubstack.chartRegularRep_openRestriction_factorThrough v hv i hi T t ⊤ hO
    have : IsIso (⊤ : T.Opens).ι :=
      isIso_of_isOpenImmersion_of_opensRange_eq_top _ (Scheme.Opens.opensRange_ι _)
    let u : (schemeStack (⊤ : T.Opens).toScheme).toSchPseudofunctor.obj ⟨op T⟩ :=
      ⟨⟨inv (⊤ : T.Opens).ι⟩⟩
    let k := (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (⊤ : T.Opens).ι)).app ⟨op T⟩
    have hk : k.toFunctor.obj u = idT := by
      exact congrArg (fun a : T ⟶ T => (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨a⟩⟩))
        (IsIso.inv_hom_id (⊤ : T.Opens).ι)
    let w := (tV.app ⟨op T⟩).toFunctor.obj u
    have hw : G.obj w ⟶ (t.app ⟨op T⟩).toFunctor.obj (k.toFunctor.obj u) :=
      (m.app ⟨op T⟩).toNatTrans.app u
    rw [hk] at hw
    exact ⟨w, ⟨et.symm ≪≫ (asIso hw).symm⟩⟩
  -- For a fixed arrow, transport both objects to the same object of V(T).
  -- Full faithfulness over V then gives a unique lift of the arrow.
  have uniqueLift (x y : CategoricalPullback F R) (φ : x.snd ⟶ y.snd) :
      ∃! a : x.fst ⟶ y.fst, F.map a ≫ y.iso.hom = x.iso.hom ≫ R.map φ := by
    obtain ⟨w, ⟨d⟩⟩ := lift y.snd
    let x' : CategoricalPullback F G := ⟨x.fst, w, x.iso ≪≫ asIso (R.map φ) ≪≫ d⟩
    let y' : CategoricalPullback F G := ⟨y.fst, w, y.iso ≪≫ d⟩
    have hiff (a : x.fst ⟶ y.fst) :
        F.map a ≫ y'.iso.hom = x'.iso.hom ≫ G.map (𝟙 w) ↔
          F.map a ≫ y.iso.hom = x.iso.hom ≫ R.map φ := by
      have hid : G.map (𝟙 w) = 𝟙 (G.obj w) := G.map_id w
      rw [hid, Category.comp_id]
      simp only [x', y', Iso.trans_hom, asIso_hom, Category.assoc]
      rw [← Category.assoc, ← Category.assoc x.iso.hom, cancel_mono]
    obtain ⟨b, hb⟩ := hp'.full.map_surjective (X := x') (Y := y') (𝟙 w)
    have hb' : b.snd = 𝟙 w := hb
    have hw := b.w
    rw [hb'] at hw
    refine ⟨b.fst, (hiff _).mp hw, fun a ha => ?_⟩
    let c : x' ⟶ y' := ⟨a, 𝟙 w, (hiff _).mpr ha⟩
    have hc : c = b := hp'.faithful.map_injective hb.symm
    exact congrArg CategoricalPullback.Hom.fst hc
  show (CategoricalPullback.π₂ F R).IsEquivalence
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro x y a b h
    have hs : a.snd = b.snd := h
    exact CategoricalPullback.hom_ext
      ((uniqueLift x y b.snd).unique (by rw [← hs]; exact a.w) b.w) hs
  · intro x y φ
    obtain ⟨a, ha, -⟩ := uniqueLift x y φ
    exact ⟨⟨a, φ, ha⟩, rfl⟩
  · intro z
    obtain ⟨w, ⟨d⟩⟩ := lift z
    obtain ⟨a, ⟨ea⟩⟩ := hp'.essSurj.mem_essImage w
    exact ⟨⟨a.fst, z, a.iso ≪≫ G.mapIso ea ≪≫ d.symm⟩, ⟨Iso.refl _⟩⟩

end HodgeAtoms.Stack
