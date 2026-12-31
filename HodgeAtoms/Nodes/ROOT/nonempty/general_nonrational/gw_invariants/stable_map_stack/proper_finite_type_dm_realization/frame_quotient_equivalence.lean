module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action
public import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_abstract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_algebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_marked
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_marked_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_pullback_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_gl
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_graph_frame_scheme_equivariant_presentation

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "CSch" => Over Base

/-- The classifying functor uses the full frame torsor, its tautological frame and
the induced transport on isomorphisms of families. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence"]
theorem frameQuotientEquivalence (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left]
    (n d : ℕ) (hd : 3 ≤ 3 * d + n) :
    let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
    let deg := stableMapPolarizationDegreeProperty Y.over H n d
    letI := (stableMapEffectiveDescent Y N j n d).2.1.choose
    let St := deg.fullsubcategory
    let P := hilbertGraphFrameScheme Y N j n d hd
    let G := (TauCeti.GeneralLinear.groupScheme ℂ (3 * d + n - 1)).X
    let I := ULift.{0} (Fin (3 * d + n - 1))
    let frameAt {S E T : CSch} (π : E ⟶ S) (V : S.left.Modules)
        (τ : SheafOfModules.free (R := E.left.ringCatSheaf) I ≅ (Scheme.Modules.pullback π.left).obj V)
        (t : T ⟶ S) (l : T ⟶ E) (h : l ≫ π = t) :
        SheafOfModules.free (R := T.left.ringCatSheaf) I ≅ (Scheme.Modules.pullback t.left).obj V :=
      have he : l.left ≫ π.left = t.left := congrArg (fun k : T ⟶ S => k.left) h
      (SheafOfModules.pullbackObjFreeIso l.left.toRingCatSheafHom I).symm ≪≫
        (Scheme.Modules.pullback l.left).mapIso τ ≪≫
        (Scheme.Modules.pullbackComp l.left π.left).app V ≪≫
        (Scheme.Modules.pullbackCongr he).app V
    ∃ (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
        letI : (pullback Y.over.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.over.hom s⟩
        IsVeryAmple K (pullback Y.over.hom s) ((InvertibleSheaf.pullback
          (pullback.fst Y.over.hom s)).obj H))
      (pol : StableMapPolarizationData Y.over H hH n d hd),
      (∀ (S : CSch) (v : MarkedMapObject Y.over.hom S.hom n), pol.sheaf S v =
        stableMapPolarization v.of.obj.curve (v.of.obj.map ≫ pullback.fst _ _) H) ∧
      let directImage (S : CSch) (v : MarkedMapObject Y.over.hom S.hom n) :=
        (Scheme.Modules.pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj
      let baseChange {S T : CSch} (a : T ⟶ S) (w : MarkedMapObject Y.over.hom T.hom n)
          (v : MarkedMapObject Y.over.hom S.hom n) (c : w.of.obj.curve.total ⟶ v.of.obj.curve.total)
          (hb : IsPullback c w.of.obj.curve.toBase v.of.obj.curve.toBase a.left)
          (hm : ∀ k, w.of.obj.curve.marking k ≫ c = a.left ≫ v.of.obj.curve.marking k)
          (hf : c ≫ (v.of.obj.map ≫ pullback.fst _ _) = w.of.obj.map ≫ pullback.fst _ _) :=
        (Scheme.Modules.pushforwardBaseChange hb.toCommSq).app (pol.sheaf S v).obj ≫
          (Scheme.Modules.pushforward w.of.obj.curve.toBase).map (pol.pullbackIso a w v c hb hm hf).hom.hom
      ∃ (fine : FineModuliSchemeOfFramedStableMapsData Y.over H hH n d hd pol) (e : fine.P ≅ P)
          (action : ModObj G P),
        letI := action
        let FC := (frameAction_exists.1 Y.over H hH n d hd pol fine).choose
        (∀ (S : CSch) (g : S ⟶ G) (p : S ⟶ P), g • p = FC.act S g (p ≫ e.inv) ≫ e.hom) ∧
        ∃ Θ : St.StrongTrans (quotientSlice G P),
          (∀ S : CSch, (Θ.app ⟨op S⟩).toFunctor.IsEquivalence) ∧
          (∀ S : CSch,
            let Q := (Θ.app ⟨op S⟩).toFunctor
            ∃ τ : ∀ ξ : St.obj ⟨op S⟩, let q := Q.obj ξ
                SheafOfModules.free (R := q.E.left.ringCatSheaf) I ≅
                  (Scheme.Modules.pullback q.π.left).obj (directImage S ξ.obj.obj),
              (∀ ξ, let q := Q.obj ξ
                    letI : ModObj G q.E := q.act
                    let v := ξ.obj.obj
                    let V := directImage S v
                    let w := fine.pullbackObj q.E (q.eps ≫ e.inv)
                    (∀ (T : CSch) (t : T ⟶ S) (φ : SheafOfModules.free (R := T.left.ringCatSheaf) I ≅
                        (Scheme.Modules.pullback t.left).obj V),
                      ∃! l : T ⟶ q.E, ∃ h : l ≫ q.π = t, frameAt q.π V (τ ξ) t l h = φ) ∧
                    (∀ (T : CSch) (g : T ⟶ G) (l : T ⟶ q.E),
                      ∃ h : (g • l) ≫ q.π = l ≫ q.π,
                        frameAt q.π V (τ ξ) _ (g • l) h =
                          (FC.glAut T g).symm ≪≫ frameAt q.π V (τ ξ) _ l rfl) ∧
                    ∃ (c : w.of.obj.curve.total ⟶ v.of.obj.curve.total) (hb : _) (hm : _) (hf : _),
                      (τ ξ).hom ≫ baseChange q.π w v c hb hm hf =
                        (fine.pullbackFrame q.E (q.eps ≫ e.inv)).hom) ∧
              ∀ {ξ ζ} (a : ξ ⟶ ζ),
                let u := (Q.map a).u
                let v := ξ.obj.obj
                let w := ζ.obj.obj
                let c := a.hom.hom.iso.inv.hom.curve.hom
                ∃ (hb : _) (hm : _) (hf : _),
                  (τ ξ).hom ≫ (Scheme.Modules.pullback (Q.obj ξ).π.left).map
                    ((Scheme.Modules.pullbackId S.left).inv.app (directImage S v) ≫
                      baseChange (𝟙 S) w v c hb hm hf) =
                    (frameAt (Q.obj ζ).π (directImage S w) (τ ζ) _ u (Q.map a).overT).hom) ∧
          ∃ hG : ∀ U : CSchᵒᵖ, IsGroupoid (St.obj ⟨U⟩),
            let X := StackOver.ofSlice St hG (stableMapEffectiveDescent Y N j n d).2.1.choose_spec
            IsAlgebraicStack X.X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X ∧
            dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X.X ∧
            ∃ (A : SmoothAtlas X.X.toSchPseudofunctor) (i : A.U ≅ P.left),
              ∀ (T : Scheme.{0}) (t : T ⟶ A.U),
                let S := Over.mk ((t ≫ i.hom) ≫ P.hom)
                let p : S ⟶ P := Over.homMk (t ≫ i.hom)
                ∃ ξ : St.obj ⟨op S⟩, ξ.obj.obj = fine.pullbackObj S (p ≫ e.inv) ∧
                  Nonempty ((A.map.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t)) ≅
                    SliceExtension.mk (F := St) S.hom ξ) := by
  intro H deg
  letI := (stableMapEffectiveDescent Y N j n d).2.1.choose
  intro St P G I frameAt
  obtain ⟨⟨hH, pol, fine, hpol, ⟨e⟩⟩, hpres⟩ :=
    hilbertGraphFrameScheme_equivariantPresentation Y N j n d hd
  refine ⟨hH, pol, hpol, ?_⟩
  intro directImage baseChange
  obtain ⟨action, hact, -⟩ := hpres hH pol fine e
  refine ⟨fine, e, action, ?_⟩
  letI := action
  intro FC
  refine ⟨hact, ?_⟩
  haveI hstack : St.IsStack (Scheme.fppfTopology.over Base) :=
    (stableMapEffectiveDescent Y N j n d).2.1.choose_spec
  obtain ⟨q, qcart, qnat, qcomp⟩ := markedMapPullback_exists Y.over n
  let vob : ∀ T : CSch, St.obj ⟨op T⟩ → MarkedMapObject Y.over.hom T.hom n := fun _ X => X.obj.obj
  let mhom : ∀ (T : CSch) (X X' : St.obj ⟨op T⟩), (X ⟶ X') → (vob T X ⟶ vob T X') :=
    fun _ _ _ f => f.hom.hom
  have hG : ∀ U : CSchᵒᵖ, IsGroupoid (St.obj ⟨U⟩) := by
    intro U
    refine ⟨fun {X X'} f => ?_⟩
    let k : vob U.unop X' ⟶ vob U.unop X := Groupoid.inv (mhom U.unop X X' f)
    refine ⟨ObjectProperty.homMk (ObjectProperty.homMk k), ?_, ?_⟩
    · exact ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
        (Groupoid.comp_inv (mhom U.unop X X' f)))
    · exact ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
        (Groupoid.inv_comp (mhom U.unop X X' f)))
  let τ : ∀ (T : CSch) (v v' : MarkedMapObject Y.over.hom T.hom n), (v ⟶ v') →
      (directImage T v ≅ directImage T v') := fun T v v' g => markedTransport pol T v v' g
  have τcomp : ∀ (T : CSch) (v v' v'' : MarkedMapObject Y.over.hom T.hom n) (g : v ⟶ v')
      (k : v' ⟶ v''), τ T v v'' (g ≫ k) = τ T v v' g ≪≫ τ T v' v'' k :=
    fun T v v' v'' g k => markedTransport_comp pol T v v' v'' g k
  have τid : ∀ (T : CSch) (v : MarkedMapObject Y.over.hom T.hom n),
      τ T v v (𝟙 v) = Iso.refl _ := fun T v => markedTransport_id pol T v
  have τc : ∀ (T : CSch) (v v' v'' : MarkedMapObject Y.over.hom T.hom n) (g : v ⟶ v')
      (k : v ⟶ v''), τ T v v' g ≪≫ τ T v' v'' (Groupoid.inv g ≫ k) = τ T v v'' k := by
    intro T v v' v'' g k
    refine (τcomp T v v' v'' g _).symm.trans (congrArg (τ T v v'') ?_)
    rw [← Category.assoc, Groupoid.comp_inv, Category.id_comp]
  have τinv : ∀ (T : CSch) (v v' : MarkedMapObject Y.over.hom T.hom n) (g : v ⟶ v'),
      τ T v v' g ≪≫ τ T v' v (Groupoid.inv g) = Iso.refl _ := by
    intro T v v' g
    refine (τcomp T v v' v g _).symm.trans ?_
    rw [Groupoid.comp_inv]
    exact τid T v
  have hiso : ∀ {S T : CSch} (a : T ⟶ S) (X : St.obj ⟨op S⟩)
      (w : MarkedMapObject Y.over.hom T.hom n)
      (c : w.of.obj.curve.total ⟶ (vob S X).of.obj.curve.total)
      (hb : IsPullback c w.of.obj.curve.toBase (vob S X).of.obj.curve.toBase a.left)
      (hm : ∀ k, w.of.obj.curve.marking k ≫ c = a.left ≫ (vob S X).of.obj.curve.marking k)
      (hf : c ≫ ((vob S X).of.obj.map ≫ pullback.fst _ _) = w.of.obj.map ≫ pullback.fst _ _),
      IsIso (baseChange a w (vob S X) c hb hm hf) := fun {S T} a X w c hb hm hf =>
    isIso_polBaseChange Y N j n d hd pol hpol a w (vob S X) X.obj.property
      (fun K _ _ s => X.property K s) c hb hm hf
  let pb : ∀ {S T : CSch}, (T ⟶ S) → St.obj ⟨op S⟩ → St.obj ⟨op T⟩ := fun a X =>
    (St.map a.op.toLoc).toFunctor.obj X
  let β0 : ∀ {S T : CSch} (a : T ⟶ S) (X : St.obj ⟨op S⟩),
      (Scheme.Modules.pullback a.left).obj (directImage S (vob S X)) ⟶
        directImage T (vob T (pb a X)) := fun {S T} a X =>
    baseChange a (vob T (pb a X)) (vob S X) (q a (vob S X))
      (qcart a (vob S X)).1 (qcart a (vob S X)).2.1 (qcart a (vob S X)).2.2
  have β0iso : ∀ {S T : CSch} (a : T ⟶ S) (X : St.obj ⟨op S⟩), IsIso (β0 a X) := fun a X =>
    hiso a X _ _ _ _ _
  let Fr : ∀ T : CSch, St.obj ⟨op T⟩ → Type := fun T X =>
    SheafOfModules.free (R := T.left.ringCatSheaf) I ≅ directImage T (vob T X)
  let push : ∀ (T : CSch) (X X' : St.obj ⟨op T⟩), (X ⟶ X') → Fr T X → Fr T X' :=
    fun T X X' f φ => φ ≪≫ τ T _ _ (mhom T X X' f)
  let pull : ∀ (T' T : CSch) (a : T' ⟶ T) (X : St.obj ⟨op T⟩), Fr T X → Fr T' (pb a X) :=
    fun T' T a X φ =>
      (SheafOfModules.pullbackObjFreeIso a.left.toRingCatSheafHom I).symm ≪≫
        (Scheme.Modules.pullback a.left).mapIso φ ≪≫
        @asIso _ _ _ _ (β0 a X) (β0iso a X)
  have push_id : ∀ T X (φ : Fr T X), push T X X (𝟙 X) φ = φ := by
    intro T X φ
    exact (congrArg (fun k => φ ≪≫ k) (τid T (vob T X))).trans (Iso.trans_refl _)
  have push_comp : ∀ T X X' X'' (f : X ⟶ X') (g : X' ⟶ X'') (φ : Fr T X),
      push T X X'' (f ≫ g) φ = push T X' X'' g (push T X X' f φ) := by
    intro T X X' X'' f g φ
    exact (congrArg (fun k => φ ≪≫ k)
      (τcomp T _ _ _ (mhom T X X' f) (mhom T X' X'' g))).trans (Iso.trans_assoc _ _ _).symm
  have hN : ∀ {S T : CSch} (a : T ⟶ S) (X X' : St.obj ⟨op S⟩) (f : X ⟶ X'),
      (Scheme.Modules.pullback a.left).map (τ S _ _ (mhom S X X' f)).hom ≫ β0 a X' =
        β0 a X ≫ (τ T _ _ (mhom T (pb a X) (pb a X')
          ((St.map a.op.toLoc).toFunctor.map f))).hom := by
    intro S T a X X' f
    exact markedTransport_naturality pol a (vob T (pb a X)) (vob T (pb a X')) (vob S X)
      (vob S X') (mhom S X X' f) (mhom T (pb a X) (pb a X') ((St.map a.op.toLoc).toFunctor.map f))
      (q a (vob S X)) (qcart a (vob S X)).1 (qcart a (vob S X)).2.1 (qcart a (vob S X)).2.2
      (q a (vob S X')) (qcart a (vob S X')).1 (qcart a (vob S X')).2.1 (qcart a (vob S X')).2.2
      (qnat a (vob S X) (vob S X') (mhom S X X' f))
  have hC : ∀ {R S T : CSch} (a : S ⟶ T) (b : R ⟶ S) (X : St.obj ⟨op T⟩),
      (Scheme.Modules.pullback b.left).map (β0 a X) ≫ β0 b (pb a X) ≫
          (τ R _ _ (mhom R (pb b (pb a X)) (pb (b ≫ a) X)
            ((St.mapComp a.op.toLoc b.op.toLoc).inv.toNatTrans.app X))).hom =
        (Scheme.Modules.pullbackComp b.left a.left).hom.app (directImage T (vob T X)) ≫
          β0 (b ≫ a) X := by
    intro R S T a b X
    exact markedTransport_baseChange_comp pol a b (vob R (pb (b ≫ a) X)) (vob R (pb b (pb a X)))
      (vob S (pb a X)) (vob T X) (q b (vob S (pb a X))) (q a (vob T X))
      (qcart b (vob S (pb a X))).1 (qcart b (vob S (pb a X))).2.1 (qcart b (vob S (pb a X))).2.2
      (qcart a (vob T X)).1 (qcart a (vob T X)).2.1 (qcart a (vob T X)).2.2
      (q (b ≫ a) (vob T X)) (qcart (b ≫ a) (vob T X)).1 (qcart (b ≫ a) (vob T X)).2.1
      (qcart (b ≫ a) (vob T X)).2.2
      (mhom R (pb b (pb a X)) (pb (b ≫ a) X)
        ((St.mapComp a.op.toLoc b.op.toLoc).inv.toNatTrans.app X))
      (qcomp a b (vob T X))
  have pull_comp : ∀ T'' T' T (a : T' ⟶ T) (b : T'' ⟶ T') X (φ : Fr T X),
      pull T'' T (b ≫ a) X φ =
        push T'' _ _ ((St.mapComp a.op.toLoc b.op.toLoc).inv.toNatTrans.app X)
          (pull T'' T' b _ (pull T' T a X φ)) := by
    intro T'' T' T a b X φ
    refine Iso.ext ?_
    exact framePull_comp a.left b.left I (directImage T (vob T X))
      (directImage T' (vob T' (pb a X))) _ _ (β0 a X) (β0 b (pb a X)) _ (β0 (b ≫ a) X)
      φ.hom (hC a b X)
  let act : ∀ (T : CSch) (X : St.obj ⟨op T⟩), (T ⟶ G) → Fr T X → Fr T X :=
    fun T X g φ => (FC.glAut T g).symm ≪≫ φ
  obtain ⟨gmul, gpull, gsimp⟩ := glPoint_freeMatrixHom_action ℂ (3 * d + n - 1)
  have glm : ∀ (T : CSch) (g g' : T ⟶ G),
      (FC.glAut T (g * g')).hom = (FC.glAut T g').hom ≫ (FC.glAut T g).hom := by
    intro T g g'
    rw [FC.glAut_matrix, FC.glAut_matrix, FC.glAut_matrix]
    exact gmul T g g'
  have glp : ∀ (T T' : CSch) (a : T' ⟶ T) (g : T ⟶ G),
      (Scheme.Modules.pullback a.left).map (FC.glAut T g).hom ≫
          (SheafOfModules.pullbackObjFreeIso a.left.toRingCatSheafHom I).hom =
        (SheafOfModules.pullbackObjFreeIso a.left.toRingCatSheafHom I).hom ≫
          (FC.glAut T' (a ≫ g)).hom := by
    intro T T' a g
    rw [FC.glAut_matrix, FC.glAut_matrix]
    exact gpull T T' a g
  have gls : ∀ (T : CSch) (α : SheafOfModules.free (R := T.left.ringCatSheaf) I ≅
      SheafOfModules.free (R := T.left.ringCatSheaf) I),
      ∃! g : T ⟶ G, (FC.glAut T g).hom = α.hom := by
    intro T α
    obtain ⟨g, hg, hu⟩ := gsimp T α
    exact ⟨g, (FC.glAut_matrix T g).trans hg, fun g' h =>
      hu g' ((FC.glAut_matrix T g').symm.trans h)⟩
  let U0 : St.obj ⟨op fine.P⟩ :=
    ⟨⟨fine.u_univ, fine.u_univ_stable⟩, fun K _ _ s => fine.u_univ_degree K s⟩
  let u : St.obj ⟨op P⟩ := (St.map e.inv.op.toLoc).toFunctor.obj U0
  let φ0 : Fr fine.P U0 := fine.frame_univ
  let φu : Fr P u := pull P fine.P e.inv U0 φ0
  have pull_of_comp : ∀ (T : CSch) (p : T ⟶ P),
      pull T P p u φu = push T _ _
        ((St.mapComp e.inv.op.toLoc p.op.toLoc).hom.toNatTrans.app U0)
        (pull T fine.P (p ≫ e.inv) U0 φ0) := by
    intro T p
    have h := pull_comp T P fine.P e.inv p U0 φ0
    have hid : (St.mapComp e.inv.op.toLoc p.op.toLoc).inv.toNatTrans.app U0 ≫
        (St.mapComp e.inv.op.toLoc p.op.toLoc).hom.toNatTrans.app U0 = 𝟙 _ := by
      rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
      rfl
    refine Eq.symm ((congrArg (push T _ _
      ((St.mapComp e.inv.op.toLoc p.op.toLoc).hom.toNatTrans.app U0)) h).trans ?_)
    refine (push_comp _ _ _ _ _ _ _).symm.trans ?_
    rw [hid]
    exact push_id _ _ _
  have Rrep : ∀ (T : CSch) (p : T ⟶ P),
      ∃ r : fine.pullbackObj T (p ≫ e.inv) ⟶ vob T (pb p u),
        pull T P p u φu = fine.pullbackFrame T (p ≫ e.inv) ≪≫ τ T _ _ r := by
    intro T p
    obtain ⟨lam, hlam⟩ := framedModuli_pullbackFrame fine T (p ≫ e.inv)
      (vob T (pb (p ≫ e.inv) U0)) (q (p ≫ e.inv) fine.u_univ)
      (qcart (p ≫ e.inv) fine.u_univ).1 (qcart (p ≫ e.inv) fine.u_univ).2.1
      (qcart (p ≫ e.inv) fine.u_univ).2.2
    have hlam' : pull T fine.P (p ≫ e.inv) U0 φ0 ≪≫ τ T _ _ lam =
        fine.pullbackFrame T (p ≫ e.inv) := by
      refine Iso.ext (Eq.trans ?_ hlam)
      refine (Category.assoc _ _ _).trans (congrArg (fun k => (SheafOfModules.pullbackObjFreeIso
        (p ≫ e.inv).left.toRingCatSheafHom I).inv ≫ k) ?_)
      exact Category.assoc _ _ _
    let mc : vob T (pb (p ≫ e.inv) U0) ⟶ vob T (pb p u) :=
      mhom T (pb (p ≫ e.inv) U0) (pb p u)
        ((St.mapComp e.inv.op.toLoc p.op.toLoc).hom.toNatTrans.app U0)
    refine ⟨Groupoid.inv lam ≫ mc, ?_⟩
    have h1 : pull T P p u φu = pull T fine.P (p ≫ e.inv) U0 φ0 ≪≫ τ T _ _ mc :=
      pull_of_comp T p
    refine h1.trans ((congrArg (fun k => pull T fine.P (p ≫ e.inv) U0 φ0 ≪≫ k)
      (τc T _ _ _ lam mc).symm).trans ?_)
    exact (Iso.trans_assoc _ _ _).symm.trans (congrArg (fun k => k ≪≫ τ T _ _ _) hlam')
  have E : ∀ (T : CSch) (p : T ⟶ P) (r : fine.pullbackObj T (p ≫ e.inv) ⟶ vob T (pb p u)),
      pull T P p u φu = fine.pullbackFrame T (p ≫ e.inv) ≪≫ τ T _ _ r →
      ∀ (v : MarkedMapObject Y.over.hom T.hom n) (g : vob T (pb p u) ⟶ v),
        pull T P p u φu ≪≫ τ T _ _ g =
          fine.pullbackFrame T (p ≫ e.inv) ≪≫ τ T _ _ (r ≫ g) := by
    intro T p r hr v g
    refine (congrArg (fun k => k ≪≫ τ T _ _ g) hr).trans ((Iso.trans_assoc _ _ _).trans ?_)
    exact congrArg (fun k => fine.pullbackFrame T (p ≫ e.inv) ≪≫ k) (τcomp T _ _ _ r g).symm
  have Urep : ∀ (T : CSch) (X : St.obj ⟨op T⟩) (φ : Fr T X),
      ∃! a : T ⟶ fine.P, ∃ g : fine.pullbackObj T a ⟶ vob T X,
        fine.pullbackFrame T a ≪≫ τ T _ _ g = φ := fun T X φ =>
    framedModuli_existsUnique fine T (vob T X) X.obj.property
      (fun K _ _ s => X.property K s) φ
  have Usub : ∀ (T : CSch) (a : T ⟶ fine.P) (X : St.obj ⟨op T⟩)
      (g g' : fine.pullbackObj T a ⟶ vob T X),
      fine.pullbackFrame T a ≪≫ τ T _ _ g = fine.pullbackFrame T a ≪≫ τ T _ _ g' →
        g = g' := fun T a X g g' h =>
    framedModuli_hom_ext fine T (vob T X) X.obj.property
      (fun K _ _ s => X.property K s) a g g' h
  have key : ∀ (T : CSch) (X : St.obj ⟨op T⟩) (φ : Fr T X) (p : T ⟶ P),
      (∃ f : pb p u ⟶ X, push T _ _ f (pull T P p u φu) = φ) ↔
        ∃ g : fine.pullbackObj T (p ≫ e.inv) ⟶ vob T X,
          fine.pullbackFrame T (p ≫ e.inv) ≪≫ τ T _ _ g = φ := by
    intro T X φ p
    obtain ⟨r, hr⟩ := Rrep T p
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨r ≫ mhom T _ _ f, ?_⟩
      exact (E T p r hr _ (mhom T _ _ f)).symm.trans hf
    · rintro ⟨g, hg⟩
      let k : vob T (pb p u) ⟶ vob T X := Groupoid.inv r ≫ g
      refine ⟨ObjectProperty.homMk (ObjectProperty.homMk k), ?_⟩
      refine (E T p r hr _ k).trans (Eq.trans ?_ hg)
      refine congrArg (fun m => fine.pullbackFrame T (p ≫ e.inv) ≪≫ τ T _ _ m) ?_
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun m => m ≫ g) (Groupoid.comp_inv r)).trans (Category.id_comp _))
  have huniv : ∀ (T : CSch) (X : St.obj ⟨op T⟩) (φ : Fr T X), ∃! p : T ⟶ P,
      ∃ f : pb p u ⟶ X, push T _ _ f (pull T P p u φu) = φ := by
    intro T X φ
    obtain ⟨a, ha, huniq⟩ := Urep T X φ
    have hae : (a ≫ e.hom) ≫ e.inv = a := by rw [Category.assoc, e.hom_inv_id, Category.comp_id]
    refine ⟨a ≫ e.hom, (key T X φ _).2 (by rw [hae]; exact ha), fun p hp => ?_⟩
    have h := huniq (p ≫ e.inv) ((key T X φ p).1 hp)
    rw [← h, Category.assoc, e.inv_hom_id, Category.comp_id]
  have hrigid : ∀ (T : CSch) (X : St.obj ⟨op T⟩) (p : T ⟶ P) (f f' : pb p u ⟶ X),
      push T _ _ f (pull T P p u φu) = push T _ _ f' (pull T P p u φu) → f = f' := by
    intro T X p f f' h
    obtain ⟨r, hr⟩ := Rrep T p
    have h' := Usub T _ X (r ≫ mhom T _ _ f) (r ≫ mhom T _ _ f')
      ((E T p r hr _ (mhom T _ _ f)).symm.trans
        (h.trans (E T p r hr _ (mhom T _ _ f'))))
    exact ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ ((cancel_epi r).1 h'))
  have haction : ∀ (T : CSch) (g : T ⟶ G) (p : T ⟶ P),
      ∃ f : pb (g • p) u ⟶ pb p u,
        push T _ _ f (pull T P (g • p) u φu) = act T _ g (pull T P p u φu) := by
    intro T g p
    obtain ⟨r1, hr1⟩ := Rrep T (g • p)
    obtain ⟨r, hr⟩ := Rrep T p
    have h1 : (g • p) ≫ e.inv = FC.act T g (p ≫ e.inv) := by
      rw [hact, Category.assoc, e.hom_inv_id, Category.comp_id]
    obtain ⟨h, hh⟩ := frameChange_pullbackFrame FC T g (p ≫ e.inv) ((g • p) ≫ e.inv) h1
    let k : vob T (pb (g • p) u) ⟶ vob T (pb p u) := Groupoid.inv r1 ≫ h ≫ r
    refine ⟨ObjectProperty.homMk (ObjectProperty.homMk k), ?_⟩
    refine (E T (g • p) r1 hr1 _ k).trans ?_
    have hk : r1 ≫ k = h ≫ r := (Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ h ≫ r) (Groupoid.comp_inv r1)).trans (Category.id_comp _))
    refine (congrArg (fun m => fine.pullbackFrame T ((g • p) ≫ e.inv) ≪≫ τ T _ _ m) hk).trans ?_
    refine (congrArg (fun m => fine.pullbackFrame T ((g • p) ≫ e.inv) ≪≫ m)
      (τcomp T _ _ _ h r)).trans ?_
    refine (Iso.trans_assoc _ _ _).symm.trans ((congrArg (fun m => m ≪≫ τ T _ _ r) hh).trans ?_)
    exact (Iso.trans_assoc _ _ _).trans (congrArg (fun m => (FC.glAut T g).symm ≪≫ m) hr.symm)
  have hloc : ∀ (S : CSch) (ξ : St.obj ⟨op S⟩) (x : S.left), ∃ U : S.left.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := U.toScheme.ringCatSheaf) I ≅
        (Scheme.Modules.pullback U.ι).obj (directImage S (vob S ξ))) := fun S ξ x =>
    exists_open_free_directImage pol S ξ.obj.obj ξ.obj.property
      (fun K _ _ s => ξ.property K s) x
  haveI : Smooth G.hom := by
    have h1 : Algebra.Smooth ℂ (TauCeti.GeneralLinear.CoordinateRing ℂ (3 * d + n - 1)) :=
      Algebra.Smooth.comp ℂ (MvPolynomial (Fin (3 * d + n - 1) × Fin (3 * d + n - 1)) ℂ) _
    have h2 : Smooth (Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (TauCeti.GeneralLinear.CoordinateRing ℂ (3 * d + n - 1))))) := by
      rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
      exact RingHom.smooth_algebraMap.mpr h1
    change Smooth (TauCeti.GeneralLinear.groupScheme ℂ (3 * d + n - 1)).X.hom
    rw [TauCeti.GeneralLinear.groupScheme_X_hom]
    infer_instance
  haveI : IsAffineHom G.hom := by
    change IsAffineHom (TauCeti.GeneralLinear.groupScheme ℂ (3 * d + n - 1)).X.hom
    rw [TauCeti.GeneralLinear.groupScheme_X_hom]
    infer_instance
  haveI : LocallyOfFiniteType P.hom := by
    haveI := fine.finiteType
    have hw : e.inv.left ≫ fine.P.hom = P.hom := Over.w e.inv
    rw [← hw]
    infer_instance
  haveI : QuasiCompact P.hom := by
    haveI := fine.quasiCompact
    have hw : e.inv.left ≫ fine.P.hom = P.hom := Over.w e.inv
    rw [← hw]
    infer_instance
  haveI : QuasiSeparated P.hom := by
    haveI := LocallyOfFiniteType.isLocallyNoetherian P.hom
    infer_instance
  obtain ⟨Θ, hΘ, hτ⟩ := frameModulePresentation_exists (S0 := Base) (G := G) (P := P) St hG I
    (fun T X => directImage T (vob T X))
    (fun T X X' f => τ T _ _ (mhom T X X' f))
    (fun T X => τid T (vob T X))
    (fun T X X' X'' f g => τcomp T _ _ _ (mhom T X X' f) (mhom T X' X'' g))
    (fun T' T a X => @asIso _ _ _ _ (β0 a X) (β0iso a X))
    (fun T' T a X X' f => hN a X X' f)
    (fun R S T a b X => hC a b X)
    (fun T g => FC.glAut T g) glm glp gls u φu huniv hrigid haction hloc
  refine ⟨Θ, hΘ, ?_, hG, ?_⟩
  · intro S Q
    obtain ⟨τn, hcl, hnat⟩ := hτ S
    refine ⟨τn, fun ξ => ?_, fun {ξ ζ} a => ?_⟩
    · intro q'
      letI : ModObj G q'.E := q'.act
      intro v V w
      obtain ⟨hframe, hact', ⟨α, hα⟩, -⟩ := hcl ξ
      refine ⟨hframe, hact', ?_⟩
      obtain ⟨r, hr⟩ := Rrep q'.E q'.eps
      let g : w ⟶ vob q'.E (pb q'.π ξ) := r ≫ mhom q'.E _ _ α
      have hα' : (τn ξ).hom ≫ β0 q'.π ξ =
          (fine.pullbackFrame q'.E (q'.eps ≫ e.inv) ≪≫ τ q'.E _ _ g).hom :=
        hα.trans (congrArg Iso.hom (E q'.E q'.eps r hr _ (mhom q'.E _ _ α)))
      let κ : vob q'.E (pb q'.π ξ) ⟶ w := Groupoid.inv g
      obtain ⟨c, hb, hm, hf, h⟩ := polBaseChange_transport pol q'.π
        (vob q'.E (pb q'.π ξ)) w (vob S ξ) κ (q q'.π (vob S ξ)) (qcart q'.π (vob S ξ)).1
        (qcart q'.π (vob S ξ)).2.1 (qcart q'.π (vob S ξ)).2.2
      refine ⟨c, hb, hm, hf, ?_⟩
      refine (congrArg (fun k => (τn ξ).hom ≫ k) h.symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (fun k => k ≫ (τ q'.E _ _ κ).hom) hα').trans ?_)
      refine (Category.assoc _ _ _).trans ?_
      exact (congrArg (fun k => (fine.pullbackFrame q'.E (q'.eps ≫ e.inv)).hom ≫ k)
        (congrArg Iso.hom (τinv q'.E _ _ g))).trans (Category.comp_id _)
    · intro u' v w c
      have F := markedMapHom_cartesian (mhom S ξ ζ a)
      refine ⟨F.1, F.2.1, F.2.2.1, ?_⟩
      have hτa : (Scheme.Modules.pullbackId S.left).inv.app (directImage S v) ≫
          baseChange (𝟙 S) w v c F.1 F.2.1 F.2.2.1 = (τ S _ _ (mhom S ξ ζ a)).hom :=
        (markedTransport_hom pol S v w (mhom S ξ ζ a) F.1 F.2.1 F.2.2.1).symm
      exact (congrArg (fun k => (τn ξ).hom ≫
        (Scheme.Modules.pullback (Q.obj ξ).π.left).map k) hτa).trans (hnat a)
  · intro X
    obtain ⟨hA, hF, hD, A, i, hAt⟩ :=
      algebraic_of_equivalence_quotientSlice (S0 := Base) G P St hG hstack Θ hΘ
    refine ⟨hA, hF, hD, A, i, fun T t => ?_⟩
    intro S p
    let a := p ≫ e.inv
    let ξ : St.obj ⟨op S⟩ := (St.map a.op.toLoc).toFunctor.obj U0
    refine ⟨ξ, (fine.pullbackObj_eq S a).symm, hAt T t ξ ?_⟩
    obtain ⟨τn, hcl, -⟩ := hτ S
    exact (hcl ξ).2.2.2 p ((St.mapComp e.inv.op.toLoc p.op.toLoc).inv.toNatTrans.app U0)

end HodgeAtoms.HilbertGraph
