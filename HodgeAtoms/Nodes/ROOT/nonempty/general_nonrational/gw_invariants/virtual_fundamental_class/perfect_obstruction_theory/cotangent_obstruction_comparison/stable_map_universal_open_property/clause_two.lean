module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_lift
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_open_aux
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_open_hpoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.CategoryTheory.MorphismProperty.Representable

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Clause (ii) of the openness property in abstract form: the locus of a test scheme over which a
map on the pulled-back curve comes from a moduli point is an open subscheme of the test scheme. -/
theorem stableMapUniversalOpenProperty_clauseTwo
    {S Y : Scheme.{0}} (sY : Y ⟶ S) {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (p₀ : P.fullsubcategory ⟶ prestableCurveStack n S)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅
      forgetfulMorphismOn P)
    {Cabs : SchPseudofunctor.{0}}
    (iM : P.fullsubcategory ⟶
      (Over.forget S).op.toPseudofunctor.comp (sliceExtension P.fullsubcategory))
    (iB : prestableCurveStack n S ⟶
      (Over.forget S).op.toPseudofunctor.comp (sliceExtension (prestableCurveStack n S)))
    (p : sliceExtension P.fullsubcategory ⟶ sliceExtension (prestableCurveStack n S))
    (q : Cabs ⟶ sliceExtension (prestableCurveStack n S))
    (bCurve : sliceExtension (prestableCurveStack n S) ⟶ markedCurveStack.{0} n)
    (ib : iB ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft bCurve ≅
      𝟙 (prestableCurveStack n S))
    (ip : iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
    (hFaithful : ∀ T : Scheme.{0}, (p.app ⟨op T⟩).toFunctor.Faithful)
    {T' : Scheme.{0}}
    (h' : (schemeStack T').toSchPseudofunctor ⟶ sliceExtension (prestableCurveStack n S))
    (R' : SpaceRep q h')
    (eR : R'.space ≅
      (MarkedCurveSections.familyOf
        (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.left.obj)
    (heR_base : eR.hom ≫
      (MarkedCurveSections.familyOf
        (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom = R'.toBase)
    (hFamily : ∀ (T : Scheme.{0}) (t : (schemeStack T).toSchPseudofunctor ⟶ sliceExtension (prestableCurveStack n S)),
      let idT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨𝟙 T⟩⟩
      let baseFamily := (t.app ⟨op T⟩).toFunctor.obj idT
      let g := SliceExtension.g baseFamily
      let tCurve := t ≫ bCurve
      let D := MarkedCurveSections.familyOf ((tCurve.app ⟨op T⟩).toFunctor.obj idT)
      let tests := Over.post (X := T) (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})
      let d := D.space.hom.hom
      let domains := tests ⋙ Over.pullback d ⋙ Over.map (d ≫ yoneda.map g)
      let target := Over.mk (yoneda.map sY)
      ∃ (R : SpaceRep p t) (H : Over (yoneda.obj T)) (j : R.space ⟶ H.left),
        IsAlgebraicSpace H.left ∧ (@IsOpenImmersion).presheaf j ∧
        ∃ (hj : j ≫ H.hom = R.toBase)
          (homRepresentation : tests.op ⋙ yoneda.obj H ≅ domains.op ⋙ yoneda.obj target),
          let stableMapFiber := tests.op ⋙ yoneda.obj (Over.mk R.toBase)
          let inclusion : stableMapFiber ⟶ domains.op ⋙ yoneda.obj target :=
            Functor.whiskerLeft tests.op (yoneda.map (Over.homMk j hj)) ≫
              homRepresentation.hom
          ∀ (V : Over T) (x : stableMapFiber.obj (op V)),
            let f := x.left.app (op V.left) (𝟙 V.left)
            let a := (⟨op V.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
            let z := (R.equiv (op V.left)).obj ⟨⟨f⟩⟩
            let mapToHom := inclusion.app (op V) x
            let v := V.hom.op.toLoc
            ∃ (k : V.left ⟶ S)
              (u : P.fullsubcategory.obj ⟨op (Over.mk k)⟩)
              (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅ z.fst)
              (h : ((schemeStack T).toSchPseudofunctor.map v).toFunctor.obj idT = z.snd),
              let s := (⟨op (Over.mk k)⟩ : LocallyDiscrete (Over S)ᵒᵖ)
              let F := u.obj.of.obj
              let forgotten := (p₀.app s).toFunctor.obj u
              let toModel :=
                (tCurve.naturality v).inv.toNatTrans.app idT ≫
                  (tCurve.app a).toFunctor.map (eqToHom h) ≫
                  (bCurve.app a).toFunctor.map
                    (z.iso.inv ≫ (p.app a).toFunctor.map e.inv ≫
                      (ip.hom.as.app s).toNatTrans.app u) ≫
                  (ib.hom.as.app s).toNatTrans.app forgotten
              let toScheme := ((mp.hom.as.app s).toNatTrans.app u).hom.iso.hom
              mapToHom.left = (pullbackSymmetry (yoneda.map V.hom) d).hom ≫
                (MarkedCurveSections.familyHom toModel).left.hom ≫ toScheme.1.left.hom ≫
                yoneda.map (F.map ≫ pullback.fst sY k))
    (v' : T' ⟶ S)
    (hg : SliceExtension.g ((h'.app ⟨op T'⟩).toFunctor.obj
      (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩)) = v')
    (Ypt : ∀ (V : Scheme.{0}) (v : V ⟶ T')
      (a : (sliceExtension P.fullsubcategory).obj ⟨op V⟩)
      (η : (p.app ⟨op V⟩).toFunctor.obj a ≅
        (h'.app ⟨op V⟩).toFunctor.obj (⟨⟨v⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op V⟩))
      (W : Scheme.{0}) (w : W ⟶ V) (z : R'.space.obj (op W))
      (hz : ((R'.equiv (op W)).obj (ULift.up (Discrete.mk z))).snd =
        (ULift.up (Discrete.mk (w ≫ v)) :
          (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩)),
      (schemeStack Y).toSchPseudofunctor.obj ⟨op W⟩)
    (hYpt : ∀ (V : Scheme.{0}) (v : V ⟶ T')
      (a : (sliceExtension P.fullsubcategory).obj ⟨op V⟩)
      (η : (p.app ⟨op V⟩).toFunctor.obj a ≅
        (h'.app ⟨op V⟩).toFunctor.obj (⟨⟨v⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op V⟩))
      (zM : CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor)
      (ezM : zM ≅ ({ fst := a, snd := ⟨⟨v⟩⟩, iso := η } :
        CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor))
      (hM_snd : ((schemeStack T').toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩) = zM.snd)
      (kV : V ⟶ S)
      (uV : P.fullsubcategory.obj ⟨op (Over.mk kV)⟩)
      (eV : (iM.app ⟨op (Over.mk kV)⟩).toFunctor.obj uV ≅ zM.fst)
      (D : Scheme.{0}) (d : D ⟶ V) (z : R'.space.obj (op D))
      (hz : ((R'.equiv (op D)).obj (ULift.up (Discrete.mk z))).snd =
        (ULift.up (Discrete.mk (d ≫ v)) :
          (schemeStack T').toSchPseudofunctor.obj ⟨op D⟩))
      (pt_D : (Limits.pullback (yoneda.map v)
        (MarkedCurveSections.familyOf
          (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
            (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom).obj (op D))
      (hpt_fst : (Limits.pullback.fst (yoneda.map v)
        (MarkedCurveSections.familyOf
          (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
            (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom).app (op D) pt_D = d)
      (hpt_snd : (Limits.pullback.snd (yoneda.map v)
        (MarkedCurveSections.familyOf
          (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
            (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom).app (op D) pt_D =
        eR.hom.app (op D) z),
      (Ypt V v a η D d z hz).down.as =
        (liftCurveMap (sY := sY) (S := S) (Y := Y) P p₀ mp iM iB p bCurve ib ip h'
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩)
          v zM hM_snd kV uV eV).app (op D) pt_D) :
    ∀ (V : Scheme.{0}) (v : V ⟶ T')
      (k : Limits.pullback R'.toBase (yoneda.map v) ⟶ yoneda.obj Y),
      k ≫ yoneda.map sY =
        (Limits.pullback.snd R'.toBase (yoneda.map v)) ≫ yoneda.map (v ≫ v') →
      ∃ V0 : V.Opens, ∀ (W : Scheme.{0}) (w : W ⟶ V),
        ((∃ (a : (sliceExtension P.fullsubcategory).obj ⟨op W⟩)
          (η : (p.app ⟨op W⟩).toFunctor.obj a ≅
            (h'.app ⟨op W⟩).toFunctor.obj
              (⟨⟨w ≫ v⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩)),
          ∀ (D : Scheme.{0}) (d : D ⟶ W)
            (z : R'.space.obj (op D))
            (hz : ((R'.equiv (op D)).obj (ULift.up (Discrete.mk z))).snd =
              (ULift.up (Discrete.mk (d ≫ w ≫ v)) :
                (schemeStack T').toSchPseudofunctor.obj ⟨op D⟩))
            (pt : (Limits.pullback R'.toBase (yoneda.map v)).obj (op D)),
            (Limits.pullback.snd R'.toBase (yoneda.map v)).app (op D) pt = d ≫ w →
            (Limits.pullback.fst R'.toBase (yoneda.map v)).app (op D) pt = z →
            (Ypt W (w ≫ v) a η D d z (by simpa [Category.assoc] using hz)).down.as =
              k.app (op D) pt) ↔
         ∃ g : W ⟶ V0.toScheme, g ≫ V0.ι = w)
:= by
  intro V v k hk
  classical
  obtain ⟨R, H, j, hHalg, hOpenJ, hj, homRepresentation, hpoint⟩ := hFamily T' h'
  have hpointClean := hpoint_apply_liftCurveMap (sY := sY) (S := S) (Y := Y) P p₀ mp iM iB p q bCurve ib ip h' R' R H j hj homRepresentation hpoint
  let idT' : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩ := ⟨⟨𝟙 T'⟩⟩
  let tCurve : (schemeStack T').toSchPseudofunctor ⟶ markedCurveStack.{0} n := h' ≫ bCurve
  let Dcurve : MarkedCurveFamily T' n := MarkedCurveSections.familyOf ((tCurve.app ⟨op T'⟩).toFunctor.obj idT')
  let d := Dcurve.space.hom.hom
  let tests := Over.post (X := T') (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})
  let g := SliceExtension.g ((h'.app ⟨op T'⟩).toFunctor.obj idT')
  let domains := tests ⋙ Over.pullback d ⋙ Over.map (d ≫ yoneda.map g)
  let target : Over (yoneda.obj S) := Over.mk (yoneda.map sY)
  let Vover : Over T' := Over.mk v
  let φ : Limits.pullback (yoneda.map v) d ⟶ Limits.pullback R'.toBase (yoneda.map v) :=
    Limits.pullback.lift
      (Limits.pullback.snd (yoneda.map v) d ≫ eR.inv)
      (Limits.pullback.fst (yoneda.map v) d)
      (by
        rw [← heR_base, Category.assoc,
          ← Category.assoc (f := eR.inv) (g := eR.hom) (h := d),
          eR.inv_hom_id, Category.id_comp]
        exact (Limits.pullback.condition (f := yoneda.map v) (g := d)).symm)
  have hφ_snd : φ ≫ Limits.pullback.snd R'.toBase (yoneda.map v) =
      Limits.pullback.fst (yoneda.map v) d := Limits.pullback.lift_snd _ _ _
  have hφ_fst : φ ≫ Limits.pullback.fst R'.toBase (yoneda.map v) =
      Limits.pullback.snd (yoneda.map v) d ≫ eR.inv := Limits.pullback.lift_fst _ _ _
  let kD : Limits.pullback (yoneda.map v) d ⟶ yoneda.obj Y := φ ≫ k
  have hkD : kD ≫ yoneda.map sY = (domains.obj Vover).hom := by
    change φ ≫ k ≫ yoneda.map sY =
      Limits.pullback.snd (yoneda.map v) d ≫ d ≫ yoneda.map g
    rw [hk]
    calc φ ≫ (Limits.pullback.snd R'.toBase (yoneda.map v) ≫ yoneda.map (v ≫ v'))
        = (φ ≫ Limits.pullback.snd R'.toBase (yoneda.map v)) ≫ yoneda.map (v ≫ v') := by
            rw [Category.assoc]
      _ = Limits.pullback.fst (yoneda.map v) d ≫ yoneda.map (v ≫ v') := by rw [hφ_snd]
      _ = (Limits.pullback.fst (yoneda.map v) d ≫ yoneda.map v) ≫ yoneda.map v' := by
            rw [Functor.map_comp yoneda v v', Category.assoc]
      _ = (Limits.pullback.snd (yoneda.map v) d ≫ d) ≫ yoneda.map v' := by
            rw [Limits.pullback.condition]
      _ = Limits.pullback.snd (yoneda.map v) d ≫ d ≫ yoneda.map g := by
            rw [Category.assoc, ← hg]
  let eK : domains.obj Vover ⟶ target := Over.homMk kD hkD
  let vHelem : (tests.op ⋙ yoneda.obj H).obj (op Vover) :=
    homRepresentation.inv.app (op Vover) eK
  let vH : yoneda.obj V ⟶ H.left := vHelem.left
  have hvH_hom : vH ≫ H.hom = yoneda.map v := Over.w vHelem
  have hvHelem_hom : homRepresentation.hom.app (op Vover) vHelem = eK := by
    change homRepresentation.hom.app (op Vover)
      (homRepresentation.inv.app (op Vover) eK) = eK
    exact Iso.inv_hom_id_apply (homRepresentation.app (op Vover)) eK
  obtain ⟨b, sndV, fU, hpb⟩ := hOpenJ.rep vH
  have hsndV_open : IsOpenImmersion sndV := hOpenJ.property vH fU sndV hpb
  let V0 : V.Opens := sndV.opensRange
  let e0 : b ≅ V0.toScheme := sndV.isoOpensRange
  have he0 : e0.hom ≫ V0.ι = sndV := sndV.isoOpensRange_hom_ι
  have hfU_base : fU ≫ R.toBase = yoneda.map (sndV ≫ v) := by
    calc fU ≫ R.toBase = fU ≫ (j ≫ H.hom) := by rw [← hj]
      _ = (fU ≫ j) ≫ H.hom := by rw [Category.assoc]
      _ = (yoneda.map sndV ≫ vH) ≫ H.hom := by rw [hpb.w]
      _ = yoneda.map sndV ≫ (vH ≫ H.hom) := by rw [Category.assoc]
      _ = yoneda.map sndV ≫ yoneda.map v := by rw [hvH_hom]
      _ = yoneda.map (sndV ≫ v) := by rw [Functor.map_comp]
  refine ⟨V0, ?_⟩
  intro W w
  have hfactor_iff :
      (∃ x : (tests.obj (Over.mk (w ≫ v)) ⟶ Over.mk R.toBase),
          x.left ≫ j = yoneda.map w ≫ vH) ↔
        ∃ g' : W ⟶ V0.toScheme, g' ≫ V0.ι = w := by
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨hh', hh'f, hh's⟩ := hpb.exists_lift x.left (yoneda.map w) hx
      let hh : W ⟶ b := yoneda.preimage hh'
      have hhmap : yoneda.map hh = hh' := yoneda.map_preimage hh'
      have hhsnd : hh ≫ sndV = w := by
        have h := congrArg (fun φ => φ) hh's
        rw [← hhmap] at h
        have hcomp : yoneda.map (hh ≫ sndV) = yoneda.map w := by
          rw [Functor.map_comp]; exact h
        exact yoneda.map_injective hcomp
      refine ⟨hh ≫ e0.hom, ?_⟩
      rw [Category.assoc, he0, hhsnd]
    · rintro ⟨g', hg'⟩
      let hh : W ⟶ b := g' ≫ e0.inv
      have hhsnd : hh ≫ sndV = w := by
        rw [← he0]
        change g' ≫ e0.inv ≫ e0.hom ≫ V0.ι = w
        rw [← Category.assoc (e0.inv), e0.inv_hom_id, Category.id_comp, hg']
      have hleft : (yoneda.map hh ≫ fU) ≫ j = yoneda.map w ≫ vH := by
        calc (yoneda.map hh ≫ fU) ≫ j = yoneda.map hh ≫ (fU ≫ j) := by rw [Category.assoc]
          _ = yoneda.map hh ≫ (yoneda.map sndV ≫ vH) := by rw [hpb.w]
          _ = (yoneda.map hh ≫ yoneda.map sndV) ≫ vH := by rw [Category.assoc]
          _ = yoneda.map (hh ≫ sndV) ≫ vH := by rw [← Functor.map_comp]
          _ = yoneda.map w ≫ vH := by rw [hhsnd]
      have hbase : (yoneda.map hh ≫ fU) ≫ R.toBase = yoneda.map (w ≫ v) := by
        calc (yoneda.map hh ≫ fU) ≫ R.toBase
            = yoneda.map hh ≫ (fU ≫ R.toBase) := by rw [Category.assoc]
          _ = yoneda.map hh ≫ yoneda.map (sndV ≫ v) := by rw [hfU_base]
          _ = yoneda.map (hh ≫ (sndV ≫ v)) := by rw [← Functor.map_comp]
          _ = yoneda.map (w ≫ v) := by rw [← Category.assoc, hhsnd]
      refine ⟨Over.homMk (yoneda.map hh ≫ fU) hbase, hleft⟩
  -- W-level chart: the test object over `W` obtained from `w : W ⟶ V`, the pulled-back
  -- curve point, and the induced map to the representing space.
  let VoverW : Over T' := Over.mk (w ≫ v)
  let φW : Limits.pullback (yoneda.map (w ≫ v)) d ⟶ Limits.pullback R'.toBase (yoneda.map v) :=
    Limits.pullback.lift
      (Limits.pullback.snd (yoneda.map (w ≫ v)) d ≫ eR.inv)
      (Limits.pullback.fst (yoneda.map (w ≫ v)) d ≫ yoneda.map w)
      (by
        calc (Limits.pullback.snd (yoneda.map (w ≫ v)) d ≫ eR.inv) ≫ R'.toBase
            = Limits.pullback.snd (yoneda.map (w ≫ v)) d ≫
                (eR.inv ≫ (eR.hom ≫ d)) := by
              rw [← heR_base, Category.assoc]
          _ = Limits.pullback.snd (yoneda.map (w ≫ v)) d ≫ d := by
              rw [← Category.assoc (f := eR.inv) (g := eR.hom) (h := d),
                eR.inv_hom_id, Category.id_comp]
          _ = Limits.pullback.fst (yoneda.map (w ≫ v)) d ≫ yoneda.map (w ≫ v) :=
              Limits.pullback.condition.symm
          _ = (Limits.pullback.fst (yoneda.map (w ≫ v)) d ≫ yoneda.map w) ≫
                yoneda.map v := by
              rw [Category.assoc, ← Functor.map_comp])
  have hφW_fst : φW ≫ Limits.pullback.fst R'.toBase (yoneda.map v) =
      Limits.pullback.snd (yoneda.map (w ≫ v)) d ≫ eR.inv := Limits.pullback.lift_fst _ _ _
  have hφW_snd : φW ≫ Limits.pullback.snd R'.toBase (yoneda.map v) =
      Limits.pullback.fst (yoneda.map (w ≫ v)) d ≫ yoneda.map w := Limits.pullback.lift_snd _ _ _
  let kDW : Limits.pullback (yoneda.map (w ≫ v)) d ⟶ yoneda.obj Y := φW ≫ k
  have hkDW : kDW ≫ yoneda.map sY = (domains.obj VoverW).hom := by
    calc kDW ≫ yoneda.map sY
        = φW ≫ (k ≫ yoneda.map sY) := by
          rw [show kDW = φW ≫ k from rfl, ← Category.assoc]
      _ = φW ≫ (Limits.pullback.snd R'.toBase (yoneda.map v) ≫
            yoneda.map (v ≫ v')) := by rw [hk]
      _ = (φW ≫ Limits.pullback.snd R'.toBase (yoneda.map v)) ≫
            yoneda.map (v ≫ v') := by rw [Category.assoc]
      _ = (Limits.pullback.fst (yoneda.map (w ≫ v)) d ≫ yoneda.map w) ≫
            yoneda.map (v ≫ v') := by rw [hφW_snd]
      _ = Limits.pullback.fst (yoneda.map (w ≫ v)) d ≫
            yoneda.map (w ≫ (v ≫ v')) := by
          rw [Category.assoc, ← Functor.map_comp]
      _ = Limits.pullback.fst (yoneda.map (w ≫ v)) d ≫
            yoneda.map ((w ≫ v) ≫ v') := by rw [← Category.assoc w v v']
      _ = Limits.pullback.fst (yoneda.map (w ≫ v)) d ≫
            (yoneda.map (w ≫ v) ≫ yoneda.map v') := by
          rw [Functor.map_comp yoneda (w ≫ v) v']
      _ = (Limits.pullback.fst (yoneda.map (w ≫ v)) d ≫ yoneda.map (w ≫ v)) ≫
            yoneda.map v' := by rw [Category.assoc]
      _ = (Limits.pullback.snd (yoneda.map (w ≫ v)) d ≫ d) ≫ yoneda.map v' := by
          rw [Limits.pullback.condition]
      _ = Limits.pullback.snd (yoneda.map (w ≫ v)) d ≫ d ≫ yoneda.map g := by
          rw [Category.assoc, ← hg]
  let eKW : domains.obj VoverW ⟶ target := Over.homMk kDW hkDW
  let uWOver : VoverW ⟶ Vover := Over.homMk w rfl
  have htests_left : (tests.map uWOver).left = yoneda.map w := rfl
  have hL : (domains.map uWOver).left =
      Limits.pullback.lift
        (Limits.pullback.fst (yoneda.map (w ≫ v)) d ≫ yoneda.map w)
        (Limits.pullback.snd (yoneda.map (w ≫ v)) d)
        (by
          have hsub : (tests.obj Vover).hom = yoneda.map v := rfl
          rw [Category.assoc, hsub, ← Functor.map_comp]
          exact Limits.pullback.condition) := rfl
  have hLφ : (domains.map uWOver).left ≫ φ = φW := by
    rw [hL]
    apply Limits.pullback.hom_ext
    · calc ((domains.map uWOver).left ≫ φ) ≫ Limits.pullback.fst R'.toBase (yoneda.map v)
          = (domains.map uWOver).left ≫ (φ ≫ Limits.pullback.fst R'.toBase (yoneda.map v)) :=
            Category.assoc _ _ _
        _ = (domains.map uWOver).left ≫ (Limits.pullback.snd (yoneda.map v) d ≫ eR.inv) := by
            rw [hφ_fst]
        _ = ((domains.map uWOver).left ≫ Limits.pullback.snd (yoneda.map v) d) ≫ eR.inv :=
            (Category.assoc _ _ _).symm
        _ = (Limits.pullback.lift
              (Limits.pullback.fst (yoneda.map (w ≫ v)) d ≫ yoneda.map w)
              (Limits.pullback.snd (yoneda.map (w ≫ v)) d)
              (by
                rw [Category.assoc, ← Functor.map_comp]
                exact Limits.pullback.condition) ≫ Limits.pullback.snd (yoneda.map v) d) ≫ eR.inv :=
            congrArg (fun m => (m ≫ Limits.pullback.snd (yoneda.map v) d) ≫ eR.inv) hL
        _ = Limits.pullback.snd (yoneda.map (w ≫ v)) d ≫ eR.inv := by
            rw [Limits.pullback.lift_snd]
        _ = φW ≫ Limits.pullback.fst R'.toBase (yoneda.map v) := hφW_fst.symm
    · calc ((domains.map uWOver).left ≫ φ) ≫ Limits.pullback.snd R'.toBase (yoneda.map v)
          = (domains.map uWOver).left ≫ (φ ≫ Limits.pullback.snd R'.toBase (yoneda.map v)) :=
            Category.assoc _ _ _
        _ = (domains.map uWOver).left ≫ Limits.pullback.fst (yoneda.map v) d := by
            rw [hφ_snd]
        _ = (Limits.pullback.lift
              (Limits.pullback.fst (yoneda.map (w ≫ v)) d ≫ yoneda.map w)
              (Limits.pullback.snd (yoneda.map (w ≫ v)) d)
              (by
                rw [Category.assoc, ← Functor.map_comp]
                exact Limits.pullback.condition) ≫ Limits.pullback.fst (yoneda.map v) d) :=
            congrArg (fun m => m ≫ Limits.pullback.fst (yoneda.map v) d) hL
        _ = Limits.pullback.fst (yoneda.map (w ≫ v)) d ≫ yoneda.map w := by
            rw [Limits.pullback.lift_fst]
        _ = φW ≫ Limits.pullback.snd R'.toBase (yoneda.map v) := hφW_snd.symm
  have hpaste : domains.map uWOver ≫ eK = eKW := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left]
    show (domains.map uWOver).left ≫ (φ ≫ k) = φW ≫ k
    rw [← Category.assoc, hLφ]
  have hvHWElem : homRepresentation.inv.app (op VoverW) eKW =
      tests.map uWOver ≫ vHelem := by
    have hnat' : homRepresentation.inv.app (op VoverW) (domains.map uWOver ≫ eK) =
        tests.map uWOver ≫ vHelem :=
      NatTrans.naturality_apply homRepresentation.inv uWOver.op eK
    rw [hpaste] at hnat'
    exact hnat'
  have hvHW : (homRepresentation.inv.app (op VoverW) eKW).left = yoneda.map w ≫ vH := by
    rw [hvHWElem, Over.comp_left, htests_left]
  constructor
  · rintro ⟨a, η, hC⟩
    let c : CategoricalPullback (p.app ⟨op W⟩).toFunctor (h'.app ⟨op W⟩).toFunctor :=
      { fst := a, snd := ⟨⟨w ≫ v⟩⟩, iso := η }
    have hbase₀ : R.toBase.app (op W) (R.pointOf c) = w ≫ v := by
      have h := SpaceRep.toBase_pointOf R c
      have hc : c.snd = schemePt (w ≫ v) := by
        change (⟨⟨w ≫ v⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩) =
          schemePt (w ≫ v)
        exact (schemePt_eq_mk (w ≫ v)).symm
      rw [hc, objEquiv_schemePt] at h
      exact h
    have hmap : yonedaEquiv.symm (R.pointOf c) ≫ R.toBase = yoneda.map (w ≫ v) := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]
      exact hbase₀
    let x : (tests.obj (Over.mk (w ≫ v)) ⟶ Over.mk R.toBase) :=
      Over.homMk (yonedaEquiv.symm (R.pointOf c)) hmap
    let f : R.space.obj (op W) := x.left.app (op VoverW.left) (𝟙 VoverW.left)
    have hf : f = R.pointOf c := by
      show x.left.app (op VoverW.left) (𝟙 VoverW.left) = R.pointOf c
      change yonedaEquiv x.left = R.pointOf c
      rw [show x.left = yonedaEquiv.symm (R.pointOf c) from rfl]
      exact yonedaEquiv.apply_symm_apply _
    have hbase : R.toBase.app (op W) f = w ≫ v := by
      rw [hf]
      exact hbase₀
    obtain ⟨kW, uW, eW, hW, hformW⟩ := hpointClean VoverW x
    have hP1 : liftCurveMap (sY := sY) (S := S) (Y := Y) P p₀ mp iM iB p bCurve ib ip h'
        (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩)
        (w ≫ v) (R.objOf f) hW kW uW eW = φW ≫ k := by
      apply presheaf_ext_yoneda
      intro D ptC
      let l : D ⟶ W := (Limits.pullback.fst (yoneda.map (w ≫ v)) d).app (op D) ptC
      let s : Dcurve.space.left.obj.obj (op D) :=
        (Limits.pullback.snd (yoneda.map (w ≫ v)) d).app (op D) ptC
      let z' : R'.space.obj (op D) := eR.inv.app (op D) s
      have h_s_eq : eR.hom.app (op D) z' = s := by
        change eR.hom.app (op D) (eR.inv.app (op D) s) = s
        exact congrArg (fun η => η.app (op D) s) eR.inv_hom_id
      have hwv : l ≫ (w ≫ v) = d.app (op D) s := by
        have hcond := congrArg (fun η => η.app (op D) ptC)
          (Limits.pullback.condition (f := yoneda.map (w ≫ v)) (g := d))
        have hleft : ((Limits.pullback.fst (yoneda.map (w ≫ v)) d ≫
            yoneda.map (w ≫ v)).app (op D)) ptC = l ≫ (w ≫ v) := by
          simp [l]
        have hright : ((Limits.pullback.snd (yoneda.map (w ≫ v)) d ≫ d).app (op D)) ptC =
            d.app (op D) s := rfl
        exact hleft.symm.trans (hcond.trans hright)
      have hRbase : R'.toBase.app (op D) z' = l ≫ (w ≫ v) := by
        have h := congrArg (fun η => η.app (op D) z') heR_base
        rw [NatTrans.comp_app_apply, h_s_eq, ← hwv] at h
        exact h.symm
      have hz' : ((R'.equiv (op D)).obj (ULift.up (Discrete.mk z'))).snd =
          (ULift.up (Discrete.mk (l ≫ w ≫ v)) :
            (schemeStack T').toSchPseudofunctor.obj ⟨op D⟩) := by
        have h := SpaceRep.objOf_snd R' z'
        rw [hRbase, ← Category.assoc] at h
        exact h.trans (schemePt_eq_mk (l ≫ w ≫ v))
      have hsnd' : (Limits.pullback.snd R'.toBase (yoneda.map v)).app (op D)
          (φW.app (op D) ptC) = l ≫ w := by
        have h := congrArg (fun η => η.app (op D) ptC) hφW_snd
        simpa [NatTrans.comp_app_apply] using h
      have hfst' : (Limits.pullback.fst R'.toBase (yoneda.map v)).app (op D)
          (φW.app (op D) ptC) = z' := by
        have h := congrArg (fun η => η.app (op D) ptC) hφW_fst
        simpa [NatTrans.comp_app_apply] using h
      have ezM : R.objOf f ≅
          ({ fst := a,
             snd := (⟨⟨w ≫ v⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩),
             iso := η } :
            CategoricalPullback (p.app ⟨op W⟩).toFunctor (h'.app ⟨op W⟩).toFunctor) := by
        have h0 : R.objOf f ≅ R.objOf (R.pointOf c) := by
          rw [hf]
        exact h0.trans (Classical.choice (R.objOf_pointOf_iso c))
      have hYptCall := hYpt W (w ≫ v) a η (R.objOf f) ezM hW kW uW eW
        D l z' (by simpa [Category.assoc] using hz') ptC
        (hpt_fst := rfl) (hpt_snd := h_s_eq.symm)
      have hCcall := hC D l z' (by simpa [Category.assoc] using hz')
        (φW.app (op D) ptC) hsnd' hfst'
      calc (liftCurveMap (sY := sY) (S := S) (Y := Y) P p₀ mp iM iB p bCurve ib ip h'
            (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩)
            (w ≫ v) (R.objOf f) hW kW uW eW).app (op D) ptC
          = (Ypt W (w ≫ v) a η D l z'
              (by simpa [Category.assoc] using hz')).down.as := hYptCall.symm
        _ = k.app (op D) (φW.app (op D) ptC) := hCcall
        _ = (φW ≫ k).app (op D) ptC := rfl
    have hleft : (homRepresentation.hom.app (op VoverW) (x ≫ Over.homMk j hj)).left =
        φW ≫ k := hformW.trans hP1
    have hhom : homRepresentation.hom.app (op VoverW) (x ≫ Over.homMk j hj) = eKW := by
      apply Over.OverMorphism.ext
      rw [hleft]
      rfl
    have h : (homRepresentation.app (op VoverW)).inv
        ((homRepresentation.app (op VoverW)).hom (x ≫ Over.homMk j hj)) =
        x ≫ Over.homMk j hj :=
      Iso.hom_inv_id_apply (homRepresentation.app (op VoverW))
        (show (tests.op ⋙ yoneda.obj H).obj (op VoverW) from x ≫ Over.homMk j hj)
    have h' : (homRepresentation.app (op VoverW)).inv eKW = x ≫ Over.homMk j hj := by
      have hh := congrArg (fun m => (homRepresentation.app (op VoverW)).inv m) hhom
      exact hh.symm.trans h
    have h'' : homRepresentation.inv.app (op VoverW) eKW = x ≫ Over.homMk j hj := h'
    have hyl : (x ≫ Over.homMk j hj).left = yoneda.map w ≫ vH := by
      rw [← h'']
      exact hvHW
    rw [Over.comp_left] at hyl
    have hyl' : x.left ≫ j = yoneda.map w ≫ vH := hyl
    exact hfactor_iff.mp ⟨x, hyl'⟩
  · intro hfact
    obtain ⟨x, hx⟩ := hfactor_iff.mpr hfact
    let f : R.space.obj (op W) := x.left.app (op W) (𝟙 W)
    have hxw : x.left ≫ R.toBase = yoneda.map (w ≫ v) := Over.w x
    have hbase : R.toBase.app (op W) f = w ≫ v := by
      have h := congrArg yonedaEquiv hxw
      rw [yonedaEquiv_comp, yonedaEquiv_apply, yonedaEquiv_yoneda_map] at h
      exact h
    have hzX : (R.objOf f).snd = ⟨⟨w ≫ v⟩⟩ := by
      have h := SpaceRep.objOf_snd R f
      rw [hbase] at h
      exact h.trans (schemePt_eq_mk (w ≫ v))
    obtain ⟨kW, uW, eW, hW, hformW⟩ := hpointClean VoverW x
    refine ⟨(R.objOf f).fst,
      (R.objOf f).iso ≪≫ (h'.app ⟨op W⟩).toFunctor.mapIso (eqToIso hzX),
      fun D dW z hz pt hsnd hfst => ?_⟩
    let η' : (p.app ⟨op W⟩).toFunctor.obj (R.objOf f).fst ≅
        (h'.app ⟨op W⟩).toFunctor.obj ⟨⟨w ≫ v⟩⟩ :=
      (R.objOf f).iso ≪≫ (h'.app ⟨op W⟩).toFunctor.mapIso (eqToIso hzX)
    have hw : (p.app ⟨op W⟩).toFunctor.map (Iso.refl (R.objOf f).fst).hom ≫ η'.hom =
        (R.objOf f).iso.hom ≫ (h'.app ⟨op W⟩).toFunctor.map (eqToIso hzX).hom := by
      show (p.app ⟨op W⟩).toFunctor.map (𝟙 _) ≫ η'.hom =
          (R.objOf f).iso.hom ≫ (h'.app ⟨op W⟩).toFunctor.map (eqToIso hzX).hom
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.trans_hom,
        CategoryTheory.Functor.mapIso_hom]
    have hcp : R'.toBase.app (op D) z = (dW ≫ w) ≫ v := by
      have h := congrArg (fun η => η.app (op D) pt)
        (Limits.pullback.condition (f := R'.toBase) (g := yoneda.map v))
      simpa [NatTrans.comp_app_apply, hsnd, hfst] using h
    have hcond : (yoneda.map (w ≫ v)).app (op D) dW =
        d.app (op D) (eR.hom.app (op D) z) := by
      have hRbase : (eR.hom ≫ d).app (op D) z = R'.toBase.app (op D) z :=
        congrArg (fun η => η.app (op D) z) heR_base
      calc (yoneda.map (w ≫ v)).app (op D) dW = dW ≫ (w ≫ v) := by simp
        _ = (dW ≫ w) ≫ v := by rw [Category.assoc]
        _ = R'.toBase.app (op D) z := hcp.symm
        _ = (eR.hom ≫ d).app (op D) z := hRbase.symm
        _ = d.app (op D) (eR.hom.app (op D) z) :=
            NatTrans.comp_app_apply eR.hom d (op D) z
    let ptD : (Limits.pullback (yoneda.map (w ≫ v)) d).obj (op D) :=
      (Limits.pullbackObjIso (yoneda.map (w ≫ v)) d (op D)).inv
        ((Types.pullbackIsoPullback (f := (yoneda.map (w ≫ v)).app (op D))
            (g := d.app (op D))).inv
          ⟨(dW, eR.hom.app (op D) z), hcond⟩)
    have hpt_iso : (Limits.pullbackObjIso (yoneda.map (w ≫ v)) d (op D)).hom ptD =
        (Types.pullbackIsoPullback (f := (yoneda.map (w ≫ v)).app (op D))
            (g := d.app (op D))).inv
          ⟨(dW, eR.hom.app (op D) z), hcond⟩ := by
      show (Limits.pullbackObjIso (yoneda.map (w ≫ v)) d (op D)).hom
          ((Limits.pullbackObjIso (yoneda.map (w ≫ v)) d (op D)).inv
            ((Types.pullbackIsoPullback (f := (yoneda.map (w ≫ v)).app (op D))
                (g := d.app (op D))).inv
              ⟨(dW, eR.hom.app (op D) z), hcond⟩)) = _
      exact Iso.inv_hom_id_apply _ _
    have hpt_fst : (Limits.pullback.fst (yoneda.map (w ≫ v)) d).app (op D) ptD = dW := by
      have hQ := congrArg (fun η => η ((Types.pullbackIsoPullback
          (f := (yoneda.map (w ≫ v)).app (op D)) (g := d.app (op D))).inv
        ⟨(dW, eR.hom.app (op D) z), hcond⟩))
        (Limits.pullbackObjIso_inv_comp_fst (yoneda.map (w ≫ v)) d (op D))
      rw [CategoryTheory.ConcreteCategory.comp_apply] at hQ
      have hQ' : (Limits.pullback.fst (yoneda.map (w ≫ v)) d).app (op D) ptD =
          Limits.pullback.fst ((yoneda.map (w ≫ v)).app (op D)) (d.app (op D))
            ((Types.pullbackIsoPullback (f := (yoneda.map (w ≫ v)).app (op D))
                (g := d.app (op D))).inv ⟨(dW, eR.hom.app (op D) z), hcond⟩) := hQ
      rw [hQ']
      simp
    have hpt_snd : (Limits.pullback.snd (yoneda.map (w ≫ v)) d).app (op D) ptD =
        eR.hom.app (op D) z := by
      have hQ := congrArg (fun η => η ((Types.pullbackIsoPullback
          (f := (yoneda.map (w ≫ v)).app (op D)) (g := d.app (op D))).inv
        ⟨(dW, eR.hom.app (op D) z), hcond⟩))
        (Limits.pullbackObjIso_inv_comp_snd (yoneda.map (w ≫ v)) d (op D))
      rw [CategoryTheory.ConcreteCategory.comp_apply] at hQ
      have hQ' : (Limits.pullback.snd (yoneda.map (w ≫ v)) d).app (op D) ptD =
          Limits.pullback.snd ((yoneda.map (w ≫ v)).app (op D)) (d.app (op D))
            ((Types.pullbackIsoPullback (f := (yoneda.map (w ≫ v)).app (op D))
                (g := d.app (op D))).inv ⟨(dW, eR.hom.app (op D) z), hcond⟩) := hQ
      rw [hQ']
      simp
    have hYptW := hYpt W (w ≫ v) (R.objOf f).fst η' (R.objOf f)
      (CategoricalPullback.mkIso (Iso.refl _) (eqToIso hzX) hw)
      (hM_snd := hW) (kV := kW) (uV := uW) (eV := eW)
      D dW z (by simpa [Category.assoc] using hz) ptD hpt_fst hpt_snd
    have hy : x ≫ Over.homMk j hj = homRepresentation.inv.app (op VoverW) eKW := by
      apply Over.OverMorphism.ext
      rw [Over.comp_left]
      show x.left ≫ j = (homRepresentation.inv.app (op VoverW) eKW).left
      rw [hvHW]
      exact hx
    have hhom : homRepresentation.hom.app (op VoverW) (x ≫ Over.homMk j hj) = eKW := by
      rw [hy]
      exact Iso.inv_hom_id_apply (homRepresentation.app (op VoverW)) eKW
    have hleft : (homRepresentation.hom.app (op VoverW) (x ≫ Over.homMk j hj)).left =
        φW ≫ k := by
      rw [hhom]
      rfl
    have hpt_phi : φW.app (op D) ptD = pt := by
      have hleft1 : (Limits.pullback.fst R'.toBase (yoneda.map v)).app (op D)
          (φW.app (op D) ptD) = z := by
        have h := congrArg (fun η => η.app (op D) ptD) hφW_fst
        rw [CategoryTheory.NatTrans.comp_app_apply,
          CategoryTheory.NatTrans.comp_app_apply] at h
        have hpt_snd' : ConcreteCategory.hom
            ((Limits.pullback.snd (yoneda.map (w ≫ v)) d).app (op D)) ptD =
            eR.hom.app (op D) z := hpt_snd
        rw [hpt_snd'] at h
        have h2 : eR.inv.app (op D) (eR.hom.app (op D) z) = z := by
          have hh := congrArg (fun η => η.app (op D) z) (Iso.hom_inv_id eR)
          rw [CategoryTheory.NatTrans.comp_app_apply] at hh
          simp
        exact h.trans h2
      have hright1 : (Limits.pullback.snd R'.toBase (yoneda.map v)).app (op D)
          (φW.app (op D) ptD) = dW ≫ w := by
        have h := congrArg (fun η => η.app (op D) ptD) hφW_snd
        rw [CategoryTheory.NatTrans.comp_app_apply,
          CategoryTheory.NatTrans.comp_app_apply] at h
        have hpt_fst' : ConcreteCategory.hom
            ((Limits.pullback.fst (yoneda.map (w ≫ v)) d).app (op D)) ptD =
            dW := hpt_fst
        rw [hpt_fst'] at h
        exact h
      have hA : (pullback.fst (R'.toBase.app (op D)) ((yoneda.map v).app (op D)))
          ((Limits.pullbackObjIso R'.toBase (yoneda.map v) (op D)).hom
            (φW.app (op D) ptD)) = z := by
        have h1 := congrArg (fun η => η (φW.app (op D) ptD))
          (Limits.pullbackObjIso_hom_comp_fst R'.toBase (yoneda.map v) (op D))
        rw [CategoryTheory.comp_apply] at h1
        exact h1.trans hleft1
      have hB : (pullback.snd (R'.toBase.app (op D)) ((yoneda.map v).app (op D)))
          ((Limits.pullbackObjIso R'.toBase (yoneda.map v) (op D)).hom
            (φW.app (op D) ptD)) = dW ≫ w := by
        have h1 := congrArg (fun η => η (φW.app (op D) ptD))
          (Limits.pullbackObjIso_hom_comp_snd R'.toBase (yoneda.map v) (op D))
        rw [CategoryTheory.comp_apply] at h1
        exact h1.trans hright1
      have hA' : (pullback.fst (R'.toBase.app (op D)) ((yoneda.map v).app (op D)))
          ((Limits.pullbackObjIso R'.toBase (yoneda.map v) (op D)).hom pt) = z := by
        have h1 := congrArg (fun η => η pt)
          (Limits.pullbackObjIso_hom_comp_fst R'.toBase (yoneda.map v) (op D))
        rw [CategoryTheory.comp_apply] at h1
        exact h1.trans hfst
      have hB' : (pullback.snd (R'.toBase.app (op D)) ((yoneda.map v).app (op D)))
          ((Limits.pullbackObjIso R'.toBase (yoneda.map v) (op D)).hom pt) = dW ≫ w := by
        have h1 := congrArg (fun η => η pt)
          (Limits.pullbackObjIso_hom_comp_snd R'.toBase (yoneda.map v) (op D))
        rw [CategoryTheory.comp_apply] at h1
        exact h1.trans hsnd
      have hinj : Function.Injective ((Limits.pullbackObjIso R'.toBase (yoneda.map v) (op D)).hom) := by
        intro a b h
        have h1 := congrArg (fun f => (Limits.pullbackObjIso R'.toBase (yoneda.map v) (op D)).inv f) h
        simpa using h1
      exact hinj (PullbackCone.IsLimit.type_ext (pullbackIsPullback _ _)
        (hA.trans hA'.symm) (hB.trans hB'.symm))
    calc (Ypt W (w ≫ v) (R.objOf f).fst η' D dW z
            (by simpa [Category.assoc] using hz)).down.as
        = (liftCurveMap (sY := sY) (S := S) (Y := Y) P p₀ mp iM iB p bCurve ib ip h'
            (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩)
            (w ≫ v) (R.objOf f) hW kW uW eW).app (op D) ptD := hYptW
      _ = ((homRepresentation.hom.app (op VoverW)
            (x ≫ Over.homMk j hj)).left).app (op D) ptD :=
          (congrArg (fun m => m.app (op D) ptD) hformW).symm
      _ = (φW ≫ k).app (op D) ptD := congrArg (fun m => m.app (op D) ptD) hleft
      _ = k.app (op D) (φW.app (op D) ptD) := rfl
      _ = k.app (op D) pt := congrArg (fun e => k.app (op D) e) hpt_phi

end HodgeAtoms.Stack
