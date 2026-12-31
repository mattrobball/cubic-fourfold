module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.curve_iso
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- A prestable map to the pullback of an identity target is the constant map on its curve
through the canonical section of the target. -/
theorem prestableMap_idTarget_eq_const {S T : Scheme.{u}} {r : ℕ} (g : T ⟶ S)
    (F : PrestableMap (pullback.snd (𝟙 S) g) r) :
    F = PrestableMap.const F.curve (pullback.lift g (𝟙 T) (by simp))
      (pullback.lift_snd g (𝟙 T) (by simp)) := by
  have hmap : F.map = F.curve.toBase ≫ pullback.lift g (𝟙 T) (by simp) := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      conv_lhs => rw [← Category.comp_id (pullback.fst (𝟙 S) g)]
      rw [pullback.condition, ← Category.assoc, F.w]
    · simp only [Category.assoc, pullback.lift_snd]
      exact F.w
  cases F with
  | mk curve map w =>
    simp only [PrestableMap.const_curve, PrestableMap.const_map]
    congr

/-- Base change of a universal stable marked curve: given a universal stable genus-zero
`r`-marked curve over a scheme `MZ` over `Z` locally of finite presentation over `Z`, its
pullback along any morphism `c : B ⟶ Z` is a universal stable genus-zero `r`-marked curve
over the fibre product `MZ ×_Z B`, locally of finite presentation over `B`, and both the map
of moduli schemes and the comparison of total curves are pullback squares respecting the
markings. -/
theorem universalStableMarkedCurve_baseChange {Z B : Scheme.{u}} (c : B ⟶ Z) {r : ℕ}
    (MZ : Over Z) [LocallyOfFinitePresentation MZ.hom]
    (UZ : universalStableMarkedCurve MZ r) :
    ∃ (M : Over B) (_ : LocallyOfFinitePresentation M.hom)
        (U : universalStableMarkedCurve M r) (p : M.left ⟶ MZ.left)
        (q : U.family.obj.of.obj.curve.total ⟶ UZ.family.obj.of.obj.curve.total),
      IsPullback p M.hom MZ.hom c ∧
      IsPullback q U.family.obj.of.obj.curve.toBase UZ.family.obj.of.obj.curve.toBase p ∧
      ∀ i, U.family.obj.of.obj.curve.marking i ≫ q =
        p ≫ UZ.family.obj.of.obj.curve.marking i := by
  let M : Over B := Over.mk (pullback.snd MZ.hom c)
  let p : M.left ⟶ MZ.left := pullback.fst MZ.hom c
  let FZ := UZ.family.obj.of.obj
  have hFZ : FZ.IsStableMap := stableMapObjectProperty_prop_iff.mp UZ.family.property
  let h : pullback (pullback.snd (𝟙 Z) MZ.hom) p ⟶ pullback (𝟙 B) M.hom :=
    pullback.lift (pullback.snd (pullback.snd (𝟙 Z) MZ.hom) p ≫ M.hom)
      (pullback.snd (pullback.snd (𝟙 Z) MZ.hom) p) (by simp)
  let hh : h ≫ pullback.snd (𝟙 B) M.hom = pullback.snd (pullback.snd (𝟙 Z) MZ.hom) p :=
    pullback.lift_snd _ _ _
  haveI : IsIso (pullback.snd (𝟙 B) M.hom) := inferInstance
  haveI : IsIso (pullback.snd (pullback.snd (𝟙 Z) MZ.hom) p) := inferInstance
  have hh_eq : h = pullback.snd (pullback.snd (𝟙 Z) MZ.hom) p ≫
      inv (pullback.snd (𝟙 B) M.hom) := by
    apply pullback.hom_ext
    · have hf : h ≫ pullback.fst (𝟙 B) M.hom =
          pullback.snd (pullback.snd (𝟙 Z) MZ.hom) p ≫ M.hom := pullback.lift_fst _ _ _
      rw [hf, Category.assoc,
        show pullback.fst (𝟙 B) M.hom = pullback.snd (𝟙 B) M.hom ≫ M.hom from by
          rw [← pullback.condition, Category.comp_id]]
      simp only [← Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    · rw [hh, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  haveI : IsIso h := by rw [hh_eq]; infer_instance
  let FU := (FZ.pullback p).postcomp h hh
  have hFU : FU.IsStableMap :=
    (PrestableMap.isStableMap_postcomp_iff _ h hh).mpr (hFZ.pullback p)
  have hgenus : GenusZero FU.curve.toBase :=
    GenusZero.of_isPullback (IsPullback.of_hasPullback FZ.curve.toBase p)
      UZ.family.obj.of.property
  let U : universalStableMarkedCurve M r :=
    { family := ⟨⟨⟨FU, hgenus⟩⟩, hFU⟩
      existsUnique_classifyingMap := fun T v => by
        let TZ : Over Z := Over.mk (T.hom ≫ c)
        let σZ : T.left ⟶ pullback (𝟙 Z) TZ.hom :=
          pullback.lift (T.hom ≫ c) (𝟙 T.left) (by simp [TZ])
        have hvB := prestableMap_idTarget_eq_const T.hom v.obj.of.obj
        have hv0 : v.obj.of.obj.IsStableMap :=
          stableMapObjectProperty_prop_iff.mp v.property
        have hvBstable := hvB ▸ hv0
        have hvZstable : (PrestableMap.const v.obj.of.obj.curve σZ
            (pullback.lift_snd (T.hom ≫ c) (𝟙 T.left) (by simp [TZ]))).IsStableMap := by
          rw [PrestableMap.isStableMap_const_iff]
          exact (PrestableMap.isStableMap_const_iff _ _ _).mp hvBstable
        let vZ : (stableMapSlicePseudofunctor (𝟙 Z) r).obj ⟨op TZ⟩ :=
          ⟨⟨⟨PrestableMap.const v.obj.of.obj.curve σZ
            (pullback.lift_snd (T.hom ≫ c) (𝟙 T.left) (by simp [TZ])), v.obj.of.property⟩⟩, hvZstable⟩
        obtain ⟨a0, ⟨isoZ⟩, ha0uniq⟩ := UZ.existsUnique_classifyingMap TZ vZ
        let b : T ⟶ M := Over.homMk
          (pullback.lift a0.left T.hom (Over.w a0)) (pullback.lift_snd _ _ _)
        have hb_p : b.left ≫ p = a0.left := pullback.lift_fst _ _ _
        have hb_hom : b.left ≫ M.hom = T.hom := pullback.lift_snd _ _ _
        refine ⟨b, ⟨?_⟩, ?_⟩
        · let ecurve1 : v.obj.of.obj.curve ≅ FZ.curve.pullback a0.left :=
            prestableCurveIsoOfIso ((ObjectProperty.ι _).mapIso isoZ.hom.hom.iso)
          let ecurve : v.obj.of.obj.curve ≅
              ((FU.pullback b.left).postcomp (r := pullback.snd (𝟙 B) T.hom)
                (pullback.map (pullback.snd (𝟙 B) M.hom) b.left (𝟙 B) T.hom
                  (pullback.fst (𝟙 B) M.hom) (𝟙 T.left) M.hom (by rw [pullback.condition])
                  ((Over.w b).trans (Category.id_comp _).symm)) (by simp only [pullback.map, pullback.lift_snd, Category.comp_id])).curve :=
            ecurve1 ≪≫ eqToIso (congrArg FZ.curve.pullback hb_p.symm) ≪≫
              (PointedPrestableFamily.pullbackCompIso FZ.curve p b.left).symm
          have hobj : (((stableMapSlicePseudofunctor (𝟙 B) r).map b.op.toLoc).toFunctor.obj
                ⟨⟨⟨FU, hgenus⟩⟩, hFU⟩).obj.of.obj =
              ((FU.pullback b.left).postcomp (r := pullback.snd (𝟙 B) T.hom)
                (pullback.map (pullback.snd (𝟙 B) M.hom) b.left (𝟙 B) T.hom
                  (pullback.fst (𝟙 B) M.hom) (𝟙 T.left) M.hom (by rw [pullback.condition])
                  ((Over.w b).trans (Category.id_comp _).symm)) (by simp only [pullback.map, pullback.lift_snd, Category.comp_id])) := by
            haveI := stableMapObjectProperty_isClosed (𝟙 B) r
            have e1 := congrArg (fun Y : MarkedMapObject (𝟙 B) T.hom r => Y.of.obj)
              (Pseudofunctor.ObjectProperty.map_obj_obj (stableMapObjectProperty (𝟙 B) r)
                b.op.toLoc ⟨⟨⟨FU, hgenus⟩⟩, hFU⟩)
            rw [markedMapSlicePseudofunctor_map_obj] at e1
            exact e1
          exact ObjectProperty.isoMk _
            (Core.isoMk (ObjectProperty.isoMk _ (hobj.symm ▸
              prestableMap_isoMk_of_mono ecurve)))
        · intro a ha
          obtain ⟨isoBa⟩ := ha
          let a0' : TZ ⟶ MZ := Over.homMk (a.left ≫ p) (by
            show (a.left ≫ p) ≫ MZ.hom = T.hom ≫ c
            rw [Category.assoc,
              show p ≫ MZ.hom = M.hom ≫ c from pullback.condition,
              ← Category.assoc, Over.w a])
          let ecurve : v.obj.of.obj.curve ≅
              ((FZ.pullback a0'.left).postcomp (r := pullback.snd (𝟙 Z) TZ.hom)
                (pullback.map (pullback.snd (𝟙 Z) MZ.hom) a0'.left (𝟙 Z) TZ.hom
                  (pullback.fst (𝟙 Z) MZ.hom) (𝟙 T.left) MZ.hom (by rw [pullback.condition])
                  ((Over.w a0').trans (Category.id_comp _).symm)) (by simp only [pullback.map, pullback.lift_snd]; exact Category.comp_id _)).curve :=
            prestableCurveIsoOfIso ((ObjectProperty.ι _).mapIso isoBa.hom.hom.iso) ≪≫
              (PointedPrestableFamily.pullbackCompIso FZ.curve p a.left)
          have hobjZ : ∀ (a0 : TZ ⟶ MZ),
              (((stableMapSlicePseudofunctor (𝟙 Z) r).map a0.op.toLoc).toFunctor.obj
                  UZ.family).obj.of.obj =
                ((FZ.pullback a0.left).postcomp
                  (pullback.map (pullback.snd (𝟙 Z) MZ.hom) a0.left (𝟙 Z) TZ.hom
                    (pullback.fst (𝟙 Z) MZ.hom) (𝟙 T.left) MZ.hom (by rw [pullback.condition])
                    ((Over.w a0).trans (Category.id_comp _).symm)) (by simp only [pullback.map, pullback.lift_snd]; exact Category.comp_id _)) := by
            intro a0
            haveI := stableMapObjectProperty_isClosed (𝟙 Z) r
            have e1 := congrArg (fun Y : MarkedMapObject (𝟙 Z) TZ.hom r => Y.of.obj)
              (Pseudofunctor.ObjectProperty.map_obj_obj (stableMapObjectProperty (𝟙 Z) r)
                a0.op.toLoc UZ.family)
            rw [markedMapSlicePseudofunctor_map_obj] at e1
            exact e1
          have isoZa : vZ ≅ ((stableMapSlicePseudofunctor (𝟙 Z) r).map a0'.op.toLoc).toFunctor.obj
              UZ.family :=
            ObjectProperty.isoMk _
              (Core.isoMk (ObjectProperty.isoMk _ ((hobjZ a0').symm ▸
                prestableMap_isoMk_of_mono ecurve)))
          have ha0eq : a0' = a0 := ha0uniq a0' ⟨isoZa⟩
          have hlp : a.left ≫ p = a0.left := congrArg (fun f : TZ ⟶ MZ => f.left) ha0eq
          have hleft : a.left = b.left := by
            apply pullback.hom_ext
            · show a.left ≫ p = b.left ≫ p
              rw [hlp, hb_p]
            · show a.left ≫ M.hom = b.left ≫ M.hom
              rw [Over.w a, hb_hom]
          calc a = Over.homMk a.left (Over.w a) := (Over.homMk_eta a (Over.w a)).symm
            _ = Over.homMk b.left (Over.w b) := by congr 1
            _ = b := Over.homMk_eta b (Over.w b)
      subsingleton_pullbackIso := fun T v a => ⟨fun e1 e2 => by
        let TZ : Over Z := Over.mk (T.hom ≫ c)
        let σZ : T.left ⟶ pullback (𝟙 Z) TZ.hom :=
          pullback.lift (T.hom ≫ c) (𝟙 T.left) (by simp [TZ])
        have hvB := prestableMap_idTarget_eq_const T.hom v.obj.of.obj
        have hv0 : v.obj.of.obj.IsStableMap :=
          stableMapObjectProperty_prop_iff.mp v.property
        have hvBstable := hvB ▸ hv0
        have hvZstable : (PrestableMap.const v.obj.of.obj.curve σZ
            (pullback.lift_snd (T.hom ≫ c) (𝟙 T.left) (by simp [TZ]))).IsStableMap := by
          rw [PrestableMap.isStableMap_const_iff]
          exact (PrestableMap.isStableMap_const_iff _ _ _).mp hvBstable
        let vZ : (stableMapSlicePseudofunctor (𝟙 Z) r).obj ⟨op TZ⟩ :=
          ⟨⟨⟨PrestableMap.const v.obj.of.obj.curve σZ
            (pullback.lift_snd (T.hom ≫ c) (𝟙 T.left) (by simp [TZ])), v.obj.of.property⟩⟩, hvZstable⟩
        let a0 : TZ ⟶ MZ := Over.homMk (a.left ≫ p) (by
          show (a.left ≫ p) ≫ MZ.hom = T.hom ≫ c
          rw [Category.assoc,
            show p ≫ MZ.hom = M.hom ≫ c from pullback.condition,
            ← Category.assoc, Over.w a])
        have hobjZ : (((stableMapSlicePseudofunctor (𝟙 Z) r).map a0.op.toLoc).toFunctor.obj
              UZ.family).obj.of.obj =
            ((FZ.pullback a0.left).postcomp
              (pullback.map (pullback.snd (𝟙 Z) MZ.hom) a0.left (𝟙 Z) TZ.hom
                (pullback.fst (𝟙 Z) MZ.hom) (𝟙 T.left) MZ.hom (by rw [pullback.condition])
                ((Over.w a0).trans (Category.id_comp _).symm)) (by simp only [pullback.map, pullback.lift_snd]; exact Category.comp_id _)) := by
          haveI := stableMapObjectProperty_isClosed (𝟙 Z) r
          have e1 := congrArg (fun Y : MarkedMapObject (𝟙 Z) TZ.hom r => Y.of.obj)
            (Pseudofunctor.ObjectProperty.map_obj_obj (stableMapObjectProperty (𝟙 Z) r)
              a0.op.toLoc UZ.family)
          rw [markedMapSlicePseudofunctor_map_obj] at e1
          exact e1
        have hobjB : (((stableMapSlicePseudofunctor (𝟙 B) r).map a.op.toLoc).toFunctor.obj
              ⟨⟨⟨FU, hgenus⟩⟩, hFU⟩).obj.of.obj =
            ((FU.pullback a.left).postcomp
              (pullback.map (pullback.snd (𝟙 B) M.hom) a.left (𝟙 B) T.hom
                (pullback.fst (𝟙 B) M.hom) (𝟙 T.left) M.hom (by rw [pullback.condition])
                ((Over.w a).trans (Category.id_comp _).symm)) (by simp only [pullback.map, pullback.lift_snd, Category.comp_id])) := by
          haveI := stableMapObjectProperty_isClosed (𝟙 B) r
          have e1 := congrArg (fun Y : MarkedMapObject (𝟙 B) T.hom r => Y.of.obj)
            (Pseudofunctor.ObjectProperty.map_obj_obj (stableMapObjectProperty (𝟙 B) r)
              a.op.toLoc ⟨⟨⟨FU, hgenus⟩⟩, hFU⟩)
          rw [markedMapSlicePseudofunctor_map_obj] at e1
          exact e1
        let ecurveZ : ∀ e : v ≅ ((stableMapSlicePseudofunctor (𝟙 B) r).map a.op.toLoc).toFunctor.obj
              ⟨⟨⟨FU, hgenus⟩⟩, hFU⟩, v.obj.of.obj.curve ≅
            (((FZ.pullback a0.left).postcomp (r := pullback.snd (𝟙 Z) TZ.hom)
              (pullback.map (pullback.snd (𝟙 Z) MZ.hom) a0.left (𝟙 Z) TZ.hom
                (pullback.fst (𝟙 Z) MZ.hom) (𝟙 T.left) MZ.hom (by rw [pullback.condition])
                ((Over.w a0).trans (Category.id_comp _).symm))
              (by simp only [pullback.map, pullback.lift_snd]; exact Category.comp_id _)).curve) :=
          fun e =>
            prestableCurveIsoOfIso ((ObjectProperty.ι _).mapIso e.hom.hom.iso) ≪≫
              eqToIso (congrArg PrestableMap.curve hobjB) ≪≫
              PointedPrestableFamily.pullbackCompIso FZ.curve p a.left
        let mkIsoZ : ∀ (e : v ≅ ((stableMapSlicePseudofunctor (𝟙 B) r).map a.op.toLoc).toFunctor.obj
            ⟨⟨⟨FU, hgenus⟩⟩, hFU⟩), vZ ≅ ((stableMapSlicePseudofunctor (𝟙 Z) r).map a0.op.toLoc).toFunctor.obj
            UZ.family := fun e =>
          ObjectProperty.isoMk _ (Core.isoMk (ObjectProperty.isoMk _
            (prestableMap_isoMk_of_mono (F := vZ.obj.of.obj) (ecurveZ e) ≪≫
              (eqToIso hobjZ).symm)))
        have hEq : mkIsoZ e1 = mkIsoZ e2 :=
          (UZ.subsingleton_pullbackIso TZ vZ a0).elim _ _
        have hcurve : ∀ e : v ≅ ((stableMapSlicePseudofunctor (𝟙 B) r).map a.op.toLoc).toFunctor.obj
              ⟨⟨⟨FU, hgenus⟩⟩, hFU⟩,
            (mkIsoZ e).hom.hom.iso.hom.hom.curve.hom =
              e.hom.hom.iso.hom.hom.curve.hom ≫
                (eqToIso (congrArg PrestableMap.curve hobjB)).hom.hom ≫
                (PointedPrestableFamily.pullbackCompIso FZ.curve p a.left).hom.hom ≫
                (eqToHom hobjZ.symm).curve.hom := fun e => by
          have step1 : (mkIsoZ e).hom.hom.iso.hom.hom.curve.hom =
              (prestableMap_isoMk_of_mono (F := vZ.obj.of.obj) (ecurveZ e)).hom.curve.hom ≫
                (eqToHom hobjZ.symm).curve.hom := rfl
          have step2 : (ecurveZ e).hom.hom =
              e.hom.hom.iso.hom.hom.curve.hom ≫
                (eqToIso (congrArg PrestableMap.curve hobjB)).hom.hom ≫
                (PointedPrestableFamily.pullbackCompIso FZ.curve p a.left).hom.hom :=
            (congrArg PointedPrestableFamily.Hom.hom
              (Iso.trans_hom (prestableCurveIsoOfIso ((ObjectProperty.ι _).mapIso e.hom.hom.iso) ≪≫
                eqToIso (congrArg PrestableMap.curve hobjB))
                (PointedPrestableFamily.pullbackCompIso FZ.curve p a.left))).trans
              (by rw [PointedPrestableFamily.comp_hom,
                    congrArg PointedPrestableFamily.Hom.hom
                      (Iso.trans_hom (prestableCurveIsoOfIso ((ObjectProperty.ι _).mapIso e.hom.hom.iso))
                        (eqToIso (congrArg PrestableMap.curve hobjB))),
                    PointedPrestableFamily.comp_hom, Category.assoc]) |>.trans
              (by rw [prestableCurveIsoOfIso_hom_hom, Functor.mapIso_hom,
                    ObjectProperty.ι_map])
          erw [step1, prestableMap_isoMk_of_mono_hom_curve (F := vZ.obj.of.obj) (ecurveZ e),
            step2, Category.assoc, Category.assoc]
        have hτ : e1.hom.hom.iso.hom.hom.curve.hom = e2.hom.hom.iso.hom.hom.curve.hom := by
          have hc := congrArg
            (fun φ : vZ ≅ ((stableMapSlicePseudofunctor (𝟙 Z) r).map a0.op.toLoc).toFunctor.obj
              UZ.family => φ.hom.hom.iso.hom.hom.curve.hom) hEq
          rw [hcurve e1, hcurve e2] at hc
          simp only [← Category.assoc] at hc
          exact (cancel_mono (eqToIso (congrArg PrestableMap.curve hobjB)).hom.hom).mp
            ((cancel_mono (PointedPrestableFamily.pullbackCompIso FZ.curve p a.left).hom.hom).mp
            ((cancel_mono (eqToHom hobjZ.symm).curve.hom).mp hc))
        exact stableMapSlice_iso_eq_of_curve_hom_eq e1 e2 hτ⟩ }
  refine ⟨M, ?_, U, p, ?_, ?_, ?_, ?_⟩
  · show LocallyOfFinitePresentation (pullback.snd MZ.hom c)
    infer_instance
  · exact pullback.fst FZ.curve.toBase p
  · exact IsPullback.of_hasPullback MZ.hom c
  · exact IsPullback.of_hasPullback FZ.curve.toBase p
  · intro i
    exact (FZ.curve.isPullback_pullback_marking p i).w

end HodgeAtoms.Stack
