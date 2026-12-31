module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.polar_transition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_pullback_maps
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {S₀ : Scheme.{0}}

variable {Y : Over S₀} {H : InvertibleSheaf Y.left}
  {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S₀),
    letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
    HodgeAtoms.IsVeryAmple K (Limits.pullback Y.hom s)
      ((InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H)}
  {n d : ℕ} {hd : 3 ≤ 3 * d + n} {pol : StableMapPolarizationData Y H hH n d hd}


/-- Arrows of marked maps factor uniquely through a restriction to a subscheme when the maps on the bases factor. -/
theorem markedMapCurveMap_lift {x y z : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.hom n)}
    (f : x ⟶ z) (g : y ⟶ z) [Mono g.base.left] (l : x.base ⟶ y.base)
    (hl : l ≫ g.base = f.base) : ∃! k : x ⟶ y, k ≫ g = f := by
  obtain ⟨hb,hm,hf⟩ := markedMapCurveMap_cartesian f
  obtain ⟨pb,pm,pf⟩ := markedMapCurveMap_cartesian g
  have em : l.left ≫ g.base.left = f.base.left := congrArg Over.Hom.left hl
  have comm : markedMapCurveMap f ≫ z.fiber.of.obj.curve.toBase =
      (x.fiber.of.obj.curve.toBase ≫ l.left) ≫ g.base.left := by
    rw [Category.assoc, em, hb.w]
  let c := pb.lift _ _ comm
  have e : c ≫ markedMapCurveMap g = markedMapCurveMap f := pb.lift_fst _ _ _
  have ec : c ≫ y.fiber.of.obj.curve.toBase = x.fiber.of.obj.curve.toBase ≫ l.left :=
    pb.lift_snd _ _ _
  have hc := IsPullback.of_right (h₁₁ := c) (h₂₁ := l.left) (by rw [e,em]; exact hb) ec pb
  have : Mono (markedMapCurveMap g) := pb.mono_fst_of_mono inferInstance
  have : Mono g.base := Over.mono_of_mono_left g.base
  have mk : ∀ i, x.fiber.of.obj.curve.marking i ≫ c = l.left ≫ y.fiber.of.obj.curve.marking i := by
    intro i
    apply (cancel_mono (markedMapCurveMap g)).mp
    rw [Category.assoc, e, hm, Category.assoc, pm, ← Category.assoc, em]
  have mp : c ≫ y.fiber.of.obj.map ≫ pullback.fst _ _ = x.fiber.of.obj.map ≫ pullback.fst _ _ := by
    rw [← pf, ← Category.assoc, e, hf]
  obtain ⟨k,hk,ek⟩ := markedMapCurveMap_exists (a := x) (b := y) l c hc mk mp
  have h : k ≫ g = f := markedMapCurveMap_ext
    (show k.base ≫ g.base = f.base by rw [hk,hl]) (by rw [markedMapCurveMap_comp, ek, e])
  refine ⟨k,h,fun u hu => markedMapCurveMap_ext ?_ ?_⟩
  · exact (cancel_mono g.base).mp (congrArg (fun j : x ⟶ z => j.base) (hu.trans h.symm))
  · apply (cancel_mono (markedMapCurveMap g)).mp
    rw [← markedMapCurveMap_comp, ← markedMapCurveMap_comp, hu, h]

/-- Restricting a polarizing frame along two arrows of marked families agrees with restriction along their composite. -/
theorem polarFramePull_comp {x y z : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.hom n)} (f : x ⟶ y) (g : y ⟶ z)
    (I : Type) (φ : SheafOfModules.free (R := z.base.left.ringCatSheaf) I ⟶
      (Scheme.Modules.pushforward z.fiber.of.obj.curve.toBase).obj (pol.sheaf z.base z.fiber).obj) :
    (SheafOfModules.pullbackObjFreeIso (f ≫ g).base.left.toRingCatSheafHom I).inv ≫
      (Scheme.Modules.pullback (f ≫ g).base.left).map φ ≫ polarFrameTransition pol (f ≫ g) =
    (SheafOfModules.pullbackObjFreeIso f.base.left.toRingCatSheafHom I).inv ≫
      (Scheme.Modules.pullback f.base.left).map
        ((SheafOfModules.pullbackObjFreeIso g.base.left.toRingCatSheafHom I).inv ≫
          (Scheme.Modules.pullback g.base.left).map φ ≫ polarFrameTransition pol g) ≫
        polarFrameTransition pol f := by
  rw [← Category.assoc]
  erw [freeIso_inv_comp_pullback_map f.base.left g.base.left I _ φ]
  simp only [Functor.map_comp, Category.assoc]
  erw [polarFrameTransition_comp pol f g]

end HodgeAtoms.Stack
