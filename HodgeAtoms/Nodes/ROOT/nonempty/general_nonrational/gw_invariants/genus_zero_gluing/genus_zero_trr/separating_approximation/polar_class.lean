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

variable (D : FineModuliSchemeOfFramedStableMapsData Y H hH n d hd pol)

/-- Pullback of the universal frame along a total-category arrow equals the tautological frame transported along the induced fibre isomorphism. -/
theorem polarFrameComparison {x : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.hom n)}
    (f : x ⟶ (⟨D.P, D.u_univ⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.hom n)))
    (g : D.pullbackObj x.base f.base ⟶ x.fiber)
    (hg : markedMapCurveMap f = g.iso.inv.hom.curve.hom ≫ D.pullbackCurveHom x.base f.base) :
    (SheafOfModules.pullbackObjFreeIso f.base.left.toRingCatSheafHom
        (ULift.{0} (Fin (3 * d + n - 1)))).inv ≫
      (Scheme.Modules.pullback f.base.left).map D.frame_univ.hom ≫ polarFrameTransition pol f =
      (D.pullbackFrame x.base f.base ≪≫ markedTransport pol x.base _ x.fiber g).hom := by
  obtain ⟨hb,hm,hf⟩ := markedMapCurveMap_cartesian f
  have h₁ := markedTransport_post pol f.base (D.pullbackObj x.base f.base) x.fiber D.u_univ g
    (D.pullbackCurveHom _ _) (D.pullbackCurve_isPullback _ _) (D.pullbackCurve_markings _ _)
    (D.pullbackCurve_f _ _) _ hg hb hm hf
  have h₂ := frame_eq_of_compat pol f.base (D.pullbackObj x.base f.base) D.u_univ
    (D.pullbackCurveHom _ _) (D.pullbackCurve_isPullback _ _) (D.pullbackCurve_markings _ _)
    (D.pullbackCurve_f _ _) (ULift.{0} (Fin (3 * d + n - 1))) D.frame_univ.hom
    (D.pullbackFrame _ _).hom (fun i => D.pullbackFrame_compat _ _ i.down)
  rw [polarFrameTransition_eq, Iso.trans_hom, h₂, Category.assoc, Category.assoc]
  exact congrArg (fun k => (SheafOfModules.pullbackObjFreeIso f.base.left.toRingCatSheafHom
      (ULift.{0} (Fin (3 * d + n - 1)))).inv ≫
    (Scheme.Modules.pullback f.base.left).map D.frame_univ.hom ≫ k) h₁.symm

/-- A frame on a stable marked map of the given degree determines a unique arrow of families to the universal framed map. -/
theorem polarFrameClassifies (x : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.hom n))
    (hs : PrestableMap.IsStableMap x.fiber.of.obj)
    (hdeg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ x.base.left),
      let C := Limits.pullback x.fiber.of.obj.curve.toBase s
      let p := Limits.pullback.fst x.fiber.of.obj.curve.toBase s
      letI : C.Over (Spec (.of K)) := ⟨Limits.pullback.snd x.fiber.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (p ≫ (x.fiber.of.obj.map ≫ pullback.fst _ _))).obj H) = (d : ℤ))
    (ψ : SheafOfModules.free (R := x.base.left.ringCatSheaf) (ULift.{0} (Fin (3 * d + n - 1))) ≅
      (Scheme.Modules.pushforward x.fiber.of.obj.curve.toBase).obj (pol.sheaf x.base x.fiber).obj) :
    ∃! f : x ⟶ (⟨D.P, D.u_univ⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.hom n)),
      (SheafOfModules.pullbackObjFreeIso f.base.left.toRingCatSheafHom
        (ULift.{0} (Fin (3 * d + n - 1)))).inv ≫
      (Scheme.Modules.pullback f.base.left).map D.frame_univ.hom ≫ polarFrameTransition pol f = ψ.hom := by
  obtain ⟨a, ⟨g, hg⟩, hu⟩ := framedModuli_existsUnique D x.base x.fiber hs hdeg ψ
  let c := g.iso.inv.hom.curve.hom ≫ D.pullbackCurveHom x.base a
  obtain ⟨hb,hm,hf,-⟩ := markedMapHom_cartesian g
  have pb : IsPullback c x.fiber.of.obj.curve.toBase D.u_univ.of.obj.curve.toBase a.left := by
    simpa only [Over.id_left, Category.id_comp] using hb.paste_horiz (D.pullbackCurve_isPullback _ _)
  have mk : ∀ i, x.fiber.of.obj.curve.marking i ≫ c = a.left ≫ D.u_univ.of.obj.curve.marking i := by
    intro i
    dsimp only [c]
    rw [← Category.assoc, hm, Over.id_left, Category.id_comp,
      D.pullbackCurve_markings]
  have mp : c ≫ D.u_univ.of.obj.map ≫ pullback.fst _ _ = x.fiber.of.obj.map ≫ pullback.fst _ _ := by
    dsimp only [c]
    rw [Category.assoc, D.pullbackCurve_f, hf]
  obtain ⟨⟨b,u⟩,he,hec⟩ := markedMapCurveMap_exists (a := x)
    (b := (⟨D.P,D.u_univ⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.hom n))) a c pb mk mp
  change b = a at he
  subst b
  refine ⟨⟨a,u⟩, (polarFrameComparison D _ g hec).trans (congrArg Iso.hom hg), ?_⟩
  intro f h
  obtain ⟨hb',hm',hf'⟩ := markedMapCurveMap_cartesian f
  obtain ⟨k,hk⟩ := markedMapHom_of_cartesian (Y := Y) f.base (D.pullbackObj _ f.base)
    x.fiber D.u_univ (D.pullbackCurveHom _ _) (D.pullbackCurve_isPullback _ _)
    (D.pullbackCurve_markings _ _) (D.pullbackCurve_f _ _) _ hb' hm' hf'
  have hk' := Iso.ext ((polarFrameComparison D f k hk.symm).symm.trans h)
  have ea := hu f.base ⟨k,hk'⟩
  apply markedMapCurveMap_ext ea
  obtain ⟨b,v⟩ := f
  change b = a at ea
  subst b
  have eg := framedModuli_hom_ext D x.base x.fiber hs hdeg a k g (hk'.trans hg.symm)
  subst k
  exact hk.symm.trans hec.symm

end HodgeAtoms.Stack
