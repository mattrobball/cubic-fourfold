module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.polar_transition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.polar_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.polar_lift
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

/-- A restriction of the universal family along a monomorphism still classifies all frames whose classifying maps factor through that monomorphism. -/
theorem polarFrameRestriction {y : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.hom n)}
    (g : y ⟶ (⟨D.P,D.u_univ⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.hom n))) [Mono g.base.left]
    [IsIso (polarFrameTransition pol g)] :
    ∃ φ : SheafOfModules.free (R := y.base.left.ringCatSheaf) (ULift.{0} (Fin (3 * d + n - 1))) ≅
      (Scheme.Modules.pushforward y.fiber.of.obj.curve.toBase).obj (pol.sheaf y.base y.fiber).obj,
    ∀ (x : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.hom n))
    (hs : PrestableMap.IsStableMap x.fiber.of.obj)
    (hdeg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ x.base.left),
      let C := Limits.pullback x.fiber.of.obj.curve.toBase s
      let p := Limits.pullback.fst x.fiber.of.obj.curve.toBase s
      letI : C.Over (Spec (.of K)) := ⟨Limits.pullback.snd x.fiber.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (p ≫ (x.fiber.of.obj.map ≫ pullback.fst _ _))).obj H) = (d : ℤ))
    (ψ : SheafOfModules.free (R := x.base.left.ringCatSheaf) (ULift.{0} (Fin (3 * d + n - 1))) ≅
      (Scheme.Modules.pushforward x.fiber.of.obj.curve.toBase).obj (pol.sheaf x.base x.fiber).obj)
    (_ : ∀ f : x ⟶ (⟨D.P,D.u_univ⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.hom n)), ∃ l : x.base ⟶ y.base, l ≫ g.base = f.base),
    ∃! k : x ⟶ y, (SheafOfModules.pullbackObjFreeIso k.base.left.toRingCatSheafHom
        (ULift.{0} (Fin (3 * d + n - 1)))).inv ≫
      (Scheme.Modules.pullback k.base.left).map φ.hom ≫ polarFrameTransition pol k = ψ.hom := by
  let I := ULift.{0} (Fin (3 * d + n - 1))
  let φ := (SheafOfModules.pullbackObjFreeIso g.base.left.toRingCatSheafHom I).symm ≪≫
    (Scheme.Modules.pullback g.base.left).mapIso D.frame_univ ≪≫ asIso (polarFrameTransition pol g)
  refine ⟨φ, ?_⟩
  intro x hs hdeg ψ hfac
  obtain ⟨f,hf,hu⟩ := polarFrameClassifies D x hs hdeg ψ
  obtain ⟨l,hl⟩ := hfac f
  obtain ⟨k,hk,huk⟩ := markedMapCurveMap_lift f g l hl
  refine ⟨k, ?_, fun k' h => huk k' (hu _ ?_)⟩
  · exact (polarFramePull_comp (pol := pol) k g I D.frame_univ.hom).symm.trans (by rw [hk]; exact hf)
  · exact (polarFramePull_comp (pol := pol) k' g I D.frame_univ.hom).trans h

end HodgeAtoms.Stack
