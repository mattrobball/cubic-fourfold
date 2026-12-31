module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.common_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.polar_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_base_change
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

open HodgeAtoms.HilbertGraph
local notation "CSch" => Over S₀

open FiniteLocallyFreeSheaf in
/-- A vector bundle trivialized on a scheme open cover by the same finite free module has constant rank. -/
theorem polarFrameRank {S : Scheme.{0}} (M : S.Modules) (r : ℕ)
    (h : ∃ (𝒰 : Scheme.OpenCover.{0} S), ∀ i : 𝒰.I₀,
      Nonempty ((Scheme.Modules.pullback (𝒰.f i)).obj M ≅
        SheafOfModules.free (R := (𝒰.X i).ringCatSheaf) (ULift.{0} (Fin r)))) :
    ∃ hM : Scheme.Modules.isFiniteLocallyFree S M,
      ∀ x : S, (show FiniteLocallyFreeSheaf S from ⟨M,hM⟩).rank x = r := by
  obtain ⟨𝒰,h𝒰⟩ := h
  have hM := (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover M).mpr
    ⟨𝒰, fun i => ⟨ULift.{0} (Fin r), inferInstance, h𝒰 i⟩⟩
  let E : FiniteLocallyFreeSheaf S := ⟨M,hM⟩
  refine ⟨hM, ?_⟩
  intro x
  obtain ⟨y,hy⟩ := 𝒰.covers x
  let i := 𝒰.idx x
  let I := ULift.{0} (Fin r)
  obtain ⟨e⟩ := h𝒰 i
  have iso : ((FiniteLocallyFreeSheaf.pullback (𝒰.f i)).obj E).obj ≅
      (FiniteLocallyFreeSheaf.free (𝒰.X i) I).obj :=
    eqToIso (pullback_obj_obj _ _) ≪≫ e ≪≫ (eqToIso (free_obj _ I)).symm
  change E.rank x = r
  exact (congrArg E.rank hy.symm).trans ((rank_pullback_apply (𝒰.f i) E y).symm.trans
    ((congrArg (fun q : LocallyConstant (𝒰.X i) ℕ => q y) (rank_eq_of_iso iso)).trans
      ((rank_free_apply I y).trans (by simp [I]))))

/-- The polarizing transition to any pullback of a stable family of the chosen numerical degree is invertible. -/
theorem polarFrameIso (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    (j : Y.over ⟶ (standardProjectiveO1 N).1) [AlgebraicGeometry.IsClosedImmersion j.left]
    (n d : ℕ) (hd : 3 ≤ 3 * d + n)
    {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of ℂ)),
      letI : (Limits.pullback Y.over.hom s).Over (Spec (.of K)) :=
        ⟨Limits.pullback.snd Y.over.hom s⟩
      HodgeAtoms.IsVeryAmple K (Limits.pullback Y.over.hom s)
        ((InvertibleSheaf.pullback (Limits.pullback.fst Y.over.hom s)).obj
          ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2))}
    (pol : StableMapPolarizationData Y.over
      ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hH n d hd)
    (hpol : ∀ (S : Over (Spec (.of ℂ))) (v : MarkedMapObject Y.over.hom S.hom n),
      pol.sheaf S v = HodgeAtoms.stableMapPolarization v.of.obj.curve
        (v.of.obj.map ≫ pullback.fst _ _)
        ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2))
    {x y : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.structureMap n)} (f : x ⟶ y)
    (hs : PrestableMap.IsStableMap y.fiber.of.obj)
    (hdeg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ y.base.left),
      let C := Limits.pullback y.fiber.of.obj.curve.toBase s
      let p := Limits.pullback.fst y.fiber.of.obj.curve.toBase s
      letI : C.Over (Spec (.of K)) := ⟨Limits.pullback.snd y.fiber.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (p ≫ (y.fiber.of.obj.map ≫ pullback.fst _ _))).obj ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)) = (d : ℤ)) :
    IsIso (polarFrameTransition pol f) := by
  rw [polarFrameTransition_eq]
  exact isIso_polBaseChange Y N j n d hd pol hpol f.base x.fiber y.fiber hs hdeg _
    (markedMapCurveMap_cartesian f).1 (markedMapCurveMap_cartesian f).2.1
    (markedMapCurveMap_cartesian f).2.2

end HodgeAtoms.Stack
