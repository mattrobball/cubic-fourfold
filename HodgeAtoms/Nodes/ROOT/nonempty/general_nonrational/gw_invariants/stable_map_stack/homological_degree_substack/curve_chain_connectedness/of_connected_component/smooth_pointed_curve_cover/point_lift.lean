module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace HodgeAtoms.ConnectedCurveChain

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.smooth_pointed_curve_cover.point_lift"]
theorem finite_surjective_complex_point_lift
    {B D : Over (Spec (CommRingCat.of ℂ))} (ν : B ⟶ D)
    (h_finite : IsFinite ν.left)
    (h_surjective : Function.Surjective ν.left)
    (d : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ D) :
    ∃ p : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ B, p ≫ ν = d := by
  let y₀ : Spec (CommRingCat.of ℂ) := IsLocalRing.closedPoint ℂ
  obtain ⟨b, hb⟩ := h_surjective (d.left y₀)
  let F : Scheme := Limits.pullback ν.left d.left
  let : IsFinite ν.left := h_finite
  let : IsFinite (Limits.pullback.snd ν.left d.left) := inferInstance
  let : LocallyOfFiniteType (Limits.pullback.snd ν.left d.left) := inferInstance
  let : JacobsonSpace (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).left.carrier := by
    change JacobsonSpace (Spec (CommRingCat.of ℂ)).carrier
    infer_instance
  let : JacobsonSpace F.carrier :=
    LocallyOfFiniteType.jacobsonSpace (Limits.pullback.snd ν.left d.left)
  obtain ⟨z₀, _, _⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := ν.left) (g := d.left) b y₀ hb
  obtain ⟨z, hz⟩ := nonempty_inter_closedPoints
    (Z := (Set.univ : Set F.carrier)) ⟨z₀, Set.mem_univ _⟩ isOpen_univ.isLocallyClosed
  have hclosed : IsClosed ({z} : Set F.carrier) := hz.2
  let q := (pointEquivClosedPoint (Limits.pullback.snd ν.left d.left)).symm ⟨z, hclosed⟩
  refine ⟨Over.homMk (q.1 ≫ Limits.pullback.fst ν.left d.left) ?_, ?_⟩
  · change q.1 ≫ Limits.pullback.fst ν.left d.left ≫ B.hom = 𝟙 _
    calc
      q.1 ≫ Limits.pullback.fst ν.left d.left ≫ B.hom =
          q.1 ≫ Limits.pullback.fst ν.left d.left ≫ ν.left ≫ D.hom := by rw [← ν.w]
      _ = q.1 ≫ Limits.pullback.snd ν.left d.left ≫ d.left ≫ D.hom := by
        simpa only [Category.assoc] using
          congrArg (fun f => q.1 ≫ f ≫ D.hom) Limits.pullback.condition
      _ = 𝟙 _ := by
        calc
          q.1 ≫ Limits.pullback.snd ν.left d.left ≫ d.left ≫ D.hom =
              𝟙 _ ≫ d.left ≫ D.hom := congrArg (fun f => f ≫ d.left ≫ D.hom) q.2
          _ = 𝟙 _ := by simp [d.w]
  · apply Over.OverMorphism.ext
    change q.1 ≫ Limits.pullback.fst ν.left d.left ≫ ν.left = d.left
    calc
      q.1 ≫ Limits.pullback.fst ν.left d.left ≫ ν.left =
          q.1 ≫ Limits.pullback.snd ν.left d.left ≫ d.left := by
        simpa only [Category.assoc] using
          congrArg (fun f => q.1 ≫ f) Limits.pullback.condition
      _ = d.left := by simpa using congrArg (fun f => f ≫ d.left) q.2


end HodgeAtoms.ConnectedCurveChain

end
