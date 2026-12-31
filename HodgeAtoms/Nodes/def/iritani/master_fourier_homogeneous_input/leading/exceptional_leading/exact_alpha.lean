module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_map
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.push

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Coefficientwise lifting for loops: let `pZ`, `pX` be linear maps into the Borel cohomology of
`F` and `rZ`, `rT` linear maps out of it, with `rT ∘ pZ = 0`, such that every class killed by `rZ`
and `rT` is in the image of `pX`. A loop killed by `rT` which has the same image under `rZ` as
`pZ u` is the sum of `pZ u` and a loop in the image of `pX`. -/
private theorem borelLoopMap_exists_lift {F A B C : Type}
    [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    [TopologicalSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    [TopologicalSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    [TopologicalSpace C] [MulAction ℂˣ C] [ContinuousSMul ℂˣ C]
    (pX : BorelCohomologyRing A ℂ →ₗ[ℂ] BorelCohomologyRing F ℂ)
    (pZ : BorelCohomologyRing B ℂ →ₗ[ℂ] BorelCohomologyRing F ℂ)
    (rZ : BorelCohomologyRing F ℂ →ₗ[ℂ] BorelCohomologyRing B ℂ)
    (rT : BorelCohomologyRing F ℂ →ₗ[ℂ] BorelCohomologyRing C ℂ)
    (h0 : ∀ b, rT (pZ b) = 0)
    (hex : ∀ v, rZ v = 0 → rT v = 0 → ∃ a, v = pX a)
    (u : BorelLoopCohomologyRing B ℂ) (L : BorelLoopCohomologyRing F ℂ)
    (hZ : borelLoopMap rZ L = borelLoopMap rZ (borelLoopMap pZ u))
    (hT : borelLoopMap rT L = 0) :
    ∃ α : BorelLoopCohomologyRing A ℂ, L = borelLoopMap pZ u + borelLoopMap pX α := by
  have key : ∀ n : ℕ, ∃ a, L.coeff n - pZ (u.coeff n) = pX a := by
    intro n
    have hZc := congrArg (fun p => p.coeff n) hZ
    have hTc := congrArg (fun p => p.coeff n) hT
    simp only [borelLoopMap_coeff] at hZc
    simp only [borelLoopMap_coeff, Polynomial.coeff_zero] at hTc
    refine hex _ ?_ ?_
    · rw [map_sub, hZc, sub_self]
    · rw [map_sub, hTc, h0, sub_self]
  choose αf hαf using key
  let s := L.support ∪ u.support
  have hout : ∀ n, n ∉ s → L.coeff n = 0 ∧ u.coeff n = 0 := fun n hn =>
    ⟨Polynomial.notMem_support_iff.mp fun h => hn (Finset.mem_union_left _ h),
      Polynomial.notMem_support_iff.mp fun h => hn (Finset.mem_union_right _ h)⟩
  refine ⟨∑ n ∈ s, Polynomial.monomial n (αf n), Polynomial.ext fun n => ?_⟩
  rw [Polynomial.coeff_add, borelLoopMap_coeff, borelLoopMap_coeff, Polynomial.finsetSum_coeff]
  by_cases hn : n ∈ s
  · rw [Finset.sum_eq_single_of_mem n hn fun m _ hm =>
      Polynomial.coeff_monomial_of_ne _ (Ne.symm hm), Polynomial.coeff_monomial_same, ← hαf n]
    exact (add_sub_cancel _ _).symm
  · rw [Finset.sum_eq_zero fun m hm => Polynomial.coeff_monomial_of_ne _
      fun h : n = m => hn (h.symm ▸ hm), (hout n hn).1, (hout n hn).2, map_zero, map_zero,
      add_zero]

/-- Exactness at the loop level: a class agreeing with a `push.2.2` class on `Z`
and vanishing on `X~` differs from it by a `push.2.1` class. -/
theorem exceptional_leading_aux_exact_alpha
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul (masterBlowup X.over I)
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
    let W := masterBlowup X.over I
    let F := ComplexPoint W
    let push := masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g
    let ρ := masterBorelRestriction (R := ℂ) X.over I g
    let rZloop : BorelLoopCohomologyRing F ℂ →
        BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ :=
      borelLoopMap ((AlgHom.fst ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp ρ)).toLinearMap
    let rXtloop : BorelLoopCohomologyRing F ℂ →
        BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ :=
      borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp ρ)).toLinearMap
    ∀ (u : BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) (L : BorelLoopCohomologyRing F ℂ),
      rZloop L = rZloop (borelLoopMap push.2.2 u) →
      rXtloop L = 0 →
      ∃ α : BorelLoopCohomologyRing (ComplexPoint X.over) ℂ,
        L = borelLoopMap push.2.2 u + borelLoopMap push.2.1 α := by
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (masterBlowup X.over I)
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
  intro W F push ρ rZloop rXtloop u L hZ hXt
  change borelLoopMap ((AlgHom.fst ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp
      (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap L =
    borelLoopMap ((AlgHom.fst ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp
      (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap
      (borelLoopMap push.2.2 u) at hZ
  change borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp
      (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap L = 0 at hXt
  refine borelLoopMap_exists_lift push.2.1 push.2.2 _ _ (fun a => ?_) (fun v hv1 hv2 => ?_) u L
    hZ hXt
  · exact masterBorelSupportGysin_snd_snd_restriction_eq_zero X.over I r hr hcodim g a
  · obtain ⟨a, c, hf⟩ := (masterBorelBlowupCoordinates X.over I r hr hcodim g).2.2 v hv2
    have hX := (masterBorelSupportGysin_snd_fst_restriction_eq_zero X.over I r hr hcodim g a).2
    have hc := (masterBorelSupportRestrictions X.over I r hr hcodim g).2.2.2.2.1 c
    have hsum : (ρ (push.2.1 a + push.2.2 c)).2.1 =
        (ρ (push.2.1 a)).2.1 + (ρ (push.2.2 c)).2.1 :=
      congrArg (fun t => t.2.1) (map_add ρ _ _)
    have h1 : (ρ (push.2.2 c)).2.1 = 0 := by
      have h2 : (ρ (push.2.1 a + push.2.2 c)).2.1 = 0 :=
        (congrArg (fun t => (ρ t).2.1) hf.symm).trans hv1
      exact ((zero_add _).symm.trans (congrArg (· + (ρ (push.2.2 c)).2.1) hX.symm)).trans
        (hsum.symm.trans h2)
    have hc0 : c = 0 := by
      apply (masterBorelSupportRestrictions X.over I r hr hcodim g).2.2.2.2.2.2.1
      exact (hc.symm.trans h1).trans (mul_zero _).symm
    exact ⟨a, hf.trans ((congrArg (fun t => push.2.1 a + push.2.2 t) hc0).trans
      ((congrArg (push.2.1 a + ·) (map_zero push.2.2)).trans (add_zero _)))⟩

end HodgeAtoms
