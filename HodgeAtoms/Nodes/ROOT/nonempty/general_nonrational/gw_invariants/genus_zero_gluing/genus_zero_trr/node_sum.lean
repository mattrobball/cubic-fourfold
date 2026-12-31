module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.support_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cuts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.step.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

/-- **The first cotangent class is the sum of the separating nodes.** On the stable maps with three
distinguished marks and `s` more, the virtual class capped with the cotangent class at the first mark
is the sum, over all splittings of the class and of the additional marks, of the images of the virtual
classes of the stable maps with a chosen node that separates the first mark from the next two. -/
theorem trrFirstPsi_nodeSum (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (s : ℕ) (hβ : β ∈ projectiveEffectiveCurveHomology Y.over)
    (D : Finset (AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)))
    (hD : ∀ δ, δ ∈ D ↔ δ ∈ projectiveEffectiveCurveHomology Y.over ∧
      β - δ ∈ projectiveEffectiveCurveHomology Y.over)
    (e : ∀ I : Finset (Fin s),
      OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) ≃ Fin (s + 3))
    (el : ∀ (I : Finset (Fin s)) (t : Fin (I.card + 1)),
      e I (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) =
        (Fin.cons 0 (fun t => (I.orderEmbOfFin rfl t).succ.succ.succ) :
          Fin (I.card + 1) → Fin (s + 3)) t)
    (er : ∀ (I : Finset (Fin s)) (t : Fin (Iᶜ.card + 2)),
      e I (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) =
        (Fin.cons 1 (Fin.cons 2 (fun t => (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ)) :
          Fin (Iᶜ.card + 2) → Fin (s + 3)) t)
    (C : ∀ δ I, OneNodeCut Y δ (β - δ) β (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) (e I))
    (c : ∀ δ I, rationalChowGroup (StackOver.twoFibreProduct (C δ I).test (C δ I).ι).X
      (OneNodeCut.dim Y δ (β - δ) (I.card + 2) (Iᶜ.card + 3)))
    (hc : ∀ δ I, (C δ I).glue.IsNodeClass (c δ I)) :
    stableMapPsiPowerStep Y (s + 3) β 0 (fun m => virtualFundamentalClass Y (s + 3) β m) =
      ∑ δ ∈ D, ∑ I ∈ (Finset.univ : Finset (Finset (Fin s))).filter
        (fun I => δ ≠ 0 ∨ 3 ≤ I.card + 2), (C δ I).push (c δ I) := by
  have hM : IsSeparatedDMFiniteType (stableMapDMRealization Y (s + 3) β) := (C 0 ∅).target_dm
  obtain ⟨A⟩ := trrSeparatingAmbient_exists Y β s e el er hM
  have := A.invertible
  let p := chosenStableMapMarkedCotangentPresentation Y (s + 3) β hM.1
  obtain ⟨hq, h⟩ := firstChern_eq_push_refinedGysin A.ambient.baseDM A.ambient.totalDM A.sepDM hM
    A.curveDM A.smooth A.ambient.family A.approximations A.familyFlat A.familyOne _ A.regular A.proper A.line A.baseClass
    A.base_fundamental A.sepClass A.sep_fundamental A.divisor A.ambient.toBase A.π A.ambient.toTotal
    A.ambient.cartesian A.flat A.one (stableMapPsiPowerCotangentModule Y (s + 3) β hM.1 p 0) A.line_iso
  have hc' {a b k : ℤ} (h₁ : a = b) (h₂ : b = k) (h₃ : a = k)
      (x : rationalChowGroup (stableMapDMRealization Y (s + 3) β).X a) :
      cast (congrArg (rationalChowGroup (stableMapDMRealization Y (s + 3) β).X) h₂)
        (rationalChowReindex h₁ x) = rationalChowReindex h₃ x := by
    rw [← rationalChowReindex_apply h₂]
    exact rationalChowReindex_trans h₁ h₂ x
  funext m
  rw [stableMapPsiPowerStep_apply, ← A.push_eq_sum_cuts hβ D hD el er C c hc m (by omega) hq,
    ← firstChernChowOperation_stableMapPsiPowerCotangentModule _ _ _ hM.1 p, h (m + 1) _ (by omega)]
  exact hc' (by omega) (by omega) (by omega) _

end HodgeAtoms
