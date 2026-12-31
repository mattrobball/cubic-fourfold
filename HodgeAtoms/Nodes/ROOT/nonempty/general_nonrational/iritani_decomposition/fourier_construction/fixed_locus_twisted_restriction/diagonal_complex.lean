module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_transfer
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.complex_dual
import HodgeAtoms.Nodes.«def».qrr_flow.grr.complex_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open scoped DirectSum TensorProduct Classical
open Stacks.WeilCohomology HodgeAtoms.Chow.StacksHomotopyBridge
open TauCeti.AlgebraicGeometry.Chow (ChowGroup)
namespace HodgeAtoms
open QRR
set_option backward.isDefEq.respectTransparency false

/-- Complex diagonal pairing with arbitrary tests on the two projective
spaces. The basis vector follows the left test and the dual precedes the right. -/
theorem bigJFixed_diagonalComplex (Y L U R W : SmoothProjectiveComplexVariety)
    (D E : ℕ) [SmoothOfRelativeDimension D L.over.hom] [SmoothOfRelativeDimension E U.over.hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left + E) R.over.hom]
    [SmoothOfRelativeDimension (D + E) W.over.hom]
    (a : L.over ⟶ Y.over) (b : R.over ⟶ Y.over) (t : R.over ⟶ U.over)
    (l : W.over ⟶ L.over) (r : W.over ⟶ R.over)
    [LocallyOfFiniteType l.left] [LocallyOfFiniteType r.left]
    (hr : IsPullback b.left t.left Y.over.hom U.over.hom)
    (hp : IsPullback l.left r.left a.left b.left)
    (i j : ℤ) {I : Type} [Fintype I] [DecidableEq I]
    (φ : Module.Basis I ℂ (CohomologyRing Y)) (deg : I → ℕ)
    (hφ : ∀ e, φ e ∈ DirectSum.summand ℂ (cohomologyPart Y) (deg e)) :
    letI : ∀ V : SmoothProjectiveComplexVariety, IsLocallyNoetherian V.over.left :=
      fun V => LocallyOfFiniteType.isLocallyNoetherian V.over.hom
    letI : ∀ V : SmoothProjectiveComplexVariety, LocallyOfFiniteType (V.over.left ↘ Spec (.of ℂ)) :=
      fun V => inferInstanceAs (LocallyOfFiniteType V.over.hom)
    ∀ (x : ChowGroup L.over.left i) (y : ChowGroup R.over.left j),
    let N := TopologicalSpace.dim Y.over.left
    let c := (D : ℤ) - i
    let d := ((N + E : ℕ) : ℤ) - j
    let k := i + j - (N : ℤ)
    ∀ (z : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation ℂ) W.over.hom k),
    chowGroupToCodimension W.over.hom k (c + d) z =
      Stacks.Chow.codimensionIntersectionProduct ℂ W.over.hom c d
        (Stacks.Chow.codimensionGysin W.over.hom L.over.hom (Over.w l) c
          (chowGroupToCodimension L.over.hom i c (tauCeti_chowEquiv L.over.hom i x)))
        (Stacks.Chow.codimensionGysin W.over.hom R.over.hom (Over.w r) d
          (chowGroupToCodimension R.over.hom j d (tauCeti_chowEquiv R.over.hom j y))) →
    let P := fun V : SmoothProjectiveComplexVariety => TopCat.of (ComplexPoint V.over)
    let pull := fun {X X' : Over (Spec (.of ℂ))} (p : X ⟶ X') =>
      show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ] OrdinaryCohomologyRing (ComplexPoint X) ℂ from ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom
    let pair := fun (V : SmoothProjectiveComplexVariety) (n : ℤ) (v : ChowGroup V.over.left n)
        (A : CohomologyRing V) =>
      totalMixedKroneckerPairing ℂ (P V) A (projectiveCycleClassTotal V.over n (1 ⊗ₜ[ℤ] v))
    ∀ A : CohomologyRing L, ∀ B : CohomologyRing R,
      pair W k ((tauCeti_chowEquiv W.over.hom k).symm z) (pull l A * pull r B) =
        ∑ e, (-1 : ℤ)^deg e • (pair L i x (A * pull a (φ e)) *
          pair R j y (pull b (dualVectors Y φ e) * B)) := by
  intro x y N c d k z hz P pull pair
  let O := fun V : SmoothProjectiveComplexVariety => OrdinaryCohomologyRing (ComplexPoint V.over) ℚ
  let ι := fun V : SmoothProjectiveComplexVariety => DirectSum.map (rationalToComplexCohomology (P V))
  let : ∀ V : SmoothProjectiveComplexVariety, IsLocallyNoetherian V.over.left :=
    fun V => LocallyOfFiniteType.isLocallyNoetherian V.over.hom
  let ev (V : SmoothProjectiveComplexVariety) (n : ℤ) (v : ChowGroup V.over.left n) :
      CohomologyRing V →ₗ[ℂ] ℂ :=
    { toFun := pair V n v
      map_add' := by intros; unfold pair; rw [map_add]; rfl
      map_smul' := by intros; unfold pair; rw [map_smul]; rfl }
  let w := (tauCeti_chowEquiv W.over.hom k).symm z
  change ∀ A B, ev W k w (pull l A * pull r B) =
    ∑ e, (-1 : ℤ)^deg e • (ev L i x (A * pull a (φ e)) * ev R j y (pull b (dualVectors Y φ e) * B))
  intro A
  have hA : A ∈ Submodule.span ℂ (Set.range (ι L)) := by rw [show _ = ⊤ from qrrFlowGRRComplexSpan L]; trivial
  induction hA using Submodule.span_induction with
  | zero => intro B; simp
  | add _ _ _ _ ha hb => intro B; simp only [map_add, add_mul, smul_add, Finset.sum_add_distrib, ha, hb]
  | smul c A _ ha =>
    intro B
    simp only [map_smul, smul_mul_assoc, ha, Finset.smul_sum, smul_comm c]
  | mem _ ha =>
    obtain ⟨A,rfl⟩ := ha
    intro B
    have hB : B ∈ Submodule.span ℂ (Set.range (ι R)) := by rw [show _ = ⊤ from qrrFlowGRRComplexSpan R]; trivial
    induction hB using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ ha hb => simp only [map_add, mul_add, smul_add, Finset.sum_add_distrib, ha, hb]
    | smul c B _ hb =>
      simp only [map_smul, mul_smul_comm, hb, Finset.smul_sum, smul_comm c]
    | mem _ hb =>
      obtain ⟨B,rfl⟩ := hb
      obtain ⟨u,hu,hm⟩ := bigJFixed_diagonalTransfer Y L U R W D E a b t l r hr hp i j x y z hz B
      let F := (ev L i x).comp ((LinearMap.mulLeft ℂ (ι L A)).comp (pull a).toLinearMap)
      let G := (ev R j y).comp ((LinearMap.mulRight ℂ (ι R B)).comp (pull b).toLinearMap)
      have hnat {V V' : SmoothProjectiveComplexVariety} (f : V.over ⟶ V'.over) (v : O V') :
          pull f (ι V' v) = ι V (ordinaryCohomologyPullback ℚ (complexAnalytification.map f).hom v) := by
        unfold pull ι
        ext n
        let p := complexAnalytification.map f
        show ((ordinaryCohomologyPullback ℂ p.hom).toLinearMap _) n =
          (DirectSum.map (rationalToComplexCohomology (P V))
            ((ordinaryCohomologyPullback ℚ p.hom).toLinearMap v)) n
        rw [ordinaryCohomologyPullback_toLinearMap, ordinaryCohomologyPullback_toLinearMap]
        simp only [DirectSum.lmap_apply, DirectSum.map_apply]
        exact rationalToComplexCohomology_naturality p n (v n)
      have hg : G = (cohomologyForm Y).comp (LinearMap.mulRight ℂ (ι Y u)) := by
        apply LinearMap.ext_on (qrrFlowGRRComplexSpan Y)
        rintro _ ⟨v,rfl⟩
        change pair R j y (pull b (ι Y v) * ι R B) = cohomologyForm Y (ι Y v * ι Y u)
        rw [hnat b, qrrFlowGRRComplexTrace, hu]
        unfold pair ι P
        rw [← rationalToComplexMap_mul, qrrFlowGRRCastPairing]
        rfl
      refine Eq.trans ?_ (qrrFlowGRRComplexDual Y φ deg hφ F G (ι Y u) (fun v => LinearMap.congr_fun hg v))
      change pair W k w (pull l (ι L A) * pull r (ι R B)) = pair L i x (ι L A * pull a (ι Y u))
      rw [hnat l, hnat r, hnat a]
      unfold pair ι P
      rw [← rationalToComplexMap_mul, ← rationalToComplexMap_mul, qrrFlowGRRCastPairing, qrrFlowGRRCastPairing]
      exact congrArg (fun q : ℚ => (q : ℂ)) (hm A)

end HodgeAtoms
