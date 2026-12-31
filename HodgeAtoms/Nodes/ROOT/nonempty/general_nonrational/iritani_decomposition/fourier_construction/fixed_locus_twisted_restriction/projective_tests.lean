module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cleared_fiber.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.capped_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_ratio
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_law
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.transferred_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_computation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.top_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_chern
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.poly_expansion
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1.api
public noncomputable section
open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget T (W).stack (W).action

open Opposite
local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)
local notation "Alg(" U ")" => (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom U))))

def bigJFixed_projective_tests
    {G : StackOver S} (hG : IsSeparatedDMFiniteType G)
    {U : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom G (StackOver.ofAlgSpace U))
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    {n s : ℕ} (D : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
      (borelApproximation Y s) (borelApproximation PUnit.{1} s))
    (k d : ℕ) (x : rationalChowGroup G.X (k : ℤ))
    (z : rationalChowGroup (D.M PUnit.unit).X ((k+s : ℕ) : ℤ)) :
    let A := complexAlgebraicSpaceRealization.obj U
    letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
    letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
    ∀ ev : Fin n → C(A,Y), (∀ i (t : ℂˣ) (a : A), ev i (t • a) = t • ev i a) → Prop :=
  let A := complexAlgebraicSpaceRealization.obj U
  letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
  letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
  fun ev he =>
    ∃ (M : StackOver S) (hM : IsSeparatedDMFiniteType M) (_ : dmFiniteTypeProperStacks.IsProperStack M)
      (B : Over S) (g : B ⟶ Over.mk (AlgebraicGeometry.ProjectiveSpace.toSpec s ℂ))
      (ρ : StackOver.Hom M G) (b : StackOver.Hom M Rep(B))
      (p : StackOver.Hom M (projStack ℂ s)) (f : StackOver.Hom M Rep(D.P))
      (hρ : IsFlatMorphismDMStacks ρ.left) (dρ : IsPureRelativeDimensionDMStacks ρ.left s)
      (_ : IsProperMorphismDMStacks hM hG ρ) (hf : IsProperMorphismDMStacks hM D.hP f),
      IsFinite g.left ∧ Flat g.left ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank g.left d ∧
      IsTwoCartesian ρ.left b.left G.toBase Rep(B).toBase ∧ p.left = b.left.vcomp (schemeStackMap g.left) ∧
      chowProperPushforward ℂ ((k+s : ℕ) : ℤ) (D.hM PUnit.unit) D.hP (D.ev PUnit.unit) (D.proper PUnit.unit)
        ((d : ℚ) • z) =
      chowProperPushforward ℂ ((k+s : ℕ) : ℤ) hM D.hP f hf
        (rationalChowReindex (Nat.cast_add k s).symm (rationalChowFlatPullback hM hG ρ hρ s dρ k x)) ∧
      ∀ (Z : Over S) [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left]
        [IsProjective Z.hom] [SmoothOfRelativeDimension (k+s) Z.hom]
        [T2Space (ComplexPoint Z)] [SecondCountableTopology (ComplexPoint Z)]
        (u : StackOver.Hom Rep(Z) M),
        ∃ (c : Z ⟶ D.P) (a : (Over.post AlgSpace.ofScheme).obj Z ⟶ U)
          (l : Z ⟶ (standardProjectiveO1 s).1)
          (r : TopCat.of (ComplexPoint Z) ⟶ borelApproximation (complexAlgebraicSpaceRealization.obj U) s),
          schemeStackMap c.left = u.left.vcomp f.left ∧
          HodgeAtoms.Stack.ofPresheafHom a.left.hom = (u.left.vcomp ρ.left).vcomp π.left ∧
          schemeStackMap l.left = u.left.vcomp p.left ∧
          (∀ i, complexAnalytification.map c ≫ D.pr i = r ≫ borelApproximationMap (ev i) (he i) s) ∧
          (∀ w : ComplexPoint Z, ∃ v : {v : Fin (s+1) → ℂ // v ≠ 0},
            r w = Quotient.mk _ (v, (complexAlgebraicSpaceSchemeMap Z a).hom w) ∧
            D.p (Point.map c w) = Quotient.mk _ (v, PUnit.unit)) ∧
          (∀ w : ComplexPoint Z, Point.map l w = standardProjectiveComplexPointMap s
            (finiteModelProjectiveProjection PUnit.{1} s (D.p (Point.map c w))))

theorem bigJFixed_cover_pairing
    {G : StackOver S} (hG : IsSeparatedDMFiniteType G)
    {U : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom G (StackOver.ofAlgSpace U))
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    {n s : ℕ} (D : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
      (borelApproximation Y s) (borelApproximation PUnit.{1} s))
    (k d : ℕ) (x0 : rationalChowGroup G.X (k : ℤ))
    (z : rationalChowGroup (D.M PUnit.unit).X ((k+s : ℕ) : ℤ))
    (proper : dmFiniteTypeProperStacks.IsProperStack G)
    (hcoarse : coarseModuliSpaceDMStack G hG.1 hG.2.1 hG.2.2 U.left π.left) :
    let A := complexAlgebraicSpaceRealization.obj U
    letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
    letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
    ∀ (ev : Fin n → C(A,Y)) (he : ∀ i (t : ℂˣ) (a : A), ev i (t • a) = t • ev i a),
    bigJFixed_projective_tests hG π D k d x0 z ev he →
    ∀ (ins : Fin n → BorelCohomologyRing Y ℂ),
        let poly :=
            ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
              (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (ins i))).prod)
    let t := k+s
    let zD := z
    let x := fun l => borelStageRestriction Y s (ins l)
    letI := D.hausdorff
    letI := D.charts
    letI := D.compact
    letI := D.integral
    letI := D.noetherian
    letI := D.projective
    letI := D.finiteType
    let cl : rationalChowGroup (D.M PUnit.unit).X (t : ℤ) →ₗ[ℚ]
        Homology ℚ (TopCat.of (ComplexPoint D.P)) (2 * t) :=
      (show _ →ₗ[ℚ] Homology ℚ (TopCat.of (ComplexPoint D.P)) (2 * t) from
        projectiveCycleClass D.P (t : ℤ)).comp
          (((exists_addEquiv_chowGroup_schemeStack ℂ D.P.left (t : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ).comp
            (chowProperPushforward ℂ (t : ℤ) (D.hM PUnit.unit) D.hP
              (D.ev PUnit.unit) (D.proper PUnit.unit)))
    let l := borelStageRestriction PUnit.{1} s (borelLambda PUnit ℂ)
    ∀ r ≤ s, mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint D.P)) (2*t)
      (((ordinaryCohomologyPullback ℂ D.p.hom l) ^ r *
        externalCupProduct ℂ n D.pr x) (2*t)) (cl ((d : ℚ) • zD)) =
      (d : ℂ) * mixedKroneckerPairing ℂ A (2*k) ((poly.coeff (s-r)) (2*k))
        (properDMStackBettiCycleClass hG proper π hcoarse k x0) := by
  intro A ev he geo ins poly t zD x cl l r hr
  let : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
  let : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
  let := D.integral
  let := D.noetherian
  let := D.projective
  let := D.finiteType
  obtain ⟨M, hM, hp, Q, g, ρ, b, p, f, hρ, dρ, hpr, hf, hgf, hgl, hg, hs, hp₀, hpush, tests⟩ := geo
  let L₀ := stackFiniteLocallyFree_toEtale (stackProjSpaceO1 ℂ s)
  have h₀ : TauCeti.SheafOfModules.IsInvertible L₀ :=
    etaleModuleHasRank_one_isInvertible L₀
      (stackFiniteLocallyFree_toEtale_hasRank (projStack_dm ℂ s).1 (stackProjSpaceO1 ℂ s) 1
        (stackProjSpaceO1_rank s))
  let N := rationalSectionPullbackTarget p.left hM.1 (projStack_dm ℂ s).1 L₀
  have hN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor) N :=
    isInvertible_rationalSectionPullbackTarget p.left hM.1 (projStack_dm ℂ s).1 L₀ h₀
  let w := (ordinaryCohomologyPullback ℂ D.p.hom l) ^ r * externalCupProduct ℂ n D.pr x
  let β := fun j : Fin (s+1) => (Polynomial.X ^ r * poly).coeff j.val
  let K := fun j : Fin (s+1) => k + (s-j.val)
  have hk (j : Fin (s+1)) : (t : ℤ) - j.val = (K j : ℤ) := by dsimp only [t, K]; omega
  let y := rationalChowReindex (Nat.cast_add k s).symm (rationalChowFlatPullback hM hG ρ hρ s dρ k x0)
  have htop : β (Fin.last s) = poly.coeff (s-r) := by
    dsimp only [β, Fin.val_last]
    simpa only [Nat.sub_add_cancel hr] using Polynomial.coeff_X_pow_mul poly r (s-r)
  dsimp only [cl, LinearMap.comp_apply, zD, t]
  rw [hpush, ← htop]
  refine (bigJFixed_pairing_expansion hG proper π hcoarse hM hp ρ hpr N D.P D.hP
    f hf w t Fin.val K hk β ?_ y).trans ?_
  · intro Z _ _ _ _ _ _ u
    obtain ⟨c, a, m, v, hc, ha, hm, hv, hvp, hmp⟩ := tests Z u
    let m' : Z ⟶ Over.mk (AlgebraicGeometry.ProjectiveSpace.toSpec s ℂ) :=
      Over.homMk m.left ((congrArg (fun f => m.left ≫ f)
        (standardProjectiveO1_hom_eq_projToSpec s)).symm.trans (Over.w m))
    obtain ⟨Bmod, L, hrank, hinv, heq, hid, hL⟩ := bigJFixed_test_line hM s p Z u m' hm
    refine ⟨c, a, Bmod, L, ?_, ?_, hrank, hinv, heq, hid, ?_⟩
    · rw [hc]
      intro W z'
      rfl
    · rw [ha]
      exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩
    · intro X aZ
      have hvv := bigJFixed_poly_expansion A Y (fun _ _ => rfl) X (TopCat.of (ComplexPoint D.P))
        s n v (complexAnalytification.map c) D.pr ev he hv D.p
        (complexAlgebraicSpaceSchemeMap Z a).hom hvp ins r
      have hchern := bigJFixed_test_chern s t Z m L hL ((complexAnalytification.map c) ≫ D.p).hom hmp
      dsimp only at hvv hchern
      rw [hchern] at hvv
      exact hvv
  · refine bigJFixed_top_pair hG proper π hcoarse k s d x0 β (fun j =>
      chowProperPushforward ℂ (K j) hM hG ρ hpr
        (rationalChowReindex (hk j) (firstChernChowOperationIter M hM N j.val t y))) ?_
    intro j
    exact bigJFixed_cover_computation hM hG Q s g d hg ρ b hs hρ dρ hpr N p.left hp₀
      (Iso.refl _) k x0 t (Nat.cast_add k s).symm j.val (Nat.lt_succ_iff.mp j.isLt) (K j) (hk j)

end HodgeAtoms
