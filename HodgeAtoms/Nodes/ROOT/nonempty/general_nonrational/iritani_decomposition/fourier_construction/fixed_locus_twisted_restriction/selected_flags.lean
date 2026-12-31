module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricts_to_twisted_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.center_normal_chern_class

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.negative_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixedEulerJTerm_finite_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_moments
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bigJFixedExpansionStages.stage_zero_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.jump_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restrict_coordinates
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_lower_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output
public import TauCeti.Algebra.Polynomial.Laurent.TensorProduct

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.selected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_sum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse_table
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_table
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slot_expansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shift_restrict
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

/-- Compare nilpotent fixed components meeting F with the sum indexed by ordered choices of original marks and moving branches at the central vertex, at a finite stage containing the support of the weighted components. -/
theorem bigJFixed_selected_flags :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (A : InvertibleSheaf Y.over.left), IsAmple Y.over.left A →
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
        IsTorusFixedComponent Y F i →
      ∀ {Wt : Finset ℤ} (hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme),
        IsNormalWeightDecomposition Y F i Wt V →
      ∀ {J : Type} [LinearOrder J] (degx : J → ℤ) (pos : J → ℕ),
        (∀ n, {j | pos j ≤ n}.Finite) →
      ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing F))
        (deg : ν → ℕ), (∀ j, φ j ∈ DirectSum.summand ℂ (cohomologyPart F) (deg j)) →
        letI : MulAction ℂˣ (ComplexPoint F.over) :=
          Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
        letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
          trivialTorusAction_continuousSMul (ComplexPoint F.over)
        let ω := energyOnEffectiveNumericalClasses Y.over.hom A
        let H := CohomologyRing F
        ∀ (heq : ∀ (t : ℂˣ) (q : ComplexPoint F.over),
            Point.continuousMap i (t • q) = t • Point.continuousMap i q)
          {N : ℕ},
        let M := BorelCohomologyRing (ComplexPoint Y.over) ℂ
        letI : Module (Polynomial ℂ) M := Module.compHom M (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
        ∀ (b : Module.Basis (Fin N) (Polynomial ℂ) M) (δ : Fin N → ℕ) (bd : Fin N → M),
        (∀ i k, k ≠ δ i → (b i) k = 0) →
        (∀ i j, IsGeometricBorelDescendantValue Y 3 0 ![b j, bd i, 1] (fun _ => 0)
          (if i = j then 1 else 0)) →
        let Γ := effectiveNumericalCurveClasses Y.over.hom
        ∀ (t : ∀ n, EulerLoopStage ω degx pos (Fin N →₀ ℂ) n),
        (∀ n, eulerLoopTransition ω degx pos (Fin N →₀ ℂ) n (t (n + 1)) = t n) →
        (∀ n, t n ∈ Submodule.span ℂ
          {u | ∃ (d : Γ) (m : J →₀ ℕ) (l k : ℕ) (v : Fin N →₀ ℂ),
            (∀ i ∈ v.support, Even (novikovDegree Y d + m.sum (fun j r => (r : ℤ) * degx j) + (δ i : ℤ))) ∧
            u = (HahnSeries.single (k : ℤ) (eulerStageMonomial ω degx pos n d m *
              laurentToEulerStage ω degx pos n (LaurentPolynomial.T (l : ℤ))) :
                LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ] v}) →
        t 0 = 0 →
        ∀ (n : ℕ) (restrict : EulerStage ω degx pos n ⊗[ℂ] (Fin N →₀ ℂ) →ₗ[ℂ]
            EulerStage ω degx pos n ⊗[ℂ] H),
        let E := borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)
        (∀ s x, restrict (stageBasisCoordinates ω degx pos b n s x) =
          ∑ᶠ l : ℤ, (s * laurentToEulerStage ω degx pos n (LaurentPolynomial.T l)) ⊗ₜ[ℂ]
            (Polynomial.toLaurent (E.symm (borelCohomologyRingPullback (R := ℂ)
              (Point.continuousMap i) heq x))).coeff l) →
        let B := EulerStage ω degx pos n ⊗[ℂ] H
        let shift (k : ℤ) := (LinearMap.mulRight ℂ
          (laurentToEulerStage ω degx pos n (LaurentPolynomial.T k))).rTensor H
        ∀ (C : Bool → ∀ m : ℕ, Γ → (Fin m → Fin N) → (Fin m → ℕ) → LaurentPolynomial ℂ), IsBigJFixedPartition Y b C →
        (∀ idx : Fin 3 → Fin N, ∃ P : Polynomial ℂ,
          IsGeometricBorelDescendantValue Y 3 0 (fun l => b (idx l)) (fun _ => 0) P ∧
          Polynomial.toLaurent P = C false 3 0 idx (fun _ => 0) + C true 3 0 idx (fun _ => 0)) →
        ∀ U : ℤ → B,
        (∃ (s : Finset ℕ) (c : ℕ → ℂ), ∀ k : ℤ, shift k (U k) =
          ∑ j ∈ s, c j • shift (k - ((j : ℤ) + 1)) (U (k - ((j : ℤ) + 1)))) →
        (∀ k : ℤ, k < 0 → bigJFixed_stageOutput (novikovDegree Y) ω degx pos b δ bd n (t n) restrict (C false) (-k-1).toNat = U k) →
        let input (k : ℤ) := restrict (eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) n k (t n))
        let emb := numericalInclusionPushforward (Z := F) (Y := Y) i.left (Over.w i)
        let dual := fun j => equivariantEulerClass F hw V * (1 ⊗ₜ[ℂ] dualVectors F φ j)
        let stable := JIndex (effectiveNumericalCurveClasses F.over.hom) ν
        ∀ τ : ∀ n, EulerLoopStage ω degx pos H n,
        (∀ s, eulerLoopTransition ω degx pos H s (τ (s + 1)) = τ s) → τ 0 = 0 →
        (∀ l : ℕ, eulerLoopCoeff ω degx pos H n l (τ n) = input l - U l) →
        let term := eulerJTerm (novikovDegree Y) ω degx pos emb
          (eulerNormalizationTwistedCorrelator F hw V) φ deg dual (fun _ => 1) n (τ n)
        ∀ (hs : (stable ∩ Function.support term).Finite) (j : ℕ),
        let res := fun x : M => E.symm (borelCohomologyRingPullback (R := ℂ)
          (Point.continuousMap i) heq x)
        let stableY := {a : Σ m : ℕ, Γ × (Fin m → ℕ) |
          ¬ (a.1 = 0 ∧ a.2.1 = 0) ∧ ¬ (a.1 = 1 ∧ a.2.1 = 0)}
        ∀ (val : ∀ m : ℕ, Γ → (Fin m → Fin N) → (Fin (m+1) → ℕ) → LaurentPolynomial ℂ),
        ∀ (p : ℕ), p < 2 → ∀ c : Fin N → Polynomial ℂ,
          (∀ l, δ l % 2 ≠ p → c l = 0) → IsBigJFixedSelected Y b F i (∑ l, c l • b l) val →
        let a := laurentToEulerStage ω degx pos n
        let scale := fun x : Σ m : ℕ, Γ × (Fin m → ℕ) =>
          (((x.1.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, x.2.2 j)) •
            Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 x.2.1))
        let factors := fun (x : Σ m : ℕ, Γ × (Fin m → ℕ)) (w : Fin x.1 → Fin N) =>
          (List.ofFn fun j : Fin x.1 =>
            eulerStageTwist ω degx pos (novikovDegree Y)
              (∑ l : Fin x.1, if l < j then (δ (w l) : ℤ) else 0) n
              (((Finsupp.basisSingleOne : Module.Basis (Fin N) ℂ (Fin N →₀ ℂ)).baseChange
                (EulerStage ω degx pos n)).repr
                (eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) n (x.2.2 j : ℤ) (t n)) (w j))).prod
        let entry := fun x : Σ m : ℕ, Γ × (Fin m → ℕ) =>
          ∑ w : Fin x.1 → Fin N,
            eulerStageTwist ω degx pos (novikovDegree Y) p n (scale x * factors x w) *
              a (val x.1 x.2.1 w (Fin.snoc (α := fun _ => ℕ) x.2.2 j))
        ∀ W : Finset (Σ m : ℕ, Γ × (Fin m → ℕ)),
          (∀ x ∈ W, x ∈ stableY) →
          (∀ x ∈ stableY, x ∉ W → entry x = 0) →
        ∑ x ∈ W, entry x =
          ∑ v ∈ hs.toFinset.filter (fun v => v.2.2.2.2 = j),
            let m := v.1
            let d := v.2.1
            let k := v.2.2.1
            let r := v.2.2.2.1
            let scalar := (((m.factorial : ℂ)⁻¹ * (-1) ^ (∑ l, k l)) •
              (Ideal.Quotient.mk (novikovFiltration ω degx pos n)
                (eulerPolyMonomial (effectiveNumericalCurveClasses Y.over.hom) degx 0 (emb d)) *
                laurentToEulerStage ω degx pos n 1)) *
              (∑ f : Fin m → Bool, eulerStageCorrelator ω degx pos (novikovDegree Y)
                (eulerNormalizationTwistedCorrelator F hw V) φ deg n d
                (Fin.snoc (α := fun _ => B) (fun l : Fin m =>
                  if f l then -U (k l : ℤ) else input (k l : ℤ)) (1 ⊗ₜ[ℂ] φ r))
                (Fin.snoc (α := fun _ => ℕ) k j))
            a (TensorProduct.rid ℂ (LaurentPolynomial ℂ)
              ((φ.coord r).lTensor (LaurentPolynomial ℂ)
                (TauCeti.toLaurentTensor ℂ (CohomologyRing F) (res (∑ l, c l • b l))))) *
              eulerStageTwist ω degx pos (novikovDegree Y) (deg r : ℤ) n scalar := by
  classical
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  refine fun A ha F i _ hi {Wt} hw V hv {J} _ degx pos hp {ν} _ _ φ deg hd => ?_
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro ω H heq N M
  let : Module (Polynomial ℂ) M := Module.compHom M
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro b δ bd hb hbd Γ t ht hteven hzero n restrict E hr B shift C hC hthree U hrec hneg
    input emb dual stable τ hτ hτ0 hinput term hs j
    res stableY val p hp' c hcp sel a scale factors entry W hW hout
  obtain ⟨D, hinv, htab⟩ := bigJFixed_inverse_table Y b C hC
  have hpoly : t n ∈ Submodule.span ℂ
      {u | ∃ (k : ℕ) (s : EulerStage ω degx pos n) (v : Fin N →₀ ℂ),
        u = (HahnSeries.single (k : ℤ) s : LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ] v} := by
    refine (Submodule.span_le.mpr ?_) (hteven n)
    rintro _ ⟨d,m,l,k,v,_,rfl⟩
    exact Submodule.subset_span ⟨k,eulerStageMonomial ω degx pos n d m * a (LaurentPolynomial.T (l : ℤ)),v,rfl⟩
  have hshift : ∀ s x k, shift k (restrict (stageBasisCoordinates ω degx pos b n s x)) =
      restrict (stageBasisCoordinates ω degx pos b n (s * a (LaurentPolynomial.T k)) x) := by
    intro s x k
    rw [hr, hr]
    exact bigJFixed_shift_restrict ω degx pos n s k _
  obtain ⟨q,ix,hinj,hstab,hout',he⟩ := bigJFixed_branch_table (novikovDegree Y) ω degx pos b δ bd
    (map_add (energyOnEffectiveNumericalClasses Y.over.hom A)) t ht hzero n
    ((ampleEnergy_nonneg_and_finite Y.over.hom A ha).2 _) hpoly restrict hshift
    (C false) D htab U hrec hneg
  let raw := bigJFixed_branchValue (novikovDegree Y) ω degx pos b δ bd n (t n) restrict D
  let counts := Fin.snoc (α := fun _ => ℕ) (fun u => (ix u).1) 1
  let g := Fin.snoc (α := fun _ => ℕ → B)
    (fun u l => -raw (ix u) l) (fun l => input l)
  have hslot (l : ℕ) : (∑ u, algebraMap ℚ ℂ (1 / ((counts u).factorial : ℚ)) • g u l) =
      input l - U l := by
    rw [he, Fin.sum_univ_castSucc]
    simp only [counts, g, Fin.snoc_castSucc, Fin.snoc_last, Nat.factorial_one, Nat.cast_one,
      div_one, map_one, one_smul, smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
    exact add_comm _ _
  refine Eq.trans (bigJFixed_star_sum Y A ha F i hi hw V hv degx pos hp φ deg hd heq b δ bd
    hb hbd t ht hteven hzero n restrict hr D hinv q ix hinj hstab hout' τ hτ hτ0
    (fun l => (hinput l).trans (hslot l).symm) hs j val p hp' c hcp sel W hW hout) ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  have marked := bigJFixed_marked_correlator ω degx pos (novikovDegree Y)
    (eulerNormalizationTwistedCorrelator F hw V) φ deg n v.2.1
    (Fin.snoc (α := fun _ => ℕ) v.2.2.1 j) (1 ⊗ₜ[ℂ] φ v.2.2.2.1) g counts
  have exp := bigJFixed_slot_expansion ω degx pos (novikovDegree Y)
    (eulerNormalizationTwistedCorrelator F hw V) φ deg n v.2.1
    (fun l : Fin v.1 => input (v.2.2.1 l : ℤ)) (fun l => U (v.2.2.1 l : ℤ))
    (1 ⊗ₜ[ℂ] φ v.2.2.2.1) (Fin.snoc (α := fun _ => ℕ) v.2.2.1 j)
  simp only [Fin.snoc_castSucc, hslot] at marked
  dsimp only at exp ⊢
  rw [← exp, ← marked]

end HodgeAtoms
