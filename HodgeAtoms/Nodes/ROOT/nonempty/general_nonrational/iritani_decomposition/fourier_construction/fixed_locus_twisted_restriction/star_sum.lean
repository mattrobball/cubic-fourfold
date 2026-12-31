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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.vertex_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_bound
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_degree_sum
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

open Finset
/-- Normalization at the moving attachments of the stationary vertex. Each ordered slot is a marked point or a branch with specified degree and powers. Count allocations of input labels and use integer powers of the moving cotangent in the gluing factors. -/
theorem bigJFixed_star_sum :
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
        ∀ (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ), IsBigJFixedInverse Y b D →
        let input (k : ℤ) := restrict (eulerLoopCoeff ω degx pos (Fin N →₀ ℂ) n k (t n))
        let stableY := {a : Σ m : ℕ, Γ × (Fin m → ℕ) |
          ¬ (a.1 = 0 ∧ a.2.1 = 0) ∧ ¬ (a.1 = 1 ∧ a.2.1 = 0)}
        ∀ (q : ℕ) (ix : Fin q → Σ m : ℕ, Γ × (Fin m → ℕ)), Function.Injective ix →
        (∀ u, ix u ∈ stableY) →
        let raw := bigJFixed_branchValue (novikovDegree Y) ω degx pos b δ bd n (t n) restrict D
        let counts := Fin.snoc (α := fun _ => ℕ) (fun u => (ix u).1) 1
        let g := Fin.snoc (α := fun _ => ℕ → B)
          (fun u l => -raw (ix u) l) (fun l => input l)
        (∀ x ∈ stableY, x ∉ Set.range ix → ∀ l, raw x l = 0) →
        let emb := numericalInclusionPushforward (Z := F) (Y := Y) i.left (Over.w i)
        let dual := fun j => equivariantEulerClass F hw V * (1 ⊗ₜ[ℂ] dualVectors F φ j)
        let stable := JIndex (effectiveNumericalCurveClasses F.over.hom) ν
        ∀ τ : ∀ n, EulerLoopStage ω degx pos H n,
        (∀ s, eulerLoopTransition ω degx pos H s (τ (s + 1)) = τ s) → τ 0 = 0 →
        (∀ l : ℕ, eulerLoopCoeff ω degx pos H n l (τ n) = ∑ u, algebraMap ℚ ℂ (1 / ((counts u).factorial : ℚ)) • g u l) →
        let term := eulerJTerm (novikovDegree Y) ω degx pos emb
          (eulerNormalizationTwistedCorrelator F hw V) φ deg dual (fun _ => 1) n (τ n)
        ∀ (hs : (stable ∩ Function.support term).Finite) (j : ℕ),
        let res := fun x : M => E.symm (borelCohomologyRingPullback (R := ℂ)
          (Point.continuousMap i) heq x)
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
              (∑ h : Fin m → Fin (q+1), algebraMap ℚ ℂ
                ((#{σ : Fin (∑ l, counts (h l)) → Fin m | ∀ l, #{i | σ i = l} = counts (h l)} : ℚ) /
                  ((∑ l, counts (h l)).factorial : ℚ)) •
                eulerStageCorrelator ω degx pos (novikovDegree Y)
                  (eulerNormalizationTwistedCorrelator F hw V) φ deg n d
                  (Fin.snoc (α := fun _ => B) (fun l : Fin m => g (h l) (k l)) (1 ⊗ₜ[ℂ] φ r))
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
  intro b δ bd hb hbd Γ t ht hteven hzero n restrict E hr B D hinv input stableY q ix hinj hstab
    raw counts g houtside emb dual stable τ hτ hτ0 hinput term hs j
    res val p hp' c hcp sel a scale factors entry W hW hout
  let weight := fun v : (Σ m : ℕ, effectiveNumericalCurveClasses F.over.hom × (Fin m → ℕ) × ν × ℕ) =>
      let m := v.1
      let d := v.2.1
      let k := v.2.2.1
      (((m.factorial : ℂ)⁻¹ * (-1) ^ (∑ l, k l)) •
        (Ideal.Quotient.mk (novikovFiltration ω degx pos n)
          (eulerPolyMonomial (effectiveNumericalCurveClasses Y.over.hom) degx 0 (emb d)) *
          laurentToEulerStage ω degx pos n 1))
  let item := fun (v : (Σ m : ℕ, effectiveNumericalCurveClasses F.over.hom × (Fin m → ℕ) × ν × ℕ)) (h : Fin v.1 → Fin (q+1)) =>
      let m := v.1
      let d := v.2.1
      let k := v.2.2.1
      let r := v.2.2.2.1
      algebraMap ℚ ℂ
          ((#{σ : Fin (∑ l, counts (h l)) → Fin m | ∀ l, #{i | σ i = l} = counts (h l)} : ℚ) /
            ((∑ l, counts (h l)).factorial : ℚ)) •
          eulerStageCorrelator ω degx pos (novikovDegree Y)
            (eulerNormalizationTwistedCorrelator F hw V) φ deg n d
            (Fin.snoc (α := fun _ => B) (fun l : Fin m => g (h l) (k l)) (1 ⊗ₜ[ℂ] φ r))
            (Fin.snoc (α := fun _ => ℕ) k j)
  let legs := Fin.snoc (α := fun _ => Γ) (fun u => (ix u).2.1) 0
  let grade := fun (v : (Σ m : ℕ, effectiveNumericalCurveClasses F.over.hom × (Fin m → ℕ) × ν × ℕ)) (h : Fin v.1 → Fin (q+1)) =>
    ((∑ l, counts (h l)), @Add.add Γ inferInstance (emb v.2.1) (∑ l, legs (h l)))
  let finish := fun (r : ν) (s : EulerStage ω degx pos n) =>
      a (TensorProduct.rid ℂ (LaurentPolynomial ℂ)
        ((φ.coord r).lTensor (LaurentPolynomial ℂ)
          (TauCeti.toLaurentTensor ℂ (CohomologyRing F) (res (∑ l, c l • b l))))) *
        eulerStageTwist ω degx pos (novikovDegree Y) (deg r : ℤ) n s
  let Z := hs.toFinset.filter (fun v => v.2.2.2.2 = j)
  have hZ (v : (Σ m : ℕ, effectiveNumericalCurveClasses F.over.hom × (Fin m → ℕ) × ν × ℕ)) : v ∈ Z ↔ (v ∈ stable ∧ term v ≠ 0) ∧ v.2.2.2.2 = j := by
    unfold Z
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  have fin : {v | v ∈ stable ∧ v.2.2.2.2 = j ∧ ∃ h, weight v * item v h ≠ 0}.Finite :=
    bigJFixed_star_bound Y A ha F i hi hw V hv degx pos hp φ deg hd heq b δ bd hb hbd t ht
      hteven hzero n restrict hr D q ix hinj hstab j
  let R := Z ∪ fin.toFinset
  have hR (v) (hv : v ∈ R) : v ∈ stable ∧ v.2.2.2.2 = j := by
    rcases Finset.mem_union.mp hv with h|h
    · exact ⟨((hZ v).mp h).1.1, ((hZ v).mp h).2⟩
    · exact ⟨(fin.mem_toFinset.mp h).1, (fin.mem_toFinset.mp h).2.1⟩
  have out (v) (h : v ∈ stable) (hj : v.2.2.2.2 = j) (hn : v ∉ R) (u) :
      weight v * item v u = 0 := by
    by_contra ne
    exact hn (Finset.mem_union_right _ (fin.mem_toFinset.mpr ⟨h,hj,u,ne⟩))
  have eq := bigJFixed_star_degree_sum Y A ha F i hi hw V hv degx pos hp φ deg hd heq b δ bd
    hb hbd t ht hteven hzero n restrict hr D hinv q ix hinj hstab houtside j val p hp' c hcp sel
    W hW hout R hR out
  let L := W.image (fun x => (x.1,x.2.1)) ∪ R.biUnion (fun v => Finset.univ.image (grade v))
  let block := fun (v : (Σ m : ℕ, effectiveNumericalCurveClasses F.over.hom × (Fin m → ℕ) × ν × ℕ)) (z : ℕ × Γ) =>
    ∑ h : Fin v.1 → Fin (q+1), if grade v h = z then weight v * item v h else 0
  let total := fun (v : (Σ m : ℕ, effectiveNumericalCurveClasses F.over.hom × (Fin m → ℕ) × ν × ℕ)) => finish v.2.2.2.1 (weight v * ∑ h, item v h)
  change _ = ∑ v ∈ Z, total v
  calc
    _ = ∑ z ∈ L, ∑ x ∈ W, if (x.1,x.2.1) = z then entry x else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))]
    _ = ∑ z ∈ L, ∑ v ∈ R, finish v.2.2.2.1 (block v z) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      exact eq z.1 z.2
    _ = ∑ v ∈ R, total v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      have e : (∑ z ∈ L, block v z) = weight v * ∑ h, item v h := by
        unfold block
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨v,hv,Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩))]
      unfold total
      rw [← e]
      simp only [finish, map_sum, Finset.mul_sum]
    _ = ∑ v ∈ Z, total v := by
      symm
      refine Finset.sum_subset (Finset.subset_union_left) fun v hv hn => ?_
      have hj := (hR v hv).2
      have hz : term v = 0 := by
        by_contra ne
        exact hn ((hZ v).mpr ⟨⟨(hR v hv).1, ne⟩,hj⟩)
      have mk := bigJFixed_marked_correlator ω degx pos (novikovDegree Y)
        (eulerNormalizationTwistedCorrelator F hw V) φ deg n v.2.1
        (Fin.snoc (α := fun _ => ℕ) v.2.2.1 j) (1 ⊗ₜ[ℂ] φ v.2.2.2.1) g counts
      simp only [Fin.snoc_castSucc, ← hinput] at mk
      unfold term at hz
      rw [eulerJTerm_def] at hz
      dsimp only at hz
      rw [hj, ← mk] at hz
      have zz : eulerStageTwist ω degx pos (novikovDegree Y) (deg v.2.2.2.1 : ℤ) n
          (weight v * ∑ h, item v h) = 0 :=
        bigJFixed_vertex_zero F hw V φ v.2.2.2.1 ω degx pos n j _ hz
      exact mul_eq_zero_of_right _ zz

end HodgeAtoms
