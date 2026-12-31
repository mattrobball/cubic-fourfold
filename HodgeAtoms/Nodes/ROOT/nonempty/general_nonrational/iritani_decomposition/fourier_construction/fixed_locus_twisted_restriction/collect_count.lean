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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.labelled_term
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.collect_padding.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.collect_deg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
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
open scoped Classical
/-- Collect the Laurent word formula in a finite Euler stage. The parity of each branch enters the order of the coefficients, while counting allocations of the labels supplies the multinomial factor. -/
theorem bigJFixed_collect_count :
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
        ∀ (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ), (∀ (m : ℕ) (d : Γ), (d ≠ 0 ∨ 3 ≤ m+1) → ∀ idx k l,
          D m d idx k l ≠ 0 → Even (∑ i, δ (idx i))) →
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
        let stable := JIndex (effectiveNumericalCurveClasses F.over.hom) ν
        ∀ j : ℕ,
        let res := fun x : M => E.symm (borelCohomologyRingPullback (R := ℂ)
          (Point.continuousMap i) heq x)
        ∀ (val : ∀ m : ℕ, Γ → (Fin m → Fin N) → (Fin (m+1) → ℕ) → LaurentPolynomial ℂ),
        ∀ (p : ℕ), p < 2 → ∀ c : Fin N → Polynomial ℂ,
          (∀ l, δ l % 2 ≠ p → c l = 0) →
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
        ∀ W : Finset (Σ m : ℕ, Γ × (Fin m → ℕ)),
          (∀ x ∈ W, x ∈ stableY) →
          (∀ x ∈ stableY, x ∉ W → entry x = 0) →
        ∀ R : Finset (Σ m : ℕ, effectiveNumericalCurveClasses F.over.hom × (Fin m → ℕ) × ν × ℕ),
          (∀ v ∈ R, v ∈ stable ∧ v.2.2.2.2 = j) →
          (∀ v ∈ stable, v.2.2.2.2 = j → v ∉ R → ∀ h, weight v * item v h = 0) →
        ∀ (m₀ : ℕ) (d₀ : Γ),
        let Centre := effectiveNumericalCurveClasses F.over.hom
        let coord := fun (x : M) (r : ν) => TensorProduct.rid ℂ (LaurentPolynomial ℂ)
          ((φ.coord r).lTensor (LaurentPolynomial ℂ)
            (TauCeti.toLaurentTensor ℂ (CohomologyRing F) (res x)))
        let summand := bigJFixed_labelledTerm (Γ := ↥Γ) (Centre := ↥Centre) (ν := ν) (N := N) emb δ
          (fun l => coord (b l)) (fun l => coord (bd l)) (coord (∑ l, c l • b l)) D
          (fun s d u => eulerNormalizationTwistedCorrelator F hw V s d (fun i => φ (u i)))
          m₀ d₀ j
        let bareCorr := fun (v : (Σ m : ℕ, Centre × (Fin m → ℕ) × ν × ℕ)) (h : Fin v.1 → Fin (q+1)) =>
            eulerStageCorrelator ω degx pos (novikovDegree Y)
              (eulerNormalizationTwistedCorrelator F hw V) φ deg n v.2.1
              (Fin.snoc (α := fun _ => B) (fun l : Fin v.1 => g (h l) (v.2.2.1 l)) (1 ⊗ₜ[ℂ] φ v.2.2.2.1))
              (Fin.snoc (α := fun _ => ℕ) v.2.2.1 j)
        (∀ (s : ℕ) (e : Centre) (t : Fin s → ℕ) (σ : Fin m₀ → Fin s) (d : Fin s → Γ) (k : Fin m₀ → ℕ),
          let L := fun i => Finset.univ.filter fun a => σ a = i
          let f := fun i => (L i).orderEmbOfFin rfl
          let matchesSlot := fun (i : Fin s) (u : Fin (q+1)) =>
            Fin.snoc (α := fun _ => Prop)
              (fun z => ix z = ⟨(L i).card, d i, fun a => k (f i a)⟩)
              ((L i).card = 1 ∧ d i = 0 ∧ ∀ a, σ a = i → k a = t i) u
          (∑ w : Fin m₀ → Fin N, eulerStageTwist ω degx pos (novikovDegree Y) p n
            (scale ⟨m₀,d₀,k⟩ * factors ⟨m₀,d₀,k⟩ w) * a (summand w k ⟨s,e,t,σ,d⟩)) =
          if (e ≠ 0 ∨ 3 ≤ s + 1) ∧ @Add.add Γ inferInstance (emb e) (∑ i, d i) = d₀ then
            ∑ r : ν, finish r (((m₀.factorial : ℂ)⁻¹) •
              (weight ⟨s,e,t,r,j⟩ * ∑ h : Fin s → Fin (q+1),
                if ∀ i, matchesSlot i (h i) then bareCorr ⟨s,e,t,r,j⟩ h else 0))
          else 0) →
        ((d₀ ≠ 0 ∨ 3 ≤ m₀+1) → ∃ L : Finset (Σ s : ℕ, Centre × (Fin s → ℕ) × (Fin m₀ → Fin s) × (Fin s → Γ)),
          (∀ w k graph, graph ∉ L → summand w k graph = 0) ∧
          ∀ w k, val m₀ d₀ w (Fin.snoc (α := fun _ => ℕ) k j) = ∑ graph ∈ L, summand w k graph) →
          (∑ x ∈ W, if (x.1, x.2.1) = (m₀,d₀) then entry x else 0) =
            ∑ v ∈ R, finish v.2.2.2.1 (∑ h : Fin v.1 → Fin (q+1),
              if grade v h = (m₀,d₀) then weight v * item v h else 0) := by
  intro Y inst A hA F i hi hfixed Wt hw V hV J ord degx pos hpos ν ft de φ deg hdeg
    ω H heq N M b δ bd hb hbd Γ t ht htpar ht0 n restrict E hres B D hD input stableY q ix
    hinj hix raw counts g hraw emb stable j res val p hp c hc a scale factors entry weight item
    legs grade finish W hW hout R hR hRout m₀ d₀ Centre coord summand bareCorr hgraph hL
  let fin (r : ν) : EulerStage ω degx pos n →+ EulerStage ω degx pos n :=
    { toFun := finish r
      map_zero' := by
        unfold finish
        have hz : (eulerStageTwist ω degx pos (novikovDegree Y) (deg r : ℤ) n) 0 = 0 := (eulerStageTwist ω degx pos (novikovDegree Y) (deg r : ℤ) n).map_zero'
        rw [hz, mul_zero]
      map_add' := by
        intro x y
        unfold finish
        have ha : (eulerStageTwist ω degx pos (novikovDegree Y) (deg r : ℤ) n) (x+y) =
            (eulerStageTwist ω degx pos (novikovDegree Y) (deg r : ℤ) n) x +
            (eulerStageTwist ω degx pos (novikovDegree Y) (deg r : ℤ) n) y :=
          (eulerStageTwist ω degx pos (novikovDegree Y) (deg r : ℤ) n).map_add' x y
        rw [ha, mul_add] }
  let Vertex := Σ s : ℕ, Centre × (Fin s → ℕ) × ν × ℕ
  have hv (v : Vertex) : v ∈ stable ↔ ¬ (v.1 = 0 ∧ v.2.1 = 0) ∧ ¬ (v.1 = 1 ∧ v.2.1 = 0) :=
    mem_JIndex_iff _ _ _ _ _
  have hv' (v : Vertex) : v ∈ stable ↔ (v.2.1 ≠ 0 ∨ 3 ≤ v.1 + 1) := by
    rw [hv]
    by_cases he : v.2.1 = 0 <;> simp [he]
    omega
  by_cases hs : d₀ ≠ 0 ∨ 3 ≤ m₀+1
  · obtain ⟨L,hoff,hval⟩ := hL hs
    let value := fun (k : Fin m₀ → ℕ)
        (graph : Σ s : ℕ, Centre × (Fin s → ℕ) × (Fin m₀ → Fin s) × (Fin s → Γ)) =>
      ∑ w : Fin m₀ → Fin N, eulerStageTwist ω degx pos (novikovDegree Y) p n
        (scale ⟨m₀,d₀,k⟩ * factors ⟨m₀,d₀,k⟩ w) * a (summand w k graph)
    let target := fun (v : Vertex) (h : Fin v.1 → Fin (q+1)) =>
      fin v.2.2.2.1 (weight v * item v h)
    let term := fun (v : Vertex) (h : Fin v.1 → Fin (q+1)) =>
      fin v.2.2.2.1 (((m₀.factorial : ℂ)⁻¹) • (weight v * bareCorr v h))
    refine Eq.trans ?_ ((bigJFixed_collect_finite (m := m₀) (Γ := ↥Γ) (Centre := ↥Centre)
      ix d₀ j emb W entry ?_ R ?_ target ?_ L value ?_ ?_ term ?_ ?_).trans ?_)
    · refine sum_congr rfl fun x _ => ?_
      split <;> rfl
    · intro k hk
      apply hout _ _ hk
      change ¬ (m₀ = 0 ∧ d₀ = 0) ∧ ¬ (m₀ = 1 ∧ d₀ = 0)
      rcases hs with h | h
      · simp [h]
      · constructor <;> intro he <;> omega
    · exact fun v h => ⟨(hv' v).mp (hR v h).1,(hR v h).2⟩
    · intro v h hvR h'
      unfold target
      rw [hRout v ((hv' v).mpr h.1) h.2 hvR h', map_zero]
    · intro k
      simp only [entry,value,hval,map_sum,mul_sum]
      rw [sum_comm]
    · intro k graph hg
      simp only [value,hoff _ _ graph hg,map_zero,mul_zero,sum_const_zero]
    · intro v h hcount
      unfold target term
      rw [← map_nsmul]
      congr 1
      dsimp only [item]
      rw [hcount, map_div₀, map_natCast, map_natCast]
      simp only [bareCorr, div_eq_mul_inv, mul_smul_comm,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      rfl
    · intro s e t' σ d k A' f
      unfold value
      rw [hgraph]
      split <;> split <;> try contradiction
      case isFalse.isFalse => rfl
      refine sum_congr rfl fun r _ => ?_
      change fin r _ = _
      rw [mul_sum, Finset.smul_sum, map_sum]
      refine sum_congr rfl fun h _ => ?_
      split <;> first | rfl | rw [mul_zero, smul_zero, map_zero]
    · refine sum_congr rfl fun v _ => ?_
      change _ = fin v.2.2.2.1 _
      rw [map_sum]
      refine sum_congr rfl fun h _ => ?_
      unfold grade target
      split <;> split <;> try contradiction
      · rfl
      · exact (fin v.2.2.2.1).map_zero.symm
  · push Not at hs
    have hm : m₀ ≤ 1 := by omega
    obtain ⟨ha,hemb⟩ := bigJFixed_collect_deg Y F i A hA
    have hsum (s : ℕ) (f : Fin s → Γ) (he : ∑ l, f l = 0) (l : Fin s) : f l = 0 :=
      (ha _ _ ((add_sum_erase _ f (mem_univ l)).trans he)).1
    have hbranch (u : Fin q) : counts u.castSucc ≠ 0 ∨ legs u.castSucc ≠ 0 := by
      simp only [counts,legs,Fin.snoc_castSucc]
      exact or_iff_not_imp_left.mpr fun hu hd => (hix u).1 ⟨not_not.mp hu,hd⟩
    trans 0
    · exact sum_eq_zero fun x hx => ite_eq_right
        (bigJFixed_collect_unstable_left hm hs.1 hW x hx)
    · symm
      refine sum_eq_zero fun v hvR => ?_
      change fin v.2.2.2.1 _ = 0
      refine Eq.trans (congrArg (fin v.2.2.2.1) ?_) (fin v.2.2.2.1).map_zero
      refine sum_eq_zero fun h _ => ite_eq_right ?_
      rw [hs.1]
      exact bigJFixed_collect_unstable_right (Γ := ↥Γ) (Centre := ↥Centre)
        emb counts legs (by simp [counts]) hbranch ha hsum hemb hm v.2.1 h ((hv v).mp (hR v hvR).1)

end HodgeAtoms
