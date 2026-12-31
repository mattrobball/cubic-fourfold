module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_convergent
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.cone_family_substitution
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.result
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.chart
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_glue
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_operator
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.big_j_order
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.big_j_repeated
import Mathlib.Tactic
public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical LaurentPolynomial TensorProduct DirectSum
namespace HodgeAtoms
open QRR
variable (Y : SmoothProjectiveComplexVariety)
local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
local notation "toC" => DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))

/-- Common line theorem at the output of twisted-cone substitution.
The input is in λ, the partial fractions in the signed coordinate L. -/
theorem lineSubstitution_finite
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {Lam ZG DW BW I : Type} [AddCommGroup Lam] [AddCommGroup ZG] [AddCommMonoid DW]
    [LinearOrder BW] [Nonempty BW] [Fintype I] [LinearOrder I] [Nonempty I]
    -- the lattice and the curve classes of the ambient space
    (Eff : AddSubmonoid Lam) (rk : Lam →+ ℤ) (hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y)
    (hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite)
    (coord : DW →+ Lam) (hcoordEff : ∀ d, coord d ∈ Eff) (hcoordInj : ∀ d, coord d = 0 → d = 0)
    (hfib : ∀ l, {d | coord d = l}.Finite)
    (degLam : Lam →+ ℤ) (hdegLam : ∀ l, Even (degLam l)) (θW : BW → ℤ) (degree : I → ℕ)
    -- the curve classes of the fixed divisor
    (DZc : AddSubmonoid ZG) (RK : ZG →+ ℤ) (hDZrk : ∀ y ∈ DZc, y ≠ 0 → 0 < RK y)
    (hDZTop : ∀ n : ℤ, {y ∈ DZc | RK y ≤ n}.Finite)
    (push : ZG →+ Lam) (rd : ZG →+ ℤ) (hpushEff : ∀ y ∈ DZc, push y ∈ Eff)
    (hpushInj : ∀ y ∈ DZc, push y = 0 → y = 0) (hpushFin : ∀ l, {y ∈ DZc | push y = l}.Finite)
    (e : effectiveNumericalCurveClasses Y.structureMap →+ ZG) (he : Function.Injective e)
    (hrange : ∀ y, y ∈ DZc ↔ ∃ d, e d = y)
    (hc1 : ∀ d, degLam (push (e d)) - 2 * rd (e d) = 2 * numericalTangentFirstChernDegree
      (k := Complex) (X := Y.over.left) (TopologicalSpace.dim Y.over.left) d)
    (s : Lam) (hs : degLam s = 2)
    (channel : Lam →+ ℤ) (hsplit : channel s = 1) (hflat : ∀ l ∈ Eff, channel l = 0)
    (C : AddSubmonoid Lam)
    (hEx : ∀ d, push (e d) - rd (e d) • s ∈ C)
    (bound : ℤ) (hb : 2 ≤ bound)
    (hbound : ∀ d, degLam (push (e d)) - 2 * rd (e d) ≤ bound * rk (push (e d)))
    (a₀ : BW) (ha₀ : θW a₀ ≤ bound)
    (a : ℤ) (ha : a = -1 ∨ a = 1) (ha0 : 0 ∉ ({a} : Finset ℤ))
    (V : ({a} : Finset ℤ) → FiniteLocallyFreeSheaf Y.scheme)
    (ρ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2))
    (hδ : ∀ d, ∀ β ∈ representedStableMapHomologyClasses Y.over d,
      ((TopCat.of (ComplexPoint Y.over)).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ 2 ρ).hom
          ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
            (TopCat.of (ComplexPoint Y.over)) 2
            (HodgeAtoms.IntegralKronecker.homologyComparison
              (TopCat.of (ComplexPoint Y.over)) 2 β)) = (rd (e d) : ℚ))
    (E : HC)
    -- the restricted J-function
    (φ : Module.Basis I ℂ HC) (series : DW → (BW →₀ ℕ) → LaurentSeries (LaurentPolynomial HC))
    (ha00 : ∀ i n k, centerDescendantInputCoefficient φ series i n k 0 0 = 0)
    (hk : ∀ d m, ∃ c : ℕ, ∀ b : I ×ₗ (ℕ ×ₗ ℤ), centerDescendantInputCoefficient φ series
      (ofLex b).1 (ofLex (ofLex b).2).1 (ofLex (ofLex b).2).2 d m ≠ 0 →
        (ofLex (ofLex b).2).2 ≤ (c : ℤ))
    (hkfin : ∀ d m (t : ℤ), {b : I ×ₗ (ℕ ×ₗ ℤ) | (ofLex (ofLex b).2).2 = t ∧
      centerDescendantInputCoefficient φ series (ofLex b).1 (ofLex (ofLex b).2).1
        (ofLex (ofLex b).2).2 d m ≠ 0}.Finite)
    (hdeg : ∀ (b : I ×ₗ (ℕ ×ₗ ℤ)) d m, centerDescendantInputCoefficient φ series
      (ofLex b).1 (ofLex (ofLex b).2).1 (ofLex (ofLex b).2).2 d m ≠ 0 →
        (2 - (degree (ofLex b).1 : ℤ) - 2 * ((ofLex (ofLex b).2).1 : ℤ)) -
            2 * (ofLex (ofLex b).2).2 =
          degLam (coord d) + m.sum (fun j n => (n : ℤ) * θW j) ∧
        (Odd (degree (ofLex b).1 : ℤ) ↔ Odd (m.sum fun j n => (n : ℤ) * θW j)))
    (hseries : ∀ d m, (∃ j, Odd (θW j) ∧ 1 < m j) → series d m = 0)
    (hcoord : Function.Injective coord)
    (P : DW → (BW →₀ ℕ) → Polynomial (LaurentPolynomial HC))
    (B : DW → (BW →₀ ℕ) → ℕ+ →₀ LaurentPolynomial HC)
    (hpf : ∀ d m n, (divisorTransformPartialFractionExpansion (LaurentPolynomial.C E)
        (P d m) (B d m)).coeff n = ((a : ℂ) ^ n) • (series d m).coeff n)
    (out : Lam → (BW →₀ ℕ) → LaurentPolynomial HC)
    (hmode : ∀ d m (k : ℤ), out (coord d + k • s) m =
      (divisorTransform (LaurentPolynomial.C E)
        (divisorTransformPartialFractionExpansion (LaurentPolynomial.C E) (P d m) (B d m))).coeff (-k))
    (hoff : ∀ l, (¬∃ d : DW × ℤ, coord d.1 + d.2 • s = l) → ∀ m, out l m = 0)
    (hsupp : ∀ l, l ∉ C → ∀ m, out l m = 0)
    (J : effectiveNumericalCurveClasses Y.structureMap → ((I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) → ℤ →
      LaurentPolynomial HC)
    (hJ : J = twistedBigJCoefficient φ degree (dualVectors Y φ)
      (gradedBundleEquivariantEulerClass Y {a} V) (eulerNormalizationTwistedCorrelator Y ha0 V))
    (hbridge : ∀ (hEff : ∀ x ∈ effMonomialCone (BW := BW) Eff,
        {fs : List (Lam × (BW →₀ ℕ)) |
          (∀ y ∈ fs, y ∈ effMonomialCone (BW := BW) Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
      (α : I ×ₗ (ℕ ×ₗ ℤ) → TwistSeries (familyTwist θW (effMonomialCone Eff) hEff))
      (u : effectiveNumericalCurveClasses Y.structureMap →
        TwistSeries (familyTwist θW (effMonomialCone Eff) hEff)),
      (∀ b s, (α b).coeff s = if s ∈ (familyTwist θW (effMonomialCone Eff) hEff).K ∧
          (familyTwist θW (effMonomialCone Eff) hEff).good s then
        ∑ d ∈ (hfib s.1).toFinset, centerDescendantInputCoefficient φ series (ofLex b).1
          (ofLex (ofLex b).2).1 (ofLex (ofLex b).2).2 d s.2 else 0) →
      (∀ b, (α b).coeff 0 = 0) →
      (∀ d s, (u d).coeff s = if s = (push (e d), 0) then 1 else 0) →
      ∀ s, (s ∈ (familyTwist θW (effMonomialCone Eff) hEff).K ∧
          (familyTwist θW (effMonomialCone Eff) hEff).good s) → ∀ p a : ℤ,
        ∑ d ∈ (hfib s.1).toFinset, ((series d s.2).coeff (-a)).coeff (p - 1) =
          ∑ᶠ x : effectiveNumericalCurveClasses Y.structureMap × ((I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ),
            (u x.1 * superMonomial α x.2).coeff s • (J x.1 x.2 p).coeff a)
    (hfin :
      let D := effectiveNumericalCurveClasses Y.structureMap
      let L := I ×ₗ (ℕ ×ₗ ℤ)
      let θ (b : L) := (degree (ofLex b).1 : ℤ)
      let off (d : D) (m : L →₀ ℕ) := rd (e d) -
        m.sum (fun b k => (k : ℤ) * (ofLex (ofLex b).2).2)
      let wt (x : D × ℤ) (m : L →₀ ℕ) :=
        2 * numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left)
          (TopologicalSpace.dim Y.over.left) x.1 - 2 * x.2 +
        m.sum (fun b k => (k : ℤ) * (2 - θ b - 2 * ((ofLex (ofLex b).2).1 : ℤ)))
      ∀ U : Finset L, let emb := Function.Embedding.subtype (· ∈ U)
      ∃ (f : D → (↥U →₀ ℕ) → LaurentSeries (LaurentPolynomial HC))
        (t : D × ℤ → (↥U →₀ ℕ) → HC) (v : D × ℤ → (↥U →₀ ℕ) → Polynomial HC),
        (∀ d m j p, ((f d m).coeff j).coeff p =
          (a : ℂ) ^ j • (J d (m.embDomain emb) (p+1)).coeff (-j)) ∧
        t 0 0 = 0 ∧ v 0 0 = 1 ∧
        (∀ x m, x.2 < 0 ∨ (∃ b : ↥U, Odd (θ b.1) ∧ 1 < m b) → t x m = 0 ∧ v x m = 0) ∧
        (∀ x m, (∀ n : ℕ, (t x m) n ≠ 0 → (n : ℤ) + wt x (m.embDomain emb) = 2) ∧
          ∀ k n : ℕ, ((v x m).coeff k) n ≠ 0 →
            (n : ℤ) + 2 * (k : ℤ) + wt x (m.embDomain emb) = 0) ∧
        OrdinaryFourierSolutionValue Y (fun b : ↥U => θ b.1) (fun d => (d, (0 : ℤ)))
          (fun _ => 1) t v
          (fun x m p => ((divisorTransform (LaurentPolynomial.C E) (f x.1 m)).coeff
            (x.2 + off x.1 (m.embDomain emb))).coeff p)) :
    ∃ Q : FourierChartFactors (ComplexPoint Y.over) Lam BW C degLam θW,
      Q.primary 0 0 = 0 ∧ Q.regular 0 0 = 1 ∧ Q.primary s 0 = 0 ∧
      OrdinaryFourierSolutionValue Y θW (fun d => push (e d) - rd (e d) • s)
        (fun _ => 1) Q.primary Q.regular (fun l m z => (out l m).coeff z) := by
  let D := effectiveNumericalCurveClasses Y.structureMap
  let L := I ×ₗ (ℕ ×ₗ ℤ)
  let θ (b : L) := (degree (ofLex b).1 : ℤ)
  let wt (x : D × ℤ) (m : L →₀ ℕ) :=
    2 * numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left)
      (TopologicalSpace.dim Y.over.left) x.1 - 2 * x.2 +
    m.sum (fun b k => (k : ℤ) * (2 - θ b - 2 * ((ofLex (ofLex b).2).1 : ℤ)))
  have hne : (a : ℂ) ≠ 0 := by rcases ha with h|h <;> simp [h]
  obtain ⟨G,hG,hGf⟩ := exists_signedDivisorTransform (LaurentPolynomial.C E) (a : ℂ)
  have raw (d : D) (m : L →₀ ℕ) :
      ∃ g : LaurentSeries (LaurentPolynomial HC),
        ∀ j p, (g.coeff j).coeff p = (J d m (p+1)).coeff (-j) := by
    let emb := Function.Embedding.subtype (· ∈ m.support)
    obtain ⟨n,hn⟩ := (Finsupp.mem_range_embDomain_iff emb m).mpr
      (fun i hi => ⟨⟨i,hi⟩,rfl⟩)
    obtain ⟨f,_,_,hf,_⟩ := hfin m.support
    refine ⟨{ coeff := fun j => ((a : ℂ) ^ j)⁻¹ • (f d n).coeff j
              isPWO_support' := (f d n).isPWO_support'.mono (by
                intro j hj
                exact fun hz => hj (by
                  change (f d n).coeff j = 0 at hz
                  simp [hz])) },?_⟩
    intro j p
    change (((a : ℂ) ^ j)⁻¹ • (f d n).coeff j).coeff p = _
    rw [AddMonoidAlgebra.coeff_smul_apply, hf, hn, inv_smul_smul₀ (zpow_ne_zero _ hne)]
  choose input hi using raw
  let A (x : D × ℤ) (m : L →₀ ℕ) := (G (input x.1 m)).coeff
    (x.2 + (rd (e x.1) - m.sum fun b n => (n : ℤ) * (ofLex (ofLex b).2).2))
  let prop (x : D × ℤ) (m : L →₀ ℕ) (t : HC) (v : Polynomial HC) :=
    (∀ n : ℕ, t n ≠ 0 → (n : ℤ) + wt x m = 2) ∧
    ∀ k n : ℕ, (v.coeff k) n ≠ 0 → (n : ℤ) + 2 * (k : ℤ) + wt x m = 0
  have glue := lineFactorPair_glue Y θ A prop (by
    intro U
    let emb := Function.Embedding.subtype (· ∈ U)
    obtain ⟨f,t,v,hf,ht,hv,hs',hp,hsol⟩ := hfin U
    have heq (d : D) (m : ↥U →₀ ℕ) :
        G (input d (m.embDomain emb)) = divisorTransform (LaurentPolynomial.C E) (f d m) := by
      apply hGf
      intro j
      ext p
      rw [AddMonoidAlgebra.coeff_smul_apply, hi, hf]
    refine ⟨t,v,ht,hv,hs',hp,?_⟩
    convert hsol using 1
    funext x m p
    unfold A
    rw [heq x.1 m])
  obtain ⟨τ,v,_,hv0,hs',hp,hval⟩ := glue
  have hex (d : D) : e d ∈ DZc := (hrange _).mpr ⟨d,rfl⟩
  obtain ⟨σ,u,hsu,hσdeg,hudeg,hσ0,hu0,hcon⟩ :=
    exists_center_convergentValue Y Eff rk hrk hEffTop coord hcoordEff hcoordInj hfib
      degLam hdegLam θW degree DZc RK hDZrk hDZTop push rd hpushEff hpushInj hpushFin
      e he hrange hc1 φ series ha00 hk hkfin hdeg hseries J
      (by rw [hJ]; exact fun d m h p => twistedBigJCoefficient_of_repeated _ _ _ _ _ d m h p)
      (by rw [hJ]; exact fun d => twistedBigJCoefficient_order_bound _ _ _ _ _ d (eulerNormalizationTwistedCorrelator_order_bound Y ha0 V d))
      hbridge ρ hδ 0 0 (by simp) IsNilpotent.zero 1 one_ne_zero G hG input
      (fun d m k p => by rw [hi, neg_neg]) τ v (by simpa using hv0) hs'
      (fun x m n hn => Classical.byContradiction fun h => hn ((hp x m).1 n h))
      (fun x m k n hn => Classical.byContradiction fun h => hn ((hp x m).2 k n h))
      (by simpa only [zero_mul, map_zero, IsNilpotent.exp_zero, one_mul, one_smul] using hval)
  refine lineSubstitution_chart Y θW Eff rk hrk hEffTop degLam hdegLam C s hs
    channel hsplit hflat (fun d => (push (e d),rd (e d))) (fun d => hpushEff _ (hex d))
    (by simp) ?_ ?_ hEx hc1 bound hb hbound a₀ ha₀ coord hcoord hcoordEff hfib
    σ u (by simpa using hσ0) (by simpa using hu0) hsu hσdeg hudeg
    (fun l m z => (out l m).coeff z) ?_ ?_ ?_
  · intro d hd h
    exact hd (he ((hpushInj _ (hex d) h).trans (map_zero e).symm))
  · intro x
    apply ((hpushFin x.1).preimage he.injOn).subset
    intro d h
    exact ⟨hex d, congrArg Prod.fst h⟩
  · intro l hl m z
    rw [hoff l hl]
    rfl
  · intro l hl m z
    rw [hsupp l hl]
    rfl
  · have hmode' (d m k) : out (coord d + k • s) m = (G (series d m)).coeff (-k) := by
      rw [hmode, hGf _ _ (hpf d m)]
    simp only [map_zero, zero_mul, IsNilpotent.exp_zero, one_mul, one_smul,
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hcon
    simpa only [hmode', neg_neg] using hcon
end HodgeAtoms
