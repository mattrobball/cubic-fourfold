module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_bridge
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_tangent_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_tangent

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.divisor_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.m_divisor_ordinary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cor_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cor_string_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open scoped Classical
open Polynomial AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

theorem novikovDivisor_stage {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [DirectSum.GRing M]
    [Module (Polynomial ℂ) (DirectSum ℕ M)] {D I O : Type} [Fintype O] [AddCommMonoid D] [Finset.HasAntidiagonal D] [LinearOrder I]
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (e : Fin N ↪o I) (odd : I → Bool)
    (BW : DirectSum ℕ M ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) (DirectSum ℕ M))
    (res : DirectSum ℕ M →+ OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hsurj : Function.Surjective res) (c : ℂ) (s : ℕ)
    (hP : ∀ x y, B (res x) (res y) = c * (BW x y).coeff s)
    (bulk : I → DirectSum ℕ M) (hbulk : ∀ t, b t = res (bulk (e t)))
    (corW : D → ℕ → List (DirectSum ℕ M) → Module.Dual (Polynomial ℂ) (DirectSum ℕ M))
    (ω : AmpleRealDivisorClass Y.scheme)
    (ι : D →+ effectiveNumericalCurveClasses Y.structureMap) (hι : Function.Injective ι)
    (hdown : ∀ x y d, x + y = ι d → ∃ u v, x = ι u ∧ y = ι v)
    (hC : ∀ d k xs y, cor (ι d) k (xs.map res) (res y) = c * (corW d k xs y).coeff s)
    (hsmul : ∀ d k (p : Polynomial ℂ) x xs,
      corW d k ((p • x) :: xs) = p • corW d k (x :: xs))
    (hresC : ∀ (r : ℂ) x, res (C r • x) = r • res x)
    (hnil : ∀ x, res ((X ^ (s + 1) : Polynomial ℂ) • x) = 0)
    (bW : Module.Basis O (Polynomial ℂ) (DirectSum ℕ M)) (oddb : O → Bool)
    (hodd : ∀ t, odd (e t) = decide (deg t % 2 = 1))
    (hpow : ∀ n : ℕ, n ≤ s → ∀ o, ∃ u,
      bulk (e u) = (X ^ n : Polynomial ℂ) • bW o ∧ odd (e u) = oddb o)
    (z : DirectSum ℕ M) (η : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2))
    (hz : res z = DirectSum.of _ 2 η)
    (t : Fin N) (o : O) (hx : ∃ v : M (deg t), bW o = DirectSum.of M (deg t) v)
    (ht : b t = res (bW o)) (ho : odd (e t) = oddb o)
    (d : D) (m : Fin N →₀ ℕ) (j : ℕ) :
    letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
    letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    letI : SecondCountableTopology (ComplexPoint Y.over) := ComplexPoint.secondCountableTopology Y.over
    let p := EquivariantConnection.gradedProductCoefficient BW odd bulk corW false z (bW o)
    (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2.choose η (ι d).1 •
      res (genusZeroFundamentalSolution BW bulk odd corW (bW o) (oddb o) d (m.mapDomain e) (j+1)) =
    res (fundamentalSolutionTangentCoefficient BW bulk odd corW bW oddb
      (fun dd mm => (bW.repr (p dd mm)).mapDomain (fun u => (u, 0))) d (m.mapDomain e)
      (-(j : ℤ))) -
      res z * res (genusZeroFundamentalSolution BW bulk odd corW (bW o) (oddb o) d (m.mapDomain e) j) := by
  letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
  letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.structureMap)
  letI : SecondCountableTopology (ComplexPoint Y.over) := ComplexPoint.secondCountableTopology Y.over
  intro p
  let : Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  let oddS := fun u => odd (e u)
  let pS := fun (dd : effectiveNumericalCurveClasses Y.structureMap) (mm : Fin N →₀ ℕ) =>
    let n := TauCeti.oddDegree (fun u => if oddS u then (1 : ZMod 2) else 0) mm
    ∑ i : Fin N, b.repr (res z) i • (((-1 : ℤ) ^ (if oddS i then n else 0)) •
      B.symm (descendantBulkCoefficient oddS mm (fun w =>
        cor dd 0 (b i :: gradedSign (fun k => Odd k ∧ Odd n) (b t) :: w.map b))))
  have hp (dd : D) (mm : Fin N →₀ ℕ) : res (p dd (mm.mapDomain e)) = pS (ι dd) mm :=
    ordinary_stage_divisor_product Y b deg hb B cor hIn e odd BW res hsurj c s hP bulk hbulk
      corW dd (ι dd) (hC dd 0) hodd z η hz t (bW o) hx ht mm
  have heq : (fun u => res (bulk (e u))) = ⇑b := funext fun u => (hbulk u).symm
  rw [tangent_stage e BW B corW cor res hsurj c s hresC hnil hP ι hι hdown hC hsmul
    bW bulk odd oddb b hbulk hpow p pS hp,
    gfs_stage e BW B corW cor res hsurj c s hP ι hι hC,
    gfs_stage e BW B corW cor res hsurj c s hP ι hι hC, heq, ← ht, ← ho]
  dsimp only [pS]
  rw [hz]
  exact genusZeroFundamentalSolution_divisor_basis_form Y b deg oddS hodd hb B cor hIn ω η
    (fun u => (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2.choose η u.1)
    (fun u k xs h => ordinaryCor_string Y B cor hIn u k xs h)
    (fun u k xs h y => ordinaryCor_divisor Y B cor hIn u k η xs h y)
    ⟨ordinaryCor_zero_three_zero Y B cor hIn, ordinaryCor_zero_three_succ Y B cor hIn⟩
    (ordinaryPairing_even_mul_left Y B cor hIn (q := 2) (by decide) η) t (ι d) m j

end HodgeAtoms
