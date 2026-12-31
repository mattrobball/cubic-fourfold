module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_lower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_convolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_negative
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry PowerSeries
open scoped IsMulCommutative
namespace HodgeAtoms
open Stack

/-- On a homogeneous Chow class apply the normalized Chern polynomials in
the prescribed order, cutting off the convolution at its original dimension. -/
theorem bigJFixed_central_product {k : Type} [Field k] {Y : StackOver (Spec (CommRingCat.of k))}
    (hY : IsSeparatedDMFiniteType Y) {I : Type} [Fintype I] [DecidableEq I]
    (F : I → StackFiniteLocallyFreeModule Y.X) (r : I → ℕ)
    (hF : ∀ a z x, ((F a).pullback z).rank x = r a)
    (B : Subalgebra ℚ (Module.End ℚ (DirectSum ℤ fun d => rationalChowGroup Y.X d)))
    [hcB : IsMulCommutative B] (c : ∀ a, Fin (r a) → B)
    (hc : ∀ a i, (c a i).val = chernOperationTotal Y hY (F a) _ (hF a) (i.val+1))
    {K M : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup M] [Module K M]
    [Module ℚ M] [IsScalarTower ℚ K M] (u : K) (q : I → ℚ)
    (L : ∀ d, rationalChowGroup Y.X d →ₗ[ℚ] M) (D : I → ℕ → Module.End K M)
    (hD : ∀ a i, i ≤ r a → ∀ d x, D a i (L d x) =
      L (d - (i : ℤ)) (chernOperationsDMStacks Y hY (F a) _ (hF a) i d x))
    (l : List I) (hl : l.Nodup) (hall : l.toFinset = Finset.univ)
    (m : ℤ) (x : rationalChowGroup Y.X m) (P : PowerSeries B) :
    let T := fun S : PowerSeries B => ∑ j ∈ Finset.range (m.toNat+1), u^j •
      L (m - (j : ℤ)) (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m-j)
        ((coeff j S).val (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m x)))
    (l.map fun a => ∑ i ∈ Finset.range (r a + 1), (algebraMap ℚ K (q a) * u)^i • D a i).prod (T P) =
      T ((∏ a, rescale (algebraMap ℚ B (q a)) (TauCeti.chernSeries (c a))) * P) := by
  intro T
  let : CommRing B := { Algebra.semiringToRing ℚ with mul_comm := hcB.is_comm.comm }
  let A := fun d => rationalChowGroup Y.X d
  let y := DirectSum.lof ℚ ℤ A m x
  let J (j : ℕ) : B →+ M := AddMonoidHom.mk'
    (fun b : B => u^j • L (m-j) (DirectSum.component ℚ ℤ A (m-j) (b.val y)))
    (by intro b d; simp [smul_add])
  have hJ (j) (hj : m.toNat+1 ≤ j) (b : B) : J j b = 0 := by
    have := rationalChowGroup_subsingleton_of_neg Y.X (m-j) (by omega)
    change u^j • L (m-j) _ = 0
    rw [Subsingleton.elim (DirectSum.component ℚ ℤ A (m-j) (b.val y)) 0, map_zero, smul_zero]
  let C := fun a => rescale (algebraMap ℚ B (q a)) (TauCeti.chernSeries (c a))
  have hC (a i) (hi : r a+1 ≤ i) : coeff i (C a) = 0 := by
    simp [C, coeff_rescale, TauCeti.coeff_chernSeries, show i ≠ 0 by omega,
      show ¬ i - 1 < r a by omega]
  have e : (l.map C).prod = ∏ a, C a := by rw [← List.prod_toFinset _ hl, hall]
  have H := bigJFixed_central_convolution _ J hJ (fun a => r a+1) C
    (fun a i => (algebraMap ℚ K (q a) * u)^i • D a i) hC (fun a i hi j b =>
      bigJFixed_central_lower hY (F a) _ (hF a) B (c a) (hc a) u (q a) L (D a)
        (hD a) m i hi j (b.val y)) l P
  rw [e] at H
  exact H
end HodgeAtoms
