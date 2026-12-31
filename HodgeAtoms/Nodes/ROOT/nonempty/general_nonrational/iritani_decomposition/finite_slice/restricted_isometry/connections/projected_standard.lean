module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.connection_coefficients
public import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison.point
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.graph_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.derivative_readings
public section
open scoped TensorProduct
namespace HodgeAtoms

local notation "Cl[" F "]" => OrdinaryCohomologyRing F ℂ

/-- One derivative of the common input gives standard connection columns
for the base and all center branches, after changing the coefficient weight. -/
theorem finiteSlice_projected_standard_columns
    {V Ft FX FZ L J : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace Ft] [TopologicalSpace FX] [TopologicalSpace FZ]
    [AddCommMonoid L] [LinearOrder J]
    {G : Σ' (carrier : ℤ → Submodule ℂ V) (levels : ∀ w, ℕ → Submodule ℂ (carrier w)),
      ∀ w, Antitone (levels w)} {r : ℕ}
    (chamber allowed : L × ℤ → Prop) (wt deg : L × ℤ → ℤ) (θ : J → ℤ)
    (sub : L × ℤ → L × ℤ) (h0 : allowed 0) (hd : deg 0 = 0)
    (maps : FourierProjectionMaps G
      (fourierTargetPositivePiece Ft L J chamber wt θ)
      (fourierTargetPositivePiece FX L J allowed deg θ)
      (fourierTargetPositivePiece FZ L J allowed deg θ) r)
    {A B K IX IZ P : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    [Fintype K] [Fintype IX] [Fintype IZ]
    (e : A ≃ₐ[ℂ] B) (ι : (IX ⊕ (Fin (r-1) × IZ)) ≃ K)
    (bT : Module.Basis K ℂ Cl[Ft]) (bX : Module.Basis IX ℂ Cl[FX])
    (bZ : Module.Basis IZ ℂ Cl[FZ])
    (l : P → L × ℤ) (m : P → J →₀ ℕ) (n : P → ℕ)
    (a : P → A → ℂ) (c : P → B →ₗ[ℂ] ℂ) (s : P → ℤ)
    (hc : ∀ p x, c p (e x) = s p • a p x)
    (D S : B → B)
    (T : B ⊗[ℂ] Cl[Ft] → B ⊗[ℂ] Cl[Ft])
    (X : B ⊗[ℂ] Cl[FX] → B ⊗[ℂ] Cl[FX])
    (Z : Fin (r-1) → B ⊗[ℂ] Cl[FZ] → B ⊗[ℂ] Cl[FZ])
    (ht : ∀ x y, T (x+y) = T x + T y) (hx : ∀ x y, X (x+y) = X x + X y)
    (hz : ∀ j x y, Z j (x+y) = Z j x + Z j y)
    (st : ∀ b x, T (b • x) = D b • x + S b • T x)
    (sx : ∀ b x, X (b • x) = D b • x + S b • X x)
    (sz : ∀ j b x, Z j (b • x) = D b • x + S b • Z j x) :
    let I := IX ⊕ (Fin (r-1) × IZ)
    ∀ (M N : Module.End A (I → A)) (_ : IsUnit M) (ψ : I → K → B),
    let Ψ := N * Ring.inverse M
    let t (x : I → A) := ∑ k, e (x (ι.symm k)) ⊗ₜ[ℂ] bT k
    let u (x : I → A) := ∑ i, e (x (.inl i)) ⊗ₜ[ℂ] bX i
    let v (j : Fin (r-1)) (x : I → A) := ∑ i, e (x (.inr (j,i))) ⊗ₜ[ℂ] bZ i
    (∀ i j, ψ i (ι j) = e (Ψ (Pi.basisFun A I j) i)) →
    (∀ (x y : I → A) w f g h, LaurentFourierComparison maps sub {p | allowed p} deg θ w f g h →
      (∀ p, (f (l p) (m p)).coeff (n p) = s p • ∑ i, a p (x i) • bT (ι i)) →
      (∀ p, (g (l p) (m p)).coeff (n p) = s p • ∑ i, a p (y (.inl i)) • bX i) →
      (∀ j p, (h j (l p) (m p)).coeff (n p) = s p • ∑ i, a p (y (.inr (j,i))) • bZ i) →
      Ψ x = y) →
    (∀ i, ∃ (w : ℤ) (q : (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w)
        (G.2.1 w) (G.2.2 w)).lim) (f : L × ℤ → (J →₀ ℕ) → Polynomial Cl[Ft]),
      FourierCoefficientReindex sub (maps.blowup w q).val f ∧
      (∀ p, tensorCoefficient LinearMap.id (c p) ((TensorProduct.comm ℂ Cl[Ft] B).symm
        (T (t (M (Pi.basisFun A I i))))) = (f (l p) (m p)).coeff (n p)) ∧
      (∀ p, tensorCoefficient LinearMap.id (c p) ((TensorProduct.comm ℂ Cl[FX] B).symm
        (X (u (N (Pi.basisFun A I i))))) = ((maps.base w q).val (l p) (m p)).coeff (n p)) ∧
      ∀ j p, tensorCoefficient LinearMap.id (c p) ((TensorProduct.comm ℂ Cl[FZ] B).symm
        (Z j (v j (N (Pi.basisFun A I i))))) =
          ((maps.center j w q).val (l p) (m p)).coeff (n p)) →
    (∀ k, ∃ d : K → B, T (1 ⊗ₜ[ℂ] bT k) = ∑ k', d k' ⊗ₜ[ℂ] bT k' ∧
      X (∑ i, ψ (.inl i) k ⊗ₜ[ℂ] bX i) =
        ∑ i, (∑ k', d k' * ψ (.inl i) k') ⊗ₜ[ℂ] bX i) ∧
    ∀ j k, ∃ d : K → B, T (1 ⊗ₜ[ℂ] bT k) = ∑ k', d k' ⊗ₜ[ℂ] bT k' ∧
      Z j (∑ i, ψ (.inr (j,i)) k ⊗ₜ[ℂ] bZ i) =
        ∑ i, (∑ k', d k' * ψ (.inr (j,i)) k') ⊗ₜ[ℂ] bZ i := by
  intro I M N hM ψ Ψ t u v hψ graph hdv
  have both (i : I) : ∃ x y, Ψ x = y ∧ T (t (M (Pi.basisFun A I i))) = t x ∧
      X (u (N (Pi.basisFun A I i))) = u y ∧
      ∀ j, Z j (v j (N (Pi.basisFun A I i))) = v j y := by
    obtain ⟨w, q, f, hf, hfT, hfX, hfZ⟩ := hdv i
    have point := laurentFourierComparison_point maps sub {p | allowed p} deg θ w h0 hd q f hf
      (fun p m h => fourierCoefficientReindex_eq_zero hf p m fun d _ =>
        (mem_fourierTargetPositivePiece_iff.mp (maps.blowup w q).property).1 d m (Or.inr h))
      (fun p m h => (mem_fourierTargetPositivePiece_iff.mp (maps.base w q).property).1 p m (Or.inr h))
      (fun j p m h =>
        (mem_fourierTargetPositivePiece_iff.mp (maps.center j w q).property).1 p m (Or.inr h))
    refine finiteSlice_integral_derivative_readings e ι bT bX bZ a c s hc
      (T (t (M (Pi.basisFun A I i)))) (X (u (N (Pi.basisFun A I i))))
      (fun j => Z j (v j (N (Pi.basisFun A I i)))) Ψ ?_
    intro x y h1 h2 h3
    exact graph x y w _ _ _ point (fun p => (hfT p).symm.trans (h1 p))
      (fun p => (hfX p).symm.trans (h2 p)) (fun j p => (hfZ j p).symm.trans (h3 j p))
  constructor
  · refine finiteSlice_standard_columns_of_integral_graph e ι Sum.inl M N hM bT bX
      (fun i => ψ (.inl i)) (fun i => hψ (.inl i)) D S T X ht hx st sx ?_
    intro i
    obtain ⟨x,y,hxy,h1,h2,_⟩ := both i
    exact ⟨x,y,hxy,h1,h2⟩
  · intro j
    refine finiteSlice_standard_columns_of_integral_graph e ι (fun i => .inr (j,i)) M N hM bT bZ
      (fun i => ψ (.inr (j,i))) (fun i => hψ (.inr (j,i))) D S T (Z j) ht (hz j) st (sz j) ?_
    intro i
    obtain ⟨x,y,hxy,h1,_,h3⟩ := both i
    exact ⟨x,y,hxy,h1,h3 j⟩

end HodgeAtoms
