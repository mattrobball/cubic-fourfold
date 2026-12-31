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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.projected_standard
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.conjugate
public section
open scoped TensorProduct
namespace HodgeAtoms

local notation "Cl[" F "]" => OrdinaryCohomologyRing F ℂ

/-- Projected derivative readings in the cochain model give one common
expansion on the standard columns for the base and all center branches. -/
theorem finiteSlice_projected_cochain_columns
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
    {H U W : Type} [AddCommGroup H] [Module ℂ H] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W]
    (et : H ≃ₗ[ℂ] Cl[Ft]) (ex : U ≃ₗ[ℂ] Cl[FX]) (ez : W ≃ₗ[ℂ] Cl[FZ])
    (bt : K → H) (bx : IX → U) (bz : IZ → W)
    (hbt : ∀ i, et (bt i) = bT i) (hbx : ∀ i, ex (bx i) = bX i)
    (hbz : ∀ i, ez (bz i) = bZ i) :
    let I := IX ⊕ (Fin (r-1) × IZ)
    ∀ (M N : Module.End A (I → A)) (_ : IsUnit M) (ψ : I → K → B),
    let Ψ := N * Ring.inverse M
    let t (x : I → A) := ∑ k, e (x (ι.symm k)) ⊗ₜ[ℂ] bt k
    let u (x : I → A) := ∑ i, e (x (.inl i)) ⊗ₜ[ℂ] bx i
    let v (j : Fin (r-1)) (x : I → A) := ∑ i, e (x (.inr (j,i))) ⊗ₜ[ℂ] bz i
    (∀ i j, ψ i (ι j) = e (Ψ (Pi.basisFun A I j) i)) →
    (∀ (x y : I → A) w f g h, LaurentFourierComparison maps sub {p | allowed p} deg θ w f g h →
      (∀ p, (f (l p) (m p)).coeff (n p) = s p • ∑ i, a p (x i) • bT (ι i)) →
      (∀ p, (g (l p) (m p)).coeff (n p) = s p • ∑ i, a p (y (.inl i)) • bX i) →
      (∀ j p, (h j (l p) (m p)).coeff (n p) = s p • ∑ i, a p (y (.inr (j,i))) • bZ i) →
      Ψ x = y) →
    ∀ (D S : B → B)
    (T : B ⊗[ℂ] H → B ⊗[ℂ] H)
    (X : B ⊗[ℂ] U → B ⊗[ℂ] U)
    (Z : Fin (r-1) → B ⊗[ℂ] W → B ⊗[ℂ] W)
    (ht : ∀ x y, T (x+y) = T x + T y) (hx : ∀ x y, X (x+y) = X x + X y)
    (hz : ∀ j x y, Z j (x+y) = Z j x + Z j y)
    (st : ∀ b x, T (b • x) = D b • x + S b • T x)
    (sx : ∀ b x, X (b • x) = D b • x + S b • X x)
    (sz : ∀ j b x, Z j (b • x) = D b • x + S b • Z j x) ,
    (∀ i, ∃ (w : ℤ) (q : (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w)
        (G.2.1 w) (G.2.2 w)).lim) (f : L × ℤ → (J →₀ ℕ) → Polynomial Cl[Ft]),
      FourierCoefficientReindex sub (maps.blowup w q).val f ∧
      (∀ p, tensorCoefficient et.toLinearMap (c p) ((TensorProduct.comm ℂ H B).symm
        (T (t (M (Pi.basisFun A I i))))) = (f (l p) (m p)).coeff (n p)) ∧
      (∀ p, tensorCoefficient ex.toLinearMap (c p) ((TensorProduct.comm ℂ U B).symm
        (X (u (N (Pi.basisFun A I i))))) = ((maps.base w q).val (l p) (m p)).coeff (n p)) ∧
      ∀ j p, tensorCoefficient ez.toLinearMap (c p) ((TensorProduct.comm ℂ W B).symm
        (Z j (v j (N (Pi.basisFun A I i))))) =
          ((maps.center j w q).val (l p) (m p)).coeff (n p)) →
    ∀ k, ∃ d : K → B, T (1 ⊗ₜ[ℂ] bt k) = ∑ k', d k' ⊗ₜ[ℂ] bt k' ∧
      X (∑ i, ψ (.inl i) k ⊗ₜ[ℂ] bx i) =
        ∑ i, (∑ k', d k' * ψ (.inl i) k') ⊗ₜ[ℂ] bx i ∧
      ∀ j, Z j (∑ i, ψ (.inr (j,i)) k ⊗ₜ[ℂ] bz i) =
        ∑ i, (∑ k', d k' * ψ (.inr (j,i)) k') ⊗ₜ[ℂ] bz i := by
  classical
  intro I M N hM ψ Ψ t u v hψ graph D S T X Z ht hx hz st sx sz hdv
  obtain ⟨T', ht', st', ct, rt⟩ := finiteSlice_connection_conjugate et D S T ht st
  obtain ⟨X', hx', sx', cx, rx⟩ := finiteSlice_connection_conjugate ex D S X hx sx
  choose Z' hz' sz' cz rz using fun j => finiteSlice_connection_conjugate ez D S (Z j) (hz j) (sz j)
  have proj := finiteSlice_projected_standard_columns chamber allowed wt deg θ sub h0 hd maps
    e ι bT bX bZ l m n a c s hc D S T' X' Z' ht' hx' hz' st' sx' sz' M N hM ψ hψ graph
  have std := proj (by
    intro i
    obtain ⟨w,q,f,hf,htm,hxm,hzm⟩ := hdv i
    refine ⟨w,q,f,hf,?_,?_,?_⟩
    · intro p
      simpa only [t, map_sum, LinearEquiv.baseChange_tmul, hbt] using
        (ct (c p) (t (M (Pi.basisFun A I i)))).trans (htm p)
    · intro p
      simpa only [u, map_sum, LinearEquiv.baseChange_tmul, hbx] using
        (cx (c p) (u (N (Pi.basisFun A I i)))).trans (hxm p)
    · intro j p
      simpa only [v, map_sum, LinearEquiv.baseChange_tmul, hbz] using
        (cz j (c p) (v j (N (Pi.basisFun A I i)))).trans (hzm j p))
  intro k
  obtain ⟨d, hd, hxk⟩ := std.1 k
  refine ⟨d, (rt _ _).mp ?_, (rx _ _).mp ?_, ?_⟩
  · simpa only [map_sum, LinearEquiv.baseChange_tmul, hbt] using hd
  · simpa only [map_sum, LinearEquiv.baseChange_tmul, hbx] using hxk
  · intro j
    obtain ⟨d', hd', hzk⟩ := std.2 j k
    let β := Algebra.TensorProduct.basis B bT
    have he (r : B) (i : K) : r ⊗ₜ[ℂ] bT i = r • β i := by
      rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have heq : d' = d := by
      apply β.equivFun.symm.injective
      simpa only [Module.Basis.equivFun_symm_apply, he] using hd'.symm.trans hd
    subst d'
    apply (rz j _ _).mp
    simpa only [map_sum, LinearEquiv.baseChange_tmul, hbz] using hzk

end HodgeAtoms
