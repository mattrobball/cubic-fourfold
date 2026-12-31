module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_polynomial
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open scoped DirectSum TensorProduct Classical
open Stacks.WeilCohomology HodgeAtoms.Chow.StacksHomotopyBridge
open TauCeti.AlgebraicGeometry.Chow (ChowGroup)
namespace HodgeAtoms
open QRR
set_option backward.isDefEq.respectTransparency false

local notation "Laur" => LaurentPolynomial ℂ

/-- On smooth projective tests, a rational bilinear match represented on integral
generators by the intersection of the two pullbacks has the signed diagonal
pairing for arbitrary polynomial insertions on either side. -/
theorem bigJFixed_diagonalPairing (Y L U R W : SmoothProjectiveComplexVariety)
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
    let N := TopologicalSpace.dim Y.over.left
    let c := (D : ℤ) - i
    let d := ((N + E : ℕ) : ℤ) - j
    let k := i + j - (N : ℤ)
    let CH := fun (V : SmoothProjectiveComplexVariety) (n : ℤ) => ℚ ⊗[ℤ] ChowGroup V.over.left n
    ∀ M : CH L i →ₗ[ℚ] CH R j →ₗ[ℚ] CH W k,
    (∀ (x : ChowGroup L.over.left i) (y : ChowGroup R.over.left j),
      ∃ z : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation ℂ) W.over.hom k,
      M (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y) = 1 ⊗ₜ[ℤ] (tauCeti_chowEquiv W.over.hom k).symm z ∧
    chowGroupToCodimension W.over.hom k (c + d) z =
      Stacks.Chow.codimensionIntersectionProduct ℂ W.over.hom c d
        (Stacks.Chow.codimensionGysin W.over.hom L.over.hom (Over.w l) c
          (chowGroupToCodimension L.over.hom i c (tauCeti_chowEquiv L.over.hom i x)))
        (Stacks.Chow.codimensionGysin W.over.hom R.over.hom (Over.w r) d
          (chowGroupToCodimension R.over.hom j d (tauCeti_chowEquiv R.over.hom j y)))) →
    let P := fun V : SmoothProjectiveComplexVariety => TopCat.of (ComplexPoint V.over)
    let pull := fun {X X' : Over (Spec (.of ℂ))} (p : X ⟶ X') =>
      show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ] OrdinaryCohomologyRing (ComplexPoint X) ℂ from ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom
    let ev := fun (V : SmoothProjectiveComplexVariety) (n : ℤ) (z : CH V n) =>
      bigJFixed_componentScalar (P V) (DirectSum.lmap (fun m : ℕ =>
        TensorProduct.mk ℚ Laur (Singular.Homology ℚ (P V) m : Type) 1)
        (projectiveCycleClassTotal V.over n z))
    ∀ (x : CH L i) (y : CH R j) (A : Polynomial (CohomologyRing L)) (B : Polynomial (CohomologyRing R)),
      ev W k (M x y) (A.map (pull l).toRingHom * B.map (pull r).toRingHom) =
        ∑ e, (-1 : ℤ)^deg e • (ev L i x (A * Polynomial.C (pull a (φ e))) *
          ev R j y (Polynomial.C (pull b (dualVectors Y φ e)) * B)) := by
  intro N c d k CH M hM P pull ev x y
  let : ∀ V : SmoothProjectiveComplexVariety, IsLocallyNoetherian V.over.left :=
    fun V => LocallyOfFiniteType.isLocallyNoetherian V.over.hom
  let : ∀ V : SmoothProjectiveComplexVariety, LocallyOfFiniteType (V.over.left ↘ Spec (.of ℂ)) :=
    fun V => inferInstanceAs (LocallyOfFiniteType V.over.hom)
  refine bigJFixed_diagonalPolynomial (P L) (P R) (P W)
    (pull l).toRingHom (pull r).toRingHom
    (projectiveCycleClassTotal L.over i x) (projectiveCycleClassTotal R.over j y)
    (projectiveCycleClassTotal W.over k (M x y)) deg
    (fun e => pull a (φ e)) (fun e => pull b (dualVectors Y φ e)) ?_
  intro A B
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, add_mul, smul_add, Finset.sum_add_distrib, hx, hx']
  | tmul s x =>
    rw [show s ⊗ₜ[ℤ] x = s • ((1 : ℚ) ⊗ₜ[ℤ] x) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, ← smul_comm s, ← Finset.smul_sum]
    apply congrArg (s • ·)
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' =>
      simp only [map_add, mul_add, smul_add, Finset.sum_add_distrib, hy, hy']
    | tmul u y =>
      rw [show u ⊗ₜ[ℤ] y = u • ((1 : ℚ) ⊗ₜ[ℤ] y) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      simp only [map_smul, mul_smul_comm, ← smul_comm u, ← Finset.smul_sum]
      apply congrArg (u • ·)
      obtain ⟨z,he,hz⟩ := hM x y
      rw [he]
      exact bigJFixed_diagonalComplex Y L U R W D E a b t l r hr hp i j φ deg hφ x y z hz A B

end HodgeAtoms
