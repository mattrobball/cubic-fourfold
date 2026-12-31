module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory TauCeti
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- Given a section `e` of a module `L` over an open `U` and a tuple of `n` sections of `L`
over `U`, the corresponding element of the `n`-th tensor power `L^n`: the zeroth power gives
`1`, and the `(n+1)`-st power tensors the first entry with the tuple of the remaining entries. -/
@[blueprint "HodgeAtoms.tensorPowTuple"]
noncomputable def tensorPowTuple {X : Scheme.{u}} (L : X.Modules) {U : X.Opens} :
    (n : ℕ) → (Fin n → Γ(L, U)) → Γ(TauCeti.tensorPow L n, U)
  | 0, _ => (1 : Γ(X, U))
  | n + 1, σ =>
      AlgebraicGeometry.Scheme.Modules.tmulRight L
        (tensorPowTuple L (n := n) (Fin.tail σ)) (σ 0)

/-- Scaling every entry of a tuple by `f r` scales its tensor-power section by
`∏ r, f r`. -/
@[blueprint "HodgeAtoms.tensorPowTuple_smul"]
theorem tensorPowTuple_smul {X : Scheme.{u}} (L : X.Modules) {U : X.Opens} (n : ℕ)
    (f : Fin n → Γ(X, U)) (e : Γ(L, U)) :
    tensorPowTuple L n (fun r => f r • e) =
      (∏ r : Fin n, f r) • AlgebraicGeometry.Scheme.Modules.tensorPowSection e n := by
  induction n with
  | zero =>
      rw [AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero]
      change (1 : Γ(X, U)) = (∏ r : Fin 0, f r) • (1 : Γ(X, U))
      rw [show (∏ r : Fin 0, f r) = (1 : Γ(X, U)) by simp]
      exact (one_smul (Γ(X, U)) (1 : Γ(X, U))).symm
  | succ n ih =>
      rw [Fin.prod_univ_succ]
      rw [AlgebraicGeometry.Scheme.Modules.tensorPowSection_succ e n]
      change AlgebraicGeometry.Scheme.Modules.tmulRight L
          (tensorPowTuple L n (Fin.tail (fun r : Fin (n + 1) => f r • e))) (f 0 • e) =
        (f 0 * ∏ i : Fin n, f i.succ) •
          AlgebraicGeometry.Scheme.Modules.tmulRight L
            (AlgebraicGeometry.Scheme.Modules.tensorPowSection e n) e
      rw [show Fin.tail (fun r : Fin (n + 1) => f r • e) =
          (fun i : Fin n => f i.succ • e) from rfl, ih]
      rw [AlgebraicGeometry.Scheme.Modules.tmulRight_smul,
        LinearMap.map_smul, smul_smul, mul_comm]

/-- Restriction of the tensor-power tuple is the tensor-power tuple of the restrictions. -/
@[blueprint "HodgeAtoms.tensorPowTuple_map"]
theorem tensorPowTuple_map {X : Scheme.{u}} (L : X.Modules) {U W : X.Opens}
    (i : W ⟶ U) (n : ℕ) (σ : Fin n → Γ(L, U)) :
    (TauCeti.tensorPow L n).presheaf.map i.op (tensorPowTuple L n σ) =
      tensorPowTuple L n (fun r => L.presheaf.map i.op (σ r)) := by
  induction n with
  | zero =>
      exact map_one (X.presheaf.map i.op).hom
  | succ n ih =>
      change (L ⊗ TauCeti.tensorPow L n).presheaf.map i.op
          (AlgebraicGeometry.Scheme.Modules.tmulRight L
            (tensorPowTuple L n (Fin.tail σ)) (σ 0)) =
        AlgebraicGeometry.Scheme.Modules.tmulRight L
          (tensorPowTuple L n (Fin.tail (fun r : Fin (n + 1) =>
            L.presheaf.map i.op (σ r)))) (L.presheaf.map i.op (σ 0))
      rw [AlgebraicGeometry.Scheme.Modules.map_tmulRight]
      rw [ih]
      rfl
end HodgeAtoms
