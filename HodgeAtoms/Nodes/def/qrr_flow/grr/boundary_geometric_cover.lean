module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms

/-- Geometric points detect equality of subsets of a scheme: if `U` and `V` have the same
preimage in every algebraically closed field fibre of `π`, then a point of `X` lies in
one exactly when it lies in the other, by taking an algebraic closure of its residue
field. -/
@[blueprint "HodgeAtoms.qrrGeometricCover"]
theorem qrrGeometricCover {X T : Scheme.{0}} (π : X ⟶ T) (U V : Set X)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T),
      (pullback.fst π s) ⁻¹' U = (pullback.fst π s) ⁻¹' V) : U = V := by
  ext x
  let g : Spec (.of (AlgebraicClosure ↥(X.residueField x))) ⟶ X :=
    Spec.map (CommRingCat.ofHom (algebraMap ↥(X.residueField x)
      (AlgebraicClosure ↥(X.residueField x)))) ≫ X.fromSpecResidueField x
  let s : Spec (.of (AlgebraicClosure ↥(X.residueField x))) ⟶ T := g ≫ π
  let t₀ : ↥(Spec (.of (AlgebraicClosure ↥(X.residueField x)))) := default
  let p : Spec (.of (AlgebraicClosure ↥(X.residueField x))) ⟶ pullback π s :=
    pullback.lift g (𝟙 _) (by simp [s])
  have hp : pullback.fst π s (p t₀) = x := by
    have h1 : (p ≫ pullback.fst π s) t₀ = g t₀ := by
      rw [pullback.lift_fst]
    have h2 : g t₀ = x := X.fromSpecResidueField_apply x _
    exact h1.trans h2
  have hx := Set.ext_iff.mp (h _ s) (p t₀)
  simpa [hp] using hx

end HodgeAtoms
