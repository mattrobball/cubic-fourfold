module

public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.decomposition_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause.iff.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_z_connection.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.tangent_chern_class_invariance

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- The `z`-connection of `Y₂` conjugated by an isomorphism `ε` of total complex cohomology
agrees with the `z`-connection of `Y₁` if `ε` carries the degree pieces, the complexified
tangent Chern class, the complex Poincaré basis and the evaluated product. -/
theorem iritaniZConnection_congr_cohomology
    (Y₁ Y₂ : SmoothProjectiveComplexVariety) {L : ℕ}
    (φ₁ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y₁.over)) n)))
    (φ₂ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y₂.over)) n)))
    (deg : Fin (L + 1) → ℕ)
    (T : AlgCat.{0} ℂ) (τ : TopologicalSpace T) {C : Type} [AddCommMonoid C]
    (d : {k : ℕ // 0 < k} → ℕ) {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : @LaurentConeBulkOperators T _ _ τ _ _ d z a Q b)
    (hdim : TopologicalSpace.dim Y₂.over.left = TopologicalSpace.dim Y₁.over.left)
    (eDeg : ∀ n, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₁.over)) n ≃ₗ[ℂ]
      Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₂.over)) n)
    (ε : (⨁ n, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₁.over)) n) ≃ₗ[ℂ]
      (⨁ n, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₂.over)) n))
    (hε : ∀ (n : ℕ) (x : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₁.over)) n),
      ε (DirectSum.of (fun k => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₁.over)) k) n x) =
        DirectSum.of (fun k => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₂.over)) k) n (eDeg n x))
    (hc₁ : DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₂.over)) n) 2
        (complexifiedTangentChernClass Y₂) =
      ε (DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₁.over)) n) 2
        (complexifiedTangentChernClass Y₁)))
    (hbasis : ∀ l, (quantumPoincareBasis Y₂ φ₂).1 l = ε ((quantumPoincareBasis Y₁ φ₁).1 l))
    (u : Fin (L + 1) → T)
    (s : (T ⊗[ℂ] (⨁ n, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₁.over)) n)) →+
      (T ⊗[ℂ] (⨁ n, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₁.over)) n)) →+
      (T ⊗[ℂ] (⨁ n, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₁.over)) n)))
    (t : (T ⊗[ℂ] (⨁ n, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₂.over)) n)) →+
      (T ⊗[ℂ] (⨁ n, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₂.over)) n)) →+
      (T ⊗[ℂ] (⨁ n, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₂.over)) n)))
    (ht : ∀ x y, t x y = ε.lTensor T (s ((ε.lTensor T).symm x) ((ε.lTensor T).symm y)))
    (f : (⨁ n, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₁.over)) n) ⊗[ℂ] T) :
    letI : TopologicalSpace T := τ
    iritaniZConnection Y₂ φ₂ deg T d ops u t (ε.rTensor T f) =
      ε.rTensor T (iritaniZConnection Y₁ φ₁ deg T d ops u s f) := by
  letI : TopologicalSpace T := τ
  rw [iritaniZConnection.eq_def, iritaniZConnection.eq_def]
  dsimp only
  rw [hdim]
  exact pullbackZConnection_congr
    (V := fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₁.over)) n)
    (V' := fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₂.over)) n)
    (T := T) (C := C) (d := d) (z := z) (a := a) (Q := Q) (b := b) (ops := ops)
    (dim := TopologicalSpace.dim Y₁.over.left)
    eDeg ε hε
    (DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₁.over)) n) 2
      (complexifiedTangentChernClass Y₁))
    (DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y₂.over)) n) 2
      (complexifiedTangentChernClass Y₂))
    hc₁
    (quantumPoincareBasis Y₁ φ₁).1 (quantumPoincareBasis Y₂ φ₂).1 hbasis
    deg u s t ht f

end HodgeAtoms
