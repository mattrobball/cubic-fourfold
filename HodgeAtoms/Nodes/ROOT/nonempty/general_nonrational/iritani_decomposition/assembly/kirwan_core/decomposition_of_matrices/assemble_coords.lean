module

public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.matrix_equiv

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

set_option linter.unusedSectionVars false

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Center[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "HCat" => fun (U : TopCat) n =>
  U.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n
local notation "HT" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "KIdx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "Zsub[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

attribute [local irreducible] quantumPoincareBasis

/-- Extract the base parameter coordinate formula from the tensor-sum equality over any object `A`
of `AlgCat ℂ`. -/
theorem assemble_kirwanSlice_base_coords
    (X : SmoothProjectiveComplexVariety)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    {ιX ιZ : ℕ → Type} (r : ℕ)
    (bX : ∀ q, Module.Basis (ιX q) ℂ (HCat (TopCat.of (ComplexPoint X.over)) q))
    [Fintype (Σ q, ιX q)]
    (A : AlgCat.{0} ℂ)
    (u : Fin (LX + 1) → A) (t : KIdx(ιX,ιZ,r) → A)
    (hpX : ∑ l, (quantumPoincareBasis X φX).1 l ⊗ₜ[ℂ] u l =
      ∑ s : (Σ q, ιX q), (complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm
        (DirectSum.of _ s.1 (bX s.1 s.2)) ⊗ₜ[ℂ] t (.inl s)) :
    ∀ i, u i = ∑ s : (Σ q, ιX q), (quantumPoincareBasis X φX).1.repr
      ((complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm
        (DirectSum.of _ s.1 (bX s.1 s.2))) i • t (.inl s) :=
  fun i => coordinates_of_sum_tmul (quantumPoincareBasis X φX).1 _ _ _ hpX i

/-- Extract the center parameter coordinate formula from the tensor-sum equality over any object
`A` of `AlgCat ℂ`. -/
theorem assemble_kirwanSlice_center_coords
    (X Z : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    {ιX ιZ : ℕ → Type} (r : ℕ)
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (HCat (TopCat.of (ComplexPoint Center[X.over,I])) q))
    [Fintype (Σ q, ιZ q)]
    (A : AlgCat.{0} ℂ)
    (u : Fin (r - 1) → Fin (LZ + 1) → A) (t : KIdx(ιX,ιZ,r) → A)
    (hpZ : ∀ j : Fin (r - 1), ∑ l, (quantumPoincareBasis Z φZ).1 l ⊗ₜ[ℂ] u j l =
      ∑ s : (Σ q, ιZ q), (complexBettiToTauCeti (TopCat.of (ComplexPoint Z.over))).symm
        (ordinaryCohomologyPullback ℂ (Point.continuousMap eZ.hom)
          (DirectSum.of (fun q => HT (TopCat.of (ComplexPoint Zsub[X.over,I])) q) s.1
            (bZ s.1 s.2))) ⊗ₜ[ℂ] t (.inr ⟨s.1, j, s.2⟩)) :
    ∀ j i, u j i = ∑ s : (Σ q, ιZ q), (quantumPoincareBasis Z φZ).1.repr
      ((complexBettiToTauCeti (TopCat.of (ComplexPoint Z.over))).symm
        (ordinaryCohomologyPullback ℂ (Point.continuousMap eZ.hom)
          (DirectSum.of (fun q => HT (TopCat.of (ComplexPoint Zsub[X.over,I])) q) s.1
            (bZ s.1 s.2)))) i • t (.inr ⟨s.1, j, s.2⟩) :=
  fun j i => coordinates_of_sum_tmul (quantumPoincareBasis Z φZ).1 _ _ _ (hpZ j) i

end HodgeAtoms
