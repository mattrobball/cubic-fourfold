module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv
import TauCeti.Algebra.Module.GradedModule.HomogeneousPart
import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift.section_projection
import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift.semilinear_part

public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "J" => {a : ℕ // 0 < a}
local notation "F[" Y "]" => ComplexPoint (SmoothProjectiveComplexVariety.over Y)
local notation "L[" Y "]" => LocalizedBorelLoopCohomology F[Y] ℂ
local notation "Bulk[" d "]" => (({a : J // Even (d a)} →₀ ℕ) × Finset {a : J // Odd (d a)})

/-- A unique translated kernel representing the section coefficients is homogeneous
when the Novikov degree differs from the indexing degree by a fixed constant. -/
theorem seidelKernel_mem_degree_of_section_degree {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [ModObj (T).X Y.over] [MulAction ℂˣ F[Y]] [ContinuousSMul ℂˣ F[Y]]
    (action : IsRankOneTorusAction Y) (E : SeidelVariety k Y)
    (degree : J → ℕ) (bulk : J → BorelCohomologyRing F[Y] ℂ)
    (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0) (odd : J → Bool)
    {D : Type*} (sec : D → EquivariantNumericalCurveGroup Y.over)
    (ν : D → ℤ) (c b : ℤ)
    (hc : ∀ q ε, E.IsSectionClass ε (sec q) → novikovCurveDegree E.variety ε = c + ν q)
    (K : D → Bulk[degree] → (L[Y] →ₗ[ℂ] L[Y])) :
    let G : TauCeti.InternalGrading ℂ L[Y] ℤ :=
      ⟨localizedBorelLoopDegree F[Y] ℂ, localizedBorelLoopDegree_isInternal F[Y] ℂ⟩
    let P := fun A : D → Bulk[degree] → (L[Y] →ₗ[ℂ] L[Y]) =>
      ∀ q mb, (∀ (z : HomogeneousParameterLocalization ℂ) (x : L[Y]),
        A q mb (z • x) = homogeneousParameterTranslationAlgEquiv ℂ b z • A q mb x) ∧
        ∀ p, ∃ y, A q mb (borelLoopToRational F[Y] p) = borelLoopToRational F[Y] y ∧
          ∀ a, seidelFibrePairing k Y action
            (seidelTransport k F[Y] (seidelFibreFromLoop 0 F[Y] y)) a =
              seidelSectionCoefficient E bulk odd (sec q) (bulkIndexExponent mb)
                (seidelFibreFromLoop 0 F[Y] p) a
    P K → (∀ A, P A → A = K) →
    ∀ q mb w x, x ∈ G.piece w → K q mb x ∈ G.piece
      (w + (4 - c) - ν q - (CountableSuperPolynomialAlgebra.monomialBidegree degree mb).1) := by
  intro G P hK huniq
  let d := fun (q : D) (mb : Bulk[degree]) =>
    4 - (c + ν q) - (CountableSuperPolynomialAlgebra.monomialBidegree degree mb).1
  let A := fun q mb => G.homogeneousPart G (K q mb) (d q mb)
  have hA : P A := by
    intro q mb
    exact ⟨localizedBorelLoop_homogeneousPart_semilinear F[Y] b (K q mb)
      (hK q mb).1 (d q mb),
      seidelSectionCoefficient_homogeneousPart action E degree bulk hbulk odd (sec q) mb
        (c + ν q) (hc q) (K q mb) (hK q mb).2⟩
  intro q mb w x hx
  rw [← huniq A hA, show w + (4 - c) - ν q -
    (CountableSuperPolynomialAlgebra.monomialBidegree degree mb).1 = w + d q mb by
      dsimp only [d]
      omega]
  exact (G.isHomogeneous_homogeneousPart G (K q mb) (d q mb)).map_mem hx

end HodgeAtoms
