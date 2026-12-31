module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.section_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.section_coefficient.add_left.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.section_coefficient.add_right.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.section_coefficient.degree.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.seidelFibrePairing_perfect
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.seidelFibrePairing_mem_piece_of_homogeneous
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.seidelFibreParamModule.api

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Represent a single bulk coefficient by an additive map of fibres. Its degree
shift is determined by the bulk weight and the common section degree. -/
theorem seidelSectionCoefficient_existsUnique_map {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (action : IsRankOneTorusAction Y)
    (E : SeidelVariety k Y) (d : {a : ℕ // 0 < a} → ℕ)
    (e : {a : ℕ // 0 < a} → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (he : ∀ a q, q ≠ d a → (e a) q = 0) (odd : {a : ℕ // 0 < a} → Bool)
    (sec : EquivariantNumericalCurveGroup Y.over) (hfin : {ε | E.IsSectionClass ε sec}.Finite)
    (p : {a : ℕ // 0 < a} →₀ ℕ) :
    ∃! K : SeidelFibreCohomology 0 (ComplexPoint Y.over) →+
        SeidelFibreCohomology k (ComplexPoint Y.over),
      (∀ x y, seidelFibrePairing k Y action (K x) y = seidelSectionCoefficient E e odd sec p x y) ∧
      ∀ b : ℤ, (∀ ε, E.IsSectionClass ε sec → novikovCurveDegree E.variety ε = b) →
        ∀ (w : ℤ) (x : SeidelFibreCohomology 0 (ComplexPoint Y.over)),
          x ∈ (seidelFibreGrading 0 (ComplexPoint Y.over)).piece w →
          K x ∈ (seidelFibreGrading k (ComplexPoint Y.over)).piece
            (w - (p.sum fun j c => (c : ℤ) * (2 - (d j : ℤ))) + 4 - b) := by
  classical
  let := seidelFibreParamModule k (ComplexPoint Y.over)
  let L (x : SeidelFibreCohomology 0 (ComplexPoint Y.over)) :
      SeidelFibreCohomology k (ComplexPoint Y.over) →ₗ[MvPolynomial Bool ℂ] MvPolynomial Bool ℂ :=
    { toFun := seidelSectionCoefficient E e odd sec p x
      map_add' := seidelSectionCoefficient_add_right E e odd sec hfin p x
      map_smul' := by
        intro f y
        rw [seidelFibreParamModule_smul]
        exact seidelSectionCoefficient_smul_right E e odd sec p x y f }
  have bij := seidelFibrePairing_perfect k Y action
  choose K hK using fun x => bij.2 (L x)
  have spec (x y) : seidelFibrePairing k Y action (K x) y =
      seidelSectionCoefficient E e odd sec p x y :=
    DFunLike.congr_fun (hK x) y
  have hadd (x z) : K (x + z) = K x + K z := by
    apply bij.1
    rw [LinearMap.map_add, hK, hK, hK]
    apply LinearMap.ext
    intro y
    exact seidelSectionCoefficient_add_left E e odd sec hfin p x z y
  refine ⟨AddMonoidHom.mk' K hadd, ⟨spec, ?_⟩, ?_⟩
  · intro b hb w x hx
    apply seidelFibrePairing_mem_piece_of_homogeneous k Y action _ (K x)
    intro v y hy m hm
    rw [spec] at hm
    have h := seidelSectionCoefficient_homogeneous_of_const_deg E d e he odd sec b hb p hx hy m hm
    rw [Nat.cast_add] at h
    exact h
  · intro K' h'
    apply AddMonoidHom.ext
    intro x
    change K' x = K x
    apply bij.1
    apply LinearMap.ext
    intro y
    exact (h'.1 x y).trans (spec x y).symm

end HodgeAtoms
