module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreFromLoop_degree
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport_degree
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.degree
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading.api

public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- If pairing a transported polynomial loop against homogeneous tests gives the
degree law for degree d, its degree d component gives exactly the same pairing. -/
theorem seidelFibrePairing_decompose_loop (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (action : IsRankOneTorusAction Y)
    (y : BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ) (d : ℤ) :
    let F := ComplexPoint Y.over
    let G := borelLoopIntegerGrading (R := ℂ) F
    let B := fun x => seidelFibrePairing k Y action
      (seidelTransport k F (seidelFibreFromLoop 0 F x))
    (∀ (t : ℕ) (a : SeidelFibreCohomology k F),
      a ∈ (seidelFibreGrading k F).piece (t : ℤ) →
      ∀ m : Bool →₀ ℕ, (B y a).coeff m ≠ 0 →
        2 * ((m true + m false : ℕ) : ℤ) =
          d + (t : ℤ) - 2 * (TopologicalSpace.dim Y.over.left : ℤ)) →
    B (DirectSum.decompose G.piece y d) = B y := by
  classical
  intro F G B hy
  let H := seidelFibreGrading k F
  have neg (u : ℤ) (x : SeidelFibreCohomology k F) (hx : x ∈ H.piece u)
      (hu : u < 0) : x = 0 := by
    let := seidelFibreAction k F
    have h : x ∈ torusBorelDegree Bool F u := by
      rw [← torusBorelGrading_piece]
      exact hx
    apply Subtype.ext
    funext n
    apply DirectSum.ext
    intro i
    exact (torusBorelDegree_mem_iff Bool F).mp h n i (by omega)
  apply H.linearMap_ext
  intro t a ha
  by_cases ht : 0 ≤ t
  · obtain ⟨t, rfl⟩ : ∃ n : ℕ, t = (n : ℤ) := ⟨t.toNat, (Int.toNat_of_nonneg ht).symm⟩
    apply MvPolynomial.ext
    intro m
    let C : BorelLoopCohomologyRing F ℂ →ₗ[ℂ] ℂ :=
      (MvPolynomial.lcoeff ℂ m).comp (((seidelFibrePairing k Y action).flip a).comp
        ((seidelTransport k F).toLinearMap.comp (seidelFibreFromLoop 0 F).toLinearMap))
    change C (DirectSum.decompose G.piece y d) = C y
    have hc (u : ℤ) (x : BorelLoopCohomologyRing F ℂ) (hx : x ∈ G.piece u)
        (hne : C x ≠ 0) : 2 * ((m true + m false : ℕ) : ℤ) =
          u + (t : ℤ) - 2 * (TopologicalSpace.dim Y.over.left : ℤ) := by
      let b := seidelTransport k F (seidelFibreFromLoop 0 F x)
      have hb : b ∈ H.piece u := by
        change b ∈ (seidelFibreGrading k F).piece u
        rw [← seidelTransport_degree]
        exact ⟨_, seidelFibreFromLoop_degree 0 F u hx, rfl⟩
      change (seidelFibrePairing k Y action b a).coeff m ≠ 0 at hne
      by_cases hu : 0 ≤ u
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, u = (n : ℤ) :=
          ⟨u.toNat, (Int.toNat_of_nonneg hu).symm⟩
        exact seidelFibrePairing_coeff_degree k Y action n t b a hb ha m hne
      · rw [neg u b hb (lt_of_not_ge hu), map_zero, LinearMap.zero_apply,
          AddMonoidAlgebra.coeff_zero] at hne
        exact (hne rfl).elim
    by_cases hd : 2 * ((m true + m false : ℕ) : ℤ) =
        d + (t : ℤ) - 2 * (TopologicalSpace.dim Y.over.left : ℤ)
    · suffices ∀ z : BorelLoopCohomologyRing F ℂ,
          C (DirectSum.decompose G.piece z d) = C z from this y
      intro z
      induction z using DirectSum.Decomposition.inductionOn G.piece with
      | zero => rw [DirectSum.decompose_zero, DirectSum.zero_apply]; rfl
      | @homogeneous u z =>
        by_cases hud : u = d
        · subst u
          rw [DirectSum.decompose_of_mem_same G.piece z.property]
        · rw [DirectSum.decompose_of_mem_ne G.piece z.property hud, map_zero]
          exact (not_ne_iff.mp fun hn => hud (by have := hc u z z.property hn; omega)).symm
      | add x z hx hz =>
        rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add,
          map_add, hx, hz]
    · have hzero : C y = 0 := not_ne_iff.mp fun hn => hd (hy t a ha m hn)
      rw [hzero]
      exact not_ne_iff.mp fun hn => hd (hc d _ (DirectSum.decompose G.piece y d).property hn)
  · rw [neg t a ha (lt_of_not_ge ht), map_zero, map_zero]

end HodgeAtoms
