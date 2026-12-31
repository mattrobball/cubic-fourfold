module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Topology.ComplexProjectiveSpace.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

/-- Specialization map `H_T²(Z; ℂ) → H²(Z; ℂ)` sending `ξ` to `ξ|_{λ = ρ/(r-1)}`. -/
def specializeLambdaZ (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (ρ : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
      (Opposite.op (TopCat.of Z)))
    (r : ℕ) (hr : r ≥ 2) (htriv : ∀ (t : ℂˣ) (z : Z), t • z = z) :
    borelCohomology (ModuleCat.of ℂ ℂ) Z 2 ⟶
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
        (Opposite.op (TopCat.of Z)) := by
  classical
  let H := fun k => (TauCeti.singularCohomologyFunctor
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k).obj (Opposite.op (TopCat.of Z))
  let hK := Classical.choose (kunnethMapBijective Z htriv ℂ (RingEquiv.refl ℂ))
  let K := hK 2 2
  let scaledRho : H 2 := ((r : ℂ) - 1)⁻¹ • ρ
  let cupBilin : H 0 →ₗ[ℂ] H 2 →ₗ[ℂ] H 2 :=
    (TopCat.of Z).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
      (λ_ (ModuleCat.of ℂ ℂ)).hom 0 2 2 (by omega)
  let cup : H 0 →ₗ[ℂ] H 2 := (LinearMap.flip cupBilin) scaledRho
  let evaluate : DirectSum ({j : ℕ // j ≤ 2 ∧ 2 * j ≤ 2})
      (fun j => H (2 - 2 * j.1)) →ₗ[ℂ] H 2 :=
    DirectSum.toModule ℂ _ _ (fun j ↦ by
      rcases j with ⟨j, hj⟩
      have hjle : j ≤ 1 := by omega
      interval_cases j
      · simpa using (LinearMap.id : H 2 →ₗ[ℂ] H 2)
      · simpa using cup)
  exact ModuleCat.ofHom (evaluate.comp K.symm.toLinearMap)

/-- The degree-two specialization `κ_Z : H_T²(W; ℂ) → H²(Z; ℂ)` in the parameterized form used by
Iritani's prescription in `equation Z_qconn_La`: it restricts an equivariant class of `W` to the
fixed component `Z` along `i_Z : Z → W`, and then sets `λ = ρ/(r-1)`. The complex points and
complex coefficients are the specialization used by the cited complex blowup formula; in its
geometric application, `ρ` is the normal first Chern class and `r` is the center's codimension.
Here `W` is a scheme over `ℂ` with a continuous action of `ℂˣ` on its complex points, `i_Z : Z → W`
is a morphism of schemes over `ℂ` with `ℂˣ`-fixed image on complex points, `Z` carries the trivial
action, `ρ` is a class in `H²(Z; ℂ)`, and `r` is a natural number `≥ 2`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization"]
def kappaZ (Z W : Over (Spec (CommRingCat.of ℂ))) [MulAction ℂˣ (ComplexPoint W)]
    [ContinuousSMul ℂˣ (ComplexPoint W)] (iZ : Z ⟶ W)
    (hfix : ∀ (t : ℂˣ) (z : ComplexPoint Z), t • Point.map iZ z = Point.map iZ z)
    (ρ : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
      (Opposite.op (TopCat.of (ComplexPoint Z))))
    (r : ℕ) (hr : r ≥ 2) :
    borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2 ⟶
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
        (Opposite.op (TopCat.of (ComplexPoint Z))) :=
  letI : MulAction ℂˣ (ComplexPoint Z) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  haveI : ContinuousSMul ℂˣ (ComplexPoint Z) := ⟨continuous_snd⟩
  borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap iZ) (fun t z => (hfix t z).symm) 2 ≫
    specializeLambdaZ (ComplexPoint Z) ρ r hr (fun _ _ => rfl)

end HodgeAtoms
