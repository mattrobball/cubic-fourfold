module
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.kunneth_span
public import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
public noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicTopology HomologicalComplex
namespace HodgeAtoms
attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts
set_option quotPrecheck false
local notation "R" => 𝟙_ (ModuleCat.{0} ℂ)

/-- Products of pullbacks span total cohomology, by homogeneous Künneth. -/
theorem bigJFixed_kunneth_product (X Y : TopCat.{0})
    (hX : ∀ p : ℕ, Module.Finite ℂ (((singularHomologyFunctor (ModuleCat.{0} ℂ) p).obj R).obj X))
    (P : Submodule ℂ (OrdinaryCohomologyRing ↥(X ⊗ Y) ℂ))
    (h : ∀ a b, ordinaryCohomologyPullback ℂ (fst X Y).hom a *
      ordinaryCohomologyPullback ℂ (snd X Y).hom b ∈ P) :
    ∀ z, z ∈ P := by
  intro z
  induction z using DirectSum.induction_on with
  | zero => exact P.zero_mem
  | add x y hx hy => exact P.add_mem hx hy
  | of n x =>
    let H := fun d : ℕ => ↥((X ⊗ Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)
    refine bigJFixed_kunneth_span X Y n (fun p _ => hX p)
      (P.comap (DirectSum.lof ℂ ℕ H n)) ?_ x
    intro p q e a b
    have hh := h (DirectSum.of _ p a) (DirectSum.of _ q b)
    have hp : ordinaryCohomologyPullback ℂ (fst X Y).hom (DirectSum.of _ p a) =
        DirectSum.of H p (TopCat.singularCohomologyMap (fst X Y) p a) :=
      (Stack.ordinaryCohomologyPullback_lof ℂ (fst X Y) p a).trans (DirectSum.lof_eq_of _ _ _ _ _)
    have hq : ordinaryCohomologyPullback ℂ (snd X Y).hom (DirectSum.of _ q b) =
        DirectSum.of H q (TopCat.singularCohomologyMap (snd X Y) q b) :=
      (Stack.ordinaryCohomologyPullback_lof ℂ (snd X Y) q b).trans (DirectSum.lof_eq_of _ _ _ _ _)
    rw [hp, hq, ordinaryCohomologyRing_of_mul_of ↥(X ⊗ Y) e] at hh
    exact hh
end HodgeAtoms
