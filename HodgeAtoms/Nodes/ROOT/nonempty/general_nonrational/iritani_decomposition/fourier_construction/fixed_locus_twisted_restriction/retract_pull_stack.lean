module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.complex_dual_sum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.retract_pull

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- **A coordinatewise retract of complexes, after an additive functor between stacks.**
Let `pT` and `ρ` exhibit complexes `T'` and `K'` on a stack as direct sums, let `d` be an
isomorphism into `K'`, and let `Fu` be an additive functor to the complexes on a second
stack with an isomorphism `c : Kb ≅ Fu K''`. Then `Kb` and `Fu T'` are direct sums of the
images of the summands, and two maps between them that are given on coordinates by the
images of `Qr k` and `Qi k` are the direct sums of these images. -/
theorem bigJFixed_retract_pull_stack {M M' : StackInGroupoids.{0}} (Fu : D[M] ⥤ D[M'])
    (hFu : Fu.Additive) {n : ℕ} {T' K'' K' : D[M]} {N Z : Fin n → D[M]}
    (pT : ∀ k, T' ⟶ N k) (d : K'' ⟶ K') (hd : IsIso d) (ρ : ∀ k, K' ⟶ Z k)
    (hT : IsIso (biproduct.lift pT)) (hK : IsIso (biproduct.lift ρ))
    (Qr : ∀ k, Z k ⟶ N k) (Qi : ∀ k, N k ⟶ Z k) {Kb : D[M']} (c : Kb ≅ Fu.obj K'') :
    ∃ (σ : Kb ≅ ⨁ fun k => Fu.obj (Z k)) (τ : Fu.obj T' ≅ ⨁ fun k => Fu.obj (N k)),
      (∀ k, σ.hom ≫ biproduct.π _ k = c.hom ≫ Fu.map (d ≫ ρ k)) ∧
      (∀ k, τ.hom ≫ biproduct.π _ k = Fu.map (pT k)) ∧
      ∀ (mr : Kb ⟶ Fu.obj T') (mi : Fu.obj T' ⟶ Kb),
        (∀ k, mr ≫ Fu.map (pT k) = c.hom ≫ Fu.map ((d ≫ ρ k) ≫ Qr k)) →
        (∀ k, mi ≫ c.hom ≫ Fu.map (d ≫ ρ k) = Fu.map (pT k ≫ Qi k)) →
        mr ≫ τ.hom = σ.hom ≫ biproduct.map (fun k => Fu.map (Qr k)) ∧
        mi ≫ σ.hom = τ.hom ≫ biproduct.map (fun k => Fu.map (Qi k)) := by
  have iK' : IsIso (biproduct.lift fun k => d ≫ ρ k) := by
    have e' : (biproduct.lift fun k => d ≫ ρ k) = d ≫ biproduct.lift ρ := by
      refine biproduct.hom_ext _ _ fun k => ?_
      rw [biproduct.lift_π, Category.assoc, biproduct.lift_π]
    rw [e']
    infer_instance
  exact bigJFixed_retract_pull Fu pT (fun k => d ≫ ρ k) hT iK' Qr Qi c

end HodgeAtoms.Stack
