module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.VectorBundle.EulerClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_euler_apply

open CategoryTheory

@[expose] public section

noncomputable section

namespace HodgeAtoms

/-- The integral Euler class of a relative class does not depend on the choice between the
preadditive integral linear structure on `ModuleCat ℤ` and `ModuleCat.instLinear`: both
applied Euler values are equal. The transport is proved by quantifying over the linear
structure and using `HEq`, at an abstract bundle. -/
@[blueprint "topological_power_gysin_euler_transport"]
theorem eulerClass_hom_preadditiveIntLinear_eq_instLinear
    {B F : Type} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] (d : ℕ)
    (β : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (TauCeti.thomPair F E)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing Linear.preadditiveIntLinear
      (ModuleCat.of ℤ (ULift.{0} ℤ)) d) :
    ((@TauCeti.eulerClass (ModuleCat.{0} ℤ) _ _ _
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing Linear.preadditiveIntLinear
        (ModuleCat.of ℤ (ULift.{0} ℤ)) B _ F _ _ E _ _ _ _ _ _ d).hom β) =
      ((@TauCeti.eulerClass (ModuleCat.{0} ℤ) _ _ _
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
        (ModuleCat.of ℤ (ULift.{0} ℤ)) B _ F _ _ E _ _ _ _ _ _ d).hom β) := by
  have hHEq : ∀ (L : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ))
      (e : L = ModuleCat.instLinear)
      (a : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (TauCeti.thomPair F E)
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing L
        (ModuleCat.of ℤ (ULift.{0} ℤ)) d)
      (b : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (TauCeti.thomPair F E)
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
        (ModuleCat.of ℤ (ULift.{0} ℤ)) d)
      (h : HEq a b),
      HEq ((@TauCeti.eulerClass (ModuleCat.{0} ℤ) _ _ _
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing L
          (ModuleCat.of ℤ (ULift.{0} ℤ)) B _ F _ _ E _ _ _ _ _ _ d).hom a)
        ((@TauCeti.eulerClass (ModuleCat.{0} ℤ) _ _ _
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
          (ModuleCat.of ℤ (ULift.{0} ℤ)) B _ F _ _ E _ _ _ _ _ _ d).hom b) := by
    intro L e a b h
    subst e
    obtain rfl := eq_of_heq h
    exact HEq.rfl
  exact eq_of_heq (hHEq Linear.preadditiveIntLinear (Subsingleton.elim _ _) β β HEq.rfl)

end HodgeAtoms
