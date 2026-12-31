module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- A fiberwise condition that forces the powers of a class to be nonzero can be replaced by that
conclusion under the existential quantifiers of a family of schemes and line bundles. -/
@[blueprint "exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.fiber_power_family"]
theorem exists_fiber_pow_ne_zero_of_family {A : Prop} {B : A → Prop}
    (YZ : Over (Spec (CommRingCat.of ℂ)))
    (YD : ∀ a, B a → Over (Spec (CommRingCat.of ℂ))) (πO : ∀ a b, YD a b ⟶ YZ) (d r : ℕ)
    (L : ∀ a b, TauCeti.AlgebraicGeometry.InvertibleSheaf (YD a b).left)
    (C : ∀ T : TopCat.{0}, (T → Prop) → Cohomology ℤ T 2 → Prop)
    (hC : ∀ (T : TopCat.{0}) (q : T → Prop) (c : Cohomology ℤ T 2), C T q c → ∀ k : ℕ, k < r →
      let F' : TopCat.{0} := TopCat.of {x : T | q x}
      let H : ℕ → Type := fun k ↦
        F'.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
      (DirectSum.of H 2 ((cochainModelComparison ℚ F' 2).hom
        (cohomologyMap ℚ 2 (TopCat.ofHom (ContinuousMap.subtypeVal {x : T | q x}))
          (integralToRationalCohomology T 2 c)))) ^ k ≠ 0)
    (h : ∃ (a : A) (b : B a),
      ∃ (_ : SmoothOfRelativeDimension d (YD a b).hom)
        (_ : T2Space (ComplexPoint (YD a b))) (_ : SecondCountableTopology (ComplexPoint (YD a b))),
        ∀ z : ComplexPoint YZ, C (TopCat.of (ComplexPoint (YD a b)))
          (fun x => Point.continuousMap (πO a b) x = z)
          (algebraicLineBundleFirstChernClass (YD a b) d (L a b))) :
    ∃ (a : A) (b : B a),
      ∃ (_ : SmoothOfRelativeDimension d (YD a b).hom)
        (_ : T2Space (ComplexPoint (YD a b))) (_ : SecondCountableTopology (ComplexPoint (YD a b))),
        let TD : TopCat.{0} := TopCat.of (ComplexPoint (YD a b))
        ∀ (z : ComplexPoint YZ) (k : ℕ), k < r →
          let F' : TopCat.{0} := TopCat.of {x : TD | Point.continuousMap (πO a b) x = z}
          let H : ℕ → Type := fun k ↦
            F'.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
          (DirectSum.of H 2 ((cochainModelComparison ℚ F' 2).hom
            (cohomologyMap ℚ 2
              (TopCat.ofHom
                (ContinuousMap.subtypeVal {x : TD | Point.continuousMap (πO a b) x = z}))
              (integralToRationalCohomology TD 2
                (algebraicLineBundleFirstChernClass (YD a b) d (L a b)))))) ^ k ≠ 0 := by
  obtain ⟨a, b, h1, h2, h3, h4⟩ := h
  exact ⟨a, b, h1, h2, h3, fun z k hk => hC _ _ _ (h4 z) k hk⟩

end HodgeAtoms
