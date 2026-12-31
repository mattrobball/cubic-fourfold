module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1

public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The transported rational cup product is compatible with a natural comparison to Tau Ceti cohomology. -/
@[blueprint "HodgeAtoms.rationalCohomologyCupOnHC_tauCeti_transport"]
theorem rationalCohomologyCupOnHC_tauCeti_transport :
    ∃ e : ∀ (T : TopCat.{0}) (n : ℕ),
        Cohomology ℚ T n ≃ₗ[ℚ]
          T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n,
      (∀ {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (a : Cohomology ℚ Y n),
        e X n (cohomologyMap ℚ n f a) =
          TopCat.singularCohomologyMap f n (e Y n a)) ∧
      (∀ (T : TopCat.{0}) (p q : ℕ) (a : Cohomology ℚ T p) (b : Cohomology ℚ T q),
        e T (p + q) (rationalCohomologyCupOnHC T p q a b) =
          T.singularCup ℚ
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom
            p q (p + q) rfl (e T p a) (e T q b)) := by
  classical
  let c := Classical.choose (betti_hc_cochain_comparison ℚ)
  let κ (T : TopCat.{0}) (n : ℕ) :
      T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n ≃ₗ[ℚ]
        Cohomology ℚ T n :=
    ((Iso.refl _).trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
        (c T))).toLinearEquiv
  let e (T : TopCat.{0}) (n : ℕ) := (κ T n).symm
  have hcomp := Classical.choose_spec (betti_hc_cochain_comparison ℚ)
  rcases hcomp with ⟨_, _, _, _, hlast⟩
  refine ⟨e, ?_, ?_⟩
  · intro X Y f n a
    have h := hlast n
    extract_lets ecomp at h
    have hmap := h.1 f
    have hκX : (ecomp X).hom.hom = (κ X n).toLinearMap := rfl
    have hκY : (ecomp Y).hom.hom = (κ Y n).toLinearMap := rfl
    have hcancelY : (κ Y n) ((κ Y n).symm a) = a :=
      (κ Y n).apply_symm_apply a
    have hmap' := congrArg (fun g => g ((κ Y n).symm a)) hmap
    change cohomologyMap ℚ n f ((κ Y n) ((κ Y n).symm a)) =
      (ecomp X).hom.hom (TopCat.singularCohomologyMap f n ((κ Y n).symm a)) at hmap'
    rw [hcancelY, hκX] at hmap'
    have hmap'' : cohomologyMap ℚ n f a =
        (κ X n) (TopCat.singularCohomologyMap f n ((κ Y n).symm a)) := hmap'
    have hmap''' := congrArg ((κ X n).symm) hmap''
    simpa [e] using hmap'''
  · intro T p q a b
    change (κ T (p + q)).symm
        ((κ T (p + q))
          (T.singularCup ℚ
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom
            p q (p + q) rfl ((κ T p).symm a) ((κ T q).symm b))) = _
    exact LinearEquiv.apply_symm_apply _ _

end HodgeAtoms
