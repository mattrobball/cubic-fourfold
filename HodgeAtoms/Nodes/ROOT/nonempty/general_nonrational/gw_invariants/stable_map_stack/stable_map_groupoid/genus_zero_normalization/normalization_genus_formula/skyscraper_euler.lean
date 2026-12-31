module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Modules.Skyscraper
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.Cohomology.Skyscraper
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules
open Module (finrank)
open scoped BigOperators

namespace HodgeAtoms

universe u

noncomputable section

/-- The Euler characteristic of a finite sum of residue-field skyscrapers at closed
points of a scheme locally of finite type over an algebraically closed field. -/
@[blueprint "finite_closed_point_skyscraper_euler"]
theorem finite_closed_point_skyscraper_euler
    (K : Type u) [Field K] [IsAlgClosed K] (D : Scheme.{u})
    [D.Over (Spec (.of K))] [LocallyOfFiniteType (D ↘ Spec (.of K))]
    (Q : Type u) [Fintype Q] (q : Q → D)
    (hclosed : ∀ j, IsClosed ({q j} : Set D))
    [HasBiproduct (fun j => D.skyscraperResidueField (q j))] :
    eulerCharBelow K D (⨁ fun j => D.skyscraperResidueField (q j)) 2 = Nat.card Q := by
  have hdegree_ne_zero (j : Q) : (D ↘ Spec (.of K)).residueDegree (q j) ≠ 0 :=
    Scheme.Hom.residueDegree_ne_zero_of_isClosed (D ↘ Spec (.of K)) (hclosed j)
  have hresidueDegree : ∀ j, (D ↘ Spec (.of K)).residueDegree (q j) = 1 := by
    intro j
    letI := Algebra.compHom (D.residueField (q j))
      ((D.Γevaluation (q j)).hom.comp
        ((Scheme.ΓSpecIso (.of K)).inv ≫ (D ↘ Spec (.of K)).appTop).hom)
    have hfield_finrank : Module.finrank K (D.residueField (q j)) =
        (D ↘ Spec (.of K)).residueDegree (q j) := by
      symm
      exact Scheme.Hom.residueDegree_eq_finrank (D ↘ Spec (.of K)) (q j)
    haveI : FiniteDimensional K (D.residueField (q j)) := by
      refine Module.finite_of_finrank_pos ?_
      rw [hfield_finrank]
      exact Nat.pos_of_ne_zero (hdegree_ne_zero j)
    have hbij : Function.Bijective (algebraMap K (D.residueField (q j))) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    rw [← hfield_finrank]
    exact finrank_eq_one (1 : D.residueField (q j)) one_ne_zero (by
      intro w
      obtain ⟨c, hc⟩ := hbij.2 w
      exact ⟨c, by simpa [Algebra.smul_def] using hc⟩)
  have hfd (j : Q) (i : ℕ) :
      FiniteDimensional K
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (D.skyscraperResidueField (q j)) i) :=
    Scheme.finiteDimensional_cohomology_skyscraperResidueField K (hdegree_ne_zero j) i
  have hcoh (i : ℕ) :
      Module.finrank K
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            (⨁ fun j => D.skyscraperResidueField (q j)) i) =
        ∑ j, Module.finrank K
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            (D.skyscraperResidueField (q j)) i) := by
    letI : ∀ j, FiniteDimensional K
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (D.skyscraperResidueField (q j)) i) := fun j => hfd j i
    rw [(Scheme.Modules.cohomologyBiproductLinearEquiv K
      (fun j => D.skyscraperResidueField (q j)) i).finrank_eq,
      Module.finrank_pi_fintype]
  have hsum :
      eulerCharBelow K D (⨁ fun j => D.skyscraperResidueField (q j)) 2 =
        ∑ j, eulerCharBelow K D (D.skyscraperResidueField (q j)) 2 := by
    simp_rw [eulerCharBelow_def]
    simp_rw [hcoh, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hsum]
  simp_rw [Scheme.eulerCharBelow_skyscraperResidueField, hresidueDegree]
  simp [Nat.card_eq_fintype_card]

end

end HodgeAtoms
