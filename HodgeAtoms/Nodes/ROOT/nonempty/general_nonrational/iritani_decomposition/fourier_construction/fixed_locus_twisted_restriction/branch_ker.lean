module
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_factor
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_dense
public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- A branch of a pushout at a smooth marking is the scheme-theoretic
closure of the complement of the other branch, even over a nonreduced base. -/
theorem bigJFixed_branch_ker {S C R : Scheme.{0}} {n : ℕ}
    (P : PointedPrestableFamily S n) (a : Fin n)
    {t : S ⟶ R} {l : P.total ⟶ C} {r : R ⟶ C}
    [IsClosedImmersion t] [IsClosedImmersion l] [IsClosedImmersion r]
    (po : IsPushout (P.marking a) t l r)
    (avoid : ∀ x, x ∉ Set.range (P.marking a) → l x ∉ Set.range r)
    (U : C.Opens) (hu : (U : Set C) = (Set.range r)ᶜ) :
    l.ker = U.ι.ker := by
  have : IsClosedImmersion (P.marking a) :=
    (P.marking a).isClosedImmersion_of_comp_eq_id (P.marking_comp_toBase a)
  apply le_antisymm
  · obtain ⟨f,hf⟩ := qrrGluedFactor po U.ι ⊤ (Scheme.Hom.ker_eq_bot_of_isIso U.toScheme.topIso.hom) (by
      intro x _
      have hx : U.ι x ∈ (U : Set C) := x.property
      rwa [hu] at hx)
    rw [← hf]
    exact Scheme.Hom.le_ker_comp f l
  obtain ⟨W,hw,away⟩ := qrrMarkingDense P a
  have sub : Set.range (W.ι ≫ l) ⊆ Set.range U.ι := by
    rw [U.range_ι,hu]
    rintro _ ⟨x,rfl⟩
    exact avoid x.val (away _ x.property)
  have h : U.ι.ker ≤ (W.ι ≫ l).ker := by
    rw [← IsOpenImmersion.lift_fac U.ι (W.ι ≫ l) sub]
    exact Scheme.Hom.le_ker_comp _ _
  rwa [Scheme.Hom.ker_comp,hw,Scheme.IdealSheafData.map_bot] at h
end HodgeAtoms
