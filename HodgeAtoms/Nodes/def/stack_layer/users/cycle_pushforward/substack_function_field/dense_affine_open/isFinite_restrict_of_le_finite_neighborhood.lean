module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Restrict

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If an open piece `W` over `V₀` is finite and the whole preimage of a smaller open `V` sits
inside `W`, then the full restriction over `V` is finite. -/
@[blueprint "isFinite_restrict_of_le_finite_neighborhood"]
theorem isFinite_restrict_of_le_finite_neighborhood
    {X U : Scheme.{u}} (f : X ⟶ U)
    {V₀ V : U.Opens} {W : X.Opens}
    (hV : V ≤ V₀)
    (hW : W ≤ f ⁻¹ᵁ V₀)
    (hfin : IsFinite (f.resLE V₀ W hW))
    (hsub : f ⁻¹ᵁ V ≤ W) :
    IsFinite (f ∣_ V) := by
  have hsource : W ⊓ f ⁻¹ᵁ V = f ⁻¹ᵁ V := by
    exact inf_eq_right.mpr hsub
  have hpull : IsPullback (X.homOfLE hsub) (f ∣_ V) (f.resLE V₀ W hW)
      (U.homOfLE hV) := by
    have hpull' : IsPullback (f ∣_ V) (X.homOfLE hsub) (U.homOfLE hV)
        (f.resLE V₀ W hW) := by
      refine IsOpenImmersion.isPullback (f ∣_ V) (X.homOfLE hsub) (U.homOfLE hV)
        (f.resLE V₀ W hW) ?_ ?_
      · apply (cancel_mono V₀.ι).1
        calc
          (X.homOfLE hsub ≫ f.resLE V₀ W hW) ≫ V₀.ι =
              X.homOfLE hsub ≫ W.ι ≫ f := by
            simp only [Category.assoc, Scheme.Hom.resLE_comp_ι]
          _ = (f ⁻¹ᵁ V).ι ≫ f := by simp
          _ = (f ∣_ V) ≫ V.ι := by rw [morphismRestrict_ι]
          _ = (f ∣_ V ≫ U.homOfLE hV) ≫ V₀.ι := by
            rw [Category.assoc, U.homOfLE_ι, morphismRestrict_ι]
      · ext x
        simp only [Scheme.opensRange_homOfLE, Scheme.Hom.resLE_preimage,
          Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
        simp [hV]
    exact hpull'.flip
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsFinite) hpull hfin

end HodgeAtoms.Stack
