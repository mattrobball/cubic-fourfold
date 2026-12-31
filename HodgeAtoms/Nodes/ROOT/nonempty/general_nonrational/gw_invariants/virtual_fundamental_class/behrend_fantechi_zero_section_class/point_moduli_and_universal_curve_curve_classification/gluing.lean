module
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Gluing
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace HodgeAtoms
universe u

/-- Morphisms on the parts of `X` over the open subsets of `T` that satisfy a property which
restricts to smaller open subsets and determines the morphism glue to a morphism on `X`. -/
theorem exists_glued_of_local_unique {T X Z : Scheme.{u}} (π : X ⟶ T)
    (Q : ∀ U : T.Opens, ((π ⁻¹ᵁ U).toScheme ⟶ Z) → Prop)
    (hres : ∀ (U V : T.Opens) (h : V ≤ U) (g : (π ⁻¹ᵁ U).toScheme ⟶ Z), Q U g →
      Q V (X.homOfLE (π.preimage_mono h) ≫ g))
    (huniq : ∀ (U : T.Opens) (g g' : (π ⁻¹ᵁ U).toScheme ⟶ Z), Q U g → Q U g' → g = g')
    (hloc : ∀ t : T, ∃ U : T.Opens, t ∈ U ∧ ∃ g, Q U g) :
    ∃ g : X ⟶ Z, ∀ t : T, ∃ U : T.Opens, t ∈ U ∧ Q U ((π ⁻¹ᵁ U).ι ≫ g) := by
  choose U hU g hg using hloc
  have hcov : IsOpenCover (fun t => π ⁻¹ᵁ U t) := by
    refine IsOpenCover.mk (eq_top_iff.2 fun x _ => ?_)
    exact Opens.mem_iSup.2 ⟨π x, hU (π x)⟩
  let c := X.openCoverOfIsOpenCover _ hcov
  have hcompat : ∀ s t, pullback.fst (π ⁻¹ᵁ U s).ι (π ⁻¹ᵁ U t).ι ≫ g s =
      pullback.snd (π ⁻¹ᵁ U s).ι (π ⁻¹ᵁ U t).ι ≫ g t := by
    intro s t
    rw [← cancel_epi (isPullback_opens_inf (π ⁻¹ᵁ U s) (π ⁻¹ᵁ U t)).isoPullback.hom,
      IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
    exact huniq (U s ⊓ U t) _ _ (hres _ _ inf_le_left _ (hg s)) (hres _ _ inf_le_right _ (hg t))
  refine ⟨c.glueMorphisms g hcompat, fun t => ⟨U t, hU t, ?_⟩⟩
  have e : (π ⁻¹ᵁ U t).ι ≫ c.glueMorphisms g hcompat = g t := c.ι_glueMorphisms g hcompat t
  rw [e]
  exact hg t
end HodgeAtoms
