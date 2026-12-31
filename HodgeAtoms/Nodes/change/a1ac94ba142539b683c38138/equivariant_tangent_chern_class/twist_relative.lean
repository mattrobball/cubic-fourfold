module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import Mathlib.AlgebraicGeometry.Morphisms.Basic

public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
namespace HodgeAtoms
universe u

variable {X V U B : Scheme.{u}} {c : X ⟶ V} {p : X ⟶ U} {v : V ⟶ B} {π : U ⟶ B}

/-- A local section identifies the restriction with the base change along the section. -/
theorem restrict_pullback_section (h : IsPullback c p v π)
    (O : B.Opens) (s : O.toScheme ⟶ U) (hs : s ≫ π = O.ι) :
    ∃ t : (v ⁻¹ᵁ O).toScheme ⟶ X, IsPullback t (v ∣_ O) p s ∧ t ≫ c = (v ⁻¹ᵁ O).ι := by
  have hO : IsPullback (v ⁻¹ᵁ O).ι (v ∣_ O) v (s ≫ π) := by
    rw [hs]; exact (isPullback_morphismRestrict v O).flip
  exact ⟨_, IsPullback.of_right' hO h, h.lift_fst _ _ _⟩

variable {I : Type*} (O : I → B.Opens) (hO : (⨆ i, O i) = ⊤)
    (s : ∀ i, (O i).toScheme ⟶ U) (hs : ∀ i, s i ≫ π = (O i).ι)
include hO hs

/-- Properties stable under base change and local on the target descend
along maps with Zariski local sections. -/
theorem morphismProperty_of_local_sections (h : IsPullback c p v π)
    (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    [P.IsStableUnderBaseChange] (hp : P p) : P v := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top O hO fun i => ?_
  obtain ⟨t, ht, -⟩ := restrict_pullback_section h (O i) (s i) (hs i)
  exact MorphismProperty.of_isPullback ht hp

/-- Relative ampleness can be checked after base change admitting local sections. -/
theorem isRelativelyAmple_of_local_sections (h : IsPullback c p v π)
    {L : LineBundleClass V} (hL : (LineBundleClass.pullback c L).IsRelativelyAmple p) :
    L.IsRelativelyAmple v := by
  refine (LineBundleClass.isRelativelyAmple_iff_of_iSup_eq_top O hO).mpr fun i => ?_
  obtain ⟨t, ht, he⟩ := restrict_pullback_section h (O i) (s i) (hs i)
  have ha := LineBundleClass.IsRelativelyAmple.of_isPullback ht hL
  rw [LineBundleClass.pullback_comp, he] at ha
  exact ha

end HodgeAtoms
