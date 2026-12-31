module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Every ideal of `ℂ` is zero or the unit ideal, so `ℂ` is Noetherian. -/
private theorem isNoetherianRing_complex : IsNoetherianRing ℂ := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  rcases Ideal.eq_bot_or_top I with rfl | rfl
  · exact ⟨∅, by simp⟩
  · exact ⟨{1}, by simp [Ideal.span_singleton_one]⟩

/-- A closed immersion into the source of a projective morphism is projective: compose
the immersion with a projective presentation. -/
private theorem isProjective_comp_isClosedImmersion {X Y T : Scheme}
    (i : X ⟶ Y) (f : Y ⟶ T) [IsClosedImmersion i] [IsProjective f] :
    IsProjective (i ≫ f) := by
  obtain ⟨P⟩ := ‹IsProjective f›.nonempty_presentation
  have := P.isClosedImmersion
  exact ⟨⟨{ ambientDimension := P.ambientDimension
            immersion := i ≫ P.immersion
            immersion_toBase := by rw [Category.assoc, P.immersion_toBase] }⟩⟩

/-- A morphism from an integral smooth projective complex scheme into a smooth projective
complex scheme factors through an integral open and closed projective component. -/
@[blueprint "base_pullback_integral_component"]
theorem basePullbackIntegralComponent
    (X Y : Over (Spec (CommRingCat.of ℂ)))
    [Smooth X.hom] [IsProjective X.hom]
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : Y ⟶ X) :
    ∃ (Z : Over (Spec (CommRingCat.of ℂ))) (j : Z ⟶ X) (g : Y ⟶ Z),
      IsOpenImmersion j.left ∧ IsClosedImmersion j.left ∧ AlgebraicGeometry.IsIntegral Z.left ∧
        Smooth Z.hom ∧ IsProjective Z.hom ∧ g ≫ j = f := by
  have : IsNoetherianRing ℂ := isNoetherianRing_complex
  have : IsLocallyNoetherian (Spec (CommRingCat.of ℂ)) := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsRegularLocalRing ℂ := inferInstance
  have : IsRegularRing ℂ := inferInstance
  obtain ⟨y⟩ := IsIntegral.nonempty (X := Y.left)
  let C := X.left.connectedComponentOpen (f.left y)
  have hrange : Set.range (f.left : Y.left → X.left) ⊆ Set.range C.ι := by
    rw [Scheme.Opens.range_ι, Scheme.coe_connectedComponentOpen]
    exact (isConnected_range f.left.continuous).subset_connectedComponent ⟨y, rfl⟩
  refine
    ⟨Over.mk (C.ι ≫ X.hom),
      Over.homMk C.ι,
      Over.homMk (IsOpenImmersion.lift C.ι f.left hrange) ?w,
      ?isOpen, ?isClosed, ?isIntegral, ?isSmooth, ?isProj, ?fac⟩
  · change IsOpenImmersion.lift C.ι f.left hrange ≫ C.ι ≫ X.hom = Y.hom
    rw [IsOpenImmersion.lift_fac_assoc, Over.w]
  · change IsOpenImmersion C.ι
    infer_instance
  · change IsClosedImmersion C.ι
    infer_instance
  · change AlgebraicGeometry.IsIntegral C.toScheme
    have : ∀ z : (C.toScheme : Scheme), IsRegularLocalRing (C.toScheme.presheaf.stalk z) :=
      fun z ↦ TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (C.ι ≫ X.hom) z
    exact TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk C.toScheme
  · change Smooth (C.ι ≫ X.hom)
    infer_instance
  · change IsProjective (C.ι ≫ X.hom)
    exact isProjective_comp_isClosedImmersion C.ι X.hom
  · exact CostructuredArrow.hom_ext _ _ (IsOpenImmersion.lift_fac _ _ hrange)

end HodgeAtoms
