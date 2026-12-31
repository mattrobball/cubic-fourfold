module
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_origin

public section
open CategoryTheory AlgebraicGeometry TauCeti NodeAlgebra
namespace HodgeAtoms

/-- The common coordinate ideal maps étale to the original node locus
and lies over the induced parameter map. -/
theorem bigJFixed_node_leg {P R B : Type} [CommRing P] [CommRing R] [CommRing B]
    (t : P) (φ : P →+* R) (f : NodeAlgebra R (φ t) →+* B) (J : Ideal B)
    (h : J = Ideal.span {f (coord (φ t) 0), f (coord (φ t) 1)})
    {Z T : Scheme.{0}} (a : Z ⟶ T) (l : Z ⟶ Spec (.of (P ⧸ Ideal.span {t})))
    (ψ : T ⟶ Spec (.of (NodeAlgebra P t)))
    (ha : IsPullback a l ψ (Spec.map (CommRingCat.ofHom (evalZero t).toRingHom)))
    (j : Spec (.of B) ⟶ T) [Etale j]
    (hj : Spec.map (CommRingCat.ofHom f) ≫
      Spec.map (CommRingCat.ofHom (mapRingHom φ (q := t) rfl)) = j ≫ ψ) :
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t})))
    let b := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
    let z := f.comp (algebraMap R (NodeAlgebra R (φ t)))
    ∃ u : Spec (.of (B ⧸ J)) ⟶ Z, Etale u ∧ u ≫ a = b ≫ j ∧
      (u ≫ l) ≫ i = (b ≫ Spec.map (CommRingCat.ofHom z)) ≫ Spec.map (CommRingCat.ofHom φ) := by
  intro i b z
  let F := f.comp (mapRingHom φ (q := t) rfl)
  have he : Spec.map (CommRingCat.ofHom F) = j ≫ ψ := by
    rw [← hj,← Spec.map_comp]
    rfl
  obtain ⟨v,hv,hm⟩ := bigJFixed_node_origin t F J (by simp only [F,RingHom.comp_apply,mapRingHom_coord,h])
  rw [he] at hv
  have hu := hv.of_bot' ha
  refine ⟨_,MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale) hu
    (inferInstanceAs (Etale j)),ha.lift_fst _ _ _,?_⟩
  rw [ha.lift_snd]
  unfold b i
  rw [← Spec.map_comp,← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  ext x
  change v (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk J (z (φ x))
  rw [hm]
  simp only [F,z,RingHom.comp_apply,mapRingHom_algebraMap]
end HodgeAtoms
