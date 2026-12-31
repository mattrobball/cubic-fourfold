module
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Pullbacks
import StacksFrontier.Deformation.Artin.FormalObject.TruncationPullback

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms

/-- A test of an étale origin over a principal divisor lifts to the
base-changed origin whenever its base map lifts to the new base. -/
theorem bigJFixed_node_divisor {R L : Type} [CommRing R] [CommRing L]
    (t : R) (l : R →+* L) [Etale (Spec.map (CommRingCat.ofHom l))]
    {Z S : Scheme.{0}} (g : Z ⟶ Spec (.of (R ⧸ Ideal.span {t}))) [Etale g]
    (w : S ⟶ Z) (k : S ⟶ Spec (.of L))
    (hw : (w ≫ g) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t}))) =
      k ≫ Spec.map (CommRingCat.ofHom l)) :
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t})))
    let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {l t})))
    ∃ (W : Scheme.{0}) (a : W ⟶ Z) (b : W ⟶ Spec (.of (L ⧸ Ideal.span {l t})))
      (v : S ⟶ W), Etale a ∧ Etale b ∧ (a ≫ g) ≫ i = (b ≫ j) ≫ Spec.map (CommRingCat.ofHom l) ∧
      v ≫ a = w ∧ (v ≫ b) ≫ j = k := by
  intro i j
  let := l.toAlgebra
  have hJ : Ideal.span {l t} = (Ideal.span {t}).map (algebraMap R L) := by
    rw [Ideal.map_span,Set.image_singleton]
    rfl
  let r := Spec.map (CommRingCat.ofHom (Ideal.quotientMap (Ideal.span {l t})
    (algebraMap R L) (Ideal.map_le_iff_le_comap.mp hJ.ge)))
  have hp : IsPullback j r (Spec.map (CommRingCat.ofHom l)) i :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (Stacks.CommRingCat.isPushout_quotientMap _ _ hJ)
  have hr : Etale r := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale) hp
    (inferInstanceAs (Etale (Spec.map (CommRingCat.ofHom l))))
  let y := hp.lift k (w ≫ g) hw.symm
  have hy : y ≫ r = w ≫ g := hp.lift_snd _ _ _
  refine ⟨pullback g r,pullback.fst _ _,pullback.snd _ _,pullback.lift w y hy.symm,
    inferInstance,inferInstance,?_,pullback.lift_fst _ _ _,?_⟩
  · rw [pullback.condition,Category.assoc,hp.w.symm,Category.assoc]
  · rw [pullback.lift_snd]
    exact hp.lift_fst _ _ _
end HodgeAtoms
