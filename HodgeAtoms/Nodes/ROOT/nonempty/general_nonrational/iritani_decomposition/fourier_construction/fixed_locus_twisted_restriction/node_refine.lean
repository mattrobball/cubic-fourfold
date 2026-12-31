module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_baseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Flat.TorsionFree

public section
open CategoryTheory AlgebraicGeometry TauCeti NodeAlgebra
namespace HodgeAtoms

/-- On a simultaneous étale neighbourhood each chart gives a regular
node model over the common base, preserving both coordinates. -/
theorem bigJFixed_node_refine {P R B : Type} [CommRing P] [CommRing R] [CommRing B]
    (t : P) (ht : IsSMulRegular P t)
    (r : Spec (.of R) ⟶ Spec (.of P)) [Etale r]
    (u : Spec (.of B) ⟶ Spec (.of R))
    (j : Spec (.of B) ⟶ Spec (.of (NodeAlgebra P t))) [Etale j]
    (h : u ≫ r = j ≫ Spec.algebraMap P (NodeAlgebra P t)) :
    ∃ (φ : P →+* R) (f : NodeAlgebra R (φ t) →+* B),
      Spec.map (CommRingCat.ofHom φ) = r ∧ IsSMulRegular R (φ t) ∧
      Etale (Spec.map (CommRingCat.ofHom f)) ∧
      Spec.map (CommRingCat.ofHom f) ≫ Spec.algebraMap R (NodeAlgebra R (φ t)) = u ∧
      Spec.map (CommRingCat.ofHom f) ≫
        Spec.map (CommRingCat.ofHom (mapRingHom φ (q := t) rfl)) = j := by
  obtain ⟨a,rfl⟩ := Spec.map_surjective r
  let φ := a.hom
  have hf : AlgebraicGeometry.Flat (Spec.map (CommRingCat.ofHom φ)) := inferInstanceAs
    (AlgebraicGeometry.Flat (Spec.map a))
  have hφ : φ.Flat := (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Flat)).mp hf
  let := φ.toAlgebra
  have : Module.Flat P R := hφ
  have hr : IsSMulRegular R (φ t) := by
    change IsSMulRegular R (algebraMap P R t)
    exact (isSMulRegular_algebraMap_iff R).mpr
      (Module.Flat.isSMulRegular_of_isRegular (isLeftRegular_iff_isRegular.mp ht))
  have hp := bigJFixed_smoothing_baseChange φ (t := t) rfl
  let k := hp.lift u j h
  let n := Spec.map (CommRingCat.ofHom (mapRingHom φ (q := t) rfl))
  have he : Etale n := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale) hp
    (inferInstanceAs (Etale (Spec.map a)))
  have hk : k ≫ n = j := hp.lift_snd _ _ _
  have : Etale (k ≫ n) := by rw [hk]; infer_instance
  have ek := Etale.of_comp k n
  obtain ⟨b,hb⟩ := Spec.map_surjective k
  refine ⟨φ,b.hom,rfl,hr,?_,?_,?_⟩
  · change Etale (Spec.map b)
    rwa [hb]
  · change Spec.map b ≫ _ = u
    rw [hb]
    exact hp.lift_fst _ _ _
  · change Spec.map b ≫ n = j
    rw [hb,hk]
end HodgeAtoms
