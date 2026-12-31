module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.AffineStratification.Peeling
import HodgeAtoms.Nodes.Concepts.EtaleNilpotentThickeningObjectLift
import HodgeAtoms.Nodes.Concepts.EtaleNilpotentThickeningMapLift

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A closed immersion with nilpotent ideal is surjective. -/
theorem surjective_of_isNilpotent_ker {T T' : Scheme.{u}} (i : T ⟶ T') [IsClosedImmersion i]
    (hi : IsNilpotent (Scheme.Hom.ker i)) : Surjective i := by
  have h := TauCeti.AlgebraicGeometry.isThickening_of_isNilpotent_ker i hi
  infer_instance

/-- An affine scheme étale over `T` extends to an affine scheme étale over a nilpotent
thickening `T'` of `T`. -/
theorem exists_affine_etale_thickening {T T' : Scheme.{u}} (i : T ⟶ T') [IsClosedImmersion i]
    (hi : IsNilpotent (Scheme.Hom.ker i)) {V : Scheme.{u}} (e : V ⟶ T) (he : Etale e)
    (hV : IsAffine V) :
    ∃ (V' : Scheme.{u}) (e' : V' ⟶ T') (c : V ⟶ V'), IsAffine V' ∧ Etale e' ∧
      IsPullback c e e' i := by
  obtain ⟨W, c, hc⟩ := exists_etale_nilpotent_thickening_object_lift i hi
    (MorphismProperty.Over.mk ⊤ e he)
  have hi' : Surjective i := surjective_of_isNilpotent_ker i hi
  have h1 : IsClosedImmersion c :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hc.flip inferInstance
  have h2 : Surjective c := MorphismProperty.of_isPullback (P := @Surjective) hc.flip hi'
  have h3 : Function.Surjective c := h2.surj
  have hA : IsAffine W.left := Stacks.AlgebraicGeometry.isAffineOfSurjectiveImmersion _ _ c
    inferInstance (Set.range_eq_univ.2 h3) hV
  exact ⟨W.left, W.hom, c, hA, W.prop, hc⟩

/-- A morphism over `T` between schemes étale over `T` extends to their étale extensions over a
nilpotent thickening of `T`. -/
theorem exists_etale_thickening_map {T T' : Scheme.{u}} {i : T ⟶ T'} [IsClosedImmersion i]
    (hi : IsNilpotent (Scheme.Hom.ker i)) {V W V' W' : Scheme.{u}} {eV : V ⟶ T} {eW : W ⟶ T}
    {eV' : V' ⟶ T'} {eW' : W' ⟶ T'} (hEV : Etale eV') (hEW : Etale eW') {cV : V ⟶ V'}
    {cW : W ⟶ W'} (hV : IsPullback cV eV eV' i) (hW : IsPullback cW eW eW' i) (m : V ⟶ W)
    (hm : m ≫ eW = eV) : ∃ μ : V' ⟶ W', cV ≫ μ = m ≫ cW ∧ μ ≫ eW' = eV' := by
  have h1 : Etale eV := MorphismProperty.of_isPullback (P := @Etale) hV hEV
  have h2 : Etale eW := MorphismProperty.of_isPullback (P := @Etale) hW hEW
  obtain ⟨k, hk, -⟩ := existsUnique_etale_nilpotent_thickening_map_lift i hi
    (V := MorphismProperty.Over.mk ⊤ eV h1) (W := MorphismProperty.Over.mk ⊤ eW h2)
    (MorphismProperty.Over.homMk m hm) (V' := MorphismProperty.Over.mk ⊤ eV' hEV)
    (W' := MorphismProperty.Over.mk ⊤ eW' hEW) cV cW hV hW
  exact ⟨k.left, hk.symm, MorphismProperty.Over.w k⟩

/-- A family of étale morphisms to a scheme whose images cover it generates a covering sieve of
the fppf topology. -/
theorem ofArrows_mem_fppfTopology_of_etale {X : Scheme.{u}} {I : Type u} {U : I → Scheme.{u}}
    (f : ∀ k, U k ⟶ X) (hf : ∀ k, Etale (f k)) (hcov : ∀ x : X, ∃ k, x ∈ Set.range (f k)) :
    Sieve.ofArrows U f ∈ Scheme.fppfTopology X := by
  have hmem : Presieve.ofArrows U f ∈ Scheme.fppfPrecoverage X := by
    refine ⟨?_, ?_⟩
    · rw [Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
      intro x
      obtain ⟨k, z, hz⟩ := hcov x
      exact ⟨_, f k, Presieve.ofArrows.mk k, z, hz⟩
    · rintro Z g ⟨k⟩
      have := hf k
      exact ⟨inferInstance, inferInstance⟩
  exact Precoverage.generate_mem_toGrothendieck hmem

end HodgeAtoms
