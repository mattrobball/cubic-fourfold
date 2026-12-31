module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk

/-!
# Local rings of an integral scheme at the points of an affine open subscheme
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The inclusion of the coordinate ring of an open affine subscheme in the function field is
injective. -/
theorem injective_of_specMap_comp_eq_fromSpecStalk {X : Scheme} [IsIntegral X] {R : Type*}
    [CommRing R] [IsDomain R] (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
    (ι : R →+* X.functionField)
    (hι : Spec.map (CommRingCat.ofHom ι) ≫ j = X.fromSpecStalk (genericPoint X)) :
    Function.Injective ι := by
  let c : Spec (X.presheaf.stalk (genericPoint X)) :=
    IsLocalRing.closedPoint (X.presheaf.stalk (genericPoint X))
  have h1 : j (Spec.map (CommRingCat.ofHom ι) c) = genericPoint X :=
    (congrArg (fun k : Spec (X.presheaf.stalk (genericPoint X)) ⟶ X => k c) hι).trans
      Scheme.fromSpecStalk_closedPoint
  have h3 : Spec.map (CommRingCat.ofHom ι) c = genericPoint (Spec (CommRingCat.of R)) :=
    j.isOpenEmbedding.injective (h1.trans (genericPoint_eq_of_isOpenImmersion j).symm)
  rw [genericPoint_eq_bot_of_affine] at h3
  have h4 : (IsLocalRing.maximalIdeal X.functionField).comap ι = ⊥ :=
    congrArg PrimeSpectrum.asIdeal h3
  rw [IsLocalRing.maximalIdeal_eq_bot] at h4
  exact (RingHom.injective_iff_ker_eq_bot ι).2 h4

/-- Let `Spec R` be an open subscheme of an integral scheme `X` and let `ι` be the inclusion of `R`
in the function field of `X`. At a point of `Spec R`, the local ring of `X` is the localization of
`R` at a prime ideal. -/
theorem exists_prime_stalk_eq_localization {X : Scheme} [IsIntegral X] {R : Type*} [CommRing R]
    (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j] (ι : R →+* X.functionField)
    (hι : Spec.map (CommRingCat.ofHom ι) ≫ j = X.fromSpecStalk (genericPoint X))
    {x : X} (hx : x ∈ Set.range j) :
    ∃ Q : Ideal R, Q.IsPrime ∧
      (∀ r, ι r ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range) ∧
      (∀ s ∉ Q, (ι s)⁻¹ ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range) ∧
      ∀ y ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range,
        ∃ s ∉ Q, ∃ c, y * ι s = ι c := by
  obtain ⟨w, rfl⟩ := hx
  let w' : PrimeSpectrum R := w
  have hloc : IsLocalization.AtPrime ((Spec.structureSheaf R).presheaf.stalk w') w'.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R w'
  let κ : CommRingCat.of R ⟶ (Spec (CommRingCat.of R)).presheaf.stalk w :=
    StructureSheaf.toStalk R w'
  have hκ : (Spec (CommRingCat.of R)).fromSpecStalk w = Spec.map κ := Spec.fromSpecStalk_eq' _ w
  let ψ := inv (j.stalkMap w)
  have hsp : genericPoint X ⤳ j w := (genericPoint_spec X).specializes trivial
  let sp := X.presheaf.stalkSpecializes hsp
  have hcomp : κ ≫ ψ ≫ sp = CommRingCat.ofHom ι := by
    apply Spec.map_injective
    have h1 : Spec.map ψ ≫ Spec.map (j.stalkMap w) = 𝟙 _ := by
      rw [← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id]
    rw [← cancel_mono j, hι, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, ← hκ,
      ← Scheme.SpecMap_stalkMap_fromSpecStalk, reassoc_of% h1,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have hι' : ∀ r, ι r = sp.hom (ψ.hom (κ.hom r)) := fun r =>
    (congrArg (fun k : CommRingCat.of R ⟶ X.functionField => k.hom r) hcomp).symm
  have hunit : ∀ s ∉ w'.asIdeal, IsUnit (κ.hom s) := fun s hs =>
    IsLocalization.map_units (M := w'.asIdeal.primeCompl)
      ((Spec.structureSheaf R).presheaf.stalk w') ⟨s, hs⟩
  refine ⟨w'.asIdeal, w'.isPrime, fun r => ⟨ψ.hom (κ.hom r), (hι' r).symm⟩, fun s hs => ?_, ?_⟩
  · obtain ⟨u, hu⟩ := (hunit s hs).exists_right_inv
    refine ⟨ψ.hom u, ?_⟩
    refine eq_inv_of_mul_eq_one_right ?_
    rw [hι']
    show sp.hom _ * sp.hom _ = 1
    rw [← map_mul, ← map_mul, hu, map_one, map_one]
  · rintro _ ⟨y, rfl⟩
    obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.surj (M := w'.asIdeal.primeCompl)
      (S := (Spec.structureSheaf R).presheaf.stalk w') ((j.stalkMap w).hom y)
    refine ⟨s, s.2, c, ?_⟩
    have h1 : (j.stalkMap w).hom y * κ.hom s = κ.hom c := hcs
    have h2 : ψ.hom ((j.stalkMap w).hom y) = y :=
      congrArg (fun k : X.presheaf.stalk (j w) ⟶ X.presheaf.stalk (j w) => k.hom y)
        (IsIso.hom_inv_id (j.stalkMap w))
    rw [hι', hι', ← h1, map_mul, map_mul, h2]
    rfl

/-- The structure morphism of a scheme `X` over an affine base gives a homomorphism from the base ring
to each local ring, compatible with the inclusion in the function field of the coordinate ring of an
affine open subscheme. -/
theorem exists_const_stalk {X : Scheme.{0}} [IsIntegral X] {k R : Type} [CommRing k] [CommRing R]
    [Algebra k R] (sX : X ⟶ Spec (CommRingCat.of k)) (j : Spec (CommRingCat.of R) ⟶ X)
    (hj : j ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap k R))) (ι : R →+* X.functionField)
    (hι : Spec.map (CommRingCat.ofHom ι) ≫ j = X.fromSpecStalk (genericPoint X)) (x : X) :
    ∃ κ : CommRingCat.of k ⟶ X.presheaf.stalk x, Spec.map κ = X.fromSpecStalk x ≫ sX ∧
      ∀ c, algebraMap (X.presheaf.stalk x) X.functionField (κ.hom c) = ι (algebraMap k R c) := by
  let κ : CommRingCat.of k ⟶ X.presheaf.stalk x := Spec.preimage (X.fromSpecStalk x ≫ sX)
  have hκ : Spec.map κ = X.fromSpecStalk x ≫ sX := Spec.map_preimage _
  have hsp : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  have h1 : κ ≫ X.presheaf.stalkSpecializes hsp =
      CommRingCat.ofHom (algebraMap k R) ≫ CommRingCat.ofHom ι := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hκ, ← hj, reassoc_of% hι,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
  exact ⟨κ, hκ, fun c =>
    congrArg (fun k' : CommRingCat.of k ⟶ X.functionField => k'.hom c) h1⟩

end HodgeAtoms
