module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import Mathlib.AlgebraicGeometry.Gluing
public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Ideal sheaf data are determined by factorization tests on affine morphisms. -/
@[blueprint "idealSheafData_eq_of_affine_factorization_iff"]
theorem idealSheafData_eq_of_affine_factorization_iff
    {X : Scheme.{0}} {I J : X.IdealSheafData}
    (h : ∀ (A : Type) [CommRing A] (g : Spec (CommRingCat.of A) ⟶ X),
      ((∃ h : Spec (CommRingCat.of A) ⟶ I.subscheme, h ≫ I.subschemeι = g) ↔
        ∃ h : Spec (CommRingCat.of A) ⟶ J.subscheme, h ≫ J.subschemeι = g)) :
    I = J := by
  -- If every affine test map factoring through `P.subscheme` also factors through
  -- `Q.subscheme`, then `P.subschemeι` itself factors through `Q.subscheme`:
  -- apply the test to each chart of the affine cover of `P.subscheme` and glue.
  have factor : ∀ {P Q : X.IdealSheafData},
      (∀ (A : Type) [CommRing A] (g : Spec (CommRingCat.of A) ⟶ X),
        (∃ t : Spec (CommRingCat.of A) ⟶ P.subscheme, t ≫ P.subschemeι = g) →
        ∃ t : Spec (CommRingCat.of A) ⟶ Q.subscheme, t ≫ Q.subschemeι = g) →
      ∃ φ : P.subscheme ⟶ Q.subscheme, φ ≫ Q.subschemeι = P.subschemeι := by
    intro P Q hdir
    -- One affine chart at a time: transport along `Y ≅ Spec Γ(Y)`.
    have key : ∀ {Y : Scheme.{0}} [IsAffine Y] (f : Y ⟶ P.subscheme),
        ∃ t : Y ⟶ Q.subscheme, t ≫ Q.subschemeι = f ≫ P.subschemeι := by
      intro Y _ f
      obtain ⟨t, ht⟩ := hdir
        (↥(Y.presheaf.obj (Opposite.op ⊤)))
        (Y.isoSpec.inv ≫ f ≫ P.subschemeι)
        ⟨Y.isoSpec.inv ≫ f, by rw [Category.assoc]⟩
      refine ⟨Y.isoSpec.hom ≫ t, ?_⟩
      rw [Category.assoc, ht, ← Category.assoc, ← Category.assoc,
        Iso.hom_inv_id, Category.id_comp]
    have hlift : ∀ i : P.subscheme.affineCover.I₀,
        ∃ t : P.subscheme.affineCover.X i ⟶ Q.subscheme,
          t ≫ Q.subschemeι =
            P.subscheme.affineCover.f i ≫ P.subschemeι :=
      fun i => key (P.subscheme.affineCover.f i)
    choose lift hlift' using hlift
    have hcompat : ∀ i j : P.subscheme.affineCover.I₀,
        Limits.pullback.fst (P.subscheme.affineCover.f i)
            (P.subscheme.affineCover.f j) ≫ lift i =
          Limits.pullback.snd (P.subscheme.affineCover.f i)
            (P.subscheme.affineCover.f j) ≫ lift j := by
      intro i j
      apply (cancel_mono Q.subschemeι).mp
      rw [Category.assoc, Category.assoc, hlift' i, hlift' j,
        ← Category.assoc, ← Category.assoc, Limits.pullback.condition]
    refine ⟨P.subscheme.affineCover.glueMorphisms lift hcompat, ?_⟩
    apply P.subscheme.affineCover.hom_ext
    intro i
    rw [← Category.assoc, Scheme.Cover.ι_glueMorphisms]
    exact hlift' i
  -- A factorization `P.subscheme ⟶ Q.subscheme` over `X` gives `Q ≤ P`, since
  -- `Q = ker Q.subschemeι ≤ ker (φ ≫ Q.subschemeι) = ker P.subschemeι = P`.
  have le_of_factor : ∀ {P Q : X.IdealSheafData} (φ : P.subscheme ⟶ Q.subscheme),
      φ ≫ Q.subschemeι = P.subschemeι → Q ≤ P := by
    intro P Q φ hφ
    have h1 : Q.subschemeι.ker ≤ (φ ≫ Q.subschemeι).ker := by
      rw [← Scheme.IdealSheafData.map_bot Q.subschemeι, Scheme.Hom.ker_comp]
      exact Scheme.IdealSheafData.map_mono Q.subschemeι bot_le
    simpa [hφ] using h1
  have hIJ : ∀ (A : Type) [CommRing A] (g : Spec (CommRingCat.of A) ⟶ X),
      (∃ t : Spec (CommRingCat.of A) ⟶ I.subscheme, t ≫ I.subschemeι = g) →
      ∃ t : Spec (CommRingCat.of A) ⟶ J.subscheme, t ≫ J.subschemeι = g :=
    fun A _ g hg => (h A g).mp hg
  have hJI : ∀ (A : Type) [CommRing A] (g : Spec (CommRingCat.of A) ⟶ X),
      (∃ t : Spec (CommRingCat.of A) ⟶ J.subscheme, t ≫ J.subschemeι = g) →
      ∃ t : Spec (CommRingCat.of A) ⟶ I.subscheme, t ≫ I.subschemeι = g :=
    fun A _ g hg => (h A g).mpr hg
  obtain ⟨φIJ, hφIJ⟩ := factor hIJ
  obtain ⟨φJI, hφJI⟩ := factor hJI
  exact le_antisymm (le_of_factor φJI hφJI) (le_of_factor φIJ hφIJ)

end HodgeAtoms
