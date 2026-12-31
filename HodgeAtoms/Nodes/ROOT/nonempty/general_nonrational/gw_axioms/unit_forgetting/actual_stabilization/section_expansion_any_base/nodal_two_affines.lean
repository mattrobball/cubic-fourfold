module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Check a relative curve over an affine base on two affine charts of its source. -/
theorem atWorstNodal_of_twoAffineCharts {A R U V : Type u}
    [CommRing A] [CommRing R] [CommRing U] [CommRing V]
    [Algebra A R] [Algebra A U] [Algebra A V]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of R))
    (i : Spec (CommRingCat.of U) ⟶ Y) (j : Spec (CommRingCat.of V) ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (g : R →ₐ[A] U) (h : R →ₐ[A] V)
    (hi : i ≫ p = Spec.map (CommRingCat.ofHom g.toRingHom))
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom h.toRingHom))
    (hc : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range j)
    (hU : AtWorstNodalOfRelativeDimensionOne (Spec.map (CommRingCat.ofHom (algebraMap A U))))
    (hV : AtWorstNodalOfRelativeDimensionOne (Spec.map (CommRingCat.ofHom (algebraMap A V)))) :
    AtWorstNodalOfRelativeDimensionOne
      (p ≫ Spec.map (CommRingCat.ofHom (algebraMap A R))) := by
  let W : Bool → Scheme.{u}
    | false => Spec (CommRingCat.of U)
    | true => Spec (CommRingCat.of V)
  let k : ∀ b, W b ⟶ Y
    | false => i
    | true => j
  have : ∀ b, Etale (k b) := by
    rintro (_ | _)
    · exact inferInstanceAs (Etale i)
    · exact inferInstanceAs (Etale j)
  apply AtWorstNodalOfRelativeDimensionOne.of_etale_cover _ k
  · intro x
    exact (hc x).elim (fun hx => ⟨false, hx⟩) (fun hx => ⟨true, hx⟩)
  · rintro (_ | _)
    · have he : CommRingCat.ofHom (algebraMap A R) ≫ CommRingCat.ofHom g.toRingHom =
          CommRingCat.ofHom (algebraMap A U) := by
        ext a
        exact g.commutes a
      rw [← Category.assoc, show k false ≫ p = _ from hi, ← Spec.map_comp, he]
      exact hU
    · have he : CommRingCat.ofHom (algebraMap A R) ≫ CommRingCat.ofHom h.toRingHom =
          CommRingCat.ofHom (algebraMap A V) := by
        ext a
        exact h.commutes a
      rw [← Category.assoc, show k true ≫ p = _ from hj, ← Spec.map_comp, he]
      exact hV

end HodgeAtoms.Stack
