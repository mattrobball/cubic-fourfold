module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.RingTheory.Etale.LiftSmoothMap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pointed_jet
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.jet_point

public section
namespace HodgeAtoms.Stack

/-- Realize the prescribed first-order comparison by an étale affine neighbourhood of a given point. Both nested ideals agree there and the lift lies over the prescribed point. -/
theorem coneSpecialization_affineJet {k R A L : Type} [CommRing k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra k A] [Algebra.Smooth k R] [IsNoetherianRing A] [Field L]
    (I J : Ideal A) (le : I ≤ J) (U V : Ideal R)
    (u : R →ₐ[k] (A ⧸ I ^ 2))
    (hi : U.map u.toRingHom = I.map (Ideal.Quotient.mk (I ^ 2)))
    (hj : V.map u.toRingHom = J.map (Ideal.Quotient.mk (I ^ 2)))
    (y : A →+* L) (hy : I ≤ RingHom.ker y) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra.Etale A B),
      let f := algebraMap A B
      ∃ (g : R →+* B) (z : B →+* L), z.comp f = y ∧
        g.comp (algebraMap k R) = f.comp (algebraMap k A) ∧
        I.map f = U.map g ∧ J.map f = V.map g ∧
        ∀ (x : R) (a : A), u x = Ideal.Quotient.mk (I ^ 2) a → g x - f a ∈ (I ^ 2).map f := by
  obtain ⟨S, c, alg, et, bij, g, r, hr, base, lift, eq⟩ :=
    coneSpecialization_pointedJet I J le U V u hi hj
  let f := algebraMap A S
  obtain ⟨z, ez, hz⟩ := coneSpecialization_jetPoint I f bij y hy
  let B := Localization.Away r
  let p := algebraMap S B
  have pr : IsUnit (p r) := IsLocalization.Away.algebraMap_isUnit r
  have zr : IsUnit (z r) := by rw [hz r hr]; exact isUnit_one
  have ep : Algebra.Etale S B := Algebra.Etale.of_isLocalizationAway r
  have ea := Algebra.Etale.comp A S B
  obtain ⟨h₁, h₂⟩ := eq p pr
  refine ⟨B, inferInstance, inferInstance, ea, p.comp g, IsLocalization.Away.lift r zr,
    ?_, ?_, h₁, h₂, ?_⟩
  · ext a
    exact (IsLocalization.Away.lift_eq (S := B) r zr (f a)).trans (DFunLike.congr_fun ez a)
  · exact congrArg (fun t => p.comp t) base
  · intro x a e
    have h := Ideal.mem_map_of_mem p (lift x a e)
    rw [map_sub, Ideal.map_pow, Ideal.map_map] at h
    rw [Ideal.map_pow]
    exact h

end HodgeAtoms.Stack
