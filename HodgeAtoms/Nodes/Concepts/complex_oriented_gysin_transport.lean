module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The integer-indexed oriented Gysin pushforward agrees, in nonnegative
degrees, under degree transport with the natural-indexed one. -/
@[blueprint "complex_oriented_gysin_transport"]
theorem complexOrientedGysinTransport
    (R : Type) [CommRing R]
    (nD nZ : ℕ)
    (D Z : Type) [TopologicalSpace D] [T2Space D]
      [ChartedSpace (Fin nD → ℝ) D] [CompactSpace D]
      [TopologicalSpace Z] [T2Space Z] [ChartedSpace (Fin nZ → ℝ) Z] [CompactSpace Z]
    (oD : TauCeti.HomologicalOrientation D (Fin nD → ℝ) nD)
    (oZ : TauCeti.HomologicalOrientation Z (Fin nZ → ℝ) nZ)
    (pi : TopCat.of D ⟶ TopCat.of Z)
    (m : ℤ) (hm : 0 ≤ m) (ht : 0 ≤ m - ((nD : ℤ) - (nZ : ℤ))) :
    let t := m - ((nD : ℤ) - (nZ : ℤ))
    let hshift : m.toNat + nZ = t.toNat + nD := by
      dsimp [t]
      omega
    let gN : Cohomology R (TopCat.of D) m.toNat →ₗ[R] Cohomology R (TopCat.of Z) t.toNat :=
      complexOrientedGysinPushforwardNat R nD nZ D Z oD oZ pi m.toNat t.toNat hshift
    let hsrc :
        (if _hm : 0 ≤ m then Cohomology R (TopCat.of D) m.toNat else ModuleCat.of R PUnit) =
          Cohomology R (TopCat.of D) m.toNat :=
      dite_eq_left hm
    let htgt :
        (if _hm : 0 ≤ t then Cohomology R (TopCat.of Z) t.toNat else ModuleCat.of R PUnit) =
          Cohomology R (TopCat.of Z) t.toNat :=
      dite_eq_left ht
    complexOrientedGysinPushforward R nD nZ D Z oD oZ pi m =
        ((@eqToHom (ModuleCat R) _ _ _ htgt.symm).hom).comp
          (gN.comp ((@eqToHom (ModuleCat R) _ _ _ hsrc).hom)) := by
  simp only [complexOrientedGysinPushforward, dite_eq_left hm, dite_eq_left ht]

end HodgeAtoms
