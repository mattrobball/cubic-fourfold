module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
import all HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

variable (R : Type) [CommRing R]



variable (nD nZ : ℕ) (D Z : Type) [TopologicalSpace D] [T2Space D]
  [ChartedSpace (Fin nD → ℝ) D] [CompactSpace D]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace (Fin nZ → ℝ) Z] [CompactSpace Z]
  (oD : TauCeti.HomologicalOrientation D (Fin nD → ℝ) nD)
  (oZ : TauCeti.HomologicalOrientation Z (Fin nZ → ℝ) nZ)
  (pi : TopCat.of D ⟶ TopCat.of Z)



/-- Capping the oriented Gysin image gives the pushforward of the capped input. -/
theorem complexOrientedGysinPushforwardNat_cap
    (m t : ℕ) (hshift : m + nZ = t + nD) (hm : m ≤ nD)
    (α : Cohomology R (TopCat.of D) m) :
    let k := nD - m
    capFundamentalClass R nZ Z oZ t k (by dsimp [k]; omega)
        (complexOrientedGysinPushforwardNat R nD nZ D Z oD oZ pi m t hshift α) =
      homologyMap R k pi
        (capFundamentalClass R nD D oD m k (Nat.add_sub_cancel' hm) α) := by
  dsimp only
  rw [complexOrientedGysinPushforwardNat, dite_eq_left hm]
  let h : t + (nD - m) = nZ := by omega
  exact (LinearEquiv.ofBijective (capFundamentalClass R nZ Z oZ t (nD - m) h)
    (capFundamentalClass_bijective R nZ Z oZ t (nD - m) h)).apply_symm_apply _

/-- Above the source dimension the oriented Gysin pushforward is zero. -/
theorem complexOrientedGysinPushforwardNat_eq_zero_of_lt
    (m t : ℕ) (hshift : m + nZ = t + nD) (hm : nD < m) :
    complexOrientedGysinPushforwardNat R nD nZ D Z oD oZ pi m t hshift = 0 := by
  rw [complexOrientedGysinPushforwardNat, dite_eq_right (not_le.2 hm)]

/-- In a nonnegative source degree whose shifted target degree is also
nonnegative, the integer-indexed oriented Gysin pushforward is the
natural-indexed one, transported along the degree identifications. -/
theorem complexOrientedGysinPushforward_nonneg (m : ℕ)
    (hm : 0 ≤ (m : ℤ)) (ht : 0 ≤ (m : ℤ) - ((nD : ℤ) - (nZ : ℤ))) :
    complexOrientedGysinPushforward R nD nZ D Z oD oZ pi (m : ℤ) =
      (@eqToHom (ModuleCat R) _ _ _ (dite_eq_left ht).symm).hom.comp
        ((complexOrientedGysinPushforwardNat R nD nZ D Z oD oZ pi (m : ℤ).toNat
            ((m : ℤ) - ((nD : ℤ) - (nZ : ℤ))).toNat (by omega)).comp
          (@eqToHom (ModuleCat R) _ _ _ (dite_eq_left hm)).hom) := by
  simp only [complexOrientedGysinPushforward, dite_eq_left hm, dite_eq_left ht]

/-- Cap with the fundamental class is the standard cap on the degree-cast class. -/
theorem capFundamentalClass_standard
    (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] [CompactSpace M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n)
    (p q : ℕ) (h : p + q = n)
    (α : Cohomology R (TopCat.of M) p) :
    capFundamentalClass R n M o p q h α =
      standardCapCohomologyLinear R (TopCat.of M) p q α
        (cast (congrArg (fun i => (Homology R (TopCat.of M) i : Type)) h.symm)
          (coefficientFundamentalClass R n M o)) := by
  rfl

end HodgeAtoms
