module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.concept.poincare_dual
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.RingTheory.PicardGroup
public import Other.AlgebraicTopology.Singular.Cap.Naturality

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

variable (R : Type) [CommRing R]

/-- Cap product with the oriented fundamental class with coefficients in `R`. -/
def capFundamentalClass
    (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] [CompactSpace M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n)
    (p q : ℕ) (h : p + q = n) :
    Cohomology R (TopCat.of M) p →ₗ[R] Homology R (TopCat.of M) q :=
  (standardCapCohomologyLinear R (TopCat.of M) p q).flip
    (cast (congrArg (fun i => (Homology R (TopCat.of M) i : Type)) h.symm)
      (coefficientFundamentalClass R n M o))

/-- Poincaré duality makes cap product with the fundamental class bijective. -/
theorem capFundamentalClass_bijective
    (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] [CompactSpace M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n)
    (p q : ℕ) (h : p + q = n) :
    Function.Bijective (capFundamentalClass R n M o p q h) := by
  have hq : q ≤ n := by omega
  obtain rfl : p = n - q := by omega
  exact (Function.bijective_iff_existsUnique _).2 (poincareDualExistsUnique R n M o q hq)

variable (nD nZ : ℕ) (D Z : Type) [TopologicalSpace D] [T2Space D]
  [ChartedSpace (Fin nD → ℝ) D] [CompactSpace D]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace (Fin nZ → ℝ) Z] [CompactSpace Z]
  (oD : TauCeti.HomologicalOrientation D (Fin nD → ℝ) nD)
  (oZ : TauCeti.HomologicalOrientation Z (Fin nZ → ℝ) nZ)
  (pi : TopCat.of D ⟶ TopCat.of Z)

/-- The oriented Gysin pushforward in nonnegative input and output degrees. -/
def complexOrientedGysinPushforwardNat (m t : ℕ) (hshift : m + nZ = t + nD) :
    Cohomology R (TopCat.of D) m →ₗ[R] Cohomology R (TopCat.of Z) t :=
  if hm : m ≤ nD then
    let k := nD - m
    let hd : m + k = nD := Nat.add_sub_cancel' hm
    let hz : t + k = nZ := by dsimp [k]; omega
    let dual := (LinearEquiv.ofBijective (capFundamentalClass R nZ Z oZ t k hz)
      (capFundamentalClass_bijective R nZ Z oZ t k hz)).symm
    dual.toLinearMap.comp ((homologyMap R k pi).comp (capFundamentalClass R nD D oD m k hd))
  else 0

/-- The oriented Gysin pushforward over a commutative coefficient ring. A negative degree
is represented by the zero module. In nonnegative degrees, cap with the source fundamental
class, push forward in homology, and take the Poincaré dual in the target. Above the source
dimension the map is zero. -/
@[blueprint "change.fe27850679be2e7955757d7a"]
def complexOrientedGysinPushforward (m : ℤ) :
    ((if _hm : 0 ≤ m then Cohomology R (TopCat.of D) m.toNat
      else ModuleCat.of R PUnit : ModuleCat R) : Type) →ₗ[R]
      ((if _hm : 0 ≤ m - ((nD : ℤ) - (nZ : ℤ)) then
          Cohomology R (TopCat.of Z) (m - ((nD : ℤ) - (nZ : ℤ))).toNat
        else ModuleCat.of R PUnit : ModuleCat R) : Type) := by
  by_cases hm : 0 ≤ m
  · by_cases ht : 0 ≤ m - ((nD : ℤ) - (nZ : ℤ))
    · let t := m - ((nD : ℤ) - (nZ : ℤ))
      have hshift : m.toNat + nZ = t.toNat + nD := by
        dsimp [t]
        omega
      exact (@eqToHom (ModuleCat R) _ _ _ (dite_eq_left ht).symm).hom.comp
        ((complexOrientedGysinPushforwardNat R nD nZ D Z oD oZ pi m.toNat t.toNat hshift).comp
          (@eqToHom (ModuleCat R) _ _ _ (dite_eq_left hm)).hom)
    · exact 0
  · exact 0


end HodgeAtoms
