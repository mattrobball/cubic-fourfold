module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify

public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap
import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.slot_smul
import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».master_borel_pushforward_lambda.cap_base_change

public section

open CategoryTheory AlgebraicTopology.Singular
open scoped MonoidalCategory

namespace HodgeAtoms

local notation "H_ℂ[" q "](" X ")" => TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X q
local notation "H_ℚ[" q "](" X ")" => TopCat.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) X q
local notation "capℂ" => fun (X : TopCat) (p q n : ℕ) (h : p + q = n) (u : H_ℂ[p](X)) =>
  ModuleCat.Hom.hom (TopCat.singularCap X ℂ (Iso.inv (λ_ (ModuleCat.of ℂ ℂ))) (Iso.hom (λ_ (ModuleCat.of ℂ ℂ))) p q n h u)
local notation "capℚ" => fun (X : TopCat) (p q n : ℕ) (h : p + q = n) (u : H_ℚ[p](X)) =>
  ModuleCat.Hom.hom (TopCat.singularCap X ℚ (Iso.inv (λ_ (ModuleCat.of ℚ ℚ))) (Iso.hom (λ_ (ModuleCat.of ℚ ℚ))) p q n h u)

/-- Let i map a compact oriented Hausdorff b-manifold B to a compact oriented Hausdorff (b+2d)-manifold B′. Assume a degree 2d complex class w caps the fundamental class of B′ to the image of that of B. For complex classes y and y′ of degree q=b−r with r≤b, suppose w capped with the Poincaré dual homology class of y′ is the image of the dual of y, and i is injective on degree r homology. Then i pulls y′ back to y. -/
theorem cohomologyMap_eq_of_cap_image
    {B B' : Type}
    [TopologicalSpace B] [T2Space B] [CompactSpace B] [TopologicalSpace B'] [T2Space B'] [CompactSpace B']
    {b b' d q r r' : ℕ} [ChartedSpace (Fin b → ℝ) B] [ChartedSpace (Fin b' → ℝ) B']
    (oB : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (oB' : TauCeti.HomologicalOrientation B' (Fin b' → ℝ) b')
    (i : TopCat.of B ⟶ TopCat.of B') (hb : 2 * d + b = b')
    (w : H_ℂ[2 * d](TopCat.of B'))
    (hwB : capℂ _ _ _ _ hb w (coefficientFundamentalClass ℂ b' B' oB') =
      homologyMap ℂ b i (coefficientFundamentalClass ℂ b B oB))
    (hinj : Function.Injective (homologyMap ℂ r i))
    (hr : q + r = b) (hr' : q + r' = b') (hd : 2 * d + r = r')
    (y : Cohomology ℂ (TopCat.of B) q) (y' : Cohomology ℂ (TopCat.of B') q)
    (he : capℂ _ _ _ _ hd w (capℂ _ _ _ _ hr' (cohomologyModelInvFun ℂ _ q y')
        (coefficientFundamentalClass ℂ b' B' oB')) =
      homologyMap ℂ r i (capℂ _ _ _ _ hr (cohomologyModelInvFun ℂ _ q y)
        (coefficientFundamentalClass ℂ b B oB))) :
    cohomologyMap ℂ q i y' = y := by
  apply Function.LeftInverse.injective (cohomologyModelFun_invFun ℂ (TopCat.of B) q)
  rw [cohomologyModelInvFun_naturality i q y']
  refine (tauCap_capFundamentalClass_bijective (K := ℂ) q r hr oB).injective ?_
  apply hinj
  have h1 := homologyMap_cap_pullback i hr
    (cohomologyModelInvFun ℂ (TopCat.of B') q y')
    (coefficientFundamentalClass ℂ b B oB)
  refine h1.trans ?_
  rw [← hwB]
  rw [singularCap_comm_of_even (c := d) (k := q) (m₁ := b) (m₂ := r') (n := b')
    hb hr hr' hd w (cohomologyModelInvFun ℂ (TopCat.of B') q y')
    (coefficientFundamentalClass ℂ b' B' oB')]
  exact he

end HodgeAtoms
