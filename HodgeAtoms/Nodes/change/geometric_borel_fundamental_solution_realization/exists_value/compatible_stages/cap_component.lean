module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify

public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_cap_pushforward
import HodgeAtoms.Nodes.«def».concept.poincare_dual_public.poincareDual.api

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

/-- For a map p from X to a compact oriented Hausdorff b-manifold B, a complex v-cycle z and a degree j complex insertion x, suppose j+r=v and q+r=b. Capping the degree q component of the virtual pushforward with the fundamental class of B gives the image of x capped with z in degree r. -/
theorem virtualBorelPushforward_cap_component
    {X : TopCat} {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    {b v j r q : ℕ} [ChartedSpace (Fin b → ℝ) B]
    (o : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (p : X ⟶ TopCat.of B) (z : Homology ℂ X v) (x : H_ℂ[j](X))
    (hv : j + r = v) (hb : q + r = b) :
    capℂ _ _ _ _ hb (cohomologyModelInvFun ℂ _ q
      (virtualBorelPushforward ℂ b v o p z (DirectSum.of (fun l => ↥(H_ℂ[l](X))) j x) q))
      (coefficientFundamentalClass ℂ b B o) =
      homologyMap ℂ r p (capℂ _ _ _ _ hv x z) := by
  have hr : r ≤ b := by omega
  have hq : q = b - r := by omega
  subst q
  rw [virtualBorelPushforward_of_remaining b o p hv hr z x]
  rw [DirectSum.of_eq_same]
  dsimp only
  have hpd := poincareDual_spec ℂ b B o r hr
    (homologyMap ℂ r p (capℂ _ _ _ _ hv x z))
  have h1 := tauCap_eInv_poincareDual_capFundamentalClass ℂ b B o r hr
    (homologyMap ℂ r p (capℂ _ _ _ _ hv x z))
  refine h1.trans ?_
  rw [← standardCap_fundamental_eq_capFundamentalClass ℂ b B o (b - r) r
    (Nat.sub_add_cancel hr)]
  exact hpd

end HodgeAtoms
