module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.cap_component
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward_degree
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward_linear
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.linear.api
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv

public section

open CategoryTheory AlgebraicTopology.Singular
open scoped MonoidalCategory DirectSum

namespace HodgeAtoms

local notation "H_ℂ[" q "](" X ")" => TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X q
local notation "capℂ" => fun (X : TopCat) (p q n : ℕ) (h : p + q = n) (u : H_ℂ[p](X)) =>
  ModuleCat.Hom.hom (TopCat.singularCap X ℂ (Iso.inv (λ_ (ModuleCat.of ℂ ℂ))) (Iso.hom (λ_ (ModuleCat.of ℂ ℂ))) p q n h u)

/-- Capping the top-degree component of the virtual Borel pushforward of an arbitrary total
complex cohomology class with the fundamental class gives the image of the degree-`v` component
capped with the virtual cycle. -/
theorem virtualBorelPushforward_top_cap
    {X : TopCat} {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    {b v : ℕ} [ChartedSpace (Fin b → ℝ) B]
    (o : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (p : X ⟶ TopCat.of B) (z : Homology ℂ X v)
    (w : OrdinaryCohomologyRing X ℂ) :
    capℂ _ _ _ _ (Nat.add_zero b)
      (cohomologyModelInvFun ℂ (TopCat.of B) b
        (virtualBorelPushforward ℂ b v o p z w b))
      (coefficientFundamentalClass ℂ b B o) =
    homologyMap ℂ 0 p (capℂ _ _ _ _ (Nat.add_zero v) (w v) z) := by
  classical
  induction w using DirectSum.induction_on with
  | zero =>
      obtain ⟨L, hL⟩ := virtualBorelPushforward_linear (K := ℂ) (X := X) (B := B) b v o p z
      have h0 : virtualBorelPushforward ℂ b v o p z (0 : OrdinaryCohomologyRing X ℂ) = 0 := by
        rw [← hL (0 : OrdinaryCohomologyRing X ℂ), map_zero]
      simp only [h0, DFinsupp.zero_apply, map_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
  | add w₁ w₂ ih₁ ih₂ =>
      have hvw : virtualBorelPushforward ℂ b v o p z (w₁ + w₂) =
          virtualBorelPushforward ℂ b v o p z w₁ +
          virtualBorelPushforward ℂ b v o p z w₂ :=
        virtualBorelPushforward_add (K := ℂ) (X := X) (B := B) b v o p z w₁ w₂
      rw [hvw]
      simp only [DirectSum.add_apply, map_add, ModuleCat.hom_add, LinearMap.add_apply]
      exact congrArg₂ (· + ·) ih₁ ih₂
  | of j x =>
      by_cases hj : j = v
      · subst j
        have hcap := virtualBorelPushforward_cap_component
          (X := X) (B := B) (b := b) (v := v) (j := v) (r := 0) (q := b)
          o p z x (Nat.add_zero v) (Nat.add_zero b)
        rw [DirectSum.of_eq_same]
        exact hcap
      · have hcomp : virtualBorelPushforward ℂ b v o p z
            (DirectSum.of (fun l => ↥(H_ℂ[l](X))) j x) b = 0 := by
          refine virtualBorelPushforward_component_eq_zero ℂ b v o p z
            (DirectSum.of (fun l => ↥(H_ℂ[l](X))) j x) b ?_
          intro l hl
          have hlj : l = j := by
            by_contra hne
            exact hl (DirectSum.of_eq_of_ne (β := fun l => ↥(H_ℂ[l](X))) j l x hne)
          omega
        have hof : ((DirectSum.of (fun l => ↥(H_ℂ[l](X))) j x) v) = 0 :=
          DirectSum.of_eq_of_ne (β := fun l => ↥(H_ℂ[l](X))) j v x (Ne.symm hj)
        rw [hcomp, hof]
        simp only [DFinsupp.zero_apply, map_zero, ModuleCat.hom_zero, LinearMap.zero_apply]

end HodgeAtoms
