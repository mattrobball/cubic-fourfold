module

public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.cap_pushforward
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
import HodgeAtoms.Nodes.change.virtual_borel_pushforward_linear
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api

/-!
# Integration against a virtual class and pushforward of the class
-/

public section

open CategoryTheory AlgebraicTopology.Singular MonoidalCategory

namespace HodgeAtoms

/-- **Projection formula for integration against a class.** Integration over `B` against the
pushforward of a homology class `z` along `c : X → X'` is integration against `z` of the pulled
back cohomology class. -/
theorem virtualBorelPushforward_homologyMap {X X' : TopCat.{0}} {B : Type} [TopologicalSpace B]
    [T2Space B] (b v : ℕ) [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (orientation : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (c : X ⟶ X') (p : X' ⟶ TopCat.of B) (z : Homology ℂ X v)
    (α : OrdinaryCohomologyRing X' ℂ) :
    virtualBorelPushforward ℂ b v orientation p (homologyMap ℂ v c z) α =
      virtualBorelPushforward ℂ b v orientation (c ≫ p) z
        (ordinaryCohomologyPullback ℂ c.hom α) := by
  classical
  obtain ⟨L, hL⟩ := virtualBorelPushforward_linear ℂ b v orientation p (homologyMap ℂ v c z)
  obtain ⟨L', hL'⟩ := virtualBorelPushforward_linear ℂ b v orientation (c ≫ p) z
  have h : L = L'.comp (ordinaryCohomologyPullback ℂ c.hom).toLinearMap := by
    refine DirectSum.linearMap_ext ℂ fun q => LinearMap.ext fun x => ?_
    refine (hL _).trans (Eq.trans ?_ (hL' _).symm)
    refine (virtualBorelPushforward_of b v orientation p (homologyMap ℂ v c z) q x).trans ?_
    have hx : ordinaryCohomologyPullback ℂ c.hom (DirectSum.of _ q x) =
        DirectSum.of _ q ((TopCat.singularCohomologyMap c q).hom x) :=
      (LinearMap.congr_fun (ordinaryCohomologyPullback_toLinearMap ℂ c)
        (DirectSum.of _ q x)).trans
        (DirectSum.lmap_of (fun n => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
          (k := ℂ) (M := ModuleCat.of ℂ ℂ) c n).hom) q x)
    refine Eq.trans ?_ (congrArg (virtualBorelPushforward ℂ b v orientation (c ≫ p) z) hx).symm
    refine Eq.trans ?_ (virtualBorelPushforward_of b v orientation (c ≫ p) z q _).symm
    by_cases hq : q ≤ v ∧ v - q ≤ b
    · rw [dite_eq_left hq, dite_eq_left hq]
      refine congrArg (fun w => DirectSum.of (fun k => ↥(Cohomology ℂ (TopCat.of B) k)) (b - (v - q))
        (poincareDual ℂ b B orientation (v - q) hq.2 w)) ?_
      refine (congrArg (homologyMap ℂ (v - q) p) (homologyMap_singularCap_pullback_all ℂ c
        (Nat.add_sub_of_le hq.1) x z).symm).trans ?_
      exact (LinearMap.congr_fun (homologyMap_comp ℂ (v - q) c p) _).symm
    · rw [dite_eq_right hq, dite_eq_right hq]
  exact ((hL α).symm.trans (congrArg (fun M => M α) h)).trans (hL' _)

end HodgeAtoms
