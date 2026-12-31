module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify

public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.cap_component
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.cap_image
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.cap_square
import HodgeAtoms.Nodes.change.virtual_borel_pushforward_linear
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
import HodgeAtoms.Nodes.change.virtual_borel_pushforward_degree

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

/-- It suffices to compare homogeneous insertions in matching degrees. -/
theorem virtualBorelPushforward_restrict_of_homogeneous
    {P P' B B' : Type} [TopologicalSpace P] [TopologicalSpace P']
    [TopologicalSpace B] [T2Space B] [CompactSpace B] [TopologicalSpace B'] [T2Space B'] [CompactSpace B']
    {b b' v v' : ℕ} [ChartedSpace (Fin b → ℝ) B] [ChartedSpace (Fin b' → ℝ) B']
    (oB : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (oB' : TauCeti.HomologicalOrientation B' (Fin b' → ℝ) b')
    (i : TopCat.of B ⟶ TopCat.of B')
    (p : TopCat.of P ⟶ TopCat.of B) (p' : TopCat.of P' ⟶ TopCat.of B')
    (z : Homology ℂ (TopCat.of P) v) (z' : Homology ℂ (TopCat.of P') v')
    (l : ∀ j, (↥(H_ℂ[j](TopCat.of P'))) →ₗ[ℂ] (↥(H_ℂ[j](TopCat.of P))))
    (dim : b + v' = b' + v)
    (α : DirectSum ℕ fun j => ↥(H_ℂ[j](TopCat.of P'))) (q : ℕ)
    (small : ∀ j (x : H_ℂ[j](TopCat.of P')), q ≤ b → q + v = b + j →
      cohomologyMap ℂ q i (virtualBorelPushforward ℂ b' v' oB' p' z'
        (DirectSum.of (fun a => ↥(H_ℂ[a](TopCat.of P'))) j x) q) =
      virtualBorelPushforward ℂ b v oB p z
        (DirectSum.of (fun a => ↥(H_ℂ[a](TopCat.of P))) j (l j x)) q) :
    cohomologyMap ℂ q i (virtualBorelPushforward ℂ b' v' oB' p' z' α q) =
      virtualBorelPushforward ℂ b v oB p z (DirectSum.lmap l α) q := by
  classical
  by_cases hq : b < q
  · apply Function.LeftInverse.injective (cohomologyModelFun_invFun ℂ (TopCat.of B) q)
    exact (cohomology_eq_zero_of_gt (K := ℂ) b hq _).trans
      (cohomology_eq_zero_of_gt (K := ℂ) b hq _).symm
  obtain ⟨L, hL⟩ := virtualBorelPushforward_linear ℂ b v oB p z
  obtain ⟨D, hD⟩ := virtualBorelPushforward_linear ℂ b' v' oB' p' z'
  let left := (cohomologyMap ℂ q i).comp ((DirectSum.component ℂ ℕ _ q).comp D)
  let right := (DirectSum.component ℂ ℕ _ q).comp (L.comp (DirectSum.lmap l))
  have heq : left = right := by
    refine DirectSum.linearMap_ext ℂ fun j => LinearMap.ext fun x => ?_
    change cohomologyMap ℂ q i (D (DirectSum.of _ j x) q) =
      L (DirectSum.lmap l (DirectSum.of _ j x)) q
    rw [hD, DirectSum.lmap_of, hL]
    by_cases he : q + v = b + j
    · exact small j x (by omega) he
    · have hz := virtualBorelPushforward_component_eq_zero ℂ b' v' oB' p'
        z'
        (DirectSum.of (fun l => ↥(H_ℂ[l](TopCat.of P'))) j x) q (by
          intro l hl
          have : j = l := by by_contra hne; exact hl (DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne))
          omega)
      rw [hz, map_zero (cohomologyMap ℂ q i)]
      symm
      apply virtualBorelPushforward_component_eq_zero
      intro l hl
      have : j = l := by by_contra hne; exact hl (DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne))
      omega

  rw [← hD, ← hL]
  exact LinearMap.congr_fun heq α

/-- Base change for the virtual pushforward. Let `f ≫ p' = p ≫ i`, let `w` on `B'` be Poincaré dual to
the image of `B` and let its pullback to `P'` cap `[P']` to the image of `[P]`. Then the virtual pushforward
along `p'` of the class dual to `u` restricts along `i` to the virtual pushforward along `p` of the class
dual to the pullback of `u`. -/
theorem virtualBorelPushforward_restrict_of_classes
    {P P' B B' : Type} [TopologicalSpace P] [TopologicalSpace P']
    [TopologicalSpace B] [T2Space B] [CompactSpace B] [TopologicalSpace B'] [T2Space B'] [CompactSpace B']
    (m m' b b' d : ℕ) [ChartedSpace (Fin b → ℝ) B] [ChartedSpace (Fin b' → ℝ) B']
    (oB : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (oB' : TauCeti.HomologicalOrientation B' (Fin b' → ℝ) b')
    (f : TopCat.of P ⟶ TopCat.of P') (i : TopCat.of B ⟶ TopCat.of B')
    (p : TopCat.of P ⟶ TopCat.of B) (p' : TopCat.of P' ⟶ TopCat.of B') (hc : f ≫ p' = p ≫ i)
    (hm : 2 * d + 2 * m = 2 * m') (hb : 2 * d + b = b')
    (fP : Homology ℚ (TopCat.of P) (2 * m)) (fP' : Homology ℚ (TopCat.of P') (2 * m'))
    (w : H_ℂ[2 * d](TopCat.of B'))
    (hwB : capℂ _ _ _ _ hb w (coefficientFundamentalClass ℂ b' B' oB') =
      homologyMap ℂ b i (coefficientFundamentalClass ℂ b B oB))
    (hwP : capℂ _ _ _ _ hm (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (2 * d)).map p'.op).hom w) (qToCHomology _ _ fP') =
      homologyMap ℂ (2 * m) f (qToCHomology _ _ fP))
    (hinj : ∀ r, Function.Injective (homologyMap ℂ r i))
    (c k k' : ℕ) (h : 2 * c + 2 * k = 2 * m) (h' : 2 * c + 2 * k' = 2 * m')
    (u : H_ℚ[2 * c](TopCat.of P'))
    (α : DirectSum ℕ fun j => ↥(H_ℂ[j](TopCat.of P'))) (q : ℕ) :
    cohomologyMap ℂ q i
        (virtualBorelPushforward ℂ b' (2 * k') oB' p'
          (qToCHomology _ _ (capℚ _ _ _ _ h' u fP')) α q) =
      virtualBorelPushforward ℂ b (2 * k) oB p
        (qToCHomology _ _ (capℚ _ _ _ _ h (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) (2 * c)).map f.op).hom u) fP))
        (DirectSum.lmap (fun j => ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) j).map f.op).hom) α) q := by
  refine virtualBorelPushforward_restrict_of_homogeneous oB oB' i p p' _ _ _ (by omega) α q ?_
  intro j x hq he
  let r := b - q
  let r' := b' - q
  have hr : q + r = b := by omega
  have hr' : q + r' = b' := by omega
  have hd : 2 * d + r = r' := by omega
  have hj : j + r = 2 * k := by omega
  have hj' : j + r' = 2 * k' := by omega
  apply cohomologyMap_eq_of_cap_image oB oB' i hb w hwB (hinj r) hr hr' hd
  erw [virtualBorelPushforward_cap_component oB' p' _ _ hj' hr',
    virtualBorelPushforward_cap_component oB p _ _ hj hr]
  exact pushforward_cap_image_of_classes f i p p' hc hm fP fP' w hwP c k k' h h' u x hj hj' hd

end HodgeAtoms
