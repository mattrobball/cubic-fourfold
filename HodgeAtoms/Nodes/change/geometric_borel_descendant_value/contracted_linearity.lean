module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.change_of_space
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.linear.api
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.zero_class.api
import HodgeAtoms.Nodes.def.concept.poincare_dual
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.coefficient_extension
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import Other.AlgebraicTopology.Singular.CoefficientBaseChange

public noncomputable section

open AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open scoped Classical

namespace HodgeAtoms

local instance homologyQModule (X : TopCat.{0}) (n : ℕ) : Module ℚ (Homology ℂ X n) :=
  Module.compHom _ (algebraMap ℚ ℂ)

local instance homologyQTower (X : TopCat.{0}) (n : ℕ) : IsScalarTower ℚ ℂ (Homology ℂ X n) :=
  IsScalarTower.of_compHom ℚ ℂ _

local notation "Hβ(" K ":" X ")" =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) X j : Type))

/-- The Poincaré dual is linear in the homology class. -/
theorem poincareDual_smul (R : Type) [CommRing R] (n : ℕ) (M : Type) [TopologicalSpace M]
    [T2Space M] [ChartedSpace (Fin n → ℝ) M] [CompactSpace M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n) (k : ℕ) (hk : k ≤ n)
    (c : R) (x : Homology R (TopCat.of M) k) :
    poincareDual R n M o k hk (c • x) =
      c • poincareDual R n M o k hk x := by
  refine (poincareDualExistsUnique R n M o k hk (c • x)).unique
    (poincareDual_spec R n M o k hk (c • x)) ?_
  rw [map_smul, LinearMap.smul_apply, poincareDual_spec]

/-- The finite-stage virtual pushforward is additive in the homology class. -/
theorem virtualBorelPushforward_add_class
    (K : Type) [CommRing K] {X : TopCat} {B : Type} [TopologicalSpace B] [T2Space B]
    (b v : ℕ) [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (orientation : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (p : X ⟶ TopCat.of B) (z₁ z₂ : Homology K X v)
    (α : DirectSum ℕ (Hβ(K : X))) :
    virtualBorelPushforward K b v orientation p (z₁ + z₂) α =
      virtualBorelPushforward K b v orientation p z₁ α +
      virtualBorelPushforward K b v orientation p z₂ α := by
  rw [virtualBorelPushforward_apply, virtualBorelPushforward_apply,
    virtualBorelPushforward_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j ≤ v ∧ v - j ≤ b
  · rw [dif_pos h, dif_pos h, dif_pos h]
    dsimp only
    rw [map_add, map_add, poincareDual_add, map_add]
  · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]

/-- The finite-stage virtual pushforward is scalar-linear in the homology class. -/
theorem virtualBorelPushforward_smul_class
    (K : Type) [CommRing K] {X : TopCat} {B : Type} [TopologicalSpace B] [T2Space B]
    (b v : ℕ) [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (orientation : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (p : X ⟶ TopCat.of B) (c : K) (z : Homology K X v)
    (α : DirectSum ℕ (Hβ(K : X))) :
    virtualBorelPushforward K b v orientation p (c • z) α =
      c • virtualBorelPushforward K b v orientation p z α := by
  rw [virtualBorelPushforward_apply, virtualBorelPushforward_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j ≤ v ∧ v - j ≤ b
  · rw [dif_pos h, dif_pos h]
    dsimp only
    rw [map_smul, map_smul, poincareDual_smul, DirectSum.of_smul]
  · rw [dif_neg h, dif_neg h, smul_zero]

/-- If a rational homology class becomes, after extension of coefficients to `ℂ`, a finite
rational linear combination of homology pushforwards on which the two cohomology classes have
equal pullbacks, then the virtual pushforwards against the two classes agree. -/
theorem virtualBorelPushforward_congr_of_sum_homologyMap
    {X : TopCat.{0}} {B : Type} [TopologicalSpace B] [T2Space B]
    (b v : ℕ) [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (orientation : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (p : X ⟶ TopCat.of B)
    {ι : Type*} [Fintype ι]
    (c : ι → ℚ) (W : ι → TopCat.{0}) (k : ∀ l, W l ⟶ X)
    (w : ∀ l, Homology ℚ (W l) v)
    (z : Homology ℚ X v)
    (hz : qToCHomology X v z =
      ∑ l, c l • homologyMap ℂ v (k l) (qToCHomology (W l) v (w l)))
    (α α' : OrdinaryCohomologyRing X ℂ)
    (h : ∀ l, ordinaryCohomologyPullback ℂ (k l).hom α =
      ordinaryCohomologyPullback ℂ (k l).hom α') :
    virtualBorelPushforward ℂ b v orientation p (qToCHomology X v z) α =
      virtualBorelPushforward ℂ b v orientation p (qToCHomology X v z) α' := by
  classical
  rw [hz]
  -- Rewrite each term as the extension of a rational homology pushforward.
  have hz' : (∑ l, c l • homologyMap ℂ v (k l) (qToCHomology (W l) v (w l))) =
      ∑ l, (c l : ℂ) • qToCHomology X v (homologyMap ℚ v (k l) (w l)) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← qToCHomology_homologyMap]
    exact (IsScalarTower.algebraMap_smul ℂ (c l) _).symm
  rw [hz']
  -- Use additivity and scalar linearity in the homology class over the finite sum.
  have hsum_lin_gen : ∀ (β : OrdinaryCohomologyRing X ℂ)
      (s : Finset ι) (u : ι → Homology ℂ X v),
      virtualBorelPushforward ℂ b v orientation p (s.sum u) β =
        s.sum (fun l => virtualBorelPushforward ℂ b v orientation p (u l) β) := by
    intro β s u
    induction s using Finset.induction_on with
    | empty => simpa using virtualBorelPushforward_zero_class ℂ b v orientation p β
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, virtualBorelPushforward_add_class, ih, Finset.sum_insert ha]
  let U : ι → Homology ℂ X v := fun l =>
    (c l : ℂ) • qToCHomology X v (homologyMap ℚ v (k l) (w l))
  change virtualBorelPushforward ℂ b v orientation p (Finset.univ.sum U) α =
    virtualBorelPushforward ℂ b v orientation p (Finset.univ.sum U) α'
  rw [hsum_lin_gen α Finset.univ U, hsum_lin_gen α' Finset.univ U]
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp only [U]
  have hU' : (c l : ℂ) • qToCHomology X v (homologyMap ℚ v (k l) (w l)) =
      (c l : ℂ) • qToCHomology X v (homologyMap ℚ v (k l) (w l)) := rfl
  rw [show virtualBorelPushforward ℂ b v orientation p
      ((c l : ℂ) • qToCHomology X v (homologyMap ℚ v (k l) (w l))) α =
      (c l : ℂ) • virtualBorelPushforward ℂ b v orientation p
        (qToCHomology X v (homologyMap ℚ v (k l) (w l))) α from
    virtualBorelPushforward_smul_class ℂ b v orientation p (c l : ℂ)
      (qToCHomology X v (homologyMap ℚ v (k l) (w l))) α]
  rw [show virtualBorelPushforward ℂ b v orientation p
      ((c l : ℂ) • qToCHomology X v (homologyMap ℚ v (k l) (w l))) α' =
      (c l : ℂ) • virtualBorelPushforward ℂ b v orientation p
        (qToCHomology X v (homologyMap ℚ v (k l) (w l))) α' from
    virtualBorelPushforward_smul_class ℂ b v orientation p (c l : ℂ)
      (qToCHomology X v (homologyMap ℚ v (k l) (w l))) α']
  congr 1
  rw [qToCHomology_homologyMap]
  have h1 : virtualBorelPushforward ℂ b v orientation p
      (homologyMap ℂ v (k l) (qToCHomology (W l) v (w l))) α =
      virtualBorelPushforward ℂ b v orientation (k l ≫ p)
        (qToCHomology (W l) v (w l)) (ordinaryCohomologyPullback ℂ (k l).hom α) :=
    virtualBorelPushforward_homologyMap b v orientation (k l) p
      (qToCHomology (W l) v (w l)) α
  have h2 : virtualBorelPushforward ℂ b v orientation p
      (homologyMap ℂ v (k l) (qToCHomology (W l) v (w l))) α' =
      virtualBorelPushforward ℂ b v orientation (k l ≫ p)
        (qToCHomology (W l) v (w l)) (ordinaryCohomologyPullback ℂ (k l).hom α') :=
    virtualBorelPushforward_homologyMap b v orientation (k l) p
      (qToCHomology (W l) v (w l)) α'
  rw [h1, h2, h l]

end HodgeAtoms
