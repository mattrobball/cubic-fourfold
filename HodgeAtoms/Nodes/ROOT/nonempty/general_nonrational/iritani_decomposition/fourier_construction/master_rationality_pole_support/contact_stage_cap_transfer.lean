module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_chow_cap
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_cap_pushforward
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_cap_coefficients
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
import HodgeAtoms.Nodes.change.virtual_borel_pushforward_linear
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_linearity
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».master_borel_pushforward_lambda.cap_base_change
import HodgeAtoms.Nodes.def.iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.proper_pushforward
import Mathlib.Algebra.Module.Rat

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular MonoidalCategory
open scoped TensorProduct BigOperators Classical

namespace HodgeAtoms

open Stack

local notation "Hβ(" X ")" =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- Capping a homology class with any ambient degree-two singular cohomology class `c` on `X`
agrees under `virtualBorelPushforward` with multiplying the total cohomology insertion on the
left by `c`. -/
theorem virtualBorelPushforward_cap_ambient_degree_two
    {X : TopCat.{0}} {B : Type} [TopologicalSpace B] [T2Space B]
    (b : ℕ) [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (o : TauCeti.HomologicalOrientation B (Fin b → ℝ) b) (p : X ⟶ TopCat.of B)
    {v n : ℕ} (h : 2 + v = n)
    (z : Homology ℂ X n) (c : Hβ(X) 2) (α : DirectSum ℕ (Hβ(X))) :
    virtualBorelPushforward ℂ b v o p
      ((X.singularCap ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
        2 v n h c).hom z) α =
      virtualBorelPushforward ℂ b n o p z (DirectSum.of (Hβ(X)) 2 c * α) := by
  induction α using DirectSum.induction_on with
  | zero =>
    have hzero : ∀ (k : ℕ) (w : Homology ℂ X k),
        virtualBorelPushforward ℂ b k o p w 0 = 0 := fun k w => by
      obtain ⟨L, hL⟩ := virtualBorelPushforward_linear ℂ b k o p w
      rw [← hL, map_zero]
    rw [mul_zero, hzero, hzero]
  | add x y hx hy =>
    rw [mul_add, virtualBorelPushforward_add, virtualBorelPushforward_add, hx, hy]
  | of i x =>
    rw [DirectSum.of_mul_of]
    by_cases hi : i ≤ v ∧ v - i ≤ b
    · have hi' : i + (v - i) = v := Nat.add_sub_of_le hi.1
      have hn : 2 + i + (v - i) = n := by omega
      rw [virtualBorelPushforward_of_remaining b o p hi' hi.2,
        virtualBorelPushforward_of_remaining b o p hn hi.2]
      have he := singularCap_assoc_deg (p := 2) (q := i) (s := 2 + i) (r := v - i)
        (m := v) (n := n) rfl h hi' hn c x z
      exact congrArg (fun t : Homology ℂ X (v - i) =>
        DirectSum.of (fun k => ↥(Cohomology ℂ (TopCat.of B) k)) (b - (v - i))
          (poincareDual ℂ b B o (v - i) hi.2 (homologyMap ℂ (v - i) p t))) he
    · rw [virtualBorelPushforward_of, virtualBorelPushforward_of, dite_eq_right hi,
        dite_eq_right (show ¬ (2 + i ≤ n ∧ n - (2 + i) ≤ b) by omega)]

/-- Any degree-two singular cohomology class is central in the graded singular cohomology ring. -/
theorem degree_two_singularCohomology_commute {X : TopCat.{0}}
    (c : Hβ(X) 2) (α : DirectSum ℕ (Hβ(X))) :
    Commute (DirectSum.of (Hβ(X)) 2 c) α := by
  cases X
  exact (ordinaryCohomologyRing_commute_of_even _ even_two c α).symm

private theorem pullback_toModule_of {X Y : TopCat.{0}} (g : X ⟶ Y) (j : ℕ) (x : Hβ(Y) j) :
    DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ(X)))
        (fun k => (DirectSum.lof ℂ ℕ (Hβ(X)) k).comp
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) g k).hom))
        (DirectSum.of (Hβ(Y)) j x) =
      DirectSum.of (Hβ(X)) j
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) g j).hom x) := by
  rw [← DirectSum.lof_eq_of ℂ ℕ (Hβ(Y)) j x, DirectSum.toModule_lof]
  rfl

private theorem pullback_toModule_mul {X Y : TopCat.{0}} (g : X ⟶ Y)
    (u v : DirectSum ℕ (Hβ(Y))) :
    let F := DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ(X)))
      (fun k => (DirectSum.lof ℂ ℕ (Hβ(X)) k).comp
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) g k).hom))
    F (u * v) = F u * F v := by
  intro F
  induction u using DirectSum.induction_on with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => rw [add_mul, map_add, map_add, h₁, h₂, add_mul]
  | of p a =>
    induction v using DirectSum.induction_on with
    | zero => simp
    | add v₁ v₂ h₁ h₂ => rw [mul_add, map_add, map_add, h₁, h₂, mul_add]
    | of q b =>
      rw [DirectSum.of_mul_of, pullback_toModule_of, pullback_toModule_of,
        pullback_toModule_of, DirectSum.of_mul_of]
      exact congrArg (DirectSum.of (Hβ(X)) (p + q))
        (singularCup_naturality_hom g p q a b).symm

/-- Multiplying an external cohomology product on the left by the pullback of a degree-two class
along the last evaluation map multiplies the last insertion by that degree-two class. -/
theorem externalProduct_mul_last_degree_two {X Y : TopCat.{0}} (n : ℕ)
    (pr : Fin (n + 1) → (X ⟶ Y))
    (gamma : Fin (n + 1) → DirectSum ℕ (Hβ(Y)))
    (e : Hβ(Y) 2) :
    let pullback := fun i =>
      DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ(X))) fun j =>
        (DirectSum.lof ℂ ℕ (Hβ(X)) j).comp
          (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
            (pr i).op).hom)
    DirectSum.of (Hβ(X)) 2
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (pr (Fin.last n)) 2).hom e) *
        (List.ofFn fun i => pullback i (gamma i)).prod =
      (List.ofFn fun i => pullback i
        (if i = Fin.last n then DirectSum.of (Hβ(Y)) 2 e * gamma i else gamma i)).prod := by
  intro pullback
  let pull : Fin (n + 1) → DirectSum ℕ (Hβ(Y)) →ₗ[ℂ] DirectSum ℕ (Hβ(X)) := fun i =>
    DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ(X))) fun j =>
      (DirectSum.lof ℂ ℕ (Hβ(X)) j).comp
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (pr i) j).hom)
  change DirectSum.of (Hβ(X)) 2
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (pr (Fin.last n)) 2).hom e) *
      (List.ofFn fun i => pull i (gamma i)).prod =
    (List.ofFn fun i => pull i
      (if i = Fin.last n then DirectSum.of (Hβ(Y)) 2 e * gamma i else gamma i)).prod
  let c : Hβ(X) 2 :=
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (pr (Fin.last n)) 2).hom e
  rw [List.ofFn_succ' (f := fun i => pull i (gamma i)),
    List.ofFn_succ' (f := fun i => pull i
      (if i = Fin.last n then DirectSum.of (Hβ(Y)) 2 e * gamma i else gamma i)),
    List.prod_concat, List.prod_concat]
  have hprefix :
      (List.ofFn fun i : Fin n => pull i.castSucc
        (if i.castSucc = Fin.last n then DirectSum.of (Hβ(Y)) 2 e * gamma i.castSucc
          else gamma i.castSucc)) =
      (List.ofFn fun i : Fin n => pull i.castSucc (gamma i.castSucc)) := by
    refine congrArg List.ofFn (funext fun i => ?_)
    rw [ite_eq_right (Fin.castSucc_ne_last i)]
  rw [hprefix, ite_eq_left rfl]
  rw [← mul_assoc, (degree_two_singularCohomology_commute c _).eq, mul_assoc]
  congr 1
  rw [pullback_toModule_mul (pr (Fin.last n)) (DirectSum.of (Hβ(Y)) 2 e) (gamma (Fin.last n)),
    pullback_toModule_of]

private theorem directSum_of_degree_two_pow {X : TopCat.{0}} (c : Hβ(X) 2) (r : ℕ) :
    ∃ u : Hβ(X) (2 * r),
      (DirectSum.of (Hβ(X)) 2 c) ^ r = DirectSum.of (Hβ(X)) (2 * r) u := by
  induction r with
  | zero =>
    refine ⟨(X.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
      (X.constSingularCocycle ℂ (𝟙 _)), ?_⟩
    rw [pow_zero]
    rfl
  | succ r ih =>
    obtain ⟨u, hu⟩ := ih
    rw [pow_succ, hu, DirectSum.of_mul_of]
    exact ⟨_, rfl⟩

private theorem virtualBorelPushforward_mul_of_gt {X : TopCat.{0}} {B : Type}
    [TopologicalSpace B] [T2Space B] (b : ℕ) [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (o : TauCeti.HomologicalOrientation B (Fin b → ℝ) b) (p : X ⟶ TopCat.of B)
    {v k : ℕ} (hk : v < k) (z : Homology ℂ X v) (w : Hβ(X) k) (α : DirectSum ℕ (Hβ(X))) :
    virtualBorelPushforward ℂ b v o p z (DirectSum.of (Hβ(X)) k w * α) = 0 := by
  induction α using DirectSum.induction_on with
  | zero =>
    obtain ⟨L, hL⟩ := virtualBorelPushforward_linear ℂ b v o p z
    rw [mul_zero, ← hL, map_zero]
  | add x y hx hy =>
    rw [mul_add, virtualBorelPushforward_add, hx, hy, add_zero]
  | of i x =>
    rw [DirectSum.of_mul_of, virtualBorelPushforward_of,
      dite_eq_right (show ¬ (k + i ≤ v ∧ v - (k + i) ≤ b) by omega)]

private theorem rationalChowReindex_eqRec_id {X : StackInGroupoids.{0}} {a b : ℤ}
    (h1 : a = b) (h2 : b = a) (z : rationalChowGroup X a) :
    rationalChowReindex h2
      (((h1 ▸ (LinearMap.id : rationalChowGroup X a →ₗ[ℚ] rationalChowGroup X a)) :
        rationalChowGroup X a →ₗ[ℚ] rationalChowGroup X b) z) = z := by
  subst h1
  rfl

private theorem firstChernChowOperationIter_succ_eq
    (M : StackOver (Spec (.of ℂ))) (hM : IsSeparatedDMFiniteType M)
    (N : SheafOfModules.{1} (structureSheaf M.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor) N]
    (r : ℕ) (m k : ℤ) (hk : m - (r : ℤ) = k) (h : m - ((r + 1 : ℕ) : ℤ) = k - 1)
    (w : rationalChowGroup M.X m) :
    rationalChowReindex h (firstChernChowOperationIter M hM N (r + 1) m w) =
      firstChernChowOperation M hM N k
        (rationalChowReindex hk (firstChernChowOperationIter M hM N r m w)) := by
  subst hk
  rw [rationalChowReindex_rfl]
  exact rationalChowReindex_eqRec_id
    (show m - (r : ℤ) - 1 = m - ((r + 1 : ℕ) : ℤ) by push_cast; omega) h _

private theorem vbp_degree_congr (Z : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left] [IsProjective Z.hom]
    [hZft : LocallyOfFiniteType Z.hom]
    (hZ : IsSeparatedDMFiniteType (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (M : StackOver (Spec (.of ℂ))) (hM : IsSeparatedDMFiniteType M)
    (ev : StackOver.Hom M (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (hev : IsProperMorphismDMStacks hM hZ ev)
    {A : Type} [TopologicalSpace A] [T2Space A]
    (b : ℕ) [ChartedSpace (Fin b → ℝ) A] [CompactSpace A]
    (o : TauCeti.HomologicalOrientation A (Fin b → ℝ) b)
    (p : TopCat.of (ComplexPoint Z) ⟶ TopCat.of A)
    {a₁ a₂ : ℕ} (ha : a₁ = a₂)
    (z₁ : rationalChowGroup M.X (a₁ : ℤ)) (z₂ : rationalChowGroup M.X (a₂ : ℤ))
    (hz : rationalChowReindex (congrArg Nat.cast ha) z₁ = z₂)
    (γ : DirectSum ℕ (Hβ(TopCat.of (ComplexPoint Z)))) :
    letI : Z.left.Over (Spec (.of ℂ)) := ⟨Z.hom⟩
    letI : LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ)) := hZft
    let cl := fun k : ℕ =>
      (show TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup Z.left (k : ℤ)) →ₗ[ℚ]
          Homology ℚ (TopCat.of (ComplexPoint Z)) (2 * k) from projectiveCycleClass Z (k : ℤ)).comp
        ((exists_addEquiv_chowGroup_schemeStack ℂ Z.left (k : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ)
    virtualBorelPushforward ℂ b (2 * a₁) o p
      (qToCHomology _ _ (cl a₁ (chowProperPushforward ℂ (a₁ : ℤ) hM hZ ev hev z₁))) γ =
    virtualBorelPushforward ℂ b (2 * a₂) o p
      (qToCHomology _ _ (cl a₂ (chowProperPushforward ℂ (a₂ : ℤ) hM hZ ev hev z₂))) γ := by
  subst ha
  rw [rationalChowReindex_rfl] at hz
  subst hz
  rfl

private theorem virtualBorelPushforward_cap_algebraicFirstChern
    {X : TopCat.{0}} {B : Type} [TopologicalSpace B] [T2Space B]
    (b : ℕ) [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (o : TauCeti.HomologicalOrientation B (Fin b → ℝ) b) (p : X ⟶ TopCat.of B)
    (n : ℕ) (a : Cohomology ℤ X 2) (c : Hβ(X) 2) (hc : complexIntegralClass X 2 a = c)
    (z : Homology ℚ X (2 * (n + 1))) (α : DirectSum ℕ (Hβ(X))) :
    virtualBorelPushforward ℂ b (2 * (n + 1)) o p (qToCHomology X (2 * (n + 1)) z)
      (DirectSum.of (Hβ(X)) 2 c * α) =
    virtualBorelPushforward ℂ b (2 * n) o p
      (qToCHomology X (2 * n) (rationalCapTwo X n a z)) α := by
  rw [← virtualBorelPushforward_cap_ambient_degree_two b o p
    (show 2 + 2 * n = 2 * (n + 1) by omega) (qToCHomology X (2 * (n + 1)) z) c α,
    ← hc, qToCHomology_rationalCapTwo]

private theorem chowProperPushforward_firstChern_step
    (Z : Over (Spec (.of ℂ)))
    (hZ : IsSeparatedDMFiniteType (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (B : StackFiniteLocallyFreeModule
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)
    [hL : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B)]
    (M : StackOver (Spec (.of ℂ))) (hM : IsSeparatedDMFiniteType M)
    (ev : StackOver.Hom M (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (hev : IsProperMorphismDMStacks hM hZ ev)
    (N : SheafOfModules.{1} (structureSheaf M.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor) N]
    (en : N ≅ rationalSectionPullbackTarget ev.left hM.1 hZ.1 (stackFiniteLocallyFree_toEtale B))
    (n : ℕ) (u : rationalChowGroup M.X ((n + 1 : ℕ) : ℤ)) :
    rationalChowReindex (by omega : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ))
      (firstChernChowOperation
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ
        (stackFiniteLocallyFree_toEtale B) ((n + 1 : ℕ) : ℤ)
        (chowProperPushforward ℂ ((n + 1 : ℕ) : ℤ) hM hZ ev hev u)) =
    chowProperPushforward ℂ (n : ℤ) hM hZ ev hev
      (rationalChowReindex (by omega : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ))
        (firstChernChowOperation M hM N ((n + 1 : ℕ) : ℤ) u)) := by
  have hpp := firstChernChowOperation_proper_pushforward
    (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ
    (stackFiniteLocallyFree_toEtale B) ((n + 1 : ℕ) : ℤ) M hM ev hev u
  have hT := isInvertible_rationalSectionPullbackTarget ev.left hM.1 hZ.1
    (stackFiniteLocallyFree_toEtale B) hL
  have hiso := LinearMap.congr_fun
    (@firstChernChowOperation_iso ℂ _ M hM N
      (rationalSectionPullbackTarget ev.left hM.1 hZ.1 (stackFiniteLocallyFree_toEtale B))
      _ hT en ((n + 1 : ℕ) : ℤ)) u
  rw [← hpp, ← chowProperPushforward_reindex (hX := hM) (hY := hZ) ev hev]
  exact congrArg (chowProperPushforward ℂ (n : ℤ) hM hZ ev hev)
    (congrArg (rationalChowReindex (by omega : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ))) hiso.symm)

private theorem virtualBorelPushforward_firstChernChowOperationIter
    (Z : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left] [IsProjective Z.hom]
    [hZft : LocallyOfFiniteType Z.hom]
    (d : ℕ) [SmoothOfRelativeDimension d Z.hom]
    [T2Space (ComplexPoint Z)] [SecondCountableTopology (ComplexPoint Z)]
    (hZ : IsSeparatedDMFiniteType (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (B : StackFiniteLocallyFreeModule
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)
    (hB : ∀ (x : (StackOver.ofAlgSpace
      (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (B.pullback x).rank t = 1)
    [hL : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B)]
    (L : InvertibleSheaf Z.left) (e : (B.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ L.obj)
    (M : StackOver (Spec (.of ℂ))) (hM : IsSeparatedDMFiniteType M)
    (ev : StackOver.Hom M (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (hev : IsProperMorphismDMStacks hM hZ ev)
    (N : SheafOfModules.{1} (structureSheaf M.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor) N]
    (en : N ≅ rationalSectionPullbackTarget ev.left hM.1 hZ.1 (stackFiniteLocallyFree_toEtale B))
    {A : Type} [TopologicalSpace A] [T2Space A]
    (b : ℕ) [ChartedSpace (Fin b → ℝ) A] [CompactSpace A]
    (o : TauCeti.HomologicalOrientation A (Fin b → ℝ) b)
    (p : TopCat.of (ComplexPoint Z) ⟶ TopCat.of A)
    (c : Hβ(TopCat.of (ComplexPoint Z)) 2)
    (hc : complexIntegralClass (TopCat.of (ComplexPoint Z)) 2
      (algebraicLineBundleFirstChernClass Z d L) = c)
    (n r : ℕ) (w : rationalChowGroup M.X ((n + r : ℕ) : ℤ))
    (β : DirectSum ℕ (Hβ(TopCat.of (ComplexPoint Z)))) :
    letI : Z.left.Over (Spec (.of ℂ)) := ⟨Z.hom⟩
    letI : LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ)) := hZft
    let cl := fun k : ℕ =>
      (show TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup Z.left (k : ℤ)) →ₗ[ℚ]
          Homology ℚ (TopCat.of (ComplexPoint Z)) (2 * k) from projectiveCycleClass Z (k : ℤ)).comp
        ((exists_addEquiv_chowGroup_schemeStack ℂ Z.left (k : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ)
    virtualBorelPushforward ℂ b (2 * (n + r)) o p
      (qToCHomology _ _ (cl (n + r) (chowProperPushforward ℂ ((n + r : ℕ) : ℤ) hM hZ ev hev w)))
      ((DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c) ^ r * β) =
    virtualBorelPushforward ℂ b (2 * n) o p
      (qToCHomology _ _ (cl n (chowProperPushforward ℂ (n : ℤ) hM hZ ev hev
        (rationalChowReindex (by omega : ((n + r : ℕ) : ℤ) - (r : ℤ) = (n : ℤ))
          (firstChernChowOperationIter M hM N r ((n + r : ℕ) : ℤ) w))))) β := by
  intro cl
  induction r generalizing n β with
  | zero =>
    rw [pow_zero, one_mul]
    have h0 : rationalChowReindex (by omega : ((n + 0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = (n : ℤ))
        (firstChernChowOperationIter M hM N 0 ((n + 0 : ℕ) : ℤ) w) = w :=
      rationalChowReindex_eqRec_id
        (show ((n + 0 : ℕ) : ℤ) = ((n + 0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) by simp)
        (by omega) w
    rw [h0]
    rfl
  | succ r ih =>
    have hdeg : n + (r + 1) = (n + 1) + r := by omega
    let w' : rationalChowGroup M.X (((n + 1) + r : ℕ) : ℤ) :=
      rationalChowReindex (congrArg Nat.cast hdeg) w
    have hw_eq := vbp_degree_congr Z hZ M hM ev hev b o p hdeg w w' rfl
      ((DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c) ^ r *
        (DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c * β))
    rw [pow_succ, mul_assoc]
    refine Eq.trans hw_eq ?_
    refine Eq.trans (ih (n + 1) w' (DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c * β)) ?_
    let u : rationalChowGroup M.X ((n + 1 : ℕ) : ℤ) :=
      rationalChowReindex (by omega : (((n + 1) + r : ℕ) : ℤ) - (r : ℤ) = ((n + 1 : ℕ) : ℤ))
        (firstChernChowOperationIter M hM N r (((n + 1) + r : ℕ) : ℤ) w')
    refine Eq.trans (virtualBorelPushforward_cap_algebraicFirstChern b o p n
      (algebraicLineBundleFirstChernClass Z d L) c hc
      (cl (n + 1) (chowProperPushforward ℂ ((n + 1 : ℕ) : ℤ) hM hZ ev hev u)) β) ?_
    have hcyc :
        rationalCapTwo (TopCat.of (ComplexPoint Z)) n
          (algebraicLineBundleFirstChernClass Z d L)
          (cl (n + 1) (chowProperPushforward ℂ ((n + 1 : ℕ) : ℤ) hM hZ ev hev u)) =
        cl n (rationalChowReindex (by omega : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ))
          (firstChernChowOperation
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ
            (stackFiniteLocallyFree_toEtale B) ((n + 1 : ℕ) : ℤ)
            (chowProperPushforward ℂ ((n + 1 : ℕ) : ℤ) hM hZ ev hev u))) :=
      (projectiveCycleClass_stack_firstChern Z d n hZ B hB L e
        (chowProperPushforward ℂ ((n + 1 : ℕ) : ℤ) hM hZ ev hev u)).symm
    have hstep1 := chowProperPushforward_firstChern_step Z hZ B M hM ev hev N en n u
    have hsucc := firstChernChowOperationIter_succ_eq M hM N r
      ((n + (r + 1) : ℕ) : ℤ) ((n + 1 : ℕ) : ℤ) (by omega) (by omega) w
    have hu_eq :
        u = rationalChowReindex (by omega : ((n + (r + 1) : ℕ) : ℤ) - (r : ℤ) = ((n + 1 : ℕ) : ℤ))
          (firstChernChowOperationIter M hM N r ((n + (r + 1) : ℕ) : ℤ) w) := by
      dsimp only [u, w']
      have hgen : ∀ {a₁ a₂ : ℤ} (ha : a₁ = a₂)
          (h1 : a₂ - (r : ℤ) = ((n + 1 : ℕ) : ℤ)) (h2 : a₁ - (r : ℤ) = ((n + 1 : ℕ) : ℤ))
          (z : rationalChowGroup M.X a₁),
          rationalChowReindex h1 (firstChernChowOperationIter M hM N r a₂ (rationalChowReindex ha z)) =
          rationalChowReindex h2 (firstChernChowOperationIter M hM N r a₁ z) := by
        intro a₁ a₂ ha h1 h2 z; subst ha; rw [rationalChowReindex_rfl]
      exact hgen (congrArg Nat.cast hdeg) (by omega) (by omega) w
    have hstep2 :
        rationalChowReindex (by omega : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ))
          (firstChernChowOperation M hM N ((n + 1 : ℕ) : ℤ) u) =
        rationalChowReindex (by omega : ((n + (r + 1) : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) = (n : ℤ))
          (firstChernChowOperationIter M hM N (r + 1) ((n + (r + 1) : ℕ) : ℤ) w) := by
      rw [hu_eq, ← hsucc, rationalChowReindex_trans]
    have hstep := hstep1.trans (congrArg (chowProperPushforward ℂ (n : ℤ) hM hZ ev hev) hstep2)
    exact congrArg (fun t => virtualBorelPushforward ℂ b (2 * n) o p
        (qToCHomology (TopCat.of (ComplexPoint Z)) (2 * n) t) β)
      (hcyc.trans (congrArg (cl n) hstep))

/-- Pass a homogeneous single-degree contact Chow relation involving iterated first Chern
operations of two ambient line bundles (`N_E` and `N_lam`) through proper evaluation, the cycle
map, and `virtualBorelPushforward` into a vanishing linear combination with powers of `c_E` and
`c_lam` multiplying the total cohomology insertion `α`. Works uniformly for every integer target
degree `m₀ : ℤ`, including negative `m₀` (where every term vanishes by degree). -/
theorem virtualBorelPushforward_of_chow_contact_relation
    (Z : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left] [IsProjective Z.hom]
    [hZft : LocallyOfFiniteType Z.hom]
    (d : ℕ) [SmoothOfRelativeDimension d Z.hom]
    [T2Space (ComplexPoint Z)] [SecondCountableTopology (ComplexPoint Z)]
    (hZ : IsSeparatedDMFiniteType (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (B_E B_lam : StackFiniteLocallyFreeModule
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)
    (hB_E : ∀ (x : (StackOver.ofAlgSpace
      (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (B_E.pullback x).rank t = 1)
    (hB_lam : ∀ (x : (StackOver.ofAlgSpace
      (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (B_lam.pullback x).rank t = 1)
    [hL_E : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B_E)]
    [hL_lam : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B_lam)]
    (L_E L_lam : InvertibleSheaf Z.left)
    (e_E : (B_E.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ L_E.obj)
    (e_lam : (B_lam.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ L_lam.obj)
    (M : StackOver (Spec (.of ℂ))) (hM : IsSeparatedDMFiniteType M)
    (ev : StackOver.Hom M (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (hev : IsProperMorphismDMStacks hM hZ ev)
    (N_E N_lam : SheafOfModules.{1} (structureSheaf M.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor) N_E]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor) N_lam]
    (en_E : N_E ≅ rationalSectionPullbackTarget ev.left hM.1 hZ.1 (stackFiniteLocallyFree_toEtale B_E))
    (en_lam : N_lam ≅
      rationalSectionPullbackTarget ev.left hM.1 hZ.1 (stackFiniteLocallyFree_toEtale B_lam))
    {A : Type} [TopologicalSpace A] [T2Space A]
    (b : ℕ) [ChartedSpace (Fin b → ℝ) A] [CompactSpace A]
    (o : TauCeti.HomologicalOrientation A (Fin b → ℝ) b)
    (p : TopCat.of (ComplexPoint Z) ⟶ TopCat.of A)
    (c_E c_lam : Hβ(TopCat.of (ComplexPoint Z)) 2)
    (hcE : complexIntegralClass (TopCat.of (ComplexPoint Z)) 2
      (algebraicLineBundleFirstChernClass Z d L_E) = c_E)
    (hclam : complexIntegralClass (TopCat.of (ComplexPoint Z)) 2
      (algebraicLineBundleFirstChernClass Z d L_lam) = c_lam)
    (α : DirectSum ℕ (Hβ(TopCat.of (ComplexPoint Z))))
    (m₀ : ℤ) {ι : Type*} (s : Finset ι) (r_lam r_E : ι → ℕ) (coef : ι → ℚ)
    (y : (j : ι) → rationalChowGroup M.X (m₀ + (r_lam j : ℤ) + (r_E j : ℤ)))
    (h : ∑ j ∈ s, coef j • rationalChowReindex
        (show m₀ + (r_lam j : ℤ) + (r_E j : ℤ) - (r_E j : ℤ) - (r_lam j : ℤ) = m₀ by omega)
        (firstChernChowOperationIter M hM N_lam (r_lam j)
          (m₀ + (r_lam j : ℤ) + (r_E j : ℤ) - (r_E j : ℤ))
          (firstChernChowOperationIter M hM N_E (r_E j)
            (m₀ + (r_lam j : ℤ) + (r_E j : ℤ)) (y j))) = 0) :
    letI : Z.left.Over (Spec (.of ℂ)) := ⟨Z.hom⟩
    letI : LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ)) := hZft
    let cl := fun k : ℕ =>
      (show TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup Z.left (k : ℤ)) →ₗ[ℚ]
          Homology ℚ (TopCat.of (ComplexPoint Z)) (2 * k) from projectiveCycleClass Z (k : ℤ)).comp
        ((exists_addEquiv_chowGroup_schemeStack ℂ Z.left (k : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ)
    ∑ j ∈ s, (coef j : ℂ) •
      (if ht : 0 ≤ m₀ + (r_lam j : ℤ) + (r_E j : ℤ) then
        let t := (m₀ + (r_lam j : ℤ) + (r_E j : ℤ)).toNat
        have hcast : (t : ℤ) = m₀ + (r_lam j : ℤ) + (r_E j : ℤ) := Int.toNat_of_nonneg ht
        virtualBorelPushforward ℂ b (2 * t) o p
          (qToCHomology _ _ (cl t
            (chowProperPushforward ℂ (t : ℤ) hM hZ ev hev (hcast.symm ▸ y j))))
          ((DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c_lam) ^ (r_lam j) *
            (DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c_E) ^ (r_E j) * α)
      else 0) = 0 := by
  intro cl
  by_cases hm : 0 ≤ m₀
  · lift m₀ to ℕ using hm
    let push := fun k : ℕ => chowProperPushforward ℂ (k : ℤ) hM hZ ev hev
    let _ : Module ℚ ((CChains (TopCat.of (ComplexPoint Z))).homology (2 * m₀)) :=
      Module.compHom _ (algebraMap ℚ ℂ)
    let _ : IsScalarTower ℚ ℂ ((CChains (TopCat.of (ComplexPoint Z))).homology (2 * m₀)) :=
      IsScalarTower.of_compHom ℚ ℂ _
    let P : Homology ℂ (TopCat.of (ComplexPoint Z)) (2 * m₀) →ₗ[ℂ]
        DirectSum ℕ (fun k => ↥(Cohomology ℂ (TopCat.of A) k)) :=
      { toFun := fun w => virtualBorelPushforward ℂ b (2 * m₀) o p w α
        map_add' := fun u v => virtualBorelPushforward_add_class ℂ b (2 * m₀) o p u v α
        map_smul' := fun t u => virtualBorelPushforward_smul_class ℂ b (2 * m₀) o p t u α }
    let Q : rationalChowGroup M.X (m₀ : ℤ) →+
        DirectSum ℕ (fun k => ↥(Cohomology ℂ (TopCat.of A) k)) :=
      { toFun := fun w => P (qToCHomology _ _ (cl m₀ (push m₀ w)))
        map_zero' :=
          (congrArg (fun x => P (qToCHomology _ _ (cl m₀ x)))
            (chowProperPushforward ℂ (m₀ : ℤ) hM hZ ev hev).map_zero).trans
          ((congrArg (fun x => P (qToCHomology _ _ x)) (cl m₀).map_zero).trans
          ((congrArg P (qToCHomology _ (2 * m₀)).map_zero).trans P.map_zero))
        map_add' := fun u v =>
          (congrArg (fun x => P (qToCHomology _ _ (cl m₀ x)))
            ((chowProperPushforward ℂ (m₀ : ℤ) hM hZ ev hev).map_add u v)).trans
          ((congrArg (fun x => P (qToCHomology _ _ x)) ((cl m₀).map_add _ _)).trans
          ((congrArg P ((qToCHomology _ (2 * m₀)).map_add _ _)).trans (P.map_add _ _))) }
    have hQsmul (t : ℚ) (w : rationalChowGroup M.X (m₀ : ℤ)) :
        (t : ℂ) • Q w = Q (t • w) := by
      change (t : ℂ) • P (qToCHomology _ _ (cl m₀ (push m₀ w))) =
        P (qToCHomology _ _ (cl m₀ (push m₀ (t • w))))
      have h1 : push m₀ (t • w) = t • push m₀ w :=
        (chowProperPushforward ℂ (m₀ : ℤ) hM hZ ev hev).map_smul t w
      have h2 : cl m₀ (t • push m₀ w) = t • cl m₀ (push m₀ w) := (cl m₀).map_smul t _
      have h3 : qToCHomology _ (2 * m₀) (t • cl m₀ (push m₀ w)) =
          (t : ℂ) • qToCHomology _ (2 * m₀) (cl m₀ (push m₀ w)) :=
        (qToCHomology _ (2 * m₀)).map_smul t _
      rw [h1, h2, h3]
      exact (P.map_smul (t : ℂ) (qToCHomology _ (2 * m₀) (cl m₀ (push m₀ w)))).symm
    let v : ι → rationalChowGroup M.X (m₀ : ℤ) := fun j =>
      rationalChowReindex
        (show (m₀ : ℤ) + (r_lam j : ℤ) + (r_E j : ℤ) - (r_E j : ℤ) - (r_lam j : ℤ) = (m₀ : ℤ) by
          omega)
        (firstChernChowOperationIter M hM N_lam (r_lam j)
          ((m₀ : ℤ) + (r_lam j : ℤ) + (r_E j : ℤ) - (r_E j : ℤ))
          (firstChernChowOperationIter M hM N_E (r_E j)
            ((m₀ : ℤ) + (r_lam j : ℤ) + (r_E j : ℤ)) (y j)))
    have hterm : ∀ j ∈ s,
        (coef j : ℂ) •
          (if ht : 0 ≤ (m₀ : ℤ) + (r_lam j : ℤ) + (r_E j : ℤ) then
            let t := ((m₀ : ℤ) + (r_lam j : ℤ) + (r_E j : ℤ)).toNat
            have hcast : (t : ℤ) = (m₀ : ℤ) + (r_lam j : ℤ) + (r_E j : ℤ) := Int.toNat_of_nonneg ht
            virtualBorelPushforward ℂ b (2 * t) o p
              (qToCHomology _ _ (cl t
                (chowProperPushforward ℂ (t : ℤ) hM hZ ev hev (hcast.symm ▸ y j))))
              ((DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c_lam) ^ (r_lam j) *
                (DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c_E) ^ (r_E j) * α)
          else 0) = Q (coef j • v j) := by
      intro j _
      have ht : 0 ≤ (m₀ : ℤ) + (r_lam j : ℤ) + (r_E j : ℤ) := by omega
      rw [dite_eq_left ht, ← hQsmul]
      congr 1
      have ht_eq : ((m₀ : ℤ) + (r_lam j : ℤ) + (r_E j : ℤ)).toNat = (m₀ + r_lam j) + r_E j := by
        omega
      let y' : rationalChowGroup M.X ((((m₀ + r_lam j) + r_E j : ℕ) : ℤ)) :=
        rationalChowReindex (by omega) (y j)
      have hcomm_pow :
          (DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c_lam) ^ (r_lam j) *
            (DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c_E) ^ (r_E j) * α =
          (DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c_E) ^ (r_E j) *
            ((DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c_lam) ^ (r_lam j) * α) := by
        have hc : Commute
            ((DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c_lam) ^ (r_lam j))
            ((DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c_E) ^ (r_E j)) :=
          ((degree_two_singularCohomology_commute c_lam _).pow_left (r_lam j)).pow_right (r_E j)
        rw [hc.eq, mul_assoc]
      have hy_cast :
          rationalChowReindex (congrArg Nat.cast ht_eq)
            ((Int.toNat_of_nonneg ht).symm ▸ y j) = y' := by
        have hgen : ∀ {a₁ a₂ a₃ : ℤ} (h1 : a₂ = a₁) (h2 : a₂ = a₃) (h3 : a₁ = a₃)
            (z : rationalChowGroup M.X a₁),
            rationalChowReindex h2 (h1.symm ▸ z) = rationalChowReindex h3 z := by
          intro a₁ a₂ a₃ h1 h2 h3 z; subst h1; subst h2; rfl
        exact hgen (Int.toNat_of_nonneg ht) (congrArg Nat.cast ht_eq) (by omega) (y j)
      have hlhs := vbp_degree_congr Z hZ M hM ev hev b o p ht_eq
        ((Int.toNat_of_nonneg ht).symm ▸ y j) y' hy_cast
        ((DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c_E) ^ (r_E j) *
          ((DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c_lam) ^ (r_lam j) * α))
      have hiterE := virtualBorelPushforward_firstChernChowOperationIter Z d hZ B_E hB_E L_E e_E
        M hM ev hev N_E en_E b o p c_E hcE (m₀ + r_lam j) (r_E j) y'
        ((DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c_lam) ^ (r_lam j) * α)
      have hiterL := virtualBorelPushforward_firstChernChowOperationIter Z d hZ B_lam hB_lam L_lam e_lam
        M hM ev hev N_lam en_lam b o p c_lam hclam m₀ (r_lam j)
        (rationalChowReindex (by omega)
          (firstChernChowOperationIter M hM N_E (r_E j) (((m₀ + r_lam j) + r_E j : ℕ) : ℤ) y')) α
      have hcast_iter :
          ∀ {a₁ a₂ b₁ b₂ : ℤ} (ha : a₁ = a₂) (hb : b₁ = b₂)
            (h1 : a₂ - (r_E j : ℤ) = b₁) (h2 : a₁ - (r_E j : ℤ) = b₂)
            (h3 : b₁ - (r_lam j : ℤ) = (m₀ : ℤ)) (h4 : b₂ - (r_lam j : ℤ) = (m₀ : ℤ))
            (z : rationalChowGroup M.X a₁),
            rationalChowReindex h3
              (firstChernChowOperationIter M hM N_lam (r_lam j) b₁
                (rationalChowReindex h1
                  (firstChernChowOperationIter M hM N_E (r_E j) a₂
                    (rationalChowReindex ha z)))) =
            rationalChowReindex h4
              (firstChernChowOperationIter M hM N_lam (r_lam j) b₂
                (rationalChowReindex h2
                  (firstChernChowOperationIter M hM N_E (r_E j) a₁ z))) := by
        intro a₁ a₂ b₁ b₂ ha hb h1 h2 h3 h4 z
        subst ha; subst hb
        rw [rationalChowReindex_rfl]
      have hfin := hcast_iter
        (a₁ := (m₀ : ℤ) + (r_lam j : ℤ) + (r_E j : ℤ))
        (a₂ := (((m₀ + r_lam j) + r_E j : ℕ) : ℤ))
        (b₁ := ((m₀ + r_lam j : ℕ) : ℤ))
        (b₂ := (m₀ : ℤ) + (r_lam j : ℤ) + (r_E j : ℤ) - (r_E j : ℤ))
        (by omega) (by omega) (by omega) rfl (by omega) (by omega) (y j)
      rw [rationalChowReindex_rfl] at hfin
      calc
        _ = virtualBorelPushforward ℂ b
              (2 * ((m₀ : ℤ) + (r_lam j : ℤ) + (r_E j : ℤ)).toNat) o p
              (qToCHomology _ _ (cl ((m₀ : ℤ) + (r_lam j : ℤ) + (r_E j : ℤ)).toNat
                (chowProperPushforward ℂ _ hM hZ ev hev ((Int.toNat_of_nonneg ht).symm ▸ y j))))
              ((DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c_E) ^ (r_E j) *
                ((DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c_lam) ^ (r_lam j) * α)) := by
            rw [hcomm_pow]
        _ = virtualBorelPushforward ℂ b (2 * ((m₀ + r_lam j) + r_E j)) o p
              (qToCHomology _ _ (cl ((m₀ + r_lam j) + r_E j)
                (chowProperPushforward ℂ _ hM hZ ev hev y')))
              ((DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c_E) ^ (r_E j) *
                ((DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c_lam) ^ (r_lam j) * α)) := hlhs
        _ = _ := hiterE
        _ = _ := hiterL
        _ = Q (v j) := congrArg Q hfin
    calc
      _ = ∑ j ∈ s, Q (coef j • v j) := Finset.sum_congr rfl hterm
      _ = Q (∑ j ∈ s, coef j • v j) := (map_sum Q _ s).symm
      _ = 0 := by rw [h, Q.map_zero]
  · refine Finset.sum_eq_zero fun j _ => ?_
    by_cases ht : 0 ≤ m₀ + (r_lam j : ℤ) + (r_E j : ℤ)
    · rw [dite_eq_left ht]
      obtain ⟨u_lam, hu_lam⟩ := directSum_of_degree_two_pow c_lam (r_lam j)
      obtain ⟨u_E, hu_E⟩ := directSum_of_degree_two_pow c_E (r_E j)
      have hpow : ∃ u : Hβ(TopCat.of (ComplexPoint Z)) (2 * r_lam j + 2 * r_E j),
          (DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c_lam) ^ (r_lam j) *
            (DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) 2 c_E) ^ (r_E j) =
          DirectSum.of (Hβ(TopCat.of (ComplexPoint Z))) (2 * r_lam j + 2 * r_E j) u := by
        rw [hu_lam, hu_E, DirectSum.of_mul_of]
        exact ⟨_, rfl⟩
      obtain ⟨u, hu⟩ := hpow
      have hlt : 2 * (m₀ + (r_lam j : ℤ) + (r_E j : ℤ)).toNat <
          2 * r_lam j + 2 * r_E j := by omega
      exact (congrArg ((coef j : ℂ) • ·)
        ((congrArg (fun x => virtualBorelPushforward ℂ b _ o p _ (x * α)) hu).trans
          (virtualBorelPushforward_mul_of_gt b o p hlt _ u α))).trans (smul_zero _)
    · rw [dite_eq_right ht, smul_zero]

end HodgeAtoms
