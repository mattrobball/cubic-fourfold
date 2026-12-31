module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.etale_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.ordinary_divisor_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.ordinary_smooth_fibre_rational
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.change_pullback

public noncomputable section


open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped TensorProduct Manifold ContDiff BigOperators Classical

open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "ch[" Y "]" => DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint (SmoothProjectiveComplexVariety.over Y))))
local notation "HQ(" Y "," K ")" => OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Y)) K
/-- The product in the cohomology of a smooth projective variety. -/
local notation "mul(" Y "," K "," a "," b ")" =>
  (@HMul.hMul (HQ(Y, K)) (HQ(Y, K)) (HQ(Y, K)) instHMul a b)

/-- A smooth morphism of smooth projective varieties and the preimage of a smooth divisor of the
base. Invariants of the total space in vertical classes of the preimage, with one insertion
multiplied by the pullback of the class of the divisor, are invariants of the preimage. -/
@[blueprint "HodgeAtoms.complexCorrelator_smooth_fibre"]
theorem complexCorrelator_smooth_fibre (V V' Q D : SmoothProjectiveComplexVariety)
    (f : V.over ⟶ Q.over) [Smooth f.left] (j : V'.over ⟶ V.over) [IsClosedImmersion j.left]
    (g : V'.over ⟶ D.over) (i : D.over ⟶ Q.over) [IsClosedImmersion i.left]
    (cart : IsPullback j g f i)
    (dim : TopologicalSpace.dim Q.over.left = TopologicalSpace.dim D.over.left + 1)
    (hloc : IsEtaleLocallyProduct f.left Q.structureMap)
    (η : OrdinaryCohomologyRing (ComplexPoint Q.over) ℂ)
    (hη : ∀ y : OrdinaryCohomologyRing (ComplexPoint Q.over) ℂ,
      complexDescendantCorrelator Q 3 (fun _ => 0) 0 ![η, y, 1] =
        complexDescendantCorrelator D 3 (fun _ => 0) 0
          ![ordinaryCohomologyPullback ℂ (complexAnalytification.map i).hom y, 1, 1])
    [IsProper g.left] (n : ℕ) (δ : effectiveNumericalCurveClasses V'.structureMap)
    (hδ : properNumericalCurvePushforward g.left (Over.w g) δ.val = 0)
    (huniq : ∀ δ', numericalInclusionPushforward j.left (Over.w j) δ' =
      numericalInclusionPushforward j.left (Over.w j) δ → δ' = δ)
    (a : OrdinaryCohomologyRing (ComplexPoint V.over) ℂ)
    (x : Fin n → OrdinaryCohomologyRing (ComplexPoint V.over) ℂ) :
    complexDescendantCorrelator V (n + 1) (fun _ => 0)
        (numericalInclusionPushforward j.left (Over.w j) δ)
        (Fin.cons mul(V, ℂ, ordinaryCohomologyPullback ℂ (complexAnalytification.map f).hom η, a) x) =
      complexDescendantCorrelator V' (n + 1) (fun _ => 0) δ
        (Fin.cons (ordinaryCohomologyPullback ℂ (complexAnalytification.map j).hom a)
          (fun k => ordinaryCohomologyPullback ℂ (complexAnalytification.map j).hom (x k))) := by
  classical
  obtain ⟨u, hu⟩ := exists_rational_divisorClass Q D i dim
  obtain rfl : η = ch[Q] (DirectSum.of _ 2 u) :=
    complexCorrelator_threePoint_injective Q _ _ fun y => (hη y).trans (hu y).symm
  let d := numericalInclusionPushforward j.left (Over.w j) δ
  let C : (Fin (n + 1) → HQ(V, ℂ)) →ₘₗ[ℂ] ℂ := complexDescendantCorrelator V (n + 1) (fun _ => 0) d
  let L : OrdinaryCohomologyRing (ComplexPoint V.over) ℂ →ₗ[ℂ]
      OrdinaryCohomologyRing (ComplexPoint V.over) ℂ :=
    LinearMap.mulLeft ℂ (ordinaryCohomologyPullback ℂ (complexAnalytification.map f).hom
      (ch[Q] (DirectSum.of _ 2 u)))
  let G : (Fin (n + 1) → HQ(V, ℂ)) →ₘₗ[ℂ] ℂ := C.compLinearMap (fun k : Fin (n + 1) => if k = 0 then L else LinearMap.id)
  let M : (Fin (n + 1) → HQ(V, ℂ)) →ₘₗ[ℂ] ℂ := (complexDescendantCorrelator V' (n + 1) (fun _ => 0) δ).compLinearMap
    (fun _ : Fin (n + 1) =>
      (ordinaryCohomologyPullback ℂ (complexAnalytification.map j).hom).toLinearMap)
  have hG : ∀ w, G w = C (Function.update w 0
      mul(V, ℂ, ordinaryCohomologyPullback ℂ (complexAnalytification.map f).hom
        (ch[Q] (DirectSum.of _ 2 u)), w 0)) := by
    intro w
    refine (MultilinearMap.compLinearMap_apply _ _ _).trans (congrArg C (funext fun k => ?_))
    by_cases hk : k = 0
    · subst hk
      simp only [if_true, Function.update_self]
      rfl
    · simp only [if_neg hk, Function.update_of_ne hk, LinearMap.id_apply]
  have hrat : ∀ w : Fin (n + 1) → OrdinaryCohomologyRing (ComplexPoint V.over) ℚ,
      G (ch[V] ∘ w) = M (ch[V] ∘ w) := by
    intro w
    have e₁ : Function.update (ch[V] ∘ w) 0
        mul(V, ℂ, ordinaryCohomologyPullback ℂ (complexAnalytification.map f).hom
          (ch[Q] (DirectSum.of _ 2 u)), (ch[V] ∘ w) 0) =
        ch[V] ∘ Function.update w 0
          mul(V, ℚ, ordinaryCohomologyPullback ℚ (complexAnalytification.map f).hom
            (DirectSum.of _ 2 u), w 0) := by
      refine Eq.trans (congrArg (fun z : HQ(V, ℂ) => Function.update (ch[V] ∘ w) 0 z) ?_)
        (Function.comp_update _ _ _ _).symm
      refine Eq.trans ?_ (Eq.symm (by apply rationalToComplexMap_mul))
      exact congrArg (fun z : HQ(V, ℂ) => z * ch[V] (w 0))
        (ordinaryCohomologyPullback_change (complexAnalytification.map f) _)
    have e₂ : (fun k => (ordinaryCohomologyPullback ℂ
        (complexAnalytification.map j).hom).toLinearMap ((ch[V] ∘ w) k)) =
        ch[V'] ∘ fun k => ordinaryCohomologyPullback ℚ (complexAnalytification.map j).hom (w k) :=
      funext fun k => ordinaryCohomologyPullback_change (complexAnalytification.map j) (w k)
    refine (hG _).trans ((congrArg C e₁).trans ?_)
    refine Eq.trans ?_ (((MultilinearMap.compLinearMap_apply _ _ _).trans
      (congrArg (complexDescendantCorrelator V' (n + 1) (fun _ => 0) δ) e₂)).symm)
    refine (complexDescendantCorrelator_rational V (n + 1) (fun _ => 0) d _).trans
      (Eq.trans ?_ (complexDescendantCorrelator_rational V' (n + 1) (fun _ => 0) δ _).symm)
    exact congrArg (fun q : ℚ => (q : ℂ))
      (descendantCorrelators_smooth_fibre V V' Q D f j g i cart dim hloc u hu n δ hδ huniq w)
  have hGM : G = M := by
    have h : C + (G - M) = C :=
      (existsUnique_complexDescendantCorrelator V (n + 1) (fun _ => 0) d).unique
        (fun w => by
          refine Eq.trans ?_ (complexDescendantCorrelator_rational V (n + 1) (fun _ => 0) d w)
          change C (ch[V] ∘ w) + (G (ch[V] ∘ w) - M (ch[V] ∘ w)) = C (ch[V] ∘ w)
          exact (congrArg (fun z => C (ch[V] ∘ w) + z) (sub_eq_zero.mpr (hrat w))).trans
            (add_zero _))
        (complexDescendantCorrelator_rational V (n + 1) (fun _ => 0) d)
    exact sub_eq_zero.mp (add_eq_left.mp h)
  have h := (hG (Fin.cons a x)).symm.trans (congrArg (fun m => m (Fin.cons a x)) hGM)
  rw [Fin.cons_zero, Fin.update_cons_zero] at h
  refine h.trans ((MultilinearMap.compLinearMap_apply _ _ _).trans (congrArg _ (funext fun k => ?_)))
  refine Fin.cases ?_ (fun k => ?_) k
  · simp only [Fin.cons_zero]
    rfl
  · simp only [Fin.cons_succ]
    rfl

end HodgeAtoms
