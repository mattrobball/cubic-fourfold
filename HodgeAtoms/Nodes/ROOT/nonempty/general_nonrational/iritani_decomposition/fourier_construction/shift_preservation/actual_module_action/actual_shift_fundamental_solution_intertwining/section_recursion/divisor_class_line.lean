module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_chow_cap
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.divisor_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.gysin_fundamental_push
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.fundamental_class

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory
open TauCeti.AlgebraicGeometry.Chow (pointsOfDimension cycleClass)
open scoped TensorProduct Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option autoImplicit false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "st(" X ")" => StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Comma.hom X)))
local notation "H[" T "," n "]" => ↥((T : TopCat.{0}).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n)
/-- The rational homology class of a rational Chow class of the stack of a projective scheme. -/
local notation "cl(" P "," k "," z ")" => projectiveCycleClass P (k : ℤ)
  (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ (Comma.left P) (k : ℤ)).toIntLinearMap z)

/-- The component of the product of a class of degree two with any class. -/
theorem component_of_two_mul (X : TopCat.{0}) (a : H[X, 2]) (w : OrdinaryCohomologyRing X ℚ) (m n : ℕ)
    (h : 2 + m = n) :
    DirectSum.component ℚ ℕ (fun r => H[X, r]) n
        ((show OrdinaryCohomologyRing X ℚ from DirectSum.of (fun r => H[X, r]) 2 a) * w) =
      X.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom 2 m n h a
        (DirectSum.component ℚ ℕ (fun r => H[X, r]) m w) := by
  subst h
  induction w using DirectSum.induction_on with
  | zero => rw [mul_zero, map_zero, map_zero, map_zero]
  | add x y hx hy => rw [mul_add, map_add, map_add, map_add, hx, hy]
  | of j x =>
    have hmul : (DirectSum.of (fun r => H[X, r]) 2 a * DirectSum.of (fun r => H[X, r]) j x : DirectSum ℕ _) =
        DirectSum.of (fun r => H[X, r]) (2 + j)
          (X.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom 2 j (2 + j) rfl a x) := by
      rw [DirectSum.of_mul_of]
      rfl
    refine (congrArg _ hmul).trans ?_
    by_cases hj : j = m
    · subst hj
      have hx : DirectSum.component ℚ ℕ (fun r => H[X, r]) j (DirectSum.of (fun r => H[X, r]) j x) = x :=
        DirectSum.of_eq_same (β := fun r => H[X, r]) j x
      exact (DirectSum.of_eq_same _ _).trans (congrArg _ hx.symm)
    · refine (DirectSum.of_eq_of_ne _ _ _ (by omega)).trans (Eq.symm ?_)
      have hx : DirectSum.component ℚ ℕ (fun r => H[X, r]) m (DirectSum.of (fun r => H[X, r]) j x) = 0 :=
        DirectSum.of_eq_of_ne (β := fun r => H[X, r]) _ _ _ (Ne.symm hj)
      exact (congrArg _ hx).trans (map_zero _)

/-- The rational homology class of a Chow class of a stack through the chosen comparison of Chow groups. -/
theorem projectiveCycleClass_chosen (P : Over S₀) [AlgebraicGeometry.IsIntegral P.left]
    [IsLocallyNoetherian P.left] [IsProjective P.hom] [hPft : LocallyOfFiniteType P.hom] (k : ℕ) :
    letI : P.left.Over S₀ := ⟨P.hom⟩
    letI : LocallyOfFiniteType (P.left ↘ S₀) := hPft
    ∀ z : rationalChowGroup (schemeStack P.left) (k : ℤ),
    projectiveCycleClass P (k : ℤ)
        ((exists_addEquiv_chowGroup_schemeStack ℂ P.left (k : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ
          z) = cl(P, k, z) := by
  let : P.left.Over S₀ := ⟨P.hom⟩
  let : LocallyOfFiniteType (P.left ↘ S₀) := hPft
  intro z
  refine congrArg (projectiveCycleClass P (k : ℤ)) (Eq.symm ?_)
  exact (LinearMap.congr_fun (congrArg
    (fun f : ChowGroup (schemeStack P.left) (k : ℤ) →+
      TauCeti.AlgebraicGeometry.Chow.ChowGroup P.left (k : ℤ) => LinearMap.lTensor ℚ f.toIntLinearMap)
    (chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom ℂ P.left (k : ℤ))) z).trans
    (congrFun (LinearMap.baseChange_eq_lTensor (A := ℚ) _) z).symm

namespace Stack

/-- The images of the fundamental classes of a stack in two equal degrees correspond. -/
theorem rationalChowReindex_push_fundamental {X Y : StackOver S₀} (hX : IsSeparatedDMFiniteType X)
    (hY : IsSeparatedDMFiniteType Y) (j : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY j)
    {a b : ℤ} (h : a = b) :
    rationalChowReindex h (chowProperPushforward ℂ a hX hY j hp
        (closedSubstackFundamentalChowClass X hX (ClosedSubstack.top _) a)) =
      chowProperPushforward ℂ b hX hY j hp
        (closedSubstackFundamentalChowClass X hX (ClosedSubstack.top _) b) := by
  subst h
  exact rationalChowReindex_rfl _

/-- If a class `c` of degree `b - 1` on `Q` is the image of the fundamental class of a divisor `D`, it is the image of
the refined intersection of the fundamental class of `Q` with `D`. -/
theorem eq_push_refinedGysin_of_eq_push_fundamental {D Q : StackOver S₀} (hD : IsSeparatedDMFiniteType D)
    (hQ : IsSeparatedDMFiniteType Q) (j : StackOver.Hom D Q)
    (hj : IsStackRegularClosedImmersionOfCodimension 1 j.left) (b k : ℤ) (hn : 0 ≤ b)
    (hdim : ∀ x : GeometricPoint Q.X, HasDimensionAt Q x b) (hp : IsProperMorphismDMStacks hD hQ j)
    (hq : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hD hQ hQ j (𝟙 Q.toOver)) hQ
      (StackOver.twoFibreProductFst (𝟙 Q.toOver) j))
    (hk : b - 1 = k) (hb : b - ((1 : ℕ) : ℤ) = b - 1) (c : rationalChowGroup Q.X (b - 1))
    (hc : rationalChowReindex hk c = chowProperPushforward ℂ k hD hQ j hp
      (closedSubstackFundamentalChowClass D hD (ClosedSubstack.top _) k)) :
    c = rationalChowReindex hb (chowProperPushforward ℂ _
      (twoFibreProduct_dmFiniteType hD hQ hQ j (𝟙 Q.toOver)) hQ _ hq
      (refinedGysin hD hQ hQ j (𝟙 Q.toOver) 1 hj b
        (closedSubstackFundamentalChowClass Q hQ (ClosedSubstack.top _) b))) := by
  have h1 := push_refinedGysin_id_fundamental hD hQ j 1 hj b hn hdim hp hq
  refine Eq.trans ?_ ((congrArg (rationalChowReindex hb) h1).trans
    (rationalChowReindex_push_fundamental hD hQ j hp hb)).symm
  refine Eq.trans ?_ (rationalChowReindex_push_fundamental hD hQ j hp hk.symm)
  rw [← hc]
  exact ((rationalChowReindex_trans hk hk.symm c).trans (rationalChowReindex_rfl c)).symm

end Stack

/-- If the first Chern class of a line bundle capped with the fundamental class of `Q` is the image of the fundamental
class of `D` in Chow groups, the same holds for the topological first Chern class in homology. -/
theorem rationalCapTwo_firstChern_eq_push (Q D : Over S₀) (k : ℕ)
    [AlgebraicGeometry.IsIntegral Q.left] [IsLocallyNoetherian Q.left] [IsProjective Q.hom]
    [hQft : LocallyOfFiniteType Q.hom] [SmoothOfRelativeDimension (k + 1) Q.hom]
    [AlgebraicGeometry.IsIntegral D.left] [IsLocallyNoetherian D.left] [IsProjective D.hom]
    [hDft : LocallyOfFiniteType D.hom] [SmoothOfRelativeDimension k D.hom]
    [T2Space (ComplexPoint Q)] [SecondCountableTopology (ComplexPoint Q)]
    (i : D ⟶ Q) [AlgebraicGeometry.IsClosedImmersion i.left]
    (hQ : IsSeparatedDMFiniteType st(Q)) (hD : IsSeparatedDMFiniteType st(D))
    (B : StackFiniteLocallyFreeModule (StackOver.X st(Q)))
    (hB : ∀ (x : (StackOver.X st(Q)).toSchPseudofunctor.CoGrothendieck) (t : x.base), (B.pullback x).rank t = 1)
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf (StackOver.X st(Q)).toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B)]
    (L : InvertibleSheaf Q.left) (e : (B.pullback ⟨Q.left, ⟨⟨𝟙 Q.left⟩⟩⟩).obj ≅ L.obj)
    (j : StackOver.Hom st(D) st(Q)) (hj : j.left = schemeStackMap i.left)
    (hp : IsProperMorphismDMStacks hD hQ j)
    (h : rationalChowReindex (by omega : (k : ℤ) + 1 - 1 = (k : ℤ))
        (firstChernChowOperation st(Q) hQ (stackFiniteLocallyFree_toEtale B) ((k : ℤ) + 1)
          (closedSubstackFundamentalChowClass st(Q) hQ (ClosedSubstack.top _) ((k : ℤ) + 1))) =
        chowProperPushforward ℂ (k : ℤ) hD hQ j hp
          (closedSubstackFundamentalChowClass st(D) hD (ClosedSubstack.top _) (k : ℤ))) :
    rationalCapTwo _ k (algebraicLineBundleFirstChernClass Q (k + 1) L) (rationalFundamentalClass (k + 1) Q) =
      homologyMap ℚ (2 * k) (complexAnalytification.map i) (rationalFundamentalClass k D) := by
  let : Q.left.Over S₀ := ⟨Q.hom⟩
  let : D.left.Over S₀ := ⟨D.hom⟩
  let : LocallyOfFiniteType (Q.left ↘ S₀) := hQft
  let : LocallyOfFiniteType (D.left ↘ S₀) := hDft
  let : i.left.IsOver S₀ := ⟨Over.w i⟩
  have dimQ : topologicalKrullDim Q.left = ((k + 1 : ℕ) : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_orderKrullDim]
    exact SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := Q.hom) (d := k + 1)
  have dimD : topologicalKrullDim D.left = (k : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_orderKrullDim]
    exact SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := D.hom) (d := k)
  have gQ := genericPoint_mem_pointsOfDimension_of_smooth Q (k + 1)
  have gD := genericPoint_mem_pointsOfDimension_of_smooth D k
  have fQ : cl(Q, (k + 1 : ℕ), (closedSubstackFundamentalChowClass st(Q) hQ (ClosedSubstack.top _)
      ((k + 1 : ℕ) : ℤ))) = rationalFundamentalClass (k + 1) Q :=
    (congrArg (projectiveCycleClass Q ((k + 1 : ℕ) : ℤ))
      (lTensor_fundamentalChowClass_schemeStack Q hQ (k + 1) dimQ gQ)).trans
      ((integralCycleClass_apply Q (k + 1) _).symm.trans (integralCycleClass_genericPoint Q (k + 1) gQ))
  have fD : cl(Q, k, (chowProperPushforward ℂ (k : ℤ) hD hQ j hp
      (closedSubstackFundamentalChowClass st(D) hD (ClosedSubstack.top _) (k : ℤ)))) =
      homologyMap ℚ (2 * k) (complexAnalytification.map i) (rationalFundamentalClass k D) := by
    have h3 := chowGroupSchemeStackHom_properPushforward ℂ D Q i (k : ℤ) hD hQ j hj hp
      (closedSubstackFundamentalChowClass st(D) hD (ClosedSubstack.top _) (k : ℤ))
    have h4 := (congrArg (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ i.left).toIntLinearMap)
      (lTensor_fundamentalChowClass_schemeStack D hD k dimD gD)).trans (LinearMap.lTensor_tmul _ _ _ _)
    refine (congrArg (projectiveCycleClass Q (k : ℤ)) (h3.trans h4)).trans ?_
    refine (integralCycleClass_apply Q k _).symm.trans ((integralCycleClass_map i k _).trans ?_)
    exact congrArg _ (integralCycleClass_genericPoint D k gD)
  have hcap := projectiveCycleClass_stack_firstChern Q (k + 1) k hQ B hB L e
    (closedSubstackFundamentalChowClass st(Q) hQ (ClosedSubstack.top _) ((k + 1 : ℕ) : ℤ))
  refine (congrArg _ (fQ.symm.trans (projectiveCycleClass_chosen Q (k + 1) _).symm)).trans (hcap.symm.trans ?_)
  exact (projectiveCycleClass_chosen Q k _).trans ((congrArg
    (fun z : rationalChowGroup (schemeStack Q.left) (k : ℤ) => cl(Q, k, z)) h).trans fD)

end HodgeAtoms
