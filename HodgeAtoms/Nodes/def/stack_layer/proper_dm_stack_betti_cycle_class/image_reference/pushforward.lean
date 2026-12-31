module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_cycles_scheme
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.point_cycle
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.factor
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.reduced_image_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.compatible_dense_affine_opens
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_unique

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped TensorProduct Classical Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

set_option quotPrecheck false in
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Rep(" U ")" => (⟨schemeStack (Over.left U), schemeStackMap (Over.hom U)⟩ : StackOver S)
set_option quotPrecheck false in
local notation3 "PointCycle(" U ", " d ", " x ", " β ")" =>
  (∃ hx : x ∈ Chow.pointsOfDimension (Over.left U) ((d : ℕ) : ℤ),
    LinearMap.lTensor ℚ (exists_addEquiv_cyclesOfDimension_schemeStack (Over.left U)
          ((d : ℕ) : ℤ)).choose.toAddMonoidHom.toIntLinearMap
        ((rationalCycleBasisComparison Rep(U) (schemeStackOver_dm_ft U) ((d : ℕ) : ℤ)).choose β) =
      (1 : ℚ) ⊗ₜ[ℤ] ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩)

variable {G : StackOver S}

/-- The pushforward of the fundamental cycle of `T` along a proper morphism sending its
generic point to the generic point of `V` is a nonzero rational multiple of `[V]`. -/
theorem pushforward_pointCycle (hG : IsSeparatedDMFiniteType G)
    (T : Over S) [AlgebraicGeometry.IsIntegral T.left] [IsLocallyNoetherian T.left]
    [IsProjective T.hom] (hT : StackOver.Hom Rep(T) G)
    (hpT : IsProperMorphismDMStacks (schemeStackOver_dm_ft T) hG hT)
    (e : ℕ) (hTe : genericPoint T.left ∈ Chow.pointsOfDimension T.left (e : ℤ))
    (V : {W : IntegralClosedSubstack G //
      W.dimension = WithBot.some (Int.toNat (e : ℤ) : ℕ∞) ∧ 0 ≤ (e : ℤ)})
    (hcl : closure ({StackPoints.ofScheme hT.left (genericPoint T.left)} :
        Set (StackPoints G.X)) =
      (Set.range V.1.W.pointsMap : Set (StackPoints G.X))) :
    ∃ c : ℚ, c ≠ 0 ∧
      ∀ β : rationalCycleGroupDMStack Rep(T) (schemeStackOver_dm_ft T).1
          (schemeStackOver_dm_ft T).2.1 (schemeStackOver_dm_ft T).2.2 (e : ℤ),
        PointCycle(T, e, genericPoint T.left, β) →
          cyclePushforward (schemeStackOver_dm_ft T) hG hT hpT (e : ℤ) β =
            c • Finsupp.single V 1 := by
  classical
  obtain ⟨β0, hβ0⟩ := existsPointCycle T e (genericPoint T.left) hTe
  obtain ⟨wT, hβ0eq, hclwT⟩ := existsSubstackSingle T e β0 hβ0
  obtain ⟨rT, hrTproper, hrTcomm, hrTdense⟩ :=
    exists_factor hG T hT hpT e wT hclwT V.1 hcl
  obtain ⟨V', r', d', hr'proper, hcomm', hdense', hdeg', hformula', -⟩ :=
    cyclePushforward_single_spec (schemeStackOver_dm_ft T) hG hT hpT (e : ℤ) wT
  obtain ⟨i1⟩ := hcomm'
  obtain ⟨i2⟩ := hrTcomm
  have hcomm'' : Nonempty (((show wT.1.W.toStack.toSchPseudofunctor ⟶
        V'.W.toStack.toSchPseudofunctor from r'.left) ≫
      (show V'.W.toStack.toSchPseudofunctor ⟶ G.X.toSchPseudofunctor from
        (V'.W.inclusionOver G).left)) ≅
    (show wT.1.W.toStack.toSchPseudofunctor ⟶ V.1.W.toStack.toSchPseudofunctor from
        rT.left) ≫
      (show V.1.W.toStack.toSchPseudofunctor ⟶ G.X.toSchPseudofunctor from
        (V.1.W.inclusionOver G).left)) := ⟨i1.trans i2.symm⟩
  have hVW : V' = V.1 := reducedImage_unique wT.1 V' V.1 r' rT hcomm'' hdense' hrTdense
  subst hVW
  obtain ⟨A, Bq, g, hAi, hBi, hdg, f₀, jA, jB, hfd, hmod, haf₀, hne₀, haf₁, hne₁, hoa, hda,
    hob, hdb, hsq, hfin⟩ :=
    compatibleDenseAffineOpens wT.1 V.1 rT hrTproper hrTdense
  letI : Algebra Bq.functionField A.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
  haveI : FiniteDimensional Bq.functionField A.functionField :=
    hfin (wT.2.1.trans V.2.1.symm)
  have hCDdeg : HasCoarseDegree wT.1 V.1 rT (Module.finrank Bq.functionField A.functionField) :=
    ⟨A, Bq, g, hAi, hBi, hdg, f₀, jA, jB, hfd, hmod, haf₀, hne₀, haf₁, hne₁, hoa, hda, hob,
      hdb, hsq, rfl⟩
  have hfr0 : Module.finrank Bq.functionField A.functionField ≠ 0 :=
    ne_of_gt Module.finrank_pos
  have hd_eq : d' = Module.finrank Bq.functionField A.functionField :=
    HasCoarseDegree.unique hcomm'' hdeg' hCDdeg
  have hd'ne : d' ≠ 0 := by rw [hd_eq]; exact hfr0
  refine ⟨(d' : ℚ) * (genericStabilizerOrder G V.1 : ℚ) /
      (genericStabilizerOrder Rep(T) wT.1 : ℚ), ?_, ?_⟩
  · exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hd'ne)
      (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (genericStabilizerOrder_pos G V.1))))
      (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
        (genericStabilizerOrder_pos Rep(T) wT.1)))
  · intro β hβ
    have hβeq : β = β0 := by
      obtain ⟨hx, hcx⟩ := hβ
      obtain ⟨hx0, hc0⟩ := hβ0
      apply (rationalCycleBasisComparison Rep(T) (schemeStackOver_dm_ft T) (e : ℤ)).choose.injective
      apply (LinearEquiv.lTensor ℚ (exists_addEquiv_cyclesOfDimension_schemeStack T.left
        (e : ℤ)).choose.toIntLinearEquiv).injective
      exact hcx.trans hc0.symm
    rw [hβeq, hβ0eq, hformula' V.2]
    simp [Finsupp.smul_single_one]

end HodgeAtoms.Stack
