module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.compatible_dense_affine_opens
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The chart pushforward coefficient is the coarse-degree formula: for
`T` an integral closed substack of `Y'` of dimension `l` with `0 <= l`, there
is a natural `d` (the finrank of the function-field extension for the
compatible dense affine opens of the reduced-image factorisation `q` of `Z`,
as read in the definition of `chartPushCoefficient`) such that `q` has coarse
degree `d`, and when the reduced image of `Z` is `T` with `Z` of dimension
`l` and `0 <= l`, some factorisation `qT : Z ⟶ T` (proper, dense image,
compatible with
the inclusions and `p'`) has coarse degree `d` and the coefficient is
`d * stab(T) / stab(Z)`; otherwise the coefficient is `0`. The bridge is
`compatibleDenseAffineOpens`: its witnesses are exactly the data of
`HasCoarseDegree`, with `d` the displayed finrank. Tested on the identity
(`d = 1`) and on the blow-up of `A^2` at `0` (`d = 1`, coefficient `1`). -/
@[blueprint "chart_push_coefficient_eq_coarse_degree"]
theorem chartPushCoefficient_eq_coarseDegree {K : Type u} [Field K]
    {X' Y' : StackOver (Spec (CommRingCat.of K))}
    (hX' : IsDeligneMumford X'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X')
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p' : StackOver.Hom X' Y') (hp' : IsProperMorphismDMStacks hX' hY' p') (l : ℤ)
    (Z : IntegralClosedSubstack X')
    (T : {T : IntegralClosedSubstack Y' //
      T.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧ 0 ≤ l}) :
    ∃ d : ℕ,
      (let V := Classical.choose (reducedImageFactorization hX' hY' p' hp' Z)
       let q := Classical.choose (Classical.choose_spec
         (Classical.choose_spec (Classical.choose_spec
           (reducedImageFactorization hX' hY' p' hp' Z))))
       HasCoarseDegree Z V q d) ∧
      ((Classical.choose (reducedImageFactorization hX' hY' p' hp' Z) = T.1 ∧
          Z.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧ 0 ≤ l) →
        ∃ qT : StackOver.Hom (Z.W.toStackOver X') (T.1.W.toStackOver Y'),
          HasCoarseDegree Z T.1 qT d ∧
          IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties X' Z)
            (closedSubstack_inherits_stack_properties Y' T.1) qT ∧
          @Dense (dmFiniteTypeProperStacks.points T.1.W.toStack)
            (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
            {y | ∃ a : StackFieldPoint Z.W.toStack.toSchPseudofunctor,
              y = (show dmFiniteTypeProperStacks.points T.1.W.toStack from
                Quot.mk _ ⟨a.S, a.isSpecOfField, (qT.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
          Nonempty (((show Z.W.toStack.toSchPseudofunctor ⟶
                T.1.W.toStack.toSchPseudofunctor from qT.left) ≫
              (show T.1.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
                (T.1.W.inclusionOver Y').left)) ≅
            ((show Z.W.toStack.toSchPseudofunctor ⟶ X'.X.toSchPseudofunctor from
                (Z.W.inclusionOver X').left) ≫
              (show X'.X.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from p'.left))) ∧
          chartPushCoefficient hX' hY' p' hp' l Z T.1 =
            (d : ℚ) * (genericStabilizerOrder Y' T.1 : ℚ) /
              (genericStabilizerOrder X' Z : ℚ)) ∧
      ((¬ (Classical.choose (reducedImageFactorization hX' hY' p' hp' Z) = T.1 ∧
            Z.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧ 0 ≤ l)) →
        chartPushCoefficient hX' hY' p' hp' l Z T.1 = 0) := by
  classical
  obtain ⟨T1, hTdim, _hTl⟩ := T
  set R := reducedImageFactorization hX' hY' p' hp' Z with hR
  set V0 := Classical.choose R with hV0
  set q0 : StackOver.Hom (Z.W.toStackOver X') (V0.W.toStackOver Y') :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec R))) with hq0
  set σ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec R))) with hσ
  set D := compatibleDenseAffineOpens Z V0 q0 σ.1 σ.2.2 with hD
  set A0 : Scheme.{u} := Classical.choose D with hA0def
  set B0 : Scheme.{u} := Classical.choose (Classical.choose_spec D) with hB0def
  set g0 : A0 ⟶ B0 := Classical.choose (Classical.choose_spec (Classical.choose_spec D)) with hg0def
  set spec3 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D)) with hspec3
  letI : AlgebraicGeometry.IsIntegral A0 := spec3.1
  letI : AlgebraicGeometry.IsIntegral B0 := spec3.2.1
  letI : IsDominant g0 := spec3.2.2.1
  letI : Algebra B0.functionField A0.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap g0).hom.toAlgebra
  set d : ℕ := Module.finrank B0.functionField A0.functionField with hd
  set spec4 := Classical.choose_spec spec3.2.2.2 with hspec4
  set f0 := Classical.choose spec3.2.2.2 with hf0
  set jA0 := Classical.choose spec4 with hjA0
  set jB0 := Classical.choose (Classical.choose_spec spec4) with hjB0
  set rest := Classical.choose_spec (Classical.choose_spec spec4) with hrest
  have hcoarse0 : HasCoarseDegree Z V0 q0 d :=
    ⟨A0, B0, g0, spec3.1, spec3.2.1, spec3.2.2.1, f0, jA0, jB0,
      rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1, rest.2.2.2.2.2.1,
      rest.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.1,
      rest.2.2.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.2.2.1, rfl⟩
  refine ⟨d, hcoarse0, ?_, ?_⟩
  · intro hcond
    obtain ⟨hVT, hZdim, hl⟩ := hcond
    have gen : ∀ (V : IntegralClosedSubstack Y')
        (q : StackOver.Hom (Z.W.toStackOver X') (V.W.toStackOver Y')),
        V = T1 →
        IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties X' Z)
          (closedSubstack_inherits_stack_properties Y' V) q →
        @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
          {y | ∃ a : StackFieldPoint Z.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} →
        Nonempty (((show Z.W.toStack.toSchPseudofunctor ⟶
              V.W.toStack.toSchPseudofunctor from q.left) ≫
            (show V.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
              (V.W.inclusionOver Y').left)) ≅
          ((show Z.W.toStack.toSchPseudofunctor ⟶
                X'.X.toSchPseudofunctor from
              (Z.W.inclusionOver X').left) ≫
            (show X'.X.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from p'.left))) →
        HasCoarseDegree Z V q d →
        ∃ qT : StackOver.Hom (Z.W.toStackOver X') (T1.W.toStackOver Y'),
          HasCoarseDegree Z T1 qT d ∧
          IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties X' Z)
            (closedSubstack_inherits_stack_properties Y' T1) qT ∧
          @Dense (dmFiniteTypeProperStacks.points T1.W.toStack)
            (dmFiniteTypeProperStacks.pointsTopology T1.W.toStack)
            {y | ∃ a : StackFieldPoint Z.W.toStack.toSchPseudofunctor,
              y = (show dmFiniteTypeProperStacks.points T1.W.toStack from
                Quot.mk _ ⟨a.S, a.isSpecOfField, (qT.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
          Nonempty (((show Z.W.toStack.toSchPseudofunctor ⟶
                T1.W.toStack.toSchPseudofunctor from qT.left) ≫
              (show T1.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
                (T1.W.inclusionOver Y').left)) ≅
            ((show Z.W.toStack.toSchPseudofunctor ⟶
                  X'.X.toSchPseudofunctor from
                (Z.W.inclusionOver X').left) ≫
              (show X'.X.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from p'.left))) := by
      intro V q hV hp hd2 hc hcoarse
      subst hV
      exact ⟨q, hcoarse, hp, hd2, hc⟩
    obtain ⟨qT, hcoarseT, hproperT, hdenseT, hcommT⟩ :=
      gen V0 q0 hVT σ.1 σ.2.2 σ.2.1 hcoarse0
    refine ⟨qT, hcoarseT, hproperT, hdenseT, hcommT, ?_⟩
    have hstab : genericStabilizerOrder Y' V0 = genericStabilizerOrder Y' T1 := by
      rw [hV0]
      exact congrArg (genericStabilizerOrder Y') hVT
    unfold chartPushCoefficient
    rw [dite_eq_left (show V0 = T1 ∧ V0.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧
        Z.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧ 0 ≤ l from
      ⟨hVT, by rw [hV0, hVT]; exact hTdim, hZdim, hl⟩)]
    show (Module.finrank B0.functionField A0.functionField : ℚ) *
        (genericStabilizerOrder Y' V0 : ℚ) / (genericStabilizerOrder X' Z : ℚ) =
      (d : ℚ) * (genericStabilizerOrder Y' T1 : ℚ) / (genericStabilizerOrder X' Z : ℚ)
    rw [hstab]
  · intro hnot
    have hbad : ¬ (V0 = T1 ∧ V0.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧
        Z.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧ 0 ≤ l) :=
      fun h => hnot ⟨h.1, h.2.2.1, h.2.2.2⟩
    unfold chartPushCoefficient
    rw [dite_eq_right hbad]

end HodgeAtoms.Stack
