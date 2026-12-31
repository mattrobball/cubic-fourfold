module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.reduced_image_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_generic_coarse_degree_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_coarse_degree_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Step of `below_rank_translation_witness`: if a proper morphism restricts on an
integral closed substack `D` of dimension `m` to a proper dense-image morphism onto
an integral closed substack `W` of dimension `m` whose generic scheme fibre is finite,
then the proper pushforward of the fundamental cycle of `D` is a nonzero rational
multiple of the fundamental cycle of `W`. -/
@[blueprint "below_rank_translation_pushforward"]
theorem belowRankTranslationPushforward {K : Type u} [Field K]
    {S V : StackOver (Spec (CommRingCat.of K))}
    (hS : IsDeligneMumford S.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack S)
    (hV : IsDeligneMumford V.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack V ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack V)
    (p : StackOver.Hom S V) (hp : IsProperMorphismDMStacks hS hV p) (m : ℤ)
    (D : {D : IntegralClosedSubstack S //
      D.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m})
    (W : {W : IntegralClosedSubstack V //
      W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m})
    (r : StackOver.Hom (D.1.W.toStackOver S) (W.1.W.toStackOver V))
    (hr : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S D.1)
      (closedSubstack_inherits_stack_properties V W.1) r)
    (hcomm : Nonempty (((show D.1.W.toStack.toSchPseudofunctor ⟶
          W.1.W.toStack.toSchPseudofunctor from r.left) ≫
        (show W.1.W.toStack.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from
          (W.1.W.inclusionOver V).left)) ≅
      (show D.1.W.toStack.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
          (D.1.W.inclusionOver S).left) ≫
        (show S.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from p.left)))
    (hdense : @Dense (dmFiniteTypeProperStacks.points W.1.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.1.W.toStack)
      {y | ∃ a : StackFieldPoint D.1.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points W.1.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (hgenfin : ∃ (F : Type u) (hF : Field F)
      (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) W.1.W.toStack),
      closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ ∧
      ∃ (R : SpaceRep r.left rV) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
        IsFinite (yoneda.preimage (e.hom ≫ R.toBase))) :
    ∃ b : ℚ, b ≠ 0 ∧ cyclePushforward hS hV p hp m (Finsupp.single D (1 : ℚ)) =
      b • Finsupp.single W (1 : ℚ) := by
  classical
  obtain ⟨V', r', d', hr'proper, hcomm', hdense', hdeg', hformula', -⟩ :=
    cyclePushforward_single_spec hS hV p hp m D
  obtain ⟨i1⟩ := hcomm'
  obtain ⟨i2⟩ := hcomm
  have hcomm'' : Nonempty (((show D.1.W.toStack.toSchPseudofunctor ⟶
        V'.W.toStack.toSchPseudofunctor from r'.left) ≫
      (show V'.W.toStack.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from
        (V'.W.inclusionOver V).left)) ≅
    (show D.1.W.toStack.toSchPseudofunctor ⟶ W.1.W.toStack.toSchPseudofunctor from
        r.left) ≫
      (show W.1.W.toStack.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from
        (W.1.W.inclusionOver V).left)) := ⟨i1.trans i2.symm⟩
  have hVW : V' = W.1 := reducedImage_unique D.1 V' W.1 r' r hcomm'' hdense' hdense
  subst hVW
  obtain ⟨d, hdeg⟩ := flatProperGenericCoarseDegreeExists D.1 W.1 r hr hdense
  have hcommassistant : Nonempty (((show D.1.W.toStack.toSchPseudofunctor ⟶
        W.1.W.toStack.toSchPseudofunctor from r'.left) ≫
      (show W.1.W.toStack.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from
        (W.1.W.inclusionOver V).left)) ≅
    (show D.1.W.toStack.toSchPseudofunctor ⟶ W.1.W.toStack.toSchPseudofunctor from
        r.left) ≫
      (show W.1.W.toStack.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from
        (W.1.W.inclusionOver V).left)) := ⟨i1.trans i2.symm⟩
  have hd'eq : d' = d := HasCoarseDegree.unique hcommassistant hdeg' hdeg
  obtain ⟨F, hF, rV, hgen, hrep⟩ := hgenfin
  letI : Field F := hF
  obtain ⟨A, B, g, hA, hB, hdg, f, jA, jB, hfdense, hπf, -, -, -, -,
    hjA, -, hjB, -, hgcomm, hdeq⟩ := hdeg
  haveI : AlgebraicGeometry.IsIntegral A := hA
  haveI : AlgebraicGeometry.IsIntegral B := hB
  letI : Algebra B.functionField A.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
  have hfin : Module.Finite B.functionField A.functionField :=
    genericCoarseDegreeFinite D.1 W.1 r hr hdense
      (by rw [D.2.1, W.2.1]) A B g hA hB hdg f jA jB hfdense hπf hjA hjB hgcomm
      d hdeq F rV hgen hrep
  have hdpos : 0 < d := by
    rw [← hdeq]
    exact Module.finrank_pos
  have hd'ne : d' ≠ 0 := by
    rw [hd'eq]
    exact Nat.pos_iff_ne_zero.mp hdpos
  refine ⟨(d' : ℚ) * (genericStabilizerOrder V W.1 : ℚ) /
    (genericStabilizerOrder S D.1 : ℚ), ?_, ?_⟩
  · refine div_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact Nat.cast_ne_zero.mpr hd'ne
    · exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
        (genericStabilizerOrder_pos V W.1))
    · exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
        (genericStabilizerOrder_pos S D.1))
  · rw [hformula' W.2]
    simp [Finsupp.smul_single_one]

end HodgeAtoms.Stack
