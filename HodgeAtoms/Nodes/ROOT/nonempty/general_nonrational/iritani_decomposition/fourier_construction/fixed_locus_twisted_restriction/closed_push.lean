module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.closed_coefficient
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.fundamental_class_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms

/-- Pushforward of the fundamental class by a closed inclusion, retaining
all generic lengths and allowing components of different dimensions. -/
theorem bigJFixed_closed_push {K : Type} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (hX : IsSeparatedDMFiniteType X)
    (C : ClosedSubstack X.X) (hC : IsSeparatedDMFiniteType (C.toStackOver X))
    (hi : IsProperMorphismDMStacks hC hX (C.inclusionOver X)) (d : ℤ) :
    chowProperPushforward K d hC hX (C.inclusionOver X) hi
      (closedSubstackFundamentalChowClass (C.toStackOver X) hC (ClosedSubstack.top _) d) =
      closedSubstackFundamentalChowClass X hX C d := by
  classical
  let Y := C.toStackOver X
  let A := {Z : IntegralClosedSubstack Y // Z.dimension = WithBot.some (d.toNat : ℕ∞) ∧ 0 ≤ d}
  let B := {Z : IntegralClosedSubstack X // Z.dimension = WithBot.some (d.toNat : ℕ∞) ∧ 0 ≤ d}
  let u := (closedSubstackFundamentalCycle_existsUnique Y hC (ClosedSubstack.top _) d).exists.choose
  let v := (closedSubstackFundamentalCycle_existsUnique X hX C d).exists.choose
  have expand : closedSubstackFundamentalChowClass X hX C d =
      v.sum (fun Z q => q • closedSubstackFundamentalChowClass X hX Z.1.W d) := by
    change (rationalChowQuotientComparison X hX d).exists.choose (Submodule.Quotient.mk v) = v.sum _
    clear_value v
    induction v using Finsupp.induction_linear with
    | zero => rw [Submodule.Quotient.mk_zero, map_zero, Finsupp.sum_zero_index]
    | add c b hc hb =>
      rw [Submodule.Quotient.mk_add, map_add, hc, hb,
        Finsupp.sum_add_index (by intros; exact zero_smul _ _) (by intros; exact add_smul _ _ _)]
    | single Z q =>
      rw [Finsupp.sum_single_index (by exact zero_smul _ _),
        closedSubstackFundamentalChowClass_eq_quotient_single hX Z.1 d Z.2,
        ← Finsupp.smul_single_one Z q, Submodule.Quotient.mk_smul, map_smul]
  choose V e h using fun I : A => bigJFixed_closed_image hX C hC hi I.1 d I.2
  let f : A → B := fun I => ⟨V I, (h I).2.1.trans I.2.1, I.2.2⟩
  have coeff (I : A) : u I = v (f I) :=
    bigJFixed_closed_coefficient hX C hC hi d I (f I) (h I).1 (e I)
      (h I).2.2.1 (h I).2.2.2.1.some
  have res (I : A) : I.1.W = (V I).W.inverseImage (C.inclusionOver X).left := by
    apply le_antisymm
    · apply ClosedSubstack.le_iff.mpr
      intro T x hx
      exact (ClosedSubstack.mem_inverseImage_iff _ _ _ _).mpr
        (((h I).1 T x.obj).mpr ⟨x.property,hx⟩)
    · apply ClosedSubstack.le_iff.mpr
      intro T x hx
      exact (((h I).1 T x.obj).mp ((ClosedSubstack.mem_inverseImage_iff _ _ _ _).mp hx)).choose_spec
  rw [chowProperPushforward_closedSubstackFundamentalChowClass, expand]
  refine Finset.sum_bij (fun I _ => f I) ?_ ?_ ?_ ?_
  · intro I hi'
    exact Finsupp.mem_support_iff.mpr ((coeff I) ▸ (show u I ≠ 0 from Finsupp.mem_support_iff.mp hi'))
  · intro I _ J _ he
    have eq : V I = V J := congrArg Subtype.val he
    apply Subtype.ext
    apply integralClosedSubstack_eq_of_W_eq
    rw [res I, res J, eq]
  · intro Z hz
    have nz : v Z ≠ 0 := Finsupp.mem_support_iff.mp hz
    have le : Z.1.W ≤ C := by
      by_contra hn
      exact nz (((closedSubstackFundamentalCycle_existsUnique X hX C d).exists.choose_spec Z).2
        fun m => hn m.1)
    obtain ⟨J,hj⟩ := bigJFixed_closed_restrict C hC Z.1 le
    obtain ⟨n,hn⟩ := integralClosedSubstack_dimension_eq_natCast J
    obtain ⟨D,_,hd,dim,-⟩ := bigJFixed_closed_image hX C hC hi J n ⟨by simpa using hn, by omega⟩
    have uniq (L : IntegralClosedSubstack X)
        (hl : ∀ T x, L.W.objects.prop T x ↔ ∃ hx : C.objects.prop T x, J.W.objects.prop T ⟨x,hx⟩) :
        L = Z.1 := by
      apply integralClosedSubstack_eq_of_W_eq
      apply le_antisymm
      · apply ClosedSubstack.le_iff.mpr
        intro T x hx
        obtain ⟨a,b⟩ := (hl T x).mp hx
        rw [hj] at b
        exact (ClosedSubstack.mem_inverseImage_iff _ _ _ _).mp b
      · apply ClosedSubstack.le_iff.mpr
        intro T x hx
        refine (hl T x).mpr ⟨ClosedSubstack.le_iff.mp le T x hx, ?_⟩
        rw [hj]
        exact (ClosedSubstack.mem_inverseImage_iff _ _ _ _).mpr hx
    rw [uniq D hd] at dim
    let I : A := ⟨J, dim.symm.trans Z.2.1, Z.2.2⟩
    have eq : f I = Z := Subtype.ext (uniq (V I) (h I).1)
    refine ⟨I, Finsupp.mem_support_iff.mpr ?_, eq⟩
    change u I ≠ 0
    rw [coeff I, eq]
    exact nz
  · intro I _
    exact congrArg₂ (fun q : ℚ => fun x : rationalChowGroup X.X d => q • x) (coeff I) (h I).2.2.2.2

end HodgeAtoms
