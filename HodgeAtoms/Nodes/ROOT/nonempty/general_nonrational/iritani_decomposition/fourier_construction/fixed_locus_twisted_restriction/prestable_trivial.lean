module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapRelativePostcompositionDescent.api
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.restriction_to_base
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "Trivial(" T "," Z "," b ")" =>
  ∃ a : DmStackGroupAction (G := (T).X) Z b,
    a.smul = groupSchemeActionProjectionPseudofunctor (T).X ⟨Z,b⟩

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- Maps between slice stacks commuting with projection carry the two
projection actions, also for an identified structure map on the base. -/
theorem trivialActionsOfSlices (T : Grp (Over S)) (B C : FppfSliceStack S)
    (q : StackInGroupoids.Hom (OnBase C).X (OnBase B).X)
    (b : StackInGroupoids.Hom (OnBase B).X (schemeStack S))
    (eb : HEq b (sliceToBase B.val))
    (e : Nonempty ((show (OnBase C).X.toSchPseudofunctor ⟶ (OnBase B).X.toSchPseudofunctor from q) ≫
      sliceToBase B.val ≅ sliceToBase C.val)) :
    Trivial(T,(OnBase B).X,b) ∧ Trivial(T,(OnBase C).X,q.vcomp b) := by
  have h : b = (OnBase B).toBase := eq_of_heq eb
  have hq : q.vcomp (OnBase B).toBase = (OnBase C).toBase :=
    @hom_schemeStack_eq_of_iso (OnBase C).X S _ _ e.some
  exact ⟨trivialDmActionOfSliceBase T B b h,
    trivialDmActionOfSliceBase T C (q.vcomp b) ((congrArg (fun i => q.vcomp i) h).trans hq)⟩

attribute [local irreducible] UniversalPrestableCurve.over universalPrestableCurve

/-- The prestable base and its universal curve both admit the projection
action, with the structure maps of the given relative obstruction theory. -/
theorem PrestableTheory.trivialActions {Y : SmoothProjectiveComplexVariety}
    {n : ℕ} {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (P : PrestableTheory Y n β) (T : Grp (Over S))
    (hb : HEq P.theory.b (sliceToBase (prestableCurveStack n S))) :
    Trivial(T,P.B,P.theory.b) ∧ Trivial(T,P.C,P.theory.h) := by
  let U : ∀ {B C : StackInGroupoids.{0}}, StackInGroupoids.Hom (stableMapDMRealization Y n β).X B →
      StackInGroupoids.Hom C B → Prop := fun {B C} _ q =>
    ∃ b : StackInGroupoids.Hom B (schemeStack S), HEq b (sliceToBase (prestableCurveStack n S)) ∧
      ¬ (Trivial(T,B,b) ∧ Trivial(T,C,q.vcomp b))
  have hqb : P.q.vcomp P.theory.b = P.theory.h :=
    hom_schemeStack_eq_of_iso P.theory.valid.2.1.some
  by_contra bad
  have h := P.universal U ⟨P.theory.b,hb,by rw [hqb]; exact bad⟩
  rw [stableMapUniversalSquareWith_eq] at h
  refine h.elim fun p₀ h => ?_
  refine h.elim fun mp h => ?_
  refine h.elim fun hBG h => ?_
  refine h.elim fun hBS h => ?_
  refine h.elim fun hCG h => ?_
  refine h.elim fun hCS h => ?_
  refine h.elim fun iM h => ?_
  refine h.elim fun iB h => ?_
  refine h.elim fun iC h => ?_
  refine h.elim fun p h => ?_
  refine h.elim fun q h => ?_
  refine h.elim fun b h => ?_
  refine h.elim fun ib h => ?_
  refine h.elim fun ip h => ?_
  refine h.elim fun iq h => ?_
  have hiB := h.2.1
  have hiC := h.2.2.1
  have data := h.2.2.2.2.2.2.2.2.2.2.2
  refine data.elim fun bb he => ?_
  have ebb := he.1
  have no := he.2
  have eq := nonempty_comp_sliceToBase_iso hiC hiB
    ((universalPrestableCurve.{0} n).projectionOver S) q ⟨iq⟩
  let B : FppfSliceStack S := ⟨prestableCurveStack n S,hBG,hBS⟩
  let C : FppfSliceStack S := ⟨(universalPrestableCurve.{0} n).over S,hCG,hCS⟩
  have aux := trivialActionsOfSlices T B C q bb ebb eq
  exact no aux

end HodgeAtoms.Stack
