module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.fppf_cover_of_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.spread_chart_frame
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chart_smooth_overlap
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.reduced_overlap_eq
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chart_frame_cover
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.descend_chart_frame
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chart_saturation

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces

/-- A family of lines admitting an invariant vector at each field point of a
dense open has a member with an invariant frame on a nonempty saturated open. -/
theorem spread_generic_invariant_section
    (Y Q : StackOver (Spec (CommRingCat.of ℂ))) (k : StackInGroupoids.Hom Y.X Q.X)
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) k)
    (hsur : IsRepresentableWith (HoldsViaSome @Surjective) k)
    (V : IntegralClosedSubstack Y)
    (C : Set (dmFiniteTypeProperStacks.points Q.X))
    (hV : ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      V.W.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ stackPointsMap k ⁻¹' C)
    (B : Set (dmFiniteTypeProperStacks.points V.W.toStack))
    (hB : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) B)
    (hd : @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) B)
    (T_B : ClosedSubstack V.W.toStack)
    (hTB : ∀ a : StackFieldPoint V.W.toStack.toSchPseudofunctor,
      T_B.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∉ B)
    (M : ℤ → StackFiniteLocallyFreeModule Q.X)
    (hM : ∀ a (x : Q.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((M a).pullback x).rank t = 1)
    (hv :
    let U := T_B.openComplement (V.W.toStackOver Y)
    let j := (U.2.left.vcomp (V.W.inclusionOver Y).left).vcomp k
    ∀ (K : Type) [Field K] (x : U.1.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      let y := (Pseudofunctor.CoGrothendieck.map j).obj ⟨Spec (CommRingCat.of K), x⟩
      ∃ (a : ℤ) (s : (M a).carrier.val.obj (op y)), s ≠ 0 ∧
        ∀ (F : Type) [Field F] (z : Q.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩),
          let w : Q.X.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of F), z⟩
          ∀ f g : w ⟶ y, (M a).carrier.val.map f.op s = (M a).carrier.val.map g.op s) :
    ∃ (a : ℤ) (A : Set (dmFiniteTypeProperStacks.points V.W.toStack))
      (T_Z : ClosedSubstack V.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A ∧ A.Nonempty ∧
      (∀ p₁ p₂ : dmFiniteTypeProperStacks.points V.W.toStack,
        stackPointsMap k (V.W.pointsMap p₁) = stackPointsMap k (V.W.pointsMap p₂) →
          (p₁ ∈ A ↔ p₂ ∈ A)) ∧
      (∀ z : StackFieldPoint V.W.toStack.toSchPseudofunctor,
        T_Z.objects.prop ⟨op z.S⟩ z.x ↔
          (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨z.S, z.isSpecOfField, z.x⟩) ∉ A) ∧
      let L := M a
      let U_V := T_Z.openComplement (V.W.toStackOver Y)
      let jQ : StackInGroupoids.Hom U_V.1.X Q.X :=
        (U_V.2.left.vcomp (V.W.inclusionOver Y).left).vcomp k
      ∃ s : ∀ u : U_V.1.X.toSchPseudofunctor.CoGrothendieck,
        L.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map jQ).obj u)),
        (∀ {u₁ u₂ : U_V.1.X.toSchPseudofunctor.CoGrothendieck} (b : u₁ ⟶ u₂),
          L.carrier.val.map ((Pseudofunctor.CoGrothendieck.map jQ).map b).op (s u₂) = s u₁) ∧
        (∀ {u₁ u₂ : U_V.1.X.toSchPseudofunctor.CoGrothendieck}
          (θ : (Pseudofunctor.CoGrothendieck.map jQ).obj u₁ ⟶
            (Pseudofunctor.CoGrothendieck.map jQ).obj u₂)
          (h : u₁.base = u₂.base),
          θ.base = eqToHom h → L.carrier.val.map θ.op (s u₂) = s u₁) ∧
        (∀ (K : Type) [Field K]
          (x : U_V.1.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
          s ⟨Spec (CommRingCat.of K), x⟩ ≠ 0) := by
  obtain ⟨a,U,hU,u,hu,s,hn,hg⟩ := spread_chart_frame Y Q k V B hB hd T_B hTB M hM hv
  let j := (u.vcomp (V.W.inclusionOver Y).left).vcomp k
  let y := (Pseudofunctor.CoGrothendieck.map j).obj ⟨U, ULift.up (Discrete.mk (𝟙 U))⟩
  obtain ⟨R,π,h₁,h₂⟩ := chart_smooth_overlap Y Q k hs V C hV U u hu
  have hc : ∀ (w : Q.X.toSchPseudofunctor.CoGrothendieck) (f g : w ⟶ y),
      (M a).carrier.val.map f.op s = (M a).carrier.val.map g.op s := by
    refine section_overlap_compat_of_spaceRep_eq j R π (M a).carrier s ?_
    intro y₀ x₀ pr₁ pr₂ hr₁ hr₂ θ₀ p₁ p₂
    refine reduced_overlap_eq Q (M a) U y.fiber s hg _ p₁ p₂ h₁ ?_
    change Smooth (𝟙 π.U ≫ pr₂)
    rw [Category.id_comp]
    exact h₂
  let A := Set.range (StackPoints.ofScheme u)
  have hA : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A :=
    (etaleChart_isOpenMap u hu).isOpen_range
  obtain ⟨ho,T,hT⟩ := chart_saturation Y Q k hs hsur V C hV A hA
  refine ⟨a,_,T,ho,?_,?_,hT,?_⟩
  · obtain ⟨x,hx⟩ := Set.range_nonempty (StackPoints.ofScheme u)
    exact ⟨x,_,⟨x,hx,rfl⟩,rfl⟩
  · intro p q hp
    simp only [Set.mem_preimage, hp]
  · exact descend_chart_frame Q (M a) y s hn hc _ _
      (chart_frame_cover Y Q k hs V C hV U u hu T hT)

end HodgeAtoms.Stack
