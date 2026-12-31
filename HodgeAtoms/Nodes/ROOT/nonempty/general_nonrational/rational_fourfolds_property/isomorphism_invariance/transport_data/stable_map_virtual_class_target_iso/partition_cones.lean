module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.partition_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.piece_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.piecewise_chow

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- An equivalence compatible with the global obstruction theories
transports a finite cone partition with its restrictions and gives
the pullback formula for their degreewise virtual classes. -/
theorem piecewiseBehrendFantechi_equiv
    {K : Type} [Field K] {M M' B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hM : IsSeparatedDMFiniteType M) (hM' : IsSeparatedDMFiniteType M')
    (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom M B) (g : StackOver.Hom M' M) (hg : g.left.IsFiberwiseEquiv)
    (fg : IsFlatMorphismDMStacks g.left) (dg : IsPureRelativeDimensionDMStacks g.left 0)
    (E : RelativePerfectObstructionTheory p.left hM.1 hB.1)
    (E' : RelativePerfectObstructionTheory (g.left.vcomp p.left) hM'.1 hB.1)
    (hc : E.IsBaseChangeCompatible E' g.left (𝟙 B.X)
      (rightUnitor (g.left ≫ p.left : M'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)).symm)
    {ι : Type} [Fintype ι] (A : ConePresentationPartition M ι)
    (hA : ∀ i, IsSeparatedDMFiniteType ((A.piece i).toStackOver M))
    (hj : ∀ i, IsProperMorphismDMStacks (hA i) hM ((A.piece i).inclusionOver M))
    (r₁ r₀ : ι → ℕ) :
    let X (i : ι) := (A.piece i).toStackOver M
    let j (i : ι) := (A.piece i).inclusionOver M
    let q (i : ι) : StackOver.Hom (X i) B :=
      StackOver.Hom.mk' ((j i).left.vcomp p.left) (fun T x =>
        (StackOver.Hom.str_app p T _).trans (StackOver.Hom.str_app (j i) T x))
    let d (i : ι) : ℤ := b + (r₀ i : ℤ) - r₁ i
    ∀ (F : ∀ i, RelativePerfectObstructionTheory (q i).left (hA i).1 hB.1)
      (w : ∀ i, BehrendFantechiConeWitness (E := F i) (hA i) hB (q i) (r₁ i) (r₀ i)),
      (∀ i, Nonempty (E.Pullback (F i) (j i).left (𝟙 B.X)
        (rightUnitor ((j i).left ≫ p.left : (X i).X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)).symm)) →
      ∃ (A' : ConePresentationPartition M' ι)
        (hA' : ∀ i, IsSeparatedDMFiniteType ((A'.piece i).toStackOver M'))
        (hj' : ∀ i, IsProperMorphismDMStacks (hA' i) hM' ((A'.piece i).inclusionOver M')),
        let X' (i : ι) := (A'.piece i).toStackOver M'
        let j' (i : ι) := (A'.piece i).inclusionOver M'
        let q' (i : ι) : StackOver.Hom (X' i) B :=
          StackOver.Hom.mk' ((j' i).left.vcomp (g.left.vcomp p.left)) (fun T x =>
            (StackOver.Hom.str_app p T _).trans ((StackOver.Hom.str_app g T _).trans
              (StackOver.Hom.str_app (j' i) T x)))
        ∃ (F' : ∀ i, RelativePerfectObstructionTheory (q' i).left (hA' i).1 hB.1)
          (w' : ∀ i, BehrendFantechiConeWitness (E := F' i) (hA' i) hB (q' i) (r₁ i) (r₀ i)),
          (∀ i, Nonempty (E'.Pullback (F' i) (j' i).left (𝟙 B.X)
            (rightUnitor ((j' i).left ≫ g.left ≫ p.left :
              (X' i).X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)).symm)) ∧
          ∀ k : ℤ, rationalChowReindex (X := M'.X) (Int.add_zero k)
            (rationalChowFlatPullback hM' hM g fg 0 dg k
              (∑ i, chowProperPushforward K k (hA i) hM (j i) (hj i)
                (if hk : d i = k then cast (congrArg (rationalChowGroup (X i).X) hk)
                  (behrendFantechiVirtualClass (hA i) hB (q i) (F i) (w i)) else 0))) =
            ∑ i, chowProperPushforward K k (hA' i) hM' (j' i) (hj' i)
              (if hk : d i = k then cast (congrArg (rationalChowGroup (X' i).X) hk)
                (behrendFantechiVirtualClass (hA' i) hB (q' i) (F' i) (w' i)) else 0) := by
  classical
  intro X j q d F w hF
  obtain ⟨A', hA', hj', r, hr⟩ := conePartition_equiv hM' g hg A hA
  refine ⟨A', hA', hj', ?_⟩
  intro X' j' q'
  let σ := fun i => (hr i).2.2.2.some
  have hpiece := fun i => conePiece_equiv hM hM' (hA i) (hA' i) hB p g (j i) (j' i) (r i)
    (σ i) (A'.isOpen i) (hr i).1 (hr i).2.1 (hr i).2.2.1 E E' hc (F i) (hF i) (w i)
  choose F' w' hp using hpiece
  refine ⟨F', w', fun i => (hp i).1, ?_⟩
  exact piecewiseChowPullback hM hM' g hg fg dg X X' hA hA' j j' hj hj' r
    (fun i => (hr i).1) (fun i => (hr i).2.1) (fun i => (hr i).2.2.1)
    (fun i => (hr i).2.2.2) d
    (fun i => behrendFantechiVirtualClass (hA i) hB (q i) (F i) (w i))
    (fun i => behrendFantechiVirtualClass (hA' i) hB (q' i) (F' i) (w' i))
    (fun i => (hp i).2)

end HodgeAtoms.Stack
