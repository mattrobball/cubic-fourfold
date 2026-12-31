module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.Concepts.piecewise_bf_overlap.api
import HodgeAtoms.Nodes.Concepts.piecewise_bf_overlap_theories
import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing
import HodgeAtoms.Nodes.Concepts.piecewise_bf_local_agreement
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

/-- Independence of the piecewise proper-pushforward Behrend–Fantechi virtual class from the choice
of finite clopen partition, globally presented relative perfect obstruction theory within its
derived isomorphism class, and pulled-back piece presentations, over an arbitrary field `K`. -/
@[blueprint "piecewise_behrend_fantechi_class_independence"]
theorem piecewiseBehrendFantechiClass_independence
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : DM X) (hB : SmoothAlgebraicStackOfDimension B b) (pOver : StackOver.Hom X B)
    (pot₁ pot₂ : RelativePerfectObstructionTheory pOver.left hX.1 hB.1)
    (hPres : pot₁.presentation = pot₂.presentation)
    (e : DerivedCategory.Q.obj pot₁.resolution ≅ DerivedCategory.Q.obj pot₂.resolution)
    (hComm : e.hom ≫ pot₂.morphism = pot₁.morphism ≫
      eqToHom (congrArg (fun P => P.cotangentObject hX.1 hB.1) hPres))
    {κ₁ : Type} [Fintype κ₁]
    (part₁ : ConePresentationPartition X κ₁)
    (hP₁ : ∀ i : κ₁, DM ((part₁.piece i).toStackOver X))
    (hPr₁ : ∀ i : κ₁, IsProperMorphismDMStacks (hP₁ i) hX ((part₁.piece i).inclusionOver X))
    (r₁ r₀ : κ₁ → ℕ)
    (potPiece₁ : ∀ i : κ₁,
      RelativePerfectObstructionTheory
        (((part₁.piece i).inclusionOver X).left.vcomp pOver.left) (hP₁ i).1 hB.1)
    (hCone₁ : ∀ i : κ₁,
      BehrendFantechiConeWitness (E := potPiece₁ i) (hP₁ i) hB
        (StackOver.Hom.mk' (((part₁.piece i).inclusionOver X).left.vcomp pOver.left) (fun T x =>
          (StackOver.Hom.str_app pOver T _).trans
            (StackOver.Hom.str_app ((part₁.piece i).inclusionOver X) T x)))
        (r₁ i) (r₀ i))
    (hPull₁ : ∀ i : κ₁,
      Nonempty (pot₁.Pullback (potPiece₁ i)
        ((part₁.piece i).inclusionOver X).left (𝟙 B.X)
        (Bicategory.rightUnitor (((part₁.piece i).inclusionOver X).left ≫ pOver.left :
          ((part₁.piece i).toStackOver X).X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)).symm))
    {κ₂ : Type} [Fintype κ₂]
    (part₂ : ConePresentationPartition X κ₂)
    (hP₂ : ∀ j : κ₂, DM ((part₂.piece j).toStackOver X))
    (hPr₂ : ∀ j : κ₂, IsProperMorphismDMStacks (hP₂ j) hX ((part₂.piece j).inclusionOver X))
    (s₁ s₀ : κ₂ → ℕ)
    (potPiece₂ : ∀ j : κ₂,
      RelativePerfectObstructionTheory
        (((part₂.piece j).inclusionOver X).left.vcomp pOver.left) (hP₂ j).1 hB.1)
    (hCone₂ : ∀ j : κ₂,
      BehrendFantechiConeWitness (E := potPiece₂ j) (hP₂ j) hB
        (StackOver.Hom.mk' (((part₂.piece j).inclusionOver X).left.vcomp pOver.left) (fun T x =>
          (StackOver.Hom.str_app pOver T _).trans
            (StackOver.Hom.str_app ((part₂.piece j).inclusionOver X) T x)))
        (s₁ j) (s₀ j))
    (hPull₂ : ∀ j : κ₂,
      Nonempty (pot₂.Pullback (potPiece₂ j)
        ((part₂.piece j).inclusionOver X).left (𝟙 B.X)
        (Bicategory.rightUnitor (((part₂.piece j).inclusionOver X).left ≫ pOver.left :
          ((part₂.piece j).toStackOver X).X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)).symm))
    (k : ℤ) :
    (∑ i : κ₁,
      chowProperPushforward K k (hP₁ i) hX ((part₁.piece i).inclusionOver X) (hPr₁ i)
        (if hk : b + (r₀ i : ℤ) - (r₁ i : ℤ) = k then
          cast (congrArg (rationalChowGroup ((part₁.piece i).toStackOver X).X) hk)
            (behrendFantechiVirtualClass (hP₁ i) hB
              (StackOver.Hom.mk' (((part₁.piece i).inclusionOver X).left.vcomp pOver.left)
                (fun T x => (StackOver.Hom.str_app pOver T _).trans
                  (StackOver.Hom.str_app ((part₁.piece i).inclusionOver X) T x)))
              (potPiece₁ i) (hCone₁ i))
        else 0)) =
    (∑ j : κ₂,
      chowProperPushforward K k (hP₂ j) hX ((part₂.piece j).inclusionOver X) (hPr₂ j)
        (if hk : b + (s₀ j : ℤ) - (s₁ j : ℤ) = k then
          cast (congrArg (rationalChowGroup ((part₂.piece j).toStackOver X).X) hk)
            (behrendFantechiVirtualClass (hP₂ j) hB
              (StackOver.Hom.mk' (((part₂.piece j).inclusionOver X).left.vcomp pOver.left)
                (fun T x => (StackOver.Hom.str_app pOver T _).trans
                  (StackOver.Hom.str_app ((part₂.piece j).inclusionOver X) T x)))
              (potPiece₂ j) (hCone₂ j))
        else 0)) := by
  classical
  refine sum_push_eq_of_overlap_agree hX part₁ part₂ hP₁ hPr₁ hP₂ hPr₂ k _ _ ?_
  intro i j r hsq hr
  obtain ⟨σ, -⟩ := hsq.exists_lift_isEquivalence
  let kW := ((overlapPartition part₁ part₂ i).piece j).inclusionOver ((part₁.piece i).toStackOver X)
  let p₁ : StackOver.Hom ((part₁.piece i).toStackOver X) B :=
    StackOver.Hom.mk' (((part₁.piece i).inclusionOver X).left.vcomp pOver.left) (fun T x =>
      (StackOver.Hom.str_app pOver T _).trans
        (StackOver.Hom.str_app ((part₁.piece i).inclusionOver X) T x))
  let p₂ : StackOver.Hom ((part₂.piece j).toStackOver X) B :=
    StackOver.Hom.mk' (((part₂.piece j).inclusionOver X).left.vcomp pOver.left) (fun T x =>
      (StackOver.Hom.str_app pOver T _).trans
        (StackOver.Hom.str_app ((part₂.piece j).inclusionOver X) T x))
  let pW : StackOver.Hom (((overlapPartition part₁ part₂ i).piece j).toStackOver
      ((part₁.piece i).toStackOver X)) B :=
    StackOver.Hom.mk' (kW.left.vcomp (((part₁.piece i).inclusionOver X).left.vcomp pOver.left))
      (fun T x => (StackOver.Hom.str_app p₁ T _).trans (StackOver.Hom.str_app kW T x))
  exact restricted_bf_classes_agree (overlapPartition_DM part₁ part₂ hP₁ i j) hB (hP₁ i) (hP₂ j)
    kW ((overlapPartition part₁ part₂ i).isOpen j) r hr p₁ p₂ (potPiece₁ i) (potPiece₂ j)
    (hCone₁ i) (hCone₂ j) pW
    (overlapCellLeft (𝓑 := SchPseudofunctor.{0}) kW.left ((part₁.piece i).inclusionOver X).left
      pOver.left)
    (overlapCellRight (𝓑 := SchPseudofunctor.{0}) σ pOver.left)
    (fun EU FU hEU hFU => overlap_theories_compare hX.1 hB.1
      (overlapPartition_DM part₁ part₂ hP₁ i j).1 (hP₁ i).1 (hP₂ j).1 pOver.left pot₁ pot₂
      hPres e hComm ((part₁.piece i).inclusionOver X).left ((part₂.piece j).inclusionOver X).left
      (potPiece₁ i) (potPiece₂ j) (hPull₁ i) (hPull₂ j) kW.left r.left σ EU FU hEU hFU) k


end HodgeAtoms.Stack
