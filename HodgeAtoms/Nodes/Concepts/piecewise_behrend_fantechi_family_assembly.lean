module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.piecewise_behrend_fantechi_class_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_negative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.RingTheory.LocalRing.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

set_option cleanup.letToHave false in
/-- Assembly of the presentation-independent rational Chow degree family `z` in degree
`D = relRank + b` from a realizing relative perfect obstruction theory and a finite clopen
partition of constant virtual relative rank `relRank` on nonempty pieces, over any field `K`. -/
@[blueprint "piecewise_behrend_fantechi_family_assembly"]
theorem piecewiseBehrendFantechiFamily_assembly
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : DM X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackInGroupoids.Hom X.X B.X)
    (pOver : StackOver.Hom X B) (hpOver : pOver.left = p)
    (I : RelativeDmCotangentPresentation p)
    (E : DerivedCategory (DifferentialStackModules X.X))
    (φ : E ⟶ I.cotangentObject hX.1 hB.1)
    (relRank : ℤ)
    (pot₀ : RelativePerfectObstructionTheory p hX.1 hB.1)
    (hPres₀ : pot₀.presentation = I)
    (eE₀ : DerivedCategory.Q.obj pot₀.resolution ≅ E)
    (hComm₀ : eE₀.hom ≫ φ = pot₀.morphism ≫
      eqToHom (congrArg (fun P => P.cotangentObject hX.1 hB.1) hPres₀))
    {ι : Type} [Fintype ι]
    (partition : ConePresentationPartition X ι)
    (hPiece : ∀ i : ι, DM ((partition.piece i).toStackOver X))
    (hProper : ∀ i : ι, IsProperMorphismDMStacks (hPiece i) hX ((partition.piece i).inclusionOver X))
    (r₁₀ r₀₀ : ι → ℕ)
    (potPiece₀ : ∀ i : ι,
      RelativePerfectObstructionTheory
        (((partition.piece i).inclusionOver X).left.vcomp p) (hPiece i).1 hB.1)
    (hCone₀ : ∀ i : ι,
      BehrendFantechiConeWitness (E := potPiece₀ i) (hPiece i) hB
        (StackOver.Hom.mk' (((partition.piece i).inclusionOver X).left.vcomp p) (fun T x => by
          change B.str ((p.app (.mk (op T))).toFunctor.obj
            ((((partition.piece i).inclusionOver X).left.app (.mk (op T))).toFunctor.obj x)) = _
          rw [← hpOver]
          exact (StackOver.Hom.str_app pOver T _).trans
            (StackOver.Hom.str_app ((partition.piece i).inclusionOver X) T x)))
        (r₁₀ i) (r₀₀ i))
    (hSpec₀ : ∀ i : ι,
      Nonempty (pot₀.Pullback (potPiece₀ i)
        ((partition.piece i).inclusionOver X).left (𝟙 B.X)
        (Bicategory.rightUnitor (((partition.piece i).inclusionOver X).left ≫ p :
          ((partition.piece i).toStackOver X).X.toSchPseudofunctor ⟶
            B.X.toSchPseudofunctor)).symm) ∧
      (Nonempty (GeometricPoint ((partition.piece i).toStackOver X).X) →
        (r₀₀ i : ℤ) - (r₁₀ i : ℤ) = relRank)) :
    let D : ℤ := relRank + b
    let IsPOT (pot : RelativePerfectObstructionTheory p hX.1 hB.1) : Prop :=
      ∃ (hPres : pot.presentation = I)
        (eE : DerivedCategory.Q.obj pot.resolution ≅ E),
        eE.hom ≫ φ = pot.morphism ≫
          eqToHom (congrArg (fun P => P.cotangentObject hX.1 hB.1) hPres)
    let pieceMap {κ : Type} (part : ConePresentationPartition X κ) (i : κ) :
        StackOver.Hom ((part.piece i).toStackOver X) B :=
      StackOver.Hom.mk' (((part.piece i).inclusionOver X).left.vcomp p) (fun T x => by
        change B.str ((p.app (.mk (op T))).toFunctor.obj
          ((((part.piece i).inclusionOver X).left.app (.mk (op T))).toFunctor.obj x)) = _
        rw [← hpOver]
        exact (StackOver.Hom.str_app pOver T _).trans
          (StackOver.Hom.str_app ((part.piece i).inclusionOver X) T x))
    let pieceSquare {κ : Type} (part : ConePresentationPartition X κ) (i : κ) :
        ((((part.piece i).inclusionOver X).left ≫ p :
          ((part.piece i).toStackOver X).X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)) ≅
        (pieceMap part i).left ≫ (𝟙 B.X : StackInGroupoids.Hom B.X B.X) :=
      (Bicategory.rightUnitor (((part.piece i).inclusionOver X).left ≫ p :
        ((part.piece i).toStackOver X).X.toSchPseudofunctor ⟶
          B.X.toSchPseudofunctor)).symm
    let pieceVirtualClass
        {κ : Type} [Fintype κ]
        (part : ConePresentationPartition X κ)
        (hP : ∀ i : κ, DM ((part.piece i).toStackOver X))
        (hPr : ∀ i : κ, IsProperMorphismDMStacks (hP i) hX ((part.piece i).inclusionOver X))
        (r₁ r₀ : κ → ℕ)
        (potPiece : ∀ i : κ,
          RelativePerfectObstructionTheory (pieceMap part i).left (hP i).1 hB.1)
        (hCone : ∀ i : κ,
          BehrendFantechiConeWitness (E := potPiece i) (hP i) hB (pieceMap part i) (r₁ i) (r₀ i))
        (k : ℤ) : rationalChowGroup X.X k :=
      ∑ i : κ,
        chowProperPushforward K k (hP i) hX
          ((part.piece i).inclusionOver X) (hPr i)
          (if hk : b + (r₀ i : ℤ) - (r₁ i : ℤ) = k then
            cast (congrArg (rationalChowGroup ((part.piece i).toStackOver X).X) hk)
              (behrendFantechiVirtualClass (hP i) hB
                (pieceMap part i) (potPiece i) (hCone i))
          else 0)
    ∃ z : RationalChowDegreeFamily X.X,
      (∀ (κ : Type) [Fintype κ]
        (part : ConePresentationPartition X κ)
        (hP : ∀ i : κ, DM ((part.piece i).toStackOver X))
        (hPr : ∀ i : κ, IsProperMorphismDMStacks (hP i) hX ((part.piece i).inclusionOver X))
        (pot : RelativePerfectObstructionTheory p hX.1 hB.1)
        (_hpot : IsPOT pot)
        (r₁ r₀ : κ → ℕ)
        (potPiece : ∀ i : κ,
          RelativePerfectObstructionTheory (pieceMap part i).left (hP i).1 hB.1)
        (hCone : ∀ i : κ,
          BehrendFantechiConeWitness (E := potPiece i) (hP i) hB (pieceMap part i) (r₁ i) (r₀ i))
        (_hPull : ∀ i : κ,
          Nonempty (pot.Pullback (potPiece i)
            ((part.piece i).inclusionOver X).left (𝟙 B.X)
            (pieceSquare part i)))
        (k : ℤ),
        z k = pieceVirtualClass part hP hPr r₁ r₀ potPiece hCone k) ∧
      (∀ k : ℤ, k ≠ D → z k = 0) ∧
      (D < 0 → Subsingleton (rationalChowGroup X.X D) ∧ z D = 0) ∧
      ((∀ (T : Scheme) (_t : StackInGroupoids.Hom (schemeStack T) X.X), IsEmpty T) →
        ∀ k : ℤ, z k = 0) := by
  cases hpOver
  let D : ℤ := relRank + b
  let pieceMap₀ (i : ι) : StackOver.Hom ((partition.piece i).toStackOver X) B :=
    StackOver.Hom.mk' (((partition.piece i).inclusionOver X).left.vcomp pOver.left) (fun T x =>
      (StackOver.Hom.str_app pOver T _).trans
        (StackOver.Hom.str_app ((partition.piece i).inclusionOver X) T x))
  let pieceClass₀ (k : ℤ) : rationalChowGroup X.X k :=
    ∑ i : ι,
      chowProperPushforward K k (hPiece i) hX
        ((partition.piece i).inclusionOver X) (hProper i)
        (if hk : b + (r₀₀ i : ℤ) - (r₁₀ i : ℤ) = k then
          cast (congrArg (rationalChowGroup ((partition.piece i).toStackOver X).X) hk)
            (behrendFantechiVirtualClass (hPiece i) hB
              (pieceMap₀ i) (potPiece₀ i) (hCone₀ i))
        else 0)
  have hPieceZeroNe : ∀ k : ℤ, k ≠ D → pieceClass₀ k = 0 := by
    intro k hk
    refine Finset.sum_eq_zero (fun i _ => ?_)
    by_cases hNe : Nonempty (GeometricPoint ((partition.piece i).toStackOver X).X)
    · have hRank := (hSpec₀ i).2 hNe
      have hNeq : b + (r₀₀ i : ℤ) - (r₁₀ i : ℤ) ≠ k := by
        intro heq
        apply hk
        linarith
      simp [hNeq]
    · have : IsEmpty (StackPoints ((partition.piece i).toStackOver X).X) :=
        stackPoints_isEmpty_of_not_nonempty_geometricPoint _ hNe
      have : Subsingleton (rationalChowGroup ((partition.piece i).toStackOver X).X k) :=
        rationalChowGroup_subsingleton_of_isEmpty _ k
      have hZero :
          (if hk : b + (r₀₀ i : ℤ) - (r₁₀ i : ℤ) = k then
            cast (congrArg (rationalChowGroup ((partition.piece i).toStackOver X).X) hk)
              (behrendFantechiVirtualClass (hPiece i) hB
                (pieceMap₀ i) (potPiece₀ i) (hCone₀ i))
          else 0) = 0 := Subsingleton.elim _ _
      rw [hZero, map_zero]
  let z := RationalChowDegreeFamily.single (X := X.X) D (pieceClass₀ D)
  have hzEq : ∀ k : ℤ, z k = pieceClass₀ k := by
    intro k
    by_cases hk : k = D
    · subst hk
      exact RationalChowDegreeFamily.single_apply_same D (pieceClass₀ D)
    · exact (RationalChowDegreeFamily.single_apply_ne hk (pieceClass₀ D)).trans
        (hPieceZeroNe k hk).symm
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro κ _ part hP hPr pot hpot r₁ r₀ potPiece hCone hPull k
    rw [hzEq k]
    obtain ⟨hPres, eE, hComm⟩ := hpot
    have hPresEq : pot₀.presentation = pot.presentation := hPres₀.trans hPres.symm
    let eIso : DerivedCategory.Q.obj pot₀.resolution ≅ DerivedCategory.Q.obj pot.resolution :=
      eE₀ ≪≫ eE.symm
    have hCommIso : eIso.hom ≫ pot.morphism = pot₀.morphism ≫
        eqToHom (congrArg (fun P => P.cotangentObject hX.1 hB.1) hPresEq) := by
      have hStep : eE.hom ≫ φ ≫
          eqToHom (congrArg (fun P => P.cotangentObject hX.1 hB.1) hPres.symm) = pot.morphism := by
        calc
          eE.hom ≫ φ ≫ eqToHom (congrArg (fun P => P.cotangentObject hX.1 hB.1) hPres.symm)
            = (eE.hom ≫ φ) ≫ eqToHom (congrArg (fun P => P.cotangentObject hX.1 hB.1) hPres.symm) := by
                rw [Category.assoc]
          _ = pot.morphism ≫ eqToHom (congrArg (fun P => P.cotangentObject hX.1 hB.1) hPres) ≫
                eqToHom (congrArg (fun P => P.cotangentObject hX.1 hB.1) hPres.symm) := by
                rw [hComm, Category.assoc]
          _ = pot.morphism := by
                rw [eqToHom_trans, eqToHom_refl, Category.comp_id]
      calc
        eIso.hom ≫ pot.morphism
          = eE₀.hom ≫ eE.inv ≫ (eE.hom ≫ φ ≫
              eqToHom (congrArg (fun P => P.cotangentObject hX.1 hB.1) hPres.symm)) := by
                simp only [eIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, hStep]
        _ = (eE₀.hom ≫ φ) ≫
              eqToHom (congrArg (fun P => P.cotangentObject hX.1 hB.1) hPres.symm) := by
                simp only [Category.assoc, Iso.inv_hom_id_assoc]
        _ = pot₀.morphism ≫ eqToHom (congrArg (fun P => P.cotangentObject hX.1 hB.1) hPres₀) ≫
              eqToHom (congrArg (fun P => P.cotangentObject hX.1 hB.1) hPres.symm) := by
                rw [hComm₀, Category.assoc]
        _ = pot₀.morphism ≫
              eqToHom (congrArg (fun P => P.cotangentObject hX.1 hB.1) hPresEq) := by
                rw [eqToHom_trans]
    exact piecewiseBehrendFantechiClass_independence hX hB pOver pot₀ pot hPresEq eIso
      hCommIso partition hPiece hProper r₁₀ r₀₀ potPiece₀ hCone₀ (fun i => (hSpec₀ i).1)
      part hP hPr r₁ r₀ potPiece hCone hPull k
  · intro k hk
    exact RationalChowDegreeFamily.single_apply_ne hk (pieceClass₀ D)
  · intro hD
    have : Subsingleton (rationalChowGroup X.X D) :=
      rationalChowGroup_subsingleton_of_neg X.X D hD
    exact ⟨inferInstance, Subsingleton.elim _ _⟩
  · intro hEmp k
    have hNoGeom : ¬ Nonempty (GeometricPoint X.X) := by
      rintro ⟨⟨L, pt⟩⟩
      have hEmpSpec : IsEmpty (Spec (CommRingCat.of L)) := hEmp _ pt
      exact hEmpSpec.false (Classical.arbitrary (PrimeSpectrum (CommRingCat.of L)))
    have : IsEmpty (StackPoints X.X) :=
      stackPoints_isEmpty_of_not_nonempty_geometricPoint X.X hNoGeom
    have : Subsingleton (rationalChowGroup X.X k) :=
      rationalChowGroup_subsingleton_of_isEmpty X.X k
    exact Subsingleton.elim _ _

end HodgeAtoms.Stack
