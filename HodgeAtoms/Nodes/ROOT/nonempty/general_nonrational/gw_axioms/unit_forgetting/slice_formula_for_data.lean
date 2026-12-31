module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_cone_partition_and_rank
import HodgeAtoms.Nodes.Concepts.piecewise_behrend_fantechi_family_assembly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_vfc_point_case
import HodgeAtoms.Blueprint.Attr
import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.CategoryTheory.Limits.SmallComplete
import Mathlib.Data.DFinsupp.FiniteInfinite
import Mathlib.Data.DFinsupp.Multiset
import Mathlib.Data.Nat.Upto
import Mathlib.RingTheory.Ideal.NatInt
public import Mathlib.SetTheory.Cardinal.Free

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] smallEtaleHasDerivedCategory

set_option synthInstance.maxSize 512
set_option quotPrecheck false

local notation "BaseC" => Spec (CommRingCat.of ℂ)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option cleanup.letToHave false in
/-- The cone-partition conclusions of `stableMapConePartitionAndRank` specialized at a fixed
`StableMapRelativePOTData` `data`, conjoined with a rational Chow degree family `z` satisfying
`IsVirtualFundamentalClassOnSlice` and agreeing with the piecewise Behrend--Fantechi virtual
class for every finite clopen partition, pulled-back relative perfect obstruction theories and
marked cone witnesses. -/
@[blueprint "slice_formula_for_data"]
theorem sliceFormulaForData
    (Y : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (moduli : StackOver BaseC)
    (hModuliEq : moduli = stableMapDMRealization Y n β)
    {B C U : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom moduli.X B)
    (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U moduli.X)
    (ρ : StackInGroupoids.Hom U C)
    (eComm : Cell(U, B; π.vcomp p, ρ.vcomp q))
    (isTargetLift : StackInGroupoids.Hom C (schemeStack BaseC) →
      StackInGroupoids.Hom U (schemeStack Y.scheme) → Prop)
    (hSquareEq : ∃ (p₀ : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B),
      HEq p p₀ ∧
      U = twoFibreProductStack p₀ q ∧
      HEq π (TauCeti.Stack.twoFiberProduct.fst p₀ q) ∧
      HEq ρ (TauCeti.Stack.twoFiberProduct.snd p₀ q) ∧
      HEq eComm (twoFibreProductComm p₀ q) ∧
      HEq isTargetLift (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p₀ q h F))
    (data : StableMapRelativePOTData Y.structureMap ((n : ℤ) - 3) moduli p q π ρ eComm
      isTargetLift) :
    let S : Scheme := BaseC
    let relRank : ℤ := (d : ℤ) + (HodgeAtoms.tangentFirstChernClass Y.over d).2.2 β
    let M := moduli.X
    let hM_sep : IsSeparatedDMFiniteType moduli := ⟨data.hM, data.hSep, data.hFT⟩
    let Bover : StackOver S := ⟨B, data.b⟩
    let baseDim : ℤ := (n : ℤ) - 3
    let pieceMap {κ : Type} (part : ConePresentationPartition moduli κ) (i : κ) :
        StackOver.Hom ((part.piece i).toStackOver moduli) Bover :=
      StackOver.Hom.mk' (((part.piece i).inclusionOver moduli).left.vcomp p) (fun T x =>
        (congrArg (fun f : StackInGroupoids.Hom M B =>
          (⟨B, data.b⟩ : StackOver S).str ((f.app (.mk (op T))).toFunctor.obj
            ((((part.piece i).inclusionOver moduli).left.app (.mk (op T))).toFunctor.obj x)))
          data.hpOver.symm).trans
        ((StackOver.Hom.str_app data.pOver T _).trans
          (StackOver.Hom.str_app ((part.piece i).inclusionOver moduli) T x)))
    let pieceSquare {κ : Type} (part : ConePresentationPartition moduli κ) (i : κ) :
        ((((part.piece i).inclusionOver moduli).left ≫ p :
          ((part.piece i).toStackOver moduli).X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)) ≅
        (pieceMap part i).left ≫ (𝟙 B : StackInGroupoids.Hom B B) :=
      (Bicategory.rightUnitor (((part.piece i).inclusionOver moduli).left ≫ p :
        ((part.piece i).toStackOver moduli).X.toSchPseudofunctor ⟶
          B.toSchPseudofunctor)).symm
    let pieceVirtualClass
        {κ : Type} [Fintype κ]
        (part : ConePresentationPartition moduli κ)
        (hP : ∀ i : κ, IsSeparatedDMFiniteType ((part.piece i).toStackOver moduli))
        (hPr : ∀ i : κ,
          IsProperMorphismDMStacks (hP i) hM_sep ((part.piece i).inclusionOver moduli))
        (r₁ r₀ : κ → ℕ)
        (potPiece : ∀ i : κ,
          RelativePerfectObstructionTheory (pieceMap part i).left (hP i).1 data.hB_dim.1)
        (hCone : ∀ i : κ,
          BehrendFantechiConeWitness (E := potPiece i) (hP i) data.hB_dim (pieceMap part i) (r₁ i) (r₀ i))
        (k : ℤ) : rationalChowGroup M k :=
      ∑ i : κ,
        chowProperPushforward ℂ k (hP i) hM_sep
          ((part.piece i).inclusionOver moduli) (hPr i)
          (if hk : baseDim + (r₀ i : ℤ) - (r₁ i : ℤ) = k then
            cast (congrArg (rationalChowGroup ((part.piece i).toStackOver moduli).X) hk)
              (behrendFantechiVirtualClass (hP i) data.hB_dim
                (pieceMap part i) (potPiece i) (hCone i))
          else 0)
    (∃ (ι : Type) (_hFin : Fintype ι)
        (partition : ConePresentationPartition moduli ι)
        (hPiece : ∀ i : ι,
          IsSeparatedDMFiniteType ((partition.piece i).toStackOver moduli))
        (hProper : ∀ i : ι,
          IsProperMorphismDMStacks (hPiece i) hM_sep
            ((partition.piece i).inclusionOver moduli)),
        let pot := data.pot;
        ∃ (r₁ r₀ : ι → ℕ)
          (potPiece : ∀ i : ι,
            RelativePerfectObstructionTheory (pieceMap partition i).left (hPiece i).1 data.hB_dim.1)
          (hCone : ∀ i : ι,
            BehrendFantechiConeWitness (E := potPiece i) (hPiece i) data.hB_dim (pieceMap partition i) (r₁ i) (r₀ i)),
          ∀ i : ι,
            Nonempty (pot.Pullback (potPiece i)
              ((partition.piece i).inclusionOver moduli).left (𝟙 B)
              (pieceSquare partition i)) ∧
            (Nonempty (GeometricPoint ((partition.piece i).toStackOver moduli).X) →
              (r₀ i : ℤ) - (r₁ i : ℤ) = relRank)) ∧
      ∃ z : RationalChowDegreeFamily moduli.X,
        IsVirtualFundamentalClassOnSlice Y d n β moduli p q π ρ eComm isTargetLift z ∧
        (∀ (κ : Type) [Fintype κ]
          (part : ConePresentationPartition moduli κ)
          (hP : ∀ i : κ, IsSeparatedDMFiniteType ((part.piece i).toStackOver moduli))
          (hPr : ∀ i : κ,
            IsProperMorphismDMStacks (hP i) hM_sep ((part.piece i).inclusionOver moduli))
          (r₁ r₀ : κ → ℕ)
          (potPiece : ∀ i : κ,
            RelativePerfectObstructionTheory (pieceMap part i).left (hP i).1 data.hB_dim.1)
          (hCone : ∀ i : κ,
            BehrendFantechiConeWitness (E := potPiece i) (hP i) data.hB_dim (pieceMap part i) (r₁ i) (r₀ i))
          (_hPull : ∀ i : κ,
            Nonempty (data.pot.Pullback (potPiece i)
              ((part.piece i).inclusionOver moduli).left (𝟙 B)
              (pieceSquare part i)))
          (k : ℤ),
          z k = pieceVirtualClass part hP hPr r₁ r₀ potPiece hCone k) := by
  let S : Scheme := BaseC
  let relRank : ℤ := (d : ℤ) + (HodgeAtoms.tangentFirstChernClass Y.over d).2.2 β
  let M := moduli.X
  let hM_sep : IsSeparatedDMFiniteType moduli := ⟨data.hM, data.hSep, data.hFT⟩
  let Bover : StackOver S := ⟨B, data.b⟩
  let baseDim : ℤ := (n : ℤ) - 3
  let pieceMap {κ : Type} (part : ConePresentationPartition moduli κ) (i : κ) :
      StackOver.Hom ((part.piece i).toStackOver moduli) Bover :=
    StackOver.Hom.mk' (((part.piece i).inclusionOver moduli).left.vcomp p) (fun T x =>
      (congrArg (fun f : StackInGroupoids.Hom M B =>
        (⟨B, data.b⟩ : StackOver S).str ((f.app (.mk (op T))).toFunctor.obj
          ((((part.piece i).inclusionOver moduli).left.app (.mk (op T))).toFunctor.obj x)))
        data.hpOver.symm).trans
      ((StackOver.Hom.str_app data.pOver T _).trans
        (StackOver.Hom.str_app ((part.piece i).inclusionOver moduli) T x)))
  let pieceSquare {κ : Type} (part : ConePresentationPartition moduli κ) (i : κ) :
      ((((part.piece i).inclusionOver moduli).left ≫ p :
        ((part.piece i).toStackOver moduli).X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)) ≅
      (pieceMap part i).left ≫ (𝟙 B : StackInGroupoids.Hom B B) :=
    (Bicategory.rightUnitor (((part.piece i).inclusionOver moduli).left ≫ p :
      ((part.piece i).toStackOver moduli).X.toSchPseudofunctor ⟶
        B.toSchPseudofunctor)).symm
  let pieceVirtualClass
      {κ : Type} [Fintype κ]
      (part : ConePresentationPartition moduli κ)
      (hP : ∀ i : κ, IsSeparatedDMFiniteType ((part.piece i).toStackOver moduli))
      (hPr : ∀ i : κ,
        IsProperMorphismDMStacks (hP i) hM_sep ((part.piece i).inclusionOver moduli))
      (r₁ r₀ : κ → ℕ)
      (potPiece : ∀ i : κ,
        RelativePerfectObstructionTheory (pieceMap part i).left (hP i).1 data.hB_dim.1)
      (hCone : ∀ i : κ,
        BehrendFantechiConeWitness (E := potPiece i) (hP i) data.hB_dim (pieceMap part i) (r₁ i) (r₀ i))
      (k : ℤ) : rationalChowGroup M k :=
    ∑ i : κ,
      chowProperPushforward ℂ k (hP i) hM_sep
        ((part.piece i).inclusionOver moduli) (hPr i)
        (if hk : baseDim + (r₀ i : ℤ) - (r₁ i : ℤ) = k then
          cast (congrArg (rationalChowGroup ((part.piece i).toStackOver moduli).X) hk)
            (behrendFantechiVirtualClass (hP i) data.hB_dim
              (pieceMap part i) (potPiece i) (hCone i))
        else 0)
  obtain ⟨hLift, hV⟩ := data.valid
  obtain ⟨hCellC, hV⟩ := hV
  obtain ⟨hCellM, hV⟩ := hV
  obtain ⟨hNorm, hV⟩ := hV
  obtain ⟨hTraceComp, hV⟩ := hV
  obtain ⟨hDesc, hV⟩ := hV
  obtain ⟨hEiso, hV⟩ := hV
  obtain ⟨hPerf, hV⟩ := hV
  obtain ⟨hbc, hV⟩ := hV
  obtain ⟨hproj, hV⟩ := hV
  obtain ⟨hPres, hV⟩ := hV
  obtain ⟨eE, hComm⟩ := hV
  obtain ⟨ι, hFin, partition, hPiece, hProper, hForAllPOT⟩ :=
    stableMapConePartitionAndRank Y d n β moduli hModuliEq p q π ρ eComm isTargetLift
      hSquareEq data hbc hproj
  let _ : Fintype ι := hFin
  obtain ⟨r₁₀, r₀₀, potPiece₀, hCone₀, hSpec₀⟩ :=
    hForAllPOT data.pot ⟨hPres, eE, hComm⟩
  obtain ⟨z, hZ⟩ :=
    piecewiseBehrendFantechiFamily_assembly ⟨data.hM, data.hSep, data.hFT⟩ data.hB_dim
      p data.pOver data.hpOver _ _ _
      ((d : ℤ) + (HodgeAtoms.tangentFirstChernClass Y.over d).2.2 β)
      data.pot hPres eE hComm partition hPiece hProper r₁₀ r₀₀ potPiece₀ hCone₀ hSpec₀
  obtain ⟨hzIndep, hZ⟩ := hZ
  obtain ⟨hzOut, hZ⟩ := hZ
  obtain ⟨hzNeg, hzEmp⟩ := hZ
  have hSlice : IsVirtualFundamentalClassOnSlice Y d n β moduli p q π ρ eComm isTargetLift z := by
    refine ⟨data.hM, data.hSep, data.hFT, data.hU, data.hB, data.hC, data.h, data.b, data.F,
      data.eF, data.hp, data.hρ, data.tr, data.system, data.hc, data.hB_dim, data.pOver,
      data.hpOver, hLift, hCellC, hCellM, hNorm, hTraceComp, hDesc,
      hEiso, hPerf, data.a, data.a', data.aS, hbc, hproj,
      ⟨data.pot, hPres, eE, hComm⟩,
      ι, hFin, partition, hPiece, hProper, hForAllPOT, hzIndep, hzOut, hzNeg, hzEmp,
      fun hYiso hn3 hβ0 => ?_⟩
    let hPt := stableMapVfcPointCase Y n β hYiso hn3 hβ0
      moduli hModuliEq p q π ρ eComm isTargetLift hSquareEq data
      partition hPiece hProper r₁₀ r₀₀ potPiece₀ hCone₀ (fun i => (hSpec₀ i).1)
    let hzEq := hzIndep ι partition hPiece hProper data.pot ⟨hPres, eE, hComm⟩
      r₁₀ r₀₀ potPiece₀ hCone₀ (fun i => (hSpec₀ i).1)
    exact ⟨hPt.1, hPt.2.1, (hzEq 0).symm ▸ hPt.2.2.1, fun k hk => (hzEq k).trans (hPt.2.2.2 k hk)⟩
  have hRule : ∀ (κ : Type) [Fintype κ]
      (part : ConePresentationPartition moduli κ)
      (hP : ∀ i : κ, IsSeparatedDMFiniteType ((part.piece i).toStackOver moduli))
      (hPr : ∀ i : κ,
        IsProperMorphismDMStacks (hP i) hM_sep ((part.piece i).inclusionOver moduli))
      (r₁ r₀ : κ → ℕ)
      (potPiece : ∀ i : κ,
        RelativePerfectObstructionTheory (pieceMap part i).left (hP i).1 data.hB_dim.1)
      (hCone : ∀ i : κ,
        BehrendFantechiConeWitness (E := potPiece i) (hP i) data.hB_dim (pieceMap part i) (r₁ i) (r₀ i))
      (_hPull : ∀ i : κ,
        Nonempty (data.pot.Pullback (potPiece i)
          ((part.piece i).inclusionOver moduli).left (𝟙 B)
          (pieceSquare part i)))
      (k : ℤ),
      z k = pieceVirtualClass part hP hPr r₁ r₀ potPiece hCone k := by
    intro κ _ part hP hPr r₁ r₀ potPiece hCone _hPull k
    exact hzIndep κ part hP hPr data.pot ⟨hPres, eE, hComm⟩ r₁ r₀ potPiece hCone _hPull k
  refine ⟨?_, ?_⟩
  · refine ⟨ι, hFin, partition, hPiece, hProper, ?_⟩
    exact ⟨r₁₀, r₀₀, potPiece₀, hCone₀, hSpec₀⟩
  · exact ⟨z, hSlice, hRule⟩

end HodgeAtoms.Stack
