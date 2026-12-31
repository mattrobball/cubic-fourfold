module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_trace_on_composite_scheme_tests
public import Mathlib.RingTheory.Henselian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.has_separated_unramified_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

attribute [local instance] _root_.Child1
attribute [local instance] smallEtaleHasDerivedCategory
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison

set_option synthInstance.maxSize 512
set_option quotPrecheck false

local notation "BaseC" => Spec (CommRingCat.of ℂ)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option cleanup.letToHave false in
/-- The slice conditions of the stable-map virtual fundamental class specification, for a given
comparison square and target-lift predicate. Each clopen piece carries a full
`BehrendFantechiConeWitness` (presentation, marked realization of the full obstruction arrow,
and cone hypotheses) for its pulled-back theory, and the class formula quantifies over full
witnesses, not cone hypotheses alone. -/
def IsVirtualFundamentalClassOnSlice
    (Y : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (moduli : StackOver BaseC)
    {B C U : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom moduli.X B)
    (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U moduli.X)
    (ρ : StackInGroupoids.Hom U C)
    (eComm : Cell(U, B; π.vcomp p, ρ.vcomp q))
    (isTargetLift : StackInGroupoids.Hom C (schemeStack BaseC) →
      StackInGroupoids.Hom U (schemeStack Y.scheme) → Prop)
    (z : RationalChowDegreeFamily moduli.X) : Prop :=
  let S : Scheme := BaseC
  let M := moduli.X
  let y := schemeStackMap Y.structureMap
  let relRank : ℤ := (d : ℤ) + (HodgeAtoms.tangentFirstChernClass Y.over d).2.2 β
  let baseDim : ℤ := (n : ℤ) - 3
  let D : ℤ := relRank + baseDim
  ∃ (hM : IsDeligneMumford M)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack moduli)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack moduli)
    (hU : IsDeligneMumford U)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (h : StackInGroupoids.Hom C (schemeStack S))
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom U (schemeStack Y.scheme))
    (eF : Cell(U, schemeStack S; F.vcomp y, ρ.vcomp h))
    (hp : HasSeparatedUnramifiedDiagonal p)
    (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
    (tr : SchemeNodalTraceFamily) (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π)
    (hB_dim : SmoothAlgebraicStackOfDimension (⟨B, b⟩ : StackOver S) baseDim)
    (pOver : StackOver.Hom moduli ⟨B, b⟩)
    (hpOver : (pOver.left : StackInGroupoids.Hom M B) = p),
    let hM_sep : IsSeparatedDMFiniteType moduli := ⟨hM, hSep, hFT⟩
    let Bover : StackOver S := ⟨B, b⟩
    isTargetLift h F ∧
    Nonempty (Cell(C, schemeStack S; q.vcomp b, h)) ∧
    Nonempty (Cell(M, schemeStack S; p.vcomp b, moduli.toBase)) ∧
    IsNormalizedSchemeTraceFamily tr ∧
    nodalTraceOnCompositeSchemeTests π p hU hM hc system ∧
    StableMapObstructionComplexWith Y.structureMap p q π ρ eComm
      hM hU hB hC hρ h F eF system hc
      (fun condition => ∃ a a' aS, condition a a' aS)
      (fun _ I E φ =>
        let IsStableMapPOT (pot : RelativePerfectObstructionTheory p hM hB) : Prop :=
          ∃ (hPres : pot.presentation = I)
            (eE : DerivedCategory.Q.obj pot.resolution ≅ E),
            eE.hom ≫ φ = pot.morphism ≫
              eqToHom (congrArg (fun P => P.cotangentObject hM hB) hPres)
        (∃ pot : RelativePerfectObstructionTheory p hM hB, IsStableMapPOT pot) ∧
        ∃ (ι : Type) (_hFin : Fintype ι)
          (partition : ConePresentationPartition moduli ι)
          (hPiece : ∀ i : ι,
            IsSeparatedDMFiniteType ((partition.piece i).toStackOver moduli))
          (hProper : ∀ i : ι,
            IsProperMorphismDMStacks (hPiece i) hM_sep
              ((partition.piece i).inclusionOver moduli)),
          let pieceMap {κ : Type} (part : ConePresentationPartition moduli κ) (i : κ) :
              StackOver.Hom ((part.piece i).toStackOver moduli) Bover :=
            StackOver.Hom.mk' (((part.piece i).inclusionOver moduli).left.vcomp p) (fun T x => by
              change (⟨B, b⟩ : StackOver S).str ((p.app (.mk (op T))).toFunctor.obj
                ((((part.piece i).inclusionOver moduli).left.app (.mk (op T))).toFunctor.obj x)) = _
              rw [← hpOver]
              exact (StackOver.Hom.str_app pOver T _).trans
                (StackOver.Hom.str_app ((part.piece i).inclusionOver moduli) T x))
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
                RelativePerfectObstructionTheory (pieceMap part i).left (hP i).1 hB_dim.1)
              (hCone : ∀ i : κ,
                BehrendFantechiConeWitness (E := potPiece i) (hP i) hB_dim (pieceMap part i) (r₁ i) (r₀ i))
              (k : ℤ) : rationalChowGroup M k :=
            ∑ i : κ,
              chowProperPushforward ℂ k (hP i) hM_sep
                ((part.piece i).inclusionOver moduli) (hPr i)
                (if hk : baseDim + (r₀ i : ℤ) - (r₁ i : ℤ) = k then
                  cast (congrArg (rationalChowGroup ((part.piece i).toStackOver moduli).X) hk)
                    (behrendFantechiVirtualClass (hP i) hB_dim
                      (pieceMap part i) (potPiece i) (hCone i))
                else 0)
          (∀ pot : RelativePerfectObstructionTheory p hM hB,
            IsStableMapPOT pot →
            ∃ (r₁ r₀ : ι → ℕ)
              (potPiece : ∀ i : ι,
                RelativePerfectObstructionTheory (pieceMap partition i).left (hPiece i).1 hB_dim.1)
              (hCone : ∀ i : ι,
                BehrendFantechiConeWitness (E := potPiece i) (hPiece i) hB_dim (pieceMap partition i) (r₁ i) (r₀ i)),
              ∀ i : ι,
                Nonempty (pot.Pullback (potPiece i)
                  ((partition.piece i).inclusionOver moduli).left (𝟙 B)
                  (pieceSquare partition i)) ∧
                (Nonempty (GeometricPoint ((partition.piece i).toStackOver moduli).X) →
                  (r₀ i : ℤ) - (r₁ i : ℤ) = relRank)) ∧
          (∀ (κ : Type) [Fintype κ]
            (part : ConePresentationPartition moduli κ)
            (hP : ∀ i : κ, IsSeparatedDMFiniteType ((part.piece i).toStackOver moduli))
            (hPr : ∀ i : κ,
              IsProperMorphismDMStacks (hP i) hM_sep ((part.piece i).inclusionOver moduli))
            (pot : RelativePerfectObstructionTheory p hM hB)
            (_hpot : IsStableMapPOT pot)
            (r₁ r₀ : κ → ℕ)
            (potPiece : ∀ i : κ,
              RelativePerfectObstructionTheory (pieceMap part i).left (hP i).1 hB_dim.1)
            (hCone : ∀ i : κ,
              BehrendFantechiConeWitness (E := potPiece i) (hP i) hB_dim (pieceMap part i) (r₁ i) (r₀ i))
            (_hPull : ∀ i : κ,
              Nonempty (pot.Pullback (potPiece i)
                ((part.piece i).inclusionOver moduli).left (𝟙 B)
                (pieceSquare part i)))
            (k : ℤ),
            z k = pieceVirtualClass part hP hPr r₁ r₀ potPiece hCone k) ∧
          (∀ k : ℤ, k ≠ D → z k = 0) ∧
          (D < 0 → Subsingleton (rationalChowGroup M D) ∧ z D = 0) ∧
          ((∀ (T : Scheme) (t : StackInGroupoids.Hom (schemeStack T) M), IsEmpty T) →
            ∀ k : ℤ, z k = 0) ∧
          (IsIso Y.structureMap → n = 3 → β = 0 →
            (∀ T : LocallyDiscrete Schemeᵒᵖ,
              (moduli.toBase.app T).toFunctor.IsEquivalence) ∧
            IsZero E ∧
            IsFundamentalRationalClass moduli hM_sep 0 (z 0) ∧
            ∀ k : ℤ, k ≠ 0 → z k = 0))

set_option cleanup.letToHave false in
/-- The Behrend–Fantechi virtual-fundamental-class specification for a rational Chow degree family
`z` on `M = M_{0,n}(Y, β)`, using the unique smooth relative dimension `d` of `Y` over `Spec ℂ`. -/
@[blueprint "is_virtual_fundamental_class"]
def IsVirtualFundamentalClass
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (z : RationalChowDegreeFamily (stableMapDMRealization Y n β).X) : Prop :=
  let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  letI : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
  stableMapUniversalSquareWith Y n β (some (fun {_B _C} p q =>
    IsVirtualFundamentalClassOnSlice Y hd.choose n β (stableMapDMRealization Y n β) p q
      (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q) (twoFibreProductComm p q)
      (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F) z))

end HodgeAtoms.Stack
