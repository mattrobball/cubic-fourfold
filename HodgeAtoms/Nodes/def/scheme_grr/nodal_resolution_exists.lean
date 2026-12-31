module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.nodal_resolution
public import HodgeAtoms.Nodes.«def».scheme_grr.node_sequence
import HodgeAtoms.Nodes.«def».scheme_grr.regular_nodes
import HodgeAtoms.Nodes.«def».scheme_grr.regular_curve
public import HodgeAtoms.Nodes.«def».scheme_grr.euler_sequence_proof
import StacksFrontier.AlgebraicGeometry.Thickenings.UnramifiedPairSplitConormalSequence
import StacksFrontier.AlgebraicGeometry.RegularImmersion.CodimConormalRank
import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFree
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.FiniteLocallyFreeReflexive
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.TwistedInverseImageStructureSheaf
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TwistByInvertible
import StacksFrontier.AlgebraicGeometry.Conormal.SmoothRank

/-! # The nodal resolution of a nodal family in a projective space -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Chow Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry (relativeSingularIdeal IsAtWorstNodalOfRelativeDimensionOne projectiveSpaceOver)
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFreeOfRank)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)

universe u

namespace HodgeAtoms.SchemeGRR

/-- Let `f` be a nodal family of curves with smooth total space over a smooth base over a field,
embedded in a projective space of dimension `r + 1`. A line bundle `ω` which is the bundle of
relative differentials where `f` is smooth, and is trivial on the nodes, and an extension of line
bundles `B` with middle term the normal bundle of the nodes give a nodal resolution. -/
theorem exists_nodalResolution {k : Type u} [Field k] {X V : Scheme.{u}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian V] (v : V ⟶ Spec (CommRingCat.of k)) [Smooth v] (f : X ⟶ V) [Smooth (f ≫ v)]
    [LocallyOfFinitePresentation f] (hf : IsAtWorstNodalOfRelativeDimensionOne f) (r : ℕ)
    (i : X ⟶ projectiveSpaceOver (r + 1) V) [IsClosedImmersion i]
    (hi : i ≫ (projectiveSpaceOver (r + 1) V ↘ V) = f)
    (ω : X.Modules) (hω : IsFiniteLocallyFreeOfRank.{u, u, u} ω 1)
    (e : Nonempty ((Scheme.Modules.restrictFunctor f.smoothLocus.ι).obj ω ≅
      (Scheme.Modules.restrictFunctor f.smoothLocus.ι).obj
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f)))
    (B : ShortComplex (relativeSingularIdeal f).subscheme.Modules) (hB : B.ShortExact)
    (eB : Nonempty (B.X₂ ≅ dualSheaf (conormalModule (relativeSingularIdeal f).subschemeι)))
    (h₁ : IsFiniteLocallyFreeOfRank.{u, u, u} B.X₁ 1)
    (h₃ : IsFiniteLocallyFreeOfRank.{u, u, u} B.X₃ 1)
    (t : Nonempty ((Scheme.Modules.pullback (relativeSingularIdeal f).subschemeι).obj ω ≅
      (SheafOfModules.unit (relativeSingularIdeal f).subscheme.ringCatSheaf :
        (relativeSingularIdeal f).subscheme.Modules))) :
    IsRegularClosedImmersionOfCodim i r ∧ ∃ N : NodalResolution X r (r + 2),
      Nonempty (N.normal ≅ dualSheaf (conormalModule i)) ∧
      Nonempty (N.hyper ≅ (Scheme.Modules.pullback i).obj (twistOver (r + 1) V 1)) ∧
      Nonempty (N.dualizing ≅ ω) ∧
      ∃ a : (relativeSingularIdeal f).subscheme ⟶ N.nodes, IsIso a ∧
        a ≫ N.inc = (relativeSingularIdeal f).subschemeι ∧
        Nonempty ((Scheme.Modules.pullback a).obj N.branchSeq.X₁ ≅ B.X₁) ∧
        Nonempty ((Scheme.Modules.pullback a).obj N.branchSeq.X₃ ≅ B.X₃) := by
  have hs := isRegularClosedImmersionOfCodim_nodes f v hf
  subst hi
  have : SmoothOfRelativeDimension (r + 1) (projectiveSpaceOver (r + 1) V ↘ V) :=
    Stacks.AlgebraicGeometry.projectiveSpaceOver.smoothOfRelativeDimension (r + 1) V
  have hr := isRegularClosedImmersionOfCodim_curve i (projectiveSpaceOver (r + 1) V ↘ V) r hf.1
  have hc := IsRegularClosedImmersionOfCodim.isFiniteLocallyFreeOfRank_conormalModule i hr
  have hC := conormalSequence_nodal i (projectiveSpaceOver (r + 1) V ↘ V) r hr hs
  obtain ⟨φ, h, hφ⟩ := nodeSequence_nodal i (projectiveSpaceOver (r + 1) V ↘ V) r hr hf hs ω hω e
  obtain ⟨S, hS, ⟨s₁⟩, ⟨s₂⟩, ⟨s₃⟩⟩ := eulerSequence_pullback (r + 1) i
  obtain ⟨t⟩ := t
  obtain ⟨eB⟩ := eB
  have hd : IsIso (toDoubleDual (conormalModule i)) :=
    isIso_toDoubleDual_conormalModule i hr.isRegularImmersion
  have hh : IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback i).obj (twistOver (r + 1) V 1)) 1 := by
    have h := Stacks.Duality.ProjectiveSpace.isInvertible_twistOver (r + 1) V 1
    have := Stacks.Chow.isFiniteLocallyFreeOfRank_one_of_isInvertible (h := h)
    exact Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_pullback i _ 1
  let N : NodalResolution X r (r + 2) :=
    { normal := dualSheaf (conormalModule i)
      hyper := (Scheme.Modules.pullback i).obj (twistOver (r + 1) V 1)
      dualizing := ω
      normal_rank := isFiniteLocallyFreeOfRank_dualSheaf _ r hc
      hyper_rank := hh
      dualizing_rank := hω
      conormalSeq := Stacks.ConormalSequenceRight.conormalShortComplex i
        (projectiveSpaceOver (r + 1) V ↘ V)
      eulerSeq := S
      nodeSeq := ShortComplex.mk φ _ h
      conormal_exact := hC
      euler_exact := hS
      node_exact := hφ
      conormalIso := Stacks.ConormalSequenceUnramifiedPair.conormalSheafComparisonIso i ≪≫
        asIso (toDoubleDual (conormalModule i))
      ambientIso := s₁
      differentialIso := Iso.refl _
      eulerIso := s₂
      eulerUnit := s₃
      dualizingIso := Iso.refl _
      nodes := (relativeSingularIdeal (i ≫ (projectiveSpaceOver (r + 1) V ↘ V))).subscheme
      inc := (relativeSingularIdeal (i ≫ (projectiveSpaceOver (r + 1) V ↘ V))).subschemeι
      closed := inferInstance
      regular := hs
      nodeIso := (Scheme.Modules.pushforward _).mapIso t
      branchSeq := B
      branch_exact := hB
      branchIso := eB
      left_rank := h₁
      right_rank := h₃
      dualizingUnit := t }
  exact ⟨hr, N, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, 𝟙 _, inferInstance, Category.id_comp _,
    ⟨(Scheme.Modules.pullbackId _).app _⟩, ⟨(Scheme.Modules.pullbackId _).app _⟩⟩

end HodgeAtoms.SchemeGRR
