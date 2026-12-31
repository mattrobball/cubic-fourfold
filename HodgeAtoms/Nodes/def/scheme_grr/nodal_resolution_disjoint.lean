module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.nodal_resolution_exists
import HodgeAtoms.Nodes.«def».scheme_grr.regular_nodes
import HodgeAtoms.Nodes.«def».scheme_grr.disjoint_sequence
import HodgeAtoms.Nodes.«def».scheme_grr.clopen_regular
import StacksFrontier.AlgebraicGeometry.Chow.ClopenDecomposition.Coproduct
import StacksFrontier.AlgebraicGeometry.Spaces.CoproductSheaf
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.DualSectionsInfinitesimal
import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison

/-! # The nodal resolution of a nodal family whose nodes are a disjoint union -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Chow Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry (relativeSingularIdeal IsAtWorstNodalOfRelativeDimensionOne projectiveSpaceOver)
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFreeOfRank)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)

universe u

namespace HodgeAtoms.SchemeGRR

private theorem closed_piece {N : Scheme.{u}} {I : Type u} {Z : I → Scheme.{u}} (ι : ∀ x, Z x ⟶ N)
    (hι : IsColimit (Cofan.mk N ι)) (x : I) : IsClosedImmersion (ι x) := by
  have h : IsClosedImmersion
      (ι x ≫ (hι.coconePointUniqueUpToIso (coproductIsCoproduct Z)).hom) := by
    rw [Stacks.AlgebraicGeometry.comp_isColimit_cofanMk_iso_hom hι x]
    exact isClosedImmersion_sigmaι Z x
  exact (MorphismProperty.cancel_right_of_respectsIso
    (@IsClosedImmersion.{u} : MorphismProperty Scheme.{u}) (ι x) _).1 h

/-- Every piece of the nodes is a closed subscheme of the total space, cut out by a regular sequence of
length two. -/
theorem nodes_piece {k : Type u} [Field k] {X V : Scheme.{u}} (v : V ⟶ Spec (CommRingCat.of k))
    [Smooth v] (f : X ⟶ V) [Smooth (f ≫ v)] (hf : IsAtWorstNodalOfRelativeDimensionOne f)
    {I : Type u} {Z : I → Scheme.{u}} (ι : ∀ x, Z x ⟶ (relativeSingularIdeal f).subscheme)
    (hι : IsColimit (Cofan.mk _ ι)) (x : I) :
    IsClosedImmersion (ι x ≫ (relativeSingularIdeal f).subschemeι) ∧
      IsRegularClosedImmersionOfCodim (ι x ≫ (relativeSingularIdeal f).subschemeι) 2 := by
  have := closed_piece ι hι x
  have := Stacks.AlgebraicGeometry.isOpenImmersion_of_isColimit_cofanMk hι x
  exact ⟨inferInstance, isRegularClosedImmersionOfCodim_clopen (ι x) _
    (isRegularClosedImmersionOfCodim_nodes f v hf)⟩

/-- Let `f` be a nodal family of curves with smooth total space over a smooth base over a field,
embedded in a projective space of dimension `r + 1`, whose nodes are the disjoint union of finitely
many schemes `Z x`. A line bundle `ω` which is the bundle of relative differentials where `f` is
smooth, and is trivial on each `Z x`, and an extension of line bundles on each `Z x` with middle term
its normal bundle give a nodal resolution. -/
theorem exists_nodalResolution_disjoint {k : Type u} [Field k] {X V : Scheme.{u}}
    [IsLocallyNoetherian X] [IsLocallyNoetherian V] (v : V ⟶ Spec (CommRingCat.of k)) [Smooth v]
    (f : X ⟶ V) [Smooth (f ≫ v)] [LocallyOfFinitePresentation f]
    (hf : IsAtWorstNodalOfRelativeDimensionOne f) (r : ℕ)
    (i : X ⟶ projectiveSpaceOver (r + 1) V) [IsClosedImmersion i]
    (hi : i ≫ (projectiveSpaceOver (r + 1) V ↘ V) = f)
    (ω : X.Modules) (hω : IsFiniteLocallyFreeOfRank.{u, u, u} ω 1)
    (e : Nonempty ((Scheme.Modules.restrictFunctor f.smoothLocus.ι).obj ω ≅
      (Scheme.Modules.restrictFunctor f.smoothLocus.ι).obj
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f)))
    {I : Type u} [Finite I] {Z : I → Scheme.{u}}
    (ι : ∀ x, Z x ⟶ (relativeSingularIdeal f).subscheme) (hι : IsColimit (Cofan.mk _ ι))
    [∀ x, IsClosedImmersion (ι x ≫ (relativeSingularIdeal f).subschemeι)]
    (S : ∀ x, ShortComplex (Z x).Modules) (hS : ∀ x, (S x).ShortExact)
    (s₂ : ∀ x, Nonempty ((S x).X₂ ≅
      dualSheaf (conormalModule (ι x ≫ (relativeSingularIdeal f).subschemeι))))
    (s₁ : ∀ x, IsFiniteLocallyFreeOfRank.{u, u, u} (S x).X₁ 1)
    (s₃ : ∀ x, IsFiniteLocallyFreeOfRank.{u, u, u} (S x).X₃ 1)
    (t : ∀ x, Nonempty ((Scheme.Modules.pullback (ι x ≫ (relativeSingularIdeal f).subschemeι)).obj ω ≅
      (SheafOfModules.unit (Z x).ringCatSheaf : (Z x).Modules))) :
    IsRegularClosedImmersionOfCodim i r ∧ ∃ N : NodalResolution X r (r + 2),
      Nonempty (N.normal ≅ dualSheaf (conormalModule i)) ∧
      Nonempty (N.hyper ≅ (Scheme.Modules.pullback i).obj (twistOver (r + 1) V 1)) ∧
      Nonempty (N.dualizing ≅ ω) ∧
      ∃ κ : ∀ x, Z x ⟶ N.nodes, Nonempty (IsColimit (Cofan.mk N.nodes κ)) ∧
        ∀ x, κ x ≫ N.inc = ι x ≫ (relativeSingularIdeal f).subschemeι ∧
          Nonempty ((Scheme.Modules.pullback (κ x)).obj N.branchSeq.X₁ ≅ (S x).X₁) ∧
          Nonempty ((Scheme.Modules.pullback (κ x)).obj N.branchSeq.X₃ ≅ (S x).X₃) := by
  have ho := Stacks.AlgebraicGeometry.isOpenImmersion_of_isColimit_cofanMk hι
  have hcl := closed_piece ι hι
  have hs := isRegularClosedImmersionOfCodim_nodes f v hf
  have hn := isFiniteLocallyFree_conormalModule (relativeSingularIdeal f).subschemeι
    hs.isRegularImmersion
  obtain ⟨B, hB, eB, h⟩ := exists_shortExact_of_disjoint ι hι
    (dualSheaf (conormalModule (relativeSingularIdeal f).subschemeι)) S hS fun x => by
      obtain ⟨a⟩ := s₂ x
      obtain ⟨b⟩ := conormalModule_clopen (ι x) (relativeSingularIdeal f).subschemeι
      exact ⟨a ≪≫ Stacks.SheafOfModules.dualSheafIso _ _ b ≪≫
        (Stacks.FundamentalGroup.pullbackDualSheafIso (ι x) _ hn).symm⟩
  have h₁ := isFiniteLocallyFreeOfRank_of_disjoint ι hι B.X₁ 1 fun x =>
    IsFiniteLocallyFreeOfRank.of_iso.{u, u, u} (h x).1.some.symm (s₁ x)
  have h₃ := isFiniteLocallyFreeOfRank_of_disjoint ι hι B.X₃ 1 fun x =>
    IsFiniteLocallyFreeOfRank.of_iso.{u, u, u} (h x).2.some.symm (s₃ x)
  have t' := nonempty_iso_of_disjoint ι hι
    ((Scheme.Modules.pullback (relativeSingularIdeal f).subschemeι).obj ω)
    (SheafOfModules.unit (relativeSingularIdeal f).subscheme.ringCatSheaf :
        (relativeSingularIdeal f).subscheme.Modules) fun x =>
      ⟨(Scheme.Modules.pullbackComp (ι x) _).app ω ≪≫ (t x).some ≪≫
        (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso (ι x)).symm⟩
  obtain ⟨hr, N, n₁, n₂, n₃, a, ha, hinc, a₁, a₃⟩ :=
    exists_nodalResolution v f hf r i hi ω hω e B hB eB h₁ h₃ t'
  refine ⟨hr, N, n₁, n₂, n₃, fun x => ι x ≫ a, ⟨hι.ofIsoColimit (Cofan.ext (asIso a) fun x => rfl)⟩,
    fun x => ⟨by rw [Category.assoc, hinc], ?_, ?_⟩⟩
  · exact ⟨((Scheme.Modules.pullbackComp (ι x) a).app _).symm ≪≫
      (Scheme.Modules.pullback (ι x)).mapIso a₁.some ≪≫ (h x).1.some⟩
  · exact ⟨((Scheme.Modules.pullbackComp (ι x) a).app _).symm ≪≫
      (Scheme.Modules.pullback (ι x)).mapIso a₃.some ≪≫ (h x).2.some⟩

end HodgeAtoms.SchemeGRR
