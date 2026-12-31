module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack

import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback.is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.atlas_property_of_fppf_prestable_models
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.fppf_prestable_isProperHom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_lfp
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_proper
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_ess_surj
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_full
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.spec_isLimit_fg_subalgebras
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Over
import StacksFrontier.AlgebraicGeometry.Quot.RelativeMorphismAlgebraicSpaceUnconditional
import StacksFrontier.AlgebraicGeometry.Quot.StackOfSpacesDiagonal
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartLocality
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartComposition
import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentationCancellation
import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentation.LimitPreservingIff
import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentationSliceGlueing.FppfMayerVietoris
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypeProperties
import StacksFrontier.AlgebraicGeometry.Spaces.Limits.UniversallyClosedAffineSpaceTest
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.FinitePresentation
import StacksFrontier.AlgebraicGeometry.Spaces.ProperSmallerBase
import StacksFrontier.AlgebraicGeometry.Spaces.RelationSize
import StacksFrontier.AlgebraicGeometry.Spaces.Representability
import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedVariants
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FlatLocalAtSource
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FinitePresentationLocalAtSource
import StacksFrontier.AlgebraicGeometry.Descent.FppfLocalOnBase.Finiteness
import StacksFrontier.AlgebraicGeometry.Descent.FppfLocalOnBase.Smoothness
public import TauCeti.CategoryTheory.Comma.Presheaf.OverYoneda
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import StacksFrontier.AlgebraicGeometry.Spaces.Basic
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
public import StacksFrontier.AlgebraicGeometry.Spaces.Flat
public import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentation
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.ProperCriteria
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.EnlargementAboveCardinal
import StacksFrontier.AlgebraicGeometry.Size.Cutoff
import Mathlib.RingTheory.FiniteType
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Restriction of a marked prestable curve family over `T₀` to any big fppf site `B` containing
`T₀` and an étale atlas of its total space is a flat, proper, finitely presented algebraic space
over `T₀`. -/
theorem markedCurveFamily_spaceRestriction_props
    {T₀ : Scheme.{u}} {n : ℕ} (C : MarkedCurveFamily T₀ n)
    (π : EtalePresentation C.space.left.obj)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hT₀ : B.Contains T₀) (hπ : B.Contains π.U) :
    let Z := (StacksBridge.spaceRestriction B T₀ hT₀ C.space.left.obj C.space.hom.hom).toFunctor
    let z := Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ Z
    Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀ Z ∧
      Stacks.AlgebraicGeometry.Space.IsFinitePresentation B T₀ hT₀ z ∧
      Stacks.AlgebraicGeometry.Space.IsFlat B T₀ hT₀ z ∧
      Stacks.AlgebraicGeometry.Space.IsProper B T₀ hT₀ z := by
  intro Z z
  let q : C.space.left.obj ⟶ yoneda.obj T₀ := C.space.hom.hom
  have hZ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀ Z :=
    StacksBridge.isAlgebraicSpace_spaceRestriction B T₀ hT₀ C.space.left.obj
      C.space.left.property q π hπ
  have hcov : Sieve.ofArrows (fun _ : PUnit.{u + 1} => T₀) (fun _ => 𝟙 T₀) ∈
      Scheme.fppfTopology T₀ := by
    have htop : Sieve.ofArrows (fun _ : PUnit.{u + 1} => T₀) (fun _ => 𝟙 T₀) = ⊤ := by
      ext Y g
      simp only [Sieve.top_apply, iff_true]
      exact (Sieve.mem_ofArrows_iff _ _ _).2 ⟨PUnit.unit, g, Category.comp_id g⟩
    rw [htop]
    exact Scheme.fppfTopology.top_mem T₀
  have hpb : ∀ _ : PUnit.{u + 1},
      IsPullback (𝟙 C.space.left.obj) q q (yoneda.map (𝟙 T₀)) := by
    intro _
    rw [yoneda.map_id]
    exact IsPullback.of_id_fst
  let rA : π.U ⟶ T₀ := yoneda.preimage (π.a ≫ q)
  have hrA : π.a ≫ q = yoneda.map rA := (yoneda.map_preimage _).symm
  have hflatA : Flat rA := atlas_property_of_fppf_prestable_models @Flat
    (fun {S} {m} P {Y} c hc => by have : Etale c := hc; infer_instance)
    (fun _ : PUnit.{u + 1} => 𝟙 T₀) hcov C.space.left.obj q
    (fun _ => C) (fun _ => 𝟙 _) hpb π.a π.isEtaleAtlas rA hrA
  have hlfpA : LocallyOfFinitePresentation rA :=
    atlas_property_of_fppf_prestable_models @LocallyOfFinitePresentation
      (fun {S} {m} P {Y} c hc => by have : Etale c := hc; infer_instance)
      (fun _ : PUnit.{u + 1} => 𝟙 T₀) hcov C.space.left.obj q
      (fun _ => C) (fun _ => 𝟙 _) hpb π.a π.isEtaleAtlas rA hrA
  have hproperAll : IsProperHom q :=
    fppf_prestable_isProperHom (fun _ : PUnit.{u + 1} => 𝟙 T₀) hcov
      C.space.left.obj C.space.left.property q
      (fun _ => C) (fun _ => 𝟙 _) hpb
  have hlfpZ : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B T₀ hT₀ z :=
    (StacksBridge.isLocallyOfFinitePresentation_spaceRestriction_iff B T₀ hT₀ C.space.left.obj
      q π hπ hZ).2 hlfpA
  have hflatZ : Stacks.AlgebraicGeometry.Space.IsFlat B T₀ hT₀ z := by
    have : MorphismProperty.RespectsIso (@Flat.{u} : MorphismProperty Scheme.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have hpre : rA = yonedaEquiv (π.a ≫ q) := by
      rw [← yonedaEquiv_yoneda_map rA, ← hrA]
    obtain ⟨V, x, e, he, key⟩ :=
      StacksBridge.exists_chart_spaceRestriction B T₀ hT₀ C.space.left.obj q π hπ
    let termObj : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀ := Over.mk (𝟙 (B.obj hT₀))
    let hV : V ⟶ termObj := Over.homMk V.hom (by simp [termObj])
    have hterm : Limits.IsTerminal (yoneda.obj termObj) :=
      (Over.mkIdTerminal (X := B.obj hT₀)).isTerminalObj yoneda _
    have hcomm : yoneda.map hV ≫ 𝟙 (yoneda.obj termObj) = yonedaEquiv.symm x ≫ z :=
      hterm.hom_ext _ _
    have hflatV : Flat ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T₀ hT₀).map hV) := by
      change Flat (B.inclusion.map V.hom)
      rw [← he, ← hpre]
      exact (MorphismProperty.cancel_left_of_respectsIso (@Flat.{u}) e.hom _).2 hflatA
    refine (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iff_surjectiveChart B T₀ hT₀
      (@Flat.{u} : MorphismProperty Scheme.{u}) Stacks.AlgebraicGeometry.Flat.isEtaleLocalOnSourceAndTarget hZ
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B T₀ hT₀ termObj) z).mpr ?_
    exact ⟨V, termObj, yonedaEquiv.symm x, 𝟙 (yoneda.obj termObj), hV,
      key _ π.isEtaleAtlas.etale, Stacks.AlgebraicGeometry.Space.presheaf_etale_id B T₀ hT₀ termObj,
      key _ π.isEtaleAtlas.surjective, hcomm, hflatV⟩
  have hproperZ : Stacks.AlgebraicGeometry.Space.IsProper B T₀ hT₀ z := by
    let termObj : Stacks.AlgebraicGeometry.BigFppfOver B T₀ hT₀ := Over.mk (𝟙 (B.obj hT₀))
    have h1 := (StacksBridge.isProperHom_iff_isProper_spaceRestriction B T₀ hT₀ termObj
      C.space.left.obj C.space.left.property q π hπ hZ).1 hproperAll
    have heq := Stacks.AlgebraicGeometry.Space.relocalizeToYoneda_eq B T₀ T₀ hT₀ hT₀ termObj.hom ⟨Z, hZ⟩
    have hcomp := (Stacks.AlgebraicGeometry.Space.isProper_isIso_comp_iff B T₀ hT₀
      ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctorForgetIso B T₀ T₀ hT₀ hT₀ termObj.hom).inv.app ⟨Z, hZ⟩)
      (((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T₀ T₀ hT₀ hT₀ termObj.hom).obj ⟨Z, hZ⟩).obj.hom)).2 h1
    rw [heq] at hcomp
    exact (Stacks.AlgebraicGeometry.Space.isProper_relocalizeToYoneda_iff B T₀ T₀ hT₀ hT₀ termObj.hom Z hZ).1 hcomp
  refine ⟨hZ, ⟨hlfpZ, hproperZ.2.1.2, Stacks.AlgebraicGeometry.Space.isQuasiSeparated_of_isSeparated B T₀ hT₀ hproperZ.1⟩,
    hflatZ, hproperZ⟩

end HodgeAtoms.Stack
