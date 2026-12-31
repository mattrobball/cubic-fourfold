module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.prestable_marked_isom_lfp.family_space_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.prestable_marked_isom_lfp.space_restriction_comparison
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
public import StacksFrontier.AlgebraicGeometry.Quot.StackOfSpacesDiagonal
public import StacksFrontier.AlgebraicGeometry.Quot.CurveFamilies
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
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.EnlargementAboveCardinal
import StacksFrontier.AlgebraicGeometry.Size.Cutoff
import Mathlib.RingTheory.FiniteType
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import StacksFrontier.AlgebraicGeometry.Quot.RelativeMorphismDiagonal
import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedTfae
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.Immersions
import StacksFrontier.AlgebraicGeometry.Spaces.ImmersionBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionQC
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactComposition
import StacksFrontier.AlgebraicGeometry.Spaces.MapDescSeparated
import StacksFrontier.AlgebraicGeometry.Spaces.ProperSmallerBase
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_separated
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.curve_isom_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.prestable_marked_isom_lfp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.marked_curve_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.relative_isom_relocalize
import StacksFrontier.AlgebraicGeometry.Quot.PolarizedCurvesUnconditionalImmersion
public import HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.space_restriction_separated
public import HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.quasi_compact_toYoneda_id
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.quasi_compact_toYoneda_id

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

open Stacks.AlgebraicGeometry in
/-- Unmarked isomorphisms of the underlying curves are quasi-compact over the base. -/
theorem markedCurveRelativeIsomQC {T : Scheme.{u}} {n : ℕ}
    (B : BigFppfSite.{u}) (hT : B.Contains T) (hZ : B.Contains integerBase)
    (C₁ C₂ : MarkedCurveFamily T n)
    (π₁ : EtalePresentation C₁.space.left.obj) (π₂ : EtalePresentation C₂.space.left.obj)
    (h₁ : B.Contains π₁.U) (h₂ : B.Contains π₂.U) :
    let Z₁ := (StacksBridge.spaceRestriction B T hT C₁.space.left.obj C₁.space.hom.hom).toFunctor
    let Z₂ := (StacksBridge.spaceRestriction B T hT C₂.space.left.obj C₂.space.hom.hom).toFunctor
    ∀ (hZ₁ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T hT Z₁)
      (hZ₂ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T hT Z₂),
      Space.IsQuasiCompact B T hT
        (Space.relativeIsomProjection B T hT Z₁ Z₂ _
          (Space.toYonedaId B T hT Z₁) (Space.toYonedaId B T hT Z₂) hZ₁ hZ₂
          (isAlgebraicSpace_yoneda B T hT (Over.mk (𝟙 (B.obj hT))))) := by
  intro Z₁ Z₂ hZ₁ hZ₂
  let g := (isTerminal_obj_integerBase B hZ).from (B.obj hT)
  let Φ := spacesOverSmallerBaseFunctor B T integerBase hT hZ g
  let family (C : MarkedCurveFamily T n) (π : EtalePresentation C.space.left.obj)
      (hπ : B.Contains π.U) : CurveFamily B hZ := by
    let Z := (StacksBridge.spaceRestriction B T hT C.space.left.obj C.space.hom.hom).toFunctor
    have h := markedCurveFamily_spaceRestriction_props C π B hT hπ
    let F : AlgebraicSpaces B T hT := ⟨Z, h.1⟩
    let X := Φ.obj F
    exact { base := Over.mk g
            total := ⟨X.obj.left, X.property⟩
            toBase := ⟨X.obj.hom⟩
            flat := (Space.holdsOnEveryEtaleChart_spacesOverSmallerBaseFunctor_obj_hom_iff
              B hT hZ g F _).2 h.2.2.1
            proper := (Space.isProper_spacesOverSmallerBaseFunctor_obj_hom_iff B hT hZ g F).2 h.2.2.2
            finitePresentation :=
              (Space.isFinitePresentation_spacesOverSmallerBaseFunctor_obj_hom_iff B hT hZ g F).2 h.2.1
            relativeDimensionLE := Space.relativeDimensionLE_spacesOverSmallerBaseFunctor g F
              (markedCurveFamily_relativeDimensionLE C π B hT hπ) }
  let F := family C₁ π₁ h₁
  let G := family C₂ π₂ h₂
  have hqc := curveFamily_isQuasiCompact_isomFunctorProjection F G rfl
  erw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id] at hqc
  obtain ⟨e⟩ := relativeIsom_relocalizeToYoneda_iso g ⟨Z₁,hZ₁⟩ ⟨Z₂,hZ₂⟩
  rw [show Space.relativeIsomProjection B T hT Z₁ Z₂ _ _ _ hZ₁ hZ₂ _ =
    Space.toYonedaId B T hT _ from
      ((Over.mkIdTerminal (X := B.obj hT)).isTerminalObj yoneda _).hom_ext _ _]
  apply (Space.isQuasiCompact_relocalizeToYoneda_iff B T integerBase hT hZ g _).mp
  exact Space.isQuasiCompact_of_arrowIso B integerBase hZ _ _ e.inv.left (𝟙 _)
    ((Over.w e.inv).trans (Category.comp_id _).symm) hqc

/-- The sheaf of marking-preserving isomorphisms is an algebraic space separated and of
finite type over the common base. -/
theorem prestableMarkedIsomSeparatedAndFiniteType (S : Scheme.{u}) (n : ℕ) :
      (∀ (T : Over S) (x y : (markedCurveStack n).obj ⟨op T.left⟩),
        ∃ (X : SchemePresheaf.{u}) (p : X ⟶ yoneda.obj T.left),
          IsAlgebraicSpace X ∧ IsSeparatedHom p ∧ HoldsViaSome @LocallyOfFiniteType p ∧
          IsQuasiCompactHom p ∧
          Nonempty
            ((((Over.forget T.left).toCostructuredArrow yoneda (yoneda.obj T.left)
                (fun V => yoneda.map V.hom) (fun g => by
                  rw [← yoneda.map_comp]
                  exact congrArg (fun f => yoneda.map f) (Over.w g))).op ⋙
              (overEquivPresheafCostructuredArrow (yoneda.obj T.left)).functor.obj (Over.mk p)) ≅
              (markedCurveStack n).presheafHom x y)) := by
  intro T x y
  let T₀ : Scheme.{u} := T.left
  let P_all : Over (yoneda.obj T₀) :=
    (TauCeti.overYonedaEquivPresheafOver T₀).inverse.obj ((markedCurveStack n).presheafHom x y)
  have : (markedCurveStack.{u} n).IsPrestack Scheme.fppfTopology :=
    Pseudofunctor.IsStack.toIsPrestack (self := markedCurveStack_isStack.{u} n)
  have hP_over_sheaf : Presheaf.IsSheaf (Scheme.fppfTopology.over T₀)
      ((markedCurveStack n).presheafHom x y) :=
    Pseudofunctor.IsPrestack.isSheaf Scheme.fppfTopology x y
  have hP_sheaf : Presheaf.IsSheaf Scheme.fppfTopology P_all.left := by
    rw [← Over.isSheaf_fppfTopology_overYonedaEquivPresheafOver_iff]
    exact (Presheaf.isSheaf_of_iso_iff
      ((TauCeti.overYonedaEquivPresheafOver T₀).counitIso.app _).symm).1 hP_over_sheaf
  let C₁ : MarkedCurveFamily T₀ n :=
    ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op T₀⟩)).obj x).obj.of
  let C₂ : MarkedCurveFamily T₀ n :=
    ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op T₀⟩)).obj y).obj.of
  obtain ⟨U₁, a₁, ha₁⟩ := C₁.space.left.property.exists_etaleAtlas
  obtain ⟨U₂, a₂, ha₂⟩ := C₂.space.left.property.exists_etaleAtlas
  let π₁ : EtalePresentation C₁.space.left.obj := ⟨U₁, a₁, ha₁⟩
  let π₂ : EtalePresentation C₂.space.left.obj := ⟨U₂, a₂, ha₂⟩
  obtain ⟨B₀, hB₀⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing ({T₀, π₁.U, π₂.U, Stacks.AlgebraicGeometry.integerBase} : Set Scheme.{u})
  have hT₀ : B₀.Contains T₀ := hB₀ T₀ (by simp)
  have hπ₁ : B₀.Contains π₁.U := hB₀ π₁.U (by simp)
  have hπ₂ : B₀.Contains π₂.U := hB₀ π₂.U (by simp)
  have hZ₀ : B₀.Contains Stacks.AlgebraicGeometry.integerBase := hB₀ _ (by simp)
  obtain ⟨hG₀_alg, hG₀_lfp, hG₀_sep, hG₀_qc⟩ :=
    markedIsom_spaceRestriction_algebraic_separated_lfp_and_qc T₀ n x y π₁ π₂ B₀ hT₀ hπ₁ hπ₂
  specialize hG₀_qc (markedCurveRelativeIsomQC B₀ hT₀ hZ₀)
  obtain ⟨X, hX, p, π, hπ, ⟨e₀⟩⟩ := StacksBridge.exists_spaceRestriction_iso B₀ T₀ hT₀
    (StacksBridge.spaceRestriction B₀ T₀ hT₀ P_all.left P_all.hom).toFunctor hG₀_alg
  have hGX_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B₀ T₀ hT₀
      (StacksBridge.spaceRestriction B₀ T₀ hT₀ X p).toFunctor :=
    StacksBridge.isAlgebraicSpace_spaceRestriction B₀ T₀ hT₀ X hX p π hπ
  have hGX_lfp : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B₀ T₀ hT₀
      (Stacks.AlgebraicGeometry.Space.toYonedaId B₀ T₀ hT₀ (StacksBridge.spaceRestriction B₀ T₀ hT₀ X p).toFunctor) := by
    let termObj : Stacks.AlgebraicGeometry.BigFppfOver B₀ T₀ hT₀ := Over.mk (𝟙 (B₀.obj hT₀))
    have hterm : Limits.IsTerminal (yoneda.obj termObj) :=
      (Over.mkIdTerminal (X := B₀.obj hT₀)).isTerminalObj yoneda _
    exact Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_of_arrowIso B₀ T₀ hT₀ _ _
      e₀.inv (𝟙 (yoneda.obj termObj)) (hterm.hom_ext _ _) hG₀_lfp
  have hlfpπ : LocallyOfFinitePresentation (yoneda.preimage (π.a ≫ p)) :=
    (StacksBridge.isLocallyOfFinitePresentation_spaceRestriction_iff B₀ T₀ hT₀ X p π hπ hGX_alg).1 hGX_lfp
  let termObj₀ : Stacks.AlgebraicGeometry.BigFppfOver B₀ T₀ hT₀ :=
    Over.mk (𝟙 (B₀.obj hT₀))
  have hterm₀ : Limits.IsTerminal (yoneda.obj termObj₀) :=
    (Over.mkIdTerminal (X := B₀.obj hT₀)).isTerminalObj yoneda _
  have hGX_sep : Stacks.AlgebraicGeometry.Space.IsSeparated B₀ T₀ hT₀
      (Stacks.AlgebraicGeometry.Space.toYonedaId B₀ T₀ hT₀
        (StacksBridge.spaceRestriction B₀ T₀ hT₀ X p).toFunctor) :=
    Stacks.AlgebraicGeometry.Space.isSeparated_of_arrowIso B₀ T₀ hT₀ _ _ e₀.inv (𝟙 _)
      (hterm₀.hom_ext _ _) hG₀_sep
  have hGX_qc : Stacks.AlgebraicGeometry.Space.IsQuasiCompact B₀ T₀ hT₀
      (Stacks.AlgebraicGeometry.Space.toYonedaId B₀ T₀ hT₀
        (StacksBridge.spaceRestriction B₀ T₀ hT₀ X p).toFunctor) :=
    Stacks.AlgebraicGeometry.Space.isQuasiCompact_of_arrowIso B₀ T₀ hT₀ _ _ e₀.inv (𝟙 _)
      (hterm₀.hom_ext _ _) hG₀_qc
  have hsepπ : IsSeparatedHom p := by
    have hsep : Stacks.AlgebraicGeometry.Space.IsSeparated B₀ T₀ hT₀
        (Stacks.AlgebraicGeometry.algebraicSpaceMap B₀ T₀ hT₀ termObj₀
          ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B₀ T₀ T₀ hT₀ hT₀
            (𝟙 (B₀.obj hT₀))).obj ⟨_, hGX_alg⟩)).hom ↔
        Stacks.AlgebraicGeometry.Space.IsSeparated B₀ T₀ hT₀
          (Stacks.AlgebraicGeometry.Space.toYonedaId B₀ T₀ hT₀
            (StacksBridge.spaceRestriction B₀ T₀ hT₀ X p).toFunctor) := by
      have heq := Stacks.AlgebraicGeometry.Space.relocalizeToYoneda_eq B₀ T₀ T₀ hT₀ hT₀
        (𝟙 (B₀.obj hT₀)) ⟨_, hGX_alg⟩
      have hcomp := (Stacks.AlgebraicGeometry.Space.isSeparated_isIso_comp_iff B₀ T₀ hT₀
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctorForgetIso B₀ T₀ T₀ hT₀ hT₀
          (𝟙 (B₀.obj hT₀))).inv.app ⟨_, hGX_alg⟩)
        (((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B₀ T₀ T₀ hT₀ hT₀
          (𝟙 (B₀.obj hT₀))).obj ⟨_, hGX_alg⟩).obj.hom)).symm
      rw [heq] at hcomp
      exact (hcomp.trans
        (Stacks.AlgebraicGeometry.Space.isSeparated_relocalizeToYoneda_iff B₀ T₀ T₀ hT₀ hT₀
          (𝟙 (B₀.obj hT₀)) _ hGX_alg))
    exact (StacksBridge.isSeparatedHom_iff_isSeparated_spaceRestriction B₀ T₀ hT₀ termObj₀
      X hX p π hπ hGX_alg).mpr (hsep.mpr hGX_sep)
  have hqcπ : IsQuasiCompactHom p :=
    (StacksBridge.isQuasiCompact_toYonedaId_iff_isQuasiCompactHom B₀ T₀ hT₀ termObj₀
      X hX p π hπ hGX_alg).mp hGX_qc
  have hlftπ : HoldsViaSome @LocallyOfFiniteType p := by
    exact ⟨π, inferInstanceAs (LocallyOfFiniteType (yoneda.preimage (π.a ≫ p)))⟩
  obtain ⟨Φ, ⟨hΦq, hΦagree⟩, -⟩ := StacksBridge.existsUnique_hom_of_spaceRestriction
    B₀ T₀ hT₀ hX.isSheaf hP_sheaf p P_all.hom π hπ e₀.hom
  have hB₀_bij : ∀ W : Stacks.AlgebraicGeometry.BigFppfOver B₀ T₀ hT₀,
      Function.Bijective (fun s : (StacksBridge.spaceRestriction B₀ T₀ hT₀ X p).toFunctor.obj (op W) =>
        (⟨Φ.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ T₀ hT₀).obj W)) s.1, by
          rw [StacksBridge.mem_spaceRestriction_iff]
          have h1 := ConcreteCategory.congr_hom
            (NatTrans.congr_app hΦq (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ T₀ hT₀).obj W))) s.1
          exact h1.trans ((StacksBridge.mem_spaceRestriction_iff B₀ T₀ hT₀ X p (op W) s.1).1 s.2)⟩ :
          (StacksBridge.spaceRestriction B₀ T₀ hT₀ P_all.left P_all.hom).toFunctor.obj (op W))) := by
    intro W
    have heq : (fun s : (StacksBridge.spaceRestriction B₀ T₀ hT₀ X p).toFunctor.obj (op W) =>
        (⟨Φ.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ T₀ hT₀).obj W)) s.1, by
          rw [StacksBridge.mem_spaceRestriction_iff]
          have h1 := ConcreteCategory.congr_hom
            (NatTrans.congr_app hΦq (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ T₀ hT₀).obj W))) s.1
          exact h1.trans ((StacksBridge.mem_spaceRestriction_iff B₀ T₀ hT₀ X p (op W) s.1).1 s.2)⟩ :
          (StacksBridge.spaceRestriction B₀ T₀ hT₀ P_all.left P_all.hom).toFunctor.obj (op W))) =
        (e₀.app (op W)).toEquiv := by
      funext s
      apply Subtype.ext
      exact (hΦagree (op W) s).symm
    rw [heq]
    exact (e₀.app (op W)).toEquiv.bijective
  have : IsIso Φ := isIso_of_spaceRestriction_lfp T₀ X P_all.left p P_all.hom
    hX hP_sheaf π hlfpπ B₀ hT₀ hπ Φ hΦq hB₀_bij (fun B hT hcont =>
      (fun z => ⟨z.1, z.2.1⟩)
        (markedIsom_spaceRestriction_algebraic_separated_lfp_and_qc T₀ n x y π₁ π₂ B hT
          (hcont.1 π₁.U hπ₁) (hcont.1 π₂.U hπ₂)))
  let e_over : Over.mk p ≅ P_all := Over.isoMk (asIso Φ) hΦq
  let e_nat : (TauCeti.overYonedaEquivPresheafOver T₀).functor.obj (Over.mk p) ≅
      (markedCurveStack n).presheafHom x y :=
    (TauCeti.overYonedaEquivPresheafOver T₀).functor.mapIso e_over ≪≫
      (TauCeti.overYonedaEquivPresheafOver T₀).counitIso.app ((markedCurveStack n).presheafHom x y)
  refine ⟨X, p, hX, hsepπ, hlftπ, hqcπ, ⟨?_⟩⟩
  exact NatIso.ofComponents (fun V => Iso.refl _) (fun f => by ext u; rfl) ≪≫ e_nat
end HodgeAtoms.Stack
