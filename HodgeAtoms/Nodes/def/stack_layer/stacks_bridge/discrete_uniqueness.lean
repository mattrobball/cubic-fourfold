module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import StacksFrontier.AlgebraicGeometry.Stacks.NoetherianValuativeCriterionSeparated
public import StacksFrontier.AlgebraicGeometry.Stacks.StructureMorphism

import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.valuative_restriction_hom_comparison
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.isom_space_presentation
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.quasi_compact_toYoneda_id
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.quasi_separated_toYoneda_id
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_isom_points_exists_pair_of_point
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_isom_points_isomSpace_iso_spaceRestriction
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_isom_points_relVert_isom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
import StacksFrontier.AlgebraicGeometry.Spaces.ProperSmallerBase
import StacksFrontier.AlgebraicGeometry.Stacks.RelativePropertyRelocalize

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- The discrete valuative uniqueness hypothesis implies StacksFrontier's
`ValuativeCriterion.DiscreteUniqueness` for the structure morphism of
`toAlgebraicStack B S hS 𝒳`: the hypothesis gives, for any two `R`-points over a DVR
`R → K` over `S`, a unique isomorphism over `R` restricting to a prescribed isomorphism
over `K`, and transporting this along the comparison between dotted arrows and
`R`-isomorphisms shows every dotted-arrow category over a discrete valuation ring is a
setoid with one isomorphism class. -/
@[blueprint "def.stack_layer.stacks_bridge.discrete_uniqueness"]
theorem discreteUniqueness_toAlgebraicStack
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (hval : ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
        (sR : Spec (CommRingCat.of R) ⟶ S)
        (x y : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of R))⟩),
        𝒳.str x = sR → 𝒳.str y = sR →
        ∀ ι : (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R K))).op.toLoc).toFunctor.obj x ≅
            (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R K))).op.toLoc).toFunctor.obj y,
          ∃! φ : x ≅ y, (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R K))).op.toLoc).toFunctor.mapIso φ = ι) :
    Stacks.AlgebraicGeometry.Stack.ValuativeCriterion.DiscreteUniqueness B S hS
      (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
        (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA)) := by
  rw [toAlgebraicStack_eq B S hS 𝒳 h𝒳 hA]
  intro D hD
  let := D.ring
  let := D.domain
  let := D.valuation
  let := hD
  have hrestrict : ∀ (a b : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS D.whole ⟶
      toCatFiberedInGroupoids B S hS 𝒳)
      (ι : (D.j ≫ a) ⟶ (D.j ≫ b)),
      ∃! θ : a ⟶ b, Bicategory.whiskerLeft D.j θ = ι := by
    intro a b ι
    obtain ⟨sR, x, y, hx, hy, E, EK, hE⟩ :=
      valuative_restriction_hom_comparison B S hS 𝒳 D.R D.generic D.whole
        D.generic_iso D.whole_iso D.inclusion D.inclusion_spec D.j D.j_canonical a b
    obtain ⟨φ, hφ, huniq⟩ := hval D.R (FractionRing D.R) sR x y hx hy (EK ι)
    refine ⟨E.symm φ, ?_, ?_⟩
    · apply EK.injective
      rw [hE, Equiv.apply_symm_apply, hφ]
    · intro θ hθ
      apply E.injective
      rw [Equiv.apply_symm_apply]
      apply huniq
      rw [← hE, hθ]
  have hthin : ∀ {a b : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS D.whole ⟶
      Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS (Over.mk (𝟙 (B.obj hS)))}
      (α β : a ⟶ b), α = β := by
    intro a b α β
    apply Bicategory.InducedBicategory.hom₂_ext
    apply BasedNatTrans.ext
    ext z
    have hfaith : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
        (Over.mk (𝟙 (B.obj hS)))).val.p.Faithful :=
      inferInstanceAs (Over.forget (Over.mk (𝟙 (B.obj hS)) : Stacks.AlgebraicGeometry.BigFppfOver B S hS)).Faithful
    apply hfaith.map_injective
    rw [IsHomLift.fac' _ (𝟙 ((Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS D.whole).val.p.obj z)) (α.hom.toNatTrans.app z),
      IsHomLift.fac' _ (𝟙 ((Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS D.whole).val.p.obj z)) (β.hom.toNatTrans.app z)]
  have hhom : ∀ a b : Stacks.CategoryTheory.DottedArrow D.x D.j
      (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
        ⟨toCatFiberedInGroupoids B S hS 𝒳,
          isAlgebraicStack_toCatFiberedInGroupoids B S hS 𝒳 h𝒳 hA⟩).hom D.y D.γ,
      ∃! θ : a ⟶ b, Bicategory.whiskerLeft D.j θ.θ = a.α ≫ inv b.α := by
    intro a b
    obtain ⟨θ, hθ, huniq⟩ := hrestrict a.a b.a (a.α ≫ inv b.α)
    refine ⟨⟨θ, ?_, hthin _ _⟩, hθ, ?_⟩
    · rw [hθ]
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    · intro ψ hψ
      apply Stacks.CategoryTheory.DottedArrow.Hom.ext
      exact huniq ψ.θ hψ
  constructor
  · refine (Stacks.isSetoid_iff _).2 ⟨fun f => inferInstance, ?_⟩
    intro a θ
    obtain ⟨φ, hφ, huniq⟩ := hhom a a
    have heq : ∀ ψ : a ⟶ a, Bicategory.whiskerLeft D.j ψ.θ = a.α ≫ inv a.α := by
      intro ψ
      calc Bicategory.whiskerLeft D.j ψ.θ =
          (Bicategory.whiskerLeft D.j ψ.θ ≫ a.α) ≫ inv a.α := by simp
        _ = a.α ≫ inv a.α := by rw [← ψ.cond_α]
    exact (huniq θ (heq θ)).trans (huniq (𝟙 a) (heq (𝟙 a))).symm
  · intro a b
    obtain ⟨φ, _, _⟩ := hhom a b
    exact ⟨asIso φ⟩

/-- **Quasi-separatedness across the bridge.** If the diagonal of `𝒳` is quasi-compact and
quasi-separated, then the structure morphism of `toAlgebraicStack B S hS 𝒳` is quasi-separated
in StacksFrontier's sense: its relative diagonal is quasi-compact and quasi-separated. -/
@[blueprint "def.stack_layer.stacks_bridge.discrete_uniqueness.isQuasiSeparated_toAlgebraicStack"]
theorem isQuasiSeparated_toAlgebraicStack
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (hΔ : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal 𝒳.X) :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsQuasiSeparated B S hS
      (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
        (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA)) := by
  rw [toAlgebraicStack_eq]
  apply (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isQuasiSeparated_iff_forall B S hS _).2
  intro U y hy F hF hE
  obtain ⟨a, b, ha, hb, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩ :=
    exists_pair_of_point_twoFibreProduct.{u, w} B S hS 𝒳 h𝒳 hA U y hy
  obtain ⟨R, hqc, hqs⟩ := hΔ U.left.obj a b
  obtain ⟨iA⟩ := isomSpace_iso_spaceRestriction_isomSpace B S hS 𝒳 U
    (Stacks.CategoryTheory.Functor.sliceValue (toCatFiberedInGroupoids B S hS 𝒳).val.p U (Y₁' y) (h1' hy))
    (Stacks.CategoryTheory.Functor.sliceValue (toCatFiberedInGroupoids B S hS 𝒳).val.p U (Y₂' y) (h2' hy))
    a b ha hb e₁ e₂ he₁ he₂ R
  obtain ⟨iI⟩ := iso_isomSpace_of_equivalenceOver_point.{u, w} B S hS
    (Stacks.AlgebraicGeometry.Stack.structureMorphism.{u, w} B S hS
      ⟨toCatFiberedInGroupoids B S hS 𝒳,
        isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩)
    (inferInstanceAs (CategoryTheory.Over.forget (Over.mk (𝟙 (B.obj hS)))).Faithful :
      (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS
        (Over.mk (𝟙 (B.obj hS)))).val.val.p.Faithful)
    U y hy F hF hE
  let G := (spaceRestriction B U.left.obj U.left.property R.isomSpace R.isomToBase).toFunctor
  let e : F ≅ G := iI.trans iA
  have hG := Stacks.AlgebraicGeometry.isAlgebraicSpace_of_iso B U.left.obj U.left.property e.symm hF
  have hR := relativeDiagonalTest_isomSpace_algebraic R
  obtain ⟨π, hπ⟩ := exists_etalePresentation_isomSpace_contains B 𝒳 hA U.left.property a b R
  have hqcG := (isQuasiCompact_toYonedaId_iff_isQuasiCompactHom B S hS U
    R.isomSpace hR R.isomToBase π hπ hG).2 hqc
  have hqsG := isQuasiSeparated_toYonedaId_of_isQuasiSeparatedHom B U.left.obj
    U.left.property R.isomSpace hR R.isomToBase hG hqs
  have hterm : Limits.IsTerminal (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property)))) :=
    (Over.mkIdTerminal (X := B.obj U.left.property)).isTerminalObj yoneda _
  have he : e.hom ≫ Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property G =
      Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property F := hterm.hom_ext _ _
  have hqcF : Stacks.AlgebraicGeometry.Space.IsQuasiCompact B U.left.obj U.left.property
      (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property F) := by
    rw [← he, Stacks.AlgebraicGeometry.Space.isQuasiCompact_isIso_comp_iff]
    exact hqcG
  have hqsF : Stacks.AlgebraicGeometry.Space.IsQuasiSeparated B U.left.obj U.left.property
      (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property F) := by
    rw [← he, Stacks.AlgebraicGeometry.Space.isQuasiSeparated_isIso_comp_iff]
    exact hqsG
  have : (Stacks.AlgebraicGeometry.Space.quasiCompactProperty B S hS).RespectsIso :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : (Stacks.AlgebraicGeometry.Space.quasiSeparatedProperty B S hS).RespectsIso :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  constructor
  · apply (Stacks.AlgebraicGeometry.Stack.prop_algebraicSpaceMap_iff B S hS
      (Stacks.AlgebraicGeometry.Space.quasiCompactProperty B S hS) U F hF).2
    exact (Stacks.AlgebraicGeometry.Space.isQuasiCompact_relocalizeToYoneda_iff B U.left.obj S U.left.property hS
      U.hom F).2 hqcF
  · apply (Stacks.AlgebraicGeometry.Stack.prop_algebraicSpaceMap_iff B S hS
      (Stacks.AlgebraicGeometry.Space.quasiSeparatedProperty B S hS) U F hF).2
    exact (Stacks.AlgebraicGeometry.Space.isQuasiSeparated_relocalizeToYoneda_iff B U.left.obj S U.left.property hS
      U.hom F).2 hqsF

end HodgeAtoms.Stack.StacksBridge
