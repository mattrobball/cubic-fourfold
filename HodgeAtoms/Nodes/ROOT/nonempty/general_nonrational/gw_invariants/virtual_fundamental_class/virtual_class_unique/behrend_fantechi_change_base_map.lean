module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConePresentation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.Concepts.bf_cone_realizes_obstruction_arrow
import HodgeAtoms.Nodes.Concepts.bf_cone_realizes_obstruction_arrow.api
import HodgeAtoms.Nodes.Concepts.bf_cone_quotient_chart_on_slice.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.chartwise_normal_cone_etale_base.api
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)

/-- A relative Behrend–Fantechi cone witness depends only on the underlying stack and map to the
base: changing the structure map of the base stack `B` to the base scheme, with the same
underlying stack and the same underlying map `p`, transports the witness. -/
def behrendFantechiConeWitness_change_base_map
    {B0 : StackInGroupoids.{0}}
    {bb bb' : StackInGroupoids.Hom B0 (schemeStack S)}
    {X : StackOver S} {b : ℤ}
    (hX : DM X)
    (hB : SmoothAlgebraicStackOfDimension (⟨B0, bb⟩ : StackOver S) b)
    (hB' : SmoothAlgebraicStackOfDimension (⟨B0, bb'⟩ : StackOver S) b)
    (f : StackInGroupoids.Hom X.X B0)
    (hp : ∀ (T : Scheme.{0}) (x : X.X.toSchPseudofunctor.obj (.mk (op T))),
      (⟨B0, bb⟩ : StackOver S).str ((f.app (.mk (op T))).toFunctor.obj x) = X.str x)
    (hp' : ∀ (T : Scheme.{0}) (x : X.X.toSchPseudofunctor.obj (.mk (op T))),
      (⟨B0, bb'⟩ : StackOver S).str ((f.app (.mk (op T))).toFunctor.obj x) = X.str x)
    (E : RelativePerfectObstructionTheory f hX.1 hB.1)
    {r₁ r₀ : ℕ}
    (W : BehrendFantechiConeWitness hX hB (StackOver.Hom.mk' f hp) E r₁ r₀) :
    BehrendFantechiConeWitness hX hB' (StackOver.Hom.mk' f hp') E r₁ r₀ := by
  let p : StackOver.Hom X (⟨B0, bb⟩ : StackOver S) := StackOver.Hom.mk' f hp
  let p' : StackOver.Hom X (⟨B0, bb'⟩ : StackOver S) := StackOver.Hom.mk' f hp'
  let P := W.presentation
  let P' : BehrendFantechiConePresentation hX hB' p' E r₁ r₀ :=
    { ambient := P.ambient
      cone := P.cone
      bundle := P.bundle
      bundleDM := P.bundleDM
      quotient := P.quotient
      projection := P.projection
      projectionFlat := P.projectionFlat
      projectionDim := P.projectionDim
      obstructionRanks := P.obstructionRanks
      homotopy := P.homotopy
      coneProjectionAgreement := P.coneProjectionAgreement
      translationQuotient := P.translationQuotient
      chartwiseNormalCone := by
        rcases P.chartwiseNormalCone with
          ⟨atlas, normal, normalProjection, toAmbient, toAmbientOver, hCNC⟩
        refine ⟨atlas, normal, normalProjection, toAmbient, toAmbientOver, ?_⟩
        rw [chartwiseNormalCone_iff] at hCNC ⊢
        exact hCNC }
  let G := W.geometry
  let G' : E.ConeHypotheses hX hB' p' r₁ r₀ :=
    { locallyFiniteType := G.locallyFiniteType
      relativeDM := G.relativeDM
      charts := G.charts
      perfect := G.perfect
      ranks := G.ranks }
  exact
    { presentation := P'
      M₁ := W.M₁
      M₀ := W.M₀
      δ := W.δ
      V₁ := W.V₁
      V₀ := W.V₀
      bundleEq := W.bundleEq
      projectionEq := W.projectionEq
      dualIso₀ := W.dualIso₀
      dualIso₁ := W.dualIso₁
      dualIsoEq := W.dualIsoEq
      quotientChartMap := W.quotientChartMap
      quotientTrivialization := W.quotientTrivialization
      quotientRestriction := W.quotientRestriction
      quotientChartEquiv := W.quotientChartEquiv
      quotientChartSections := W.quotientChartSections
      quotientHeQ := W.quotientHeQ
      quotientSectionProjection := W.quotientSectionProjection
      quotientTriangle := W.quotientTriangle
      quotientCommutation := W.quotientCommutation
      quotientUniversalSection := W.quotientUniversalSection
      quotientCommutationLaw := W.quotientCommutationLaw
      geometry := G'
      realizesMorphism := by
        have hOld := W.realizesMorphism
        rw [bfConeRealizesObstructionArrow_iff] at hOld ⊢
        rcases hOld with
          ⟨F, hF, hStk, site, e, overBase, hM, a, hComp, hSheaf, hLoc, hFl, hAb, A, Q, hchart⟩
        refine ⟨F, hF, hStk, site, e, overBase, hM, a, hComp, hSheaf, hLoc, hFl, hAb, A, Q, ?_⟩
        simp only [StackOver.Hom.mk', CategoryTheory.Over.homMk_left] at hchart ⊢
        dsimp only [P'] at ⊢
        exact bfConeQuotientChartOnSlice_ofRealizesConeEmbedding _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (bfConeQuotientChartOnSlice_toRealizesConeEmbedding (B := (⟨B0, bb⟩ : StackOver S))
            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hchart)
      conePullbackMap := W.conePullbackMap
      conePullbackSquare := W.conePullbackSquare
      conePullbackApex := W.conePullbackApex
      conePullbackFst := W.conePullbackFst
      conePullbackSnd := W.conePullbackSnd
      coneDimension := W.coneDimension }

/-- The Behrend–Fantechi virtual class does not change when the base stack structure map to the
base scheme is changed, keeping the underlying base stack, the underlying map, and the witness. -/
theorem behrendFantechiVirtualClass_change_base_map
    {B0 : StackInGroupoids.{0}}
    {bb bb' : StackInGroupoids.Hom B0 (schemeStack S)}
    {X : StackOver S} {b : ℤ}
    (hX : DM X)
    (hB : SmoothAlgebraicStackOfDimension (⟨B0, bb⟩ : StackOver S) b)
    (hB' : SmoothAlgebraicStackOfDimension (⟨B0, bb'⟩ : StackOver S) b)
    (f : StackInGroupoids.Hom X.X B0)
    (hp : ∀ (T : Scheme.{0}) (x : X.X.toSchPseudofunctor.obj (.mk (op T))),
      (⟨B0, bb⟩ : StackOver S).str ((f.app (.mk (op T))).toFunctor.obj x) = X.str x)
    (hp' : ∀ (T : Scheme.{0}) (x : X.X.toSchPseudofunctor.obj (.mk (op T))),
      (⟨B0, bb'⟩ : StackOver S).str ((f.app (.mk (op T))).toFunctor.obj x) = X.str x)
    (E : RelativePerfectObstructionTheory f hX.1 hB.1)
    {r₁ r₀ : ℕ}
    (W : BehrendFantechiConeWitness hX hB (StackOver.Hom.mk' f hp) E r₁ r₀) :
    behrendFantechiVirtualClass hX hB (StackOver.Hom.mk' f hp) E W =
      behrendFantechiVirtualClass hX hB' (StackOver.Hom.mk' f hp') E
        (behrendFantechiConeWitness_change_base_map hX hB hB' f hp hp' E W) := by
  rw [behrendFantechiVirtualClass_eq, behrendFantechiVirtualClass_eq]
  rfl

end HodgeAtoms.Stack
