module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.bf_cone_realizes_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.cone_of_charts
import HodgeAtoms.Nodes.Concepts.graded_cone_chart_identification.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.cone_dimension_transport
import HodgeAtoms.Nodes.Concepts.bf_cone_realizes_obstruction_arrow.api
import HodgeAtoms.Nodes.Concepts.bf_cone_quotient_chart_on_slice.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TensorProduct Bicategory Order
open Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans Classical Bicategory

namespace HodgeAtoms.Stack

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

attribute [local instance] smallEtaleHasDerivedCategory

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)

/-- The presentation-compatible closed subcone realizing the obstruction arrow has
dimension `b` over the ambient stack, at every geometric point. -/
@[blueprint "bf_cone_dimension"]
theorem coneDimension_of_realized {X B : StackOver S} {b : ℤ}
    (hX : DM X) (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (h : E.ConeHypotheses hX hB p r₁ r₀)
    (M₁ M₀ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r₁ M₁)
    (Q : BehrendFantechiQuotientPart X hX.1 M₀ M₁ δ V₁)
    (hQeq : Q.ambient.toBase = Q.ambientProj.vcomp X.toBase)
    (cone : PresentationCompatibleClosedSubconeStack X Q.ambient.X)
    (hp : cone.p = Q.ambientProj)
    (hreal : BfConeRealizesObstructionArrow.{0, 0} hX.1 hB.1 p E cone V₁
      (Q.bundleEq ▸ Q.quotient).left) :
    ∀ x : GeometricPoint (cone.subcone.toStackOver Q.ambient).X,
      HasDimensionAt (cone.subcone.toStackOver Q.ambient) x b := by
  obtain ⟨F, hF, hStk, site, e, overBase, hM, a, i1, i2, i3, hFl, hAb, A, P, hq⟩ :=
    (bfConeRealizesObstructionArrow_iff hX.1 hB.1 p E cone V₁ _).mp hreal
  letI := i1
  letI := i2
  letI := i3
  letI := hFl
  letI := hAb
  have R := bfConeQuotientChartOnSlice_toRealizesConeEmbedding.{0, 0} site hX.1 hB.1 hM e.inv overBase
    _ a A _ _ P cone V₁ _ hq
  obtain ⟨Krep, eK, KrepE, eKE, maps, chain, -, -, repMap, coneWithAction, localData, ambientEq,
    modelN, Ecal, image, model, picardMap, dualMap, ee, -, -, -, -, -, -, -, hdesc, -, -, -, -, -, -,
    -, -, ⟨hproj⟩, -, hext⟩ := R
  obtain ⟨incl, -, hrestr, -⟩ := hdesc
  obtain ⟨w, hinv, ⟨hover⟩⟩ := gradedChart_over _ _ _ _ _ _ _ hext
  -- the slice morphism over the base
  have hover1 : e.hom ≫ X.toBase ≅ (StackOver.ofSlice F hF hStk).toBase :=
    Bicategory.whiskerLeftIso e.hom overBase.symm ≪≫ (α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso e.unit.symm _ ≪≫ λ_ _
  let g : StackOver.Hom (StackOver.ofSlice F hF hStk) X := StackOver.Hom.mk' e.hom (fun T x =>
    Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj (Spec (CommRingCat.of K)))
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hover1
        (LocallyDiscrete.mk (op T)))).hom.app x))
  obtain ⟨hbase, -⟩ := sliceModel_baseChange (M := StackOver.ofSlice F hF hStk) (B := B)
    (e.hom ≫ p.left) (Over.w (g ≫ p)) hM.1 hM.2.2 hB.1
  have joint := dmToArtin_relativeConeEmbeddingCharts hM.1 hB.1 (e.hom ≫ p.left)
    (fun T t => (hbase T t).2)
  let pM : StackOver.Hom (StackOver.ofSlice F hF hStk) B :=
    Over.homMk (e.hom ≫ p.left) (Over.w (g ≫ p))
  have hC := coneOfCharts_hasDimensionAt (X := StackOver.ofSlice F hF hStk) hB hM.1 pM joint
    coneWithAction.1.coneProjection coneWithAction.2 localData.1 localData.2 incl hrestr
  have hD := closedSubstack_hasDimensionAt_of_cone_equivalence (M := StackOver.ofSlice F hF hStk)
    coneWithAction.1.coneProjection image.p image.subcone ee ⟨hproj⟩ hC
  refine inverseImage_hasDimensionAt_of_equivalence (Y := Q.ambient)
    (Z := ⟨Ecal, image.p.vcomp (StackOver.ofSlice F hF hStk).toBase⟩) w ⟨?_⟩
    image.subcone cone.subcone hinv hD
  exact hover ≪≫ eqToIso (by rw [hQeq, hp]; rfl)

end HodgeAtoms.Stack

