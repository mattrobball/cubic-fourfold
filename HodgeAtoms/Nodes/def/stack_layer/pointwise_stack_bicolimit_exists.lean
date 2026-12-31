module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.pointwise_stack_bicolimit
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.pointwise_stack_bicolimit_exists.common_stage_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.pointwise_stack_bicolimit_exists.fppf_stackification
import HodgeAtoms.Nodes.«def».stack_layer.filtered_bicolimit_of_stacks.stackification_of_bicolimit_cocone

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- A filtered diagram of fppf stacks admitting a small, filtered cofinal category
has a pointwise bicolimit of groupoids, whose stackification is its stack bicolimit. -/
@[blueprint "pointwise_stack_bicolimit_exists"]
theorem pointwiseStackBicolimit_exists {S : Scheme.{u}}
    {I : Type (u + 1)} [Category.{u} I] [IsFiltered I]
    (D : LocallyDiscrete I ⥤ᵖ StackInGroupoidsOn.{u + 1, u, u, u + 1}
      (Scheme.fppfTopology.over S))
    {K : Type u} [Category.{u} K] [IsFiltered K] (E : K ⥤ I)
    (cofinal : ∀ i, IsFiltered (StructuredArrow i E)) :
    Nonempty (PointwiseStackBicolimit (Scheme.fppfTopology.over S) D) := by
  haveI : CommonStage.SmallHoms (Scheme.fppfTopology.over S) D :=
    (CommonStage.smallHoms_of_cofinal (Scheme.fppfTopology.over S) D E cofinal).1
  obtain ⟨Q, hQ, q, hev, hq⟩ :=
    CommonStage.exists_pointwise_presentation (Scheme.fppfTopology.over S) D
  obtain ⟨St⟩ := fppfStackification_exists S Q hQ
  obtain ⟨p, hp, hcmp⟩ :=
    stackificationOfBicolimitCocone_spec (Scheme.fppfTopology.over S) D Q hQ q hq St
  exact ⟨{
    pointwise := Q
    isGroupoid := hQ
    pointwiseCocone := q
    eval_isBicolimit := hev
    stackification := St
    cocone := p
    stackification_compare := hcmp
    isBicolimit := hp }⟩

end HodgeAtoms
