module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.full_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleQuotient
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_conormal

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] HasDerivedCategory.standard

universe u

namespace HodgeAtoms.Stack

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b


set_option backward.isDefEq.respectTransparency false in
/-- The actual quotient kernels on the test and curve correspond by an
isomorphism computing both the values of ideal sections and the transport
of cotangent descent followed by conormal truncation. -/
theorem traceKernel_curve_coefficient {X X' : AlgSpace.{u}} {T T' : Scheme.{u}}
    (i : T ⟶ T') (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T) (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (sq : IsPullback j π π' (AlgSpace.ofScheme.map i)) (hp : HoldsViaSome @Flat π'.hom)
    (t : StackInGroupoids.Hom (ofAlgSpace X) (schemeStack T))
    (v : StackInGroupoids.Hom (ofAlgSpace X') (schemeStack T'))
    (e : Cell(ofAlgSpace X, schemeStack T; t, algebraicSpaceStackMap π))
    (e' : Cell(ofAlgSpace X', schemeStack T'; v, algebraicSpaceStackMap π'))
    (δ : Cell(ofAlgSpace X, schemeStack T'; t.vcomp (schemeStackMap i),
      (algebraicSpaceStackMap j).vcomp v))
    (B : RelativeDmCotangentPresentation (schemeStackMap i))
    (D : RelativeDmCotangentPresentation (algebraicSpaceStackMap j)) :
    let hF := schemeStack_isDeligneMumford T
    let hX := schemeStack_isDeligneMumford T'
    let hF' := algebraicSpace_isDeligneMumford X
    let hX' := algebraicSpace_isDeligneMumford X'
    let I := schemeStackMap i
    let J := algebraicSpaceStackMap j
    let ri := inducedEtaleRingedToposMorphism I hX hF
    let ri' := inducedEtaleRingedToposMorphism J hX' hF'
    let rg := inducedEtaleRingedToposMorphism t hF hF'
    let rf := inducedEtaleRingedToposMorphism v hX hX'
    let σ := (ringedToposIsoSymm (etaleRingedToposCompositionIso I t hX hF hF')).trans
      ((etaleRingedToposTwoCellIso hX hF' δ).trans
        (etaleRingedToposCompositionIso v J hX hX' hF'))
    let a := Sheaf.RingedToposMorphism.squareBaseRingMap ri ri' rf rg σ
    let hiq := squareZeroEtaleQuotient i hi
    let hjq := squareZeroEtaleQuotient_fullSpace i hi j π π' sq (traceKernel_space_flat π' hp)
    let l := dmCotangentPresentationIso hF hX I B
    let l' := dmCotangentPresentationIso hF' hX' J D
    let s := cotangentSquareZeroQuotientTruncation ri.structureMap hiq.1 hiq.2
    let s' := cotangentSquareZeroQuotientTruncation ri'.structureMap hjq.1 hjq.2.1
    let d := (RelativeDmCotangentDescent hF hF' hX.isAlgebraicStack hX'.isAlgebraicStack
      I J t v δ B D).val
    ∃ θ, isConormalSectionMap ri.structureMap ri'.structureMap rg a.1 θ ∧ IsIso θ ∧
      d ≫ l'.inv ≫ conormalTruncationMap s' =
        (dmStackDerivedPullback t hF hF').map (l.inv ≫ conormalTruncationMap s) ≫
          ringedToposSinglePullbackComparison rg (-1) _ ≫
          (DerivedCategory.singleFunctor _ (-1)).map θ := by
  intro hF hX hF' hX' I J ri ri' rg rf σ a hiq hjq l l' s s' d
  have H := traceKernel_curve_conormal hF hX hF' hX' (g := t) (h := v) δ B D
  unfold IsConormalBaseChange at H
  obtain ⟨θ, hθ, hcomp⟩ := H hiq.1 hiq.2 hjq.1 hjq.2.1
  exact ⟨θ, hθ, traceKernel_curve_square i hi j π π' sq hp t v e e' δ hF hX hF' hX' θ hθ, hcomp⟩

end HodgeAtoms.Stack
