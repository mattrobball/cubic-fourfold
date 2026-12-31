module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.algebraic_space_stack_map

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.space_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_flat.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.space_pullback.api
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening.api
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks.of_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b


set_option backward.isDefEq.respectTransparency false in
/-- On the curve of a lifting test, the coefficient of conormal descent
is invertible for the given projections, even if these are only identified
with the space maps by comparison cells. -/
theorem traceKernel_curve_square {X X' : AlgSpace.{u}} {T T' : Scheme.{u}}
    (i : T ⟶ T') (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T) (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (sq : IsPullback j π π' (AlgSpace.ofScheme.map i)) (hp : HoldsViaSome @Flat π'.hom)
    (t : StackInGroupoids.Hom (ofAlgSpace X) (schemeStack T))
    (v : StackInGroupoids.Hom (ofAlgSpace X') (schemeStack T'))
    (e : Cell(ofAlgSpace X, schemeStack T; t, algebraicSpaceStackMap π))
    (e' : Cell(ofAlgSpace X', schemeStack T'; v, algebraicSpaceStackMap π'))
    (δ : Cell(ofAlgSpace X, schemeStack T'; t.vcomp (schemeStackMap i),
      (algebraicSpaceStackMap j).vcomp v))
    (hF : IsDeligneMumford (schemeStack T)) (hX : IsDeligneMumford (schemeStack T'))
    (hF' : IsDeligneMumford (ofAlgSpace X)) (hX' : IsDeligneMumford (ofAlgSpace X')) :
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
    ∀ θ, isConormalSectionMap ri.structureMap ri'.structureMap rg a.1 θ → IsIso θ := by
  have : AlgebraicGeometry.IsClosedImmersion i :=
    ((HodgeAtoms.Nodes.«def».c.square_zero_thickening.isSquareZeroThickening_iff i).mp hi).1
  exact isIso_of_isConormalSectionMap hF hX hF' hX' (schemeStackMap i) v t
    (algebraicSpaceStackMap j) δ (schemeStackMap_isClosedImmersion i)
    (isFlatMorphismDMStacks_of_isRepresentableWith v
      (isRepresentableWith_of_iso e'.symm (traceKernel_space_flat π' hp)))
    (traceKernel_twoCartesian_of_pullback sq t v e e' δ)

end HodgeAtoms.Stack
