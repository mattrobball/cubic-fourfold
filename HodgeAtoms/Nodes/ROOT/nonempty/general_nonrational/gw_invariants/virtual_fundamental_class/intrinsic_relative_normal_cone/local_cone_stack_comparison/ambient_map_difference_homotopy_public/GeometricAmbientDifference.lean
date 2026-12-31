module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.geometric_relative_ambient_difference

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_difference_models_public.AmbientDifferenceModels
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_map_difference_homotopy_public.RelativeAmbientConeHomotopy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Artinian

public noncomputable section

open CategoryTheory Bicategory Pseudofunctor AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

namespace HodgeAtoms.Stack

local notation "SS" X:arg => StackInGroupoids.toSchPseudofunctor (schemeStack X)
local notation "PB" f:arg => Scheme.Modules.pullback f







set_option backward.isDefEq.respectTransparency false in
/-- A specified cone homotopy packages one specified geometric ambient difference. -/
def GeometricAmbientDifference
    {B : Scheme.{0}} {S : StackOver B} {P P' U U' : Over B}
    (p : SS P.left ⟶ S.X.toSchPseudofunctor) (p' : SS P'.left ⟶ S.X.toSchPseudofunctor)
    (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U) [IsClosedImmersion i.left]
    [IsClosedImmersion i'.left] (q₀ q₁ : P' ⟶ P)
    (overS₀ : (show SS P'.left ⟶ S.X.toSchPseudofunctor from
      (schemeStackMap q₀.left).vcomp p) ≅ p')
    (overS₁ : (show SS P'.left ⟶ S.X.toSchPseudofunctor from
      (schemeStackMap q₁.left).vcomp p) ≅ p')
    (sq₀ : i' ≫ q₀ = h ≫ i) (sq₁ : i' ≫ q₁ = h ≫ i)
    (M : AmbientDifferenceModels p p' i.left i'.left h.left)
    (Δ : (PB h.left).obj ((PB i.left).obj M.Ω) ⟶ (Scheme.Hom.conormal i'.left).obj)
    (homotopy : RelativeAmbientConeHomotopy U'.left) : Prop :=
  IsGeometricRelativeAmbientDifference i.left i'.left h.left M.Ω M.chartIso
    q₀.left q₁.left overS₀ overS₁ Δ ∧
  let I := (PB h.left).obj (Scheme.Hom.conormal i.left).obj
  let I' : Scheme.Modules _ := (Scheme.Hom.conormal i'.left).obj
  let V := (PB h.left).obj ((PB i.left).obj M.Ω)
  let V' := (PB i'.left).obj M.Ω'
  let c₀ := conormalSquareMap (i := i.left) (i' := i'.left) (h := h.left) (q := q₀.left)
    (congrArg Over.Hom.left sq₀)
  let c₁ := conormalSquareMap (i := i.left) (i' := i'.left) (h := h.left) (q := q₁.left)
    (congrArg Over.Hom.left sq₁)
  let dh := (PB h.left).map M.d
  ∃ hdi : dh ≫ Δ = c₁ - c₀,
    ∃ hdq : Δ ≫ M.d' = M.diff₁ - M.diff₀,
    ∃ hchain₀ : c₀ ≫ M.d' = dh ≫ M.diff₀,
    ∃ hchain₁ : c₁ ≫ M.d' = dh ≫ M.diff₁,
    ∃ cone : RelativeDifferenceInducesConeHomotopy M.d' dh M.diff₀ M.diff₁ c₀ c₁ Δ hdq hdi,
    homotopy = ⟨I, I', V, V', dh, M.d', M.diff₀, M.diff₁, c₀, c₁,
      hchain₀, hchain₁, { hom := Δ, comm := hdi.symm, right_comm := hdq }, cone⟩

end HodgeAtoms.Stack
