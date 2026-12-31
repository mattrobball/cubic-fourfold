module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.def.iritani.borel_marking_symmetry.value_perm.api
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.last.api

public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex

public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.canonical

public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.marked_line.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.section_operation

public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.def.iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.cartier_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
public noncomputable section
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open AlgebraicTopology.Singular HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism
  structureSheafCommRing rationalSectionRepresentative.pullback

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "S" => Spec (CommRingCat.of ℂ)

/-- An ordinary stable map presents a mixed scheme chart if its trivial torsor object is isomorphic to the projection of the chart to the quotient. -/
def IsMixedForgetChart
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    (n s : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    {A : StackOver S} (V : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack V) A.X)
    (g : V ⟶ S) :
    letI := degreeStableMapProperty_isClosed Y (n + 2) β
    let U := (degreeStableMapProperty Y (n + 2) β).fullsubcategory
    U.obj ⟨op (Over.mk g)⟩ → Prop := by
  letI := degreeStableMapProperty_isClosed Y (n + 2) β
  refine fun ξ => ?_
  let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let H := stableMapEquivariantChowStack Y T hT (n + 2) β (𝟙 T)
  let a := mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s+1) (by omega)
  let r := a.toQuotient (stackActionQuotientForget T H.stack H.action)
  let t := stackActionQuotientAtlasMap T H.stack H.action
  let x := (p.app ⟨op V⟩).toFunctor.obj ⟨⟨𝟙 V⟩⟩
  let y := SliceExtension.mk (F := (degreeStableMapProperty Y (n+2) β).fullsubcategory) g ξ
  exact ∃ l : StackInGroupoids.Hom A.X (stackActionQuotient T H.stack H.action).X,
    HEq l r.left ∧ Nonempty ((l.app ⟨op V⟩).toFunctor.obj x ≅ (t.left.app ⟨op V⟩).toFunctor.obj y)

end HodgeAtoms
