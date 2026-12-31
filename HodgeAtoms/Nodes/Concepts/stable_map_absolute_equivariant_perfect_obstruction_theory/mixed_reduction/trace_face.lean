module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_property
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.prestable_geometric_stack_fibres
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_property_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_two_objects
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareUniqueness.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.coefficient_comparison_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.finite_locally_free.api
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MonoidalCategory MonoidalClosed Bicategory
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack


local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "D[" X "]" => DerivedCategory (Mod[X])

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false



local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
set_option cleanup.letToHave false

/-- A trace-preserving comparison of shifted lines commutes with Cartesian
pullback whenever the trace comparison on the pulled-back curve is unique. -/
theorem normalizedTraceIso_pullback
    {X S Y T : StackInGroupoids.{0}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {q : StackInGroupoids.Hom Y T}
    (sq : @TwoCartesianSquareAt _ _ _ _ _ Y.toSchPseudofunctor f g k q)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hf : hasAffineNodalSchemeCharts f) (hq : hasAffineNodalSchemeCharts q)
    {tr₁ tr₂ : SchemeNodalTraceFamily.{0}}
    (A : NodalTraceDescentSystem tr₁) (B : NodalTraceDescentSystem tr₂) :
    let D := (A.descent f hX hS hf).data
    let E := (B.descent f hX hS hf).data
    let D' := (A.descent q hY hT hq).data
    let E' := (B.descent q hY hT hq).data
    let a := shiftedLinePullback E[k,hX,hY] _ _ (A.lineBaseChange sq hX hS hY hT hf hq).hom
    let b := shiftedLinePullback E[k,hX,hY] _ _ (B.lineBaseChange sq hX hS hY hT hf hq).hom
    let F := unboundedTotalDirectImage E[f,hS,hX]
    let R := unboundedTotalDirectImage E[q,hT,hY]
    ∀ (i : (Shift[X]).obj D.line ≅ (Shift[X]).obj E.line)
      (j : (Shift[Y]).obj D'.line ≅ (Shift[Y]).obj E'.line),
      F.map i.hom ≫ (E.trace ≫ (etaleDerivedTensorUnitIso S).inv) =
        D.trace ≫ (etaleDerivedTensorUnitIso S).inv →
      (∀ j' : (Shift[Y]).obj D'.line ≅ (Shift[Y]).obj E'.line,
        R.map j'.hom ≫ (E'.trace ≫ (etaleDerivedTensorUnitIso T).inv) =
          D'.trace ≫ (etaleDerivedTensorUnitIso T).inv → j' = j) →
      (dmStackDerivedPullback k hX hY).map i.hom ≫ b = a ≫ j.hom := by
  intro D E D' E' a b F R i j hi hu
  let J := dmStackDerivedPullback k hX hY
  let G := dmStackDerivedPullback g hS hT
  have hD : SheafOfModules.isFiniteLocallyFree (Oet[X]) D.line := by
    have := D.invertible
    exact ⟨inferInstance, inferInstance⟩
  have hE : SheafOfModules.isFiniteLocallyFree (Oet[X]) E.line := by
    have := E.invertible
    exact ⟨inferInstance, inferInstance⟩
  have : IsIso a := shiftedLinePullback_isIso_of_finiteLocallyFree E[k,hX,hY] _ _
    (A.lineBaseChange sq hX hS hY hT hf hq) hD
  have : IsIso b := shiftedLinePullback_isIso_of_finiteLocallyFree E[k,hX,hY] _ _
    (B.lineBaseChange sq hX hS hY hT hf hq) hE
  let j' := (asIso a).symm ≪≫ J.mapIso i ≪≫ asIso b
  have hj : a ≫ j'.hom = J.map i.hom ≫ b := by
    change a ≫ inv a ≫ J.map i.hom ≫ b = _
    rw [IsIso.hom_inv_id_assoc]
  let c := nodalCartesianDerivedComparison sq hX hS hY hT ((Shift[X]).obj D.line)
  let d := nodalCartesianDerivedComparison sq hX hS hY hT ((Shift[X]).obj E.line)
  have h₁ := A.traceBaseChange sq hX hS hY hT hf hq
  have h₂ := B.traceBaseChange sq hX hS hY hT hf hq
  dsimp only at h₁ h₂
  rw [nodalCartesianTraceBaseChange_def] at h₁ h₂
  have : IsIso (c ≫ R.map a) := h₁.1
  have hnat : G.map (F.map i.hom) ≫ d = c ≫ R.map (J.map i.hom) :=
    nodalCartesianDerivedComparison_naturality sq hX hS hY hT i.hom
  have htrace : F.map i.hom ≫ E.trace = D.trace := by
    rw [← cancel_mono (etaleDerivedTensorUnitIso S).inv, Category.assoc, hi]
  have eq : R.map j'.hom ≫ E'.trace = D'.trace := by
    rw [← cancel_epi (c ≫ R.map a), Category.assoc c, ← Category.assoc (R.map a),
      ← R.map_comp, hj, R.map_comp, Category.assoc, ← Category.assoc c, ← hnat,
      Category.assoc, ← Category.assoc d, h₂.2, h₁.2, ← Category.assoc]
    exact congrArg (fun m => m ≫ etaleStructureSheafPullback g hS hT)
      ((G.map_comp (F.map i.hom) E.trace).symm.trans (congrArg G.map htrace))
  have He := hu j' (by rw [← Category.assoc, eq])
  rw [← He, hj]

end HodgeAtoms.Stack
