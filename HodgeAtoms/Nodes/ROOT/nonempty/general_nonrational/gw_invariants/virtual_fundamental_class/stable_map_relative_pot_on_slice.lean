module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_trace_on_composite_scheme_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_type.pushforward_finite_type_for_coherent_module.local_finite_type_from_open_cover_public.instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
public import HodgeAtoms.Nodes.«def».stack_layer.has_separated_unramified_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.CategoryTheory.Abelian.Preradical.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.Galois.Basic
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Order.Category.OmegaCompletePartialOrder

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] smallEtaleHasDerivedCategory
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison

set_option synthInstance.maxSize 512
set_option quotPrecheck false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option cleanup.letToHave false in
/-- Data packaging the Behrend–Fantechi stable-map relative perfect obstruction theory
`RelativePerfectObstructionTheory` on a stack `moduli` over a base scheme `S` with smooth target
morphism `y : Y ⟶ S` and universal square `(p : M → B, q : C → B, π : U → M, ρ : U → C,
eComm : π ∘ p ≅ ρ ∘ q)` over a smooth algebraic base stack `B` of pure dimension `baseDim`. -/
@[blueprint "stable_map_relative_pot_on_slice"]
structure StableMapRelativePOTData
    {Y S : Scheme.{u}} (y : Y ⟶ S) [Smooth y]
    (baseDim : ℤ)
    (moduli : StackOver S)
    {B C U : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B)
    (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U moduli.X)
    (ρ : StackInGroupoids.Hom U C)
    (eComm : Cell(U, B; π.vcomp p, ρ.vcomp q))
    (isTargetLift : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop) where
  hM : IsDeligneMumford moduli.X
  hSep : dmFiniteTypeProperStacks.IsSeparatedStack moduli
  hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack moduli
  hU : IsDeligneMumford U
  hB : IsAlgebraicStack B
  hC : IsAlgebraicStack C
  h : StackInGroupoids.Hom C (schemeStack S)
  b : StackInGroupoids.Hom B (schemeStack S)
  F : StackInGroupoids.Hom U (schemeStack Y)
  eF : Cell(U, schemeStack S; F.vcomp (schemeStackMap y), ρ.vcomp h)
  hp : HasSeparatedUnramifiedDiagonal p
  hρ : IsRepresentableWith (fun _ _ _ => True) ρ
  tr : SchemeNodalTraceFamily.{u}
  system : NodalTraceDescentSystem tr
  hc : hasAffineNodalSchemeCharts π
  hB_dim : SmoothAlgebraicStackOfDimension (⟨B, b⟩ : StackOver S) baseDim
  pOver : StackOver.Hom moduli ⟨B, b⟩
  hpOver : (pOver.left : StackInGroupoids.Hom moduli.X B) = p
  a : SmoothAtlas B.toSchPseudofunctor
  a' : SmoothAtlas C.toSchPseudofunctor
  aS : SmoothAtlas (schemeStack S).toSchPseudofunctor
  pot : RelativePerfectObstructionTheory p hM hB
  valid :
    isTargetLift h F ∧
    Nonempty (Cell(C, schemeStack S; q.vcomp b, h)) ∧
    Nonempty (Cell(moduli.X, schemeStack S; p.vcomp b, moduli.toBase)) ∧
    IsNormalizedSchemeTraceFamily tr ∧
    nodalTraceOnCompositeSchemeTests π p hU hM hc system ∧
    StableMapObstructionComplexWith y p q π ρ eComm
      hM hU hB hC hρ h F eF system hc
      (fun condition => condition a a' aS)
      (fun _ I E φ =>
        ∃ (hPres : pot.presentation = I)
          (eE : DerivedCategory.Q.obj pot.resolution ≅ E),
          eE.hom ≫ φ = pot.morphism ≫
            eqToHom (congrArg (fun P => P.cotangentObject hM hB) hPres))

end HodgeAtoms.Stack
