module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.EtaleTraceDualityBaseChangeSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.exact_pairing_single
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.chart_direct_image_perfect
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.internal_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.last_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalSchemeChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.EtaleTraceDualityBaseChangeSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality.api

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] derivedSheafMonoidalClosedData
attribute [local instance] pullback_symmetric_monoidal

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
set_option quotPrecheck false in
local notation "Db[" X "]" => DerivedCategory.{1} (Mod[X])
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
set_option quotPrecheck false in
local notation "Unit[" X "]" => Functor.obj (DerivedCategory.singleFunctor (Mod[X]) 0)
  (SheafOfModules.unit (ringCatSheaf (Ring[X])))
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
set_option quotPrecheck false in
local notation "Perfect[" X "]" => (etaleLocallyPerfect (StackInGroupoids.toSchPseudofunctor X)).FullSubcategory

set_option linter.style.haveILetI false in
/-- On a Cartesian square of Deligne–Mumford stacks, the étale trace-duality
base-change square for the degree-zero complex of a finite locally free module `V` follows
from: the isomorphism of derived base-change at `V[0]` for the given square and for the
dual-tensored coefficient (the content of the scheme-case comparison), isomorphism of the
coefficient line map, the isomorphism of derived base-change at `V[0]` for a chart `U`
whose derived direct images of finite locally free modules are perfect, and compatibility
of the two traces with the mate of the triangle comparison. Only charts, the monoidal
internal-dual comparison, and the last clause are used. -/
@[blueprint "etale_trace_duality_base_change_square_of_chart"]
theorem etaleTraceDualityBaseChangeSquare_of_chart
    {X S Y T : StackInGroupoids.{0}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {q : StackInGroupoids.Hom Y T}
    (sq : Square[Y.toSchPseudofunctor; k, q; f, g])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (V : Mod[X]) (hV : SheafOfModules.isFiniteLocallyFree (Oet[X]) V)
    (U : NodalSchemeChart f)
    (het : IsRepresentableWith (HoldsViaSome @Etale) U.toBase)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) U.toBase)
    (hperf : ∀ N : U.curve.Modules, Scheme.Modules.isFiniteLocallyFree U.curve N →
      Nodes.Concepts.schemeDerivedIsPerfect ((Stacks.Duality.derivedPushforward U.family).obj
        ((DerivedCategory.singleFunctor U.curve.Modules 0).obj N)))
    (hchart : IsIso (nodalCartesianDerivedComparison U.cartesian hX hS (DM[U.curve]) (DM[U.base])
      ((Single[X]).obj V)))
    (H : Db[X]) (H' : Db[Y])
    (lineComparison : (L(E[k,hX,hY])).obj H ⟶ H')
    (trace : (R(E[f,hS,hX])).obj H ⟶ Unit[S])
    (trace' : (R(E[q,hT,hY])).obj H' ⟶ Unit[T])
    (hLine : IsIso lineComparison)
    (hSquare : IsIso (nodalCartesianDerivedComparison sq hX hS hY hT ((Single[X]).obj V)))
    (hJOB3B : IsIso (nodalCartesianDerivedComparison sq hX hS hY hT
      ((ihom ((Single[X]).obj V)).obj (𝟙_ _) ⊗ H)))
    (hTraces :
      (mateEquiv
        (derivedPullbackDirectImageAdjunction _ _ E[f,hS,hX]).derivedAdj
        (derivedPullbackDirectImageAdjunction _ _ E[q,hT,hY]).derivedAdj
        (dmEtaleDerivedTriangleComparison g q (q.vcomp g) (Iso.refl _) hT hS hY ≪≫
          (dmEtaleDerivedTriangleComparison f k (q.vcomp g) (cartesianSquareCell sq)
            hX hS hY).symm).hom).app H ≫
        (R(E[q,hT,hY])).map lineComparison ≫ trace' =
      (L(E[g,hS,hT])).map trace ≫ etaleStructureSheafPullback g hS hT) :
    EtaleTraceDualityBaseChangeSquare sq hX hS hY hT ((Single[X]).obj V) H H'
      lineComparison trace trace' := by
  classical
  letI : (L(E[k,hX,hY])).Braided := pullback_symmetric_monoidal _ _ E[k,hX,hY]
  haveI := hLine
  haveI : IsIso (monoidalInternalDualComparison (L(E[k,hX,hY])) ((Single[X]).obj V)) :=
    isIso_monoidalInternalDualComparison_single V hV
  haveI : IsIso (dualTensorTransport (L(E[k,hX,hY]))
      (Iso.refl ((L(E[k,hX,hY])).obj ((Single[X]).obj V))) lineComparison) :=
    dualTensorTransport_isIso_of_isIso (L(E[k,hX,hY])) _ (h := lineComparison)
  have hP : ∃ P' : Perfect[S],
      Nonempty ((R(E[f,hS,hX])).obj ((Single[X]).obj V) ≅
        (etaleDerivedModuleEquivalence S hS).functor.obj P'.obj.obj) :=
    directImage_etalePerfect_of_chart hX hS U het hsurj V hV hchart hperf
  haveI := hJOB3B
  haveI : IsIso (nodalCartesianDerivedComparison sq hX hS hY hT ((Single[X]).obj V) ≫
      (R(E[q,hT,hY])).map (Iso.refl _).hom) := by
    rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]
    exact hSquare
  rw [EtaleTraceDualityBaseChangeSquare_def, EtaleTraceDualityBaseChangeSquareWith_def]
  refine ⟨hLine, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hSquare
  · infer_instance
  · infer_instance
  · exact etalePerfect_internalDual_pullback_isIso g hS hT _ hP
  · exact traceDualityBaseChange_lastClause sq hX hS hY hT _ H H'
      lineComparison trace trace' hTraces

end HodgeAtoms
