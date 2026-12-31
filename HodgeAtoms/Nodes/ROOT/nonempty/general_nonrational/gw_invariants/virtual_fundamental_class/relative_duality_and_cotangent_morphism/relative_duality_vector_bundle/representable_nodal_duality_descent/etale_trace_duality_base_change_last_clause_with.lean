module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.last_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etale_trace_duality_last_clause_helpers

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] derivedSheafMonoidalClosedData
attribute [local instance] pullback_symmetric_monoidal

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "Unit[" X "]" => Functor.obj (DerivedCategory.singleFunctor (Mod[X]) 0)
  (SheafOfModules.unit (ringCatSheaf (Ring[X])))
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

/-- The last clause of the étale trace-duality base-change square for an arbitrary
coefficient isomorphism `bundle : L[k] A ≅ A'`: if the two traces are compatible with
the Cartesian comparison on the coefficient line, then the two trace-duality maps
agree after base change. -/
theorem etaleTraceDualityBaseChangeSquareWith_lastClause
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {q : StackInGroupoids.Hom Y T}
    (sq : Square[Y.toSchPseudofunctor; k, q; f, g])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (A H : DerivedCategory.{u + 1} (Mod[X]))
    (A' H' : DerivedCategory.{u + 1} (Mod[Y]))
    (bundle : (L(E[k,hX,hY])).obj A ≅ A')
    (lineComparison : (L(E[k,hX,hY])).obj H ⟶ H')
    (trace : (R(E[f,hS,hX])).obj H ⟶ Unit[S])
    (trace' : (R(E[q,hT,hY])).obj H' ⟶ Unit[T])
    (hTraces :
      nodalCartesianDerivedComparison sq hX hS hY hT H ≫
        (R(E[q,hT,hY])).map lineComparison ≫ trace' =
      (L(E[g,hS,hT])).map trace ≫ etaleStructureSheafPullback g hS hT) :
    letI := derivedSheafMonoidalClosedData (Ring[X])
    letI := derivedSheafMonoidalClosedData (Ring[S])
    letI := derivedSheafMonoidalClosedData (Ring[Y])
    letI := derivedSheafMonoidalClosedData (Ring[T])
    letI : (L(E[g,hS,hT])).Braided := pullback_symmetric_monoidal _ _ E[g,hS,hT]
    letI : (L(E[k,hX,hY])).Braided := pullback_symmetric_monoidal _ _ E[k,hX,hY]
    (L(E[g,hS,hT])).map (etaleNodalTraceDuality f hX hS A H trace) ≫
        ((L(E[g,hS,hT])).ihomComparison ((R(E[f,hS,hX])).obj A)).app (Unit[S]) ≫
          (ihom ((L(E[g,hS,hT])).obj ((R(E[f,hS,hX])).obj A))).map
            (etaleStructureSheafPullback g hS hT) =
      (nodalCartesianDerivedComparison sq hX hS hY hT ((ihom A).obj (𝟙_ _) ⊗ H) ≫
          (R(E[q,hT,hY])).map (dualTensorTransport (L(E[k,hX,hY])) bundle lineComparison)) ≫
        etaleNodalTraceDuality q hY hT A' H' trace' ≫
        (MonoidalClosed.internalHom.flip.obj (Unit[T])).map
          (Quiver.Hom.op (nodalCartesianDerivedComparison sq hX hS hY hT A ≫
            (R(E[q,hT,hY])).map bundle.hom)) := by
  letI := derivedSheafMonoidalClosedData (Ring[X])
  letI := derivedSheafMonoidalClosedData (Ring[S])
  letI := derivedSheafMonoidalClosedData (Ring[Y])
  letI := derivedSheafMonoidalClosedData (Ring[T])
  letI : (L(E[g,hS,hT])).Braided := pullback_symmetric_monoidal _ _ E[g,hS,hT]
  letI : (L(E[k,hX,hY])).Braided := pullback_symmetric_monoidal _ _ E[k,hX,hY]
  have hTraces_mate :
      (mateEquiv
        (derivedPullbackDirectImageAdjunction _ _ E[f,hS,hX]).derivedAdj
        (derivedPullbackDirectImageAdjunction _ _ E[q,hT,hY]).derivedAdj
        (dmEtaleDerivedTriangleComparison g q (q.vcomp g) (Iso.refl _) hT hS hY ≪≫
          (dmEtaleDerivedTriangleComparison f k (q.vcomp g) (cartesianSquareCell sq)
            hX hS hY).symm).hom).app H ≫
        (R(E[q,hT,hY])).map lineComparison ≫ trace' =
      (L(E[g,hS,hT])).map trace ≫ etaleStructureSheafPullback g hS hT := by
    rw [← nodalCartesianDerivedComparison_eq_mate sq hX hS hY hT H]
    exact hTraces
  have hBase := traceDualityBaseChange_lastClause sq hX hS hY hT A H H'
    lineComparison trace trace' hTraces_mate
  have hNorm := eq_of_map_pre_cancel (R(E[q,hT,hY])) bundle H' (Unit[T])
    (etaleNodalTraceDuality q hY hT ((L(E[k,hX,hY])).obj A) H' trace')
    (etaleNodalTraceDuality q hY hT A' H' trace')
    (etaleNodalTraceDuality_naturality q hY hT bundle.inv H' trace')
  have hTransport := dualTensorTransport_refl_comp (L(E[k,hX,hY])) bundle lineComparison
  have hCombine := pre_app_internalHom_flip_map
    ((R(E[q,hT,hY])).map bundle.hom)
    (nodalCartesianDerivedComparison sq hX hS hY hT A) (Unit[T])
  have hmap :
      (R(E[q,hT,hY])).map (dualTensorTransport (L(E[k,hX,hY]))
          (Iso.refl ((L(E[k,hX,hY])).obj A)) lineComparison) ≫
        (R(E[q,hT,hY])).map (((MonoidalClosed.pre bundle.inv).app (𝟙_ _)) ▷ H') =
      (R(E[q,hT,hY])).map (dualTensorTransport (L(E[k,hX,hY])) bundle lineComparison) := by
    rw [← CategoryTheory.Functor.map_comp, hTransport]
  have hrefl : (R(E[q,hT,hY])).map
      (Iso.refl ((L(E[k,hX,hY])).obj A)).hom = 𝟙 _ := by
    rw [Iso.refl_hom, CategoryTheory.Functor.map_id]
  have hPrefl :
      (MonoidalClosed.internalHom.flip.obj (Unit[T])).map
          (Quiver.Hom.op (nodalCartesianDerivedComparison sq hX hS hY hT A ≫
            (R(E[q,hT,hY])).map (Iso.refl ((L(E[k,hX,hY])).obj A)).hom)) =
        (MonoidalClosed.internalHom.flip.obj (Unit[T])).map
          (Quiver.Hom.op (nodalCartesianDerivedComparison sq hX hS hY hT A)) := by
    rw [hrefl, Category.comp_id]
  refine hBase.trans ?_
  exact assembly_final
    (nodalCartesianDerivedComparison sq hX hS hY hT ((ihom A).obj (𝟙_ _) ⊗ H))
    ((R(E[q,hT,hY])).map (dualTensorTransport (L(E[k,hX,hY]))
      (Iso.refl ((L(E[k,hX,hY])).obj A)) lineComparison))
    ((R(E[q,hT,hY])).map (((MonoidalClosed.pre bundle.inv).app (𝟙_ _)) ▷ H'))
    ((R(E[q,hT,hY])).map (dualTensorTransport (L(E[k,hX,hY])) bundle lineComparison))
    (etaleNodalTraceDuality q hY hT ((L(E[k,hX,hY])).obj A) H' trace')
    (etaleNodalTraceDuality q hY hT A' H' trace')
    ((MonoidalClosed.pre ((R(E[q,hT,hY])).map bundle.hom)).app (Unit[T]))
    ((MonoidalClosed.internalHom.flip.obj (Unit[T])).map
      (Quiver.Hom.op (nodalCartesianDerivedComparison sq hX hS hY hT A ≫
        (R(E[q,hT,hY])).map (Iso.refl ((L(E[k,hX,hY])).obj A)).hom)))
    ((MonoidalClosed.internalHom.flip.obj (Unit[T])).map
      (Quiver.Hom.op (nodalCartesianDerivedComparison sq hX hS hY hT A)))
    ((MonoidalClosed.internalHom.flip.obj (Unit[T])).map
      (Quiver.Hom.op (nodalCartesianDerivedComparison sq hX hS hY hT A ≫
        (R(E[q,hT,hY])).map bundle.hom)))
    hPrefl hNorm hmap hCombine

end HodgeAtoms
