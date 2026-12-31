module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.etale_trace_unfold.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.trace_duality_base_change_generic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.nodal_cartesian_comparison_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.triangle_comparison_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell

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

/-- The last clause of the étale trace-duality base-change square: if the two traces are
compatible with the mate of the composite of the two triangle comparisons, then the two
trace-duality maps agree after base change. No comparison map has to be an isomorphism. -/
theorem traceDualityBaseChange_lastClause
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {q : StackInGroupoids.Hom Y T}
    (sq : Square[Y.toSchPseudofunctor; k, q; f, g])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (A H : DerivedCategory.{u + 1} (Mod[X])) (H' : DerivedCategory.{u + 1} (Mod[Y]))
    (lineComparison : (L(E[k,hX,hY])).obj H ⟶ H')
    (trace : (R(E[f,hS,hX])).obj H ⟶ Unit[S])
    (trace' : (R(E[q,hT,hY])).obj H' ⟶ Unit[T])
    (hTraces :
      (mateEquiv
        (derivedPullbackDirectImageAdjunction _ _ E[f,hS,hX]).derivedAdj
        (derivedPullbackDirectImageAdjunction _ _ E[q,hT,hY]).derivedAdj
        (dmEtaleDerivedTriangleComparison g q (q.vcomp g) (Iso.refl _) hT hS hY ≪≫
          (dmEtaleDerivedTriangleComparison f k (q.vcomp g) (cartesianSquareCell sq)
            hX hS hY).symm).hom).app H ≫
        (R(E[q,hT,hY])).map lineComparison ≫ trace' =
      (L(E[g,hS,hT])).map trace ≫ etaleStructureSheafPullback g hS hT) :
    (L(E[g,hS,hT])).map (etaleNodalTraceDuality f hX hS A H trace) ≫
        ((L(E[g,hS,hT])).ihomComparison ((R(E[f,hS,hX])).obj A)).app (Unit[S]) ≫
          (ihom ((L(E[g,hS,hT])).obj ((R(E[f,hS,hX])).obj A))).map
            (etaleStructureSheafPullback g hS hT) =
      ((nodalCartesianDerivedComparison sq hX hS hY hT ((ihom A).obj (𝟙_ _) ⊗ H)) ≫
          (R(E[q,hT,hY])).map (dualTensorTransport (L(E[k,hX,hY])) (Iso.refl _)
            lineComparison)) ≫
        etaleNodalTraceDuality q hY hT ((L(E[k,hX,hY])).obj A) H' trace' ≫
        (MonoidalClosed.internalHom.flip.obj (Unit[T])).map
          (Quiver.Hom.op (nodalCartesianDerivedComparison sq hX hS hY hT A ≫
            (R(E[q,hT,hY])).map (Iso.refl _).hom)) := by
  classical
  letI : (dmStackDerivedPullback (q.vcomp g) hS hY).Braided :=
    Sheaf.pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism (q.vcomp g) hS hY)
  letI : (dmStackDerivedPullback g hS hT).Braided :=
    Sheaf.pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism g hS hT)
  letI : (dmStackDerivedPullback q hT hY).Braided :=
    Sheaf.pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism q hT hY)
  letI : (dmStackDerivedPullback f hS hX).Braided :=
    Sheaf.pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism f hS hX)
  letI : (dmStackDerivedPullback k hX hY).Braided :=
    Sheaf.pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism k hX hY)
  have hMon1 : NatTrans.IsMonoidal
      (dmEtaleDerivedTriangleComparison g q (q.vcomp g) (Iso.refl _) hT hS hY).hom := by
    haveI h := dmEtaleDerivedTriangleComparison_isMonoidal g q (q.vcomp g)
      (Iso.refl _) hT hS hY
    exact h
  have hMon2 : NatTrans.IsMonoidal
      (dmEtaleDerivedTriangleComparison f k (q.vcomp g) (cartesianSquareCell sq)
        hX hS hY).hom := by
    haveI h := dmEtaleDerivedTriangleComparison_isMonoidal f k (q.vcomp g)
      (cartesianSquareCell sq) hX hS hY
    exact h
  haveI hφI : NatTrans.IsMonoidal
      (dmEtaleDerivedTriangleComparison g q (q.vcomp g) (Iso.refl _) hT hS hY ≪≫
        (dmEtaleDerivedTriangleComparison f k (q.vcomp g) (cartesianSquareCell sq)
          hX hS hY).symm).hom := by
    haveI := hMon1
    haveI := hMon2
    rw [show (dmEtaleDerivedTriangleComparison g q (q.vcomp g) (Iso.refl _) hT hS hY ≪≫
        (dmEtaleDerivedTriangleComparison f k (q.vcomp g) (cartesianSquareCell sq)
          hX hS hY).symm).hom =
      (dmEtaleDerivedTriangleComparison g q (q.vcomp g) (Iso.refl _) hT hS hY).hom ≫
        (dmEtaleDerivedTriangleComparison f k (q.vcomp g) (cartesianSquareCell sq)
          hX hS hY).inv from rfl]
    infer_instance
  have hEv := dualTensorTransport_ev_compat (K := L(E[k,hX,hY])) (X := A)
    lineComparison
  rw [← traceEvalPair_eq A H, ← traceEvalPair_eq ((L(E[k,hX,hY])).obj A) H'] at hEv
  have hpair :=
    traceDualityMorphism_baseChange_of_mate
      (derivedPullbackDirectImageAdjunction _ _ E[f,hS,hX]).derivedAdj
      (derivedPullbackDirectImageAdjunction _ _ E[q,hT,hY]).derivedAdj
      (dmEtaleDerivedTriangleComparison g q (q.vcomp g) (Iso.refl _) hT hS hY ≪≫
        (dmEtaleDerivedTriangleComparison f k (q.vcomp g) (cartesianSquareCell sq)
          hX hS hY).symm).hom
      (traceEvalPair A H)
      (traceEvalPair ((L(E[k,hX,hY])).obj A) H')
      (dualTensorTransport (L(E[k,hX,hY])) (Iso.refl _) lineComparison)
      lineComparison
      (etaleStructureSheafPullback g hS hT)
      trace trace' hEv hTraces
  have hB : (mateEquiv
      (derivedPullbackDirectImageAdjunction _ _ E[f,hS,hX]).derivedAdj
      (derivedPullbackDirectImageAdjunction _ _ E[q,hT,hY]).derivedAdj
      (dmEtaleDerivedTriangleComparison g q (q.vcomp g) (Iso.refl _) hT hS hY ≪≫
        (dmEtaleDerivedTriangleComparison f k (q.vcomp g) (cartesianSquareCell sq)
          hX hS hY).symm).hom).app ((ihom A).obj (𝟙_ _) ⊗ H) =
      nodalCartesianDerivedComparison sq hX hS hY hT ((ihom A).obj (𝟙_ _) ⊗ H) :=
    (nodalCartesianDerivedComparison_eq_mate sq hX hS hY hT _).symm
  have hA : (mateEquiv
      (derivedPullbackDirectImageAdjunction _ _ E[f,hS,hX]).derivedAdj
      (derivedPullbackDirectImageAdjunction _ _ E[q,hT,hY]).derivedAdj
      (dmEtaleDerivedTriangleComparison g q (q.vcomp g) (Iso.refl _) hT hS hY ≪≫
        (dmEtaleDerivedTriangleComparison f k (q.vcomp g) (cartesianSquareCell sq)
          hX hS hY).symm).hom).app A =
      nodalCartesianDerivedComparison sq hX hS hY hT A :=
    (nodalCartesianDerivedComparison_eq_mate sq hX hS hY hT _).symm
  rw [hB, hA] at hpair
  have hflip : ((MonoidalClosed.pre
        (nodalCartesianDerivedComparison sq hX hS hY hT A)).app (Unit[T])) =
      (MonoidalClosed.internalHom.flip.obj (Unit[T])).map
        (Quiver.Hom.op (nodalCartesianDerivedComparison sq hX hS hY hT A ≫
          (R(E[q,hT,hY])).map (Iso.refl ((L(E[k,hX,hY])).obj A)).hom)) := by
    have h1 : (R(E[q,hT,hY])).map (Iso.refl ((L(E[k,hX,hY])).obj A)).hom = 𝟙 _ := by
      simp only [Iso.refl_hom, CategoryTheory.Functor.map_id]
    rw [Functor.flip_obj_map, MonoidalClosed.internalHom_map, Quiver.Hom.unop_op, h1,
      Category.comp_id]
  have e1 := etaleNodalTraceDuality_eq_traceDualityMorphism f hX hS A H trace
  have e2 := etaleNodalTraceDuality_eq_traceDualityMorphism q hY hT
    ((L(E[k,hX,hY])).obj A) H' trace'
  rw [e1, e2]
  rw [hflip] at hpair
  simp only [dmStackDerivedPullback_eq] at hpair
  rw [Category.assoc]
  exact hpair

end HodgeAtoms
