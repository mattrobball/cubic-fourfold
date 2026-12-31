module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_trace_coeff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.coefficient_comparison_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512



attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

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

/-- A base change of the trace pairing precomposed with a coefficient map. -/
theorem bigJFixed_arm_trace_face
    {X S Y T : StackInGroupoids.{0}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {q : StackInGroupoids.Hom Y T}
    (sq : Square[Y.toSchPseudofunctor; k, q; f, g])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (A H : DerivedCategory.{1} (Mod[X]))
    (A' H' : DerivedCategory.{1} (Mod[Y]))
    {B : DerivedCategory (Mod[X])} (b : B ⟶ complexDual A)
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
    let K := L(E[k,hX,hY])
    let G := L(E[g,hS,hT])
    let R := R(E[f,hS,hX])
    let R' := R(E[q,hT,hY])
    let b' := K.map b ≫ dualPullback hX hY k A ≫ complexDualMap bundle.inv
    G.map (R.map (b ▷ H) ≫ traceDualityMorphism
      (derivedPullbackDirectImageAdjunction _ _ E[f,hS,hX]).derivedAdj
      (traceEvalPair A H) (trace ≫ (etaleDerivedTensorUnitIso S).inv)) ≫
        dualPullback hS hT g (R.obj A) =
      nodalCartesianDerivedComparison sq hX hS hY hT (B ⊗ H) ≫
      R'.map (Functor.OplaxMonoidal.δ K B H ≫ (b' ⊗ₘ lineComparison)) ≫
        traceDualityMorphism (derivedPullbackDirectImageAdjunction _ _ E[q,hT,hY]).derivedAdj
          (traceEvalPair A' H') (trace' ≫ (etaleDerivedTensorUnitIso T).inv) ≫
        complexDualMap (nodalCartesianDerivedComparison sq hX hS hY hT A ≫ R'.map bundle.hom) := by
  intro K G R R' b'
  have h := bigJFixed_arm_trace_square sq hX hS hY hT A H A' H' bundle lineComparison trace trace' hTraces
  have n := nodalCartesianDerivedComparison_naturality sq hX hS hY hT (b ▷ H)
  rw [Functor.map_comp, Category.assoc, h, Category.assoc, ← Category.assoc, n, Category.assoc]
  congr 1
  rw [← Category.assoc, ← Functor.map_comp, bigJFixed_arm_trace_coeff]
end HodgeAtoms.Stack
