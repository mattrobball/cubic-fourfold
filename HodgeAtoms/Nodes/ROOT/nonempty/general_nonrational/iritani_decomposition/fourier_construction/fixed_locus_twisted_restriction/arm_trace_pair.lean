module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_trace_face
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

/-- Two Cartesian faces with compatible pairings induce contragredient
operators on their direct images. -/
theorem bigJFixed_arm_trace_pair
    {X S Y T : StackInGroupoids.{0}} {f : StackInGroupoids.Hom X S}
    {g g₂ : StackInGroupoids.Hom T S} {k k₂ : StackInGroupoids.Hom Y X}
    {q : StackInGroupoids.Hom Y T}
    (p : Square[Y.toSchPseudofunctor; k, q; f, g])
    (a : Square[Y.toSchPseudofunctor; k₂, q; f, g₂])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (V H : DerivedCategory (Mod[X])) (H' : DerivedCategory (Mod[Y]))
    {A : DerivedCategory (Mod[X])} (b : A ⟶ complexDual V)
    (τ : (R(E[f,hS,hX])).obj H ⟶ Unit[S]) (τ' : (R(E[q,hT,hY])).obj H' ⟶ Unit[T]) :
    letI := derivedSheafMonoidalClosedData (Ring[X])
    letI := derivedSheafMonoidalClosedData (Ring[S])
    let K := L(E[k,hX,hY])
    let K₂ := L(E[k₂,hX,hY])
    let G := L(E[g,hS,hT])
    let G₂ := L(E[g₂,hS,hT])
    let R := R(E[f,hS,hX])
    let R' := R(E[q,hT,hY])
    let P := nodalCartesianDerivedComparison p hX hS hY hT
    let Q := nodalCartesianDerivedComparison a hX hS hY hT
    let Θ := R.map (b ▷ H) ≫ traceDualityMorphism
      (derivedPullbackDirectImageAdjunction _ _ E[f,hS,hX]).derivedAdj
      (traceEvalPair V H) (τ ≫ (etaleDerivedTensorUnitIso S).inv)
    ∀ (l : K.obj H ⟶ H') (l₂ : K₂.obj H ⟶ H')
      (χ : K₂.obj V ≅ K.obj V)
      (w : K.obj (A ⊗ H) ⟶ K₂.obj (A ⊗ H))
      (z : G.obj (R.obj (A ⊗ H)) ⟶ G₂.obj (R.obj (A ⊗ H)))
      (s : G₂.obj (R.obj V) ⟶ G.obj (R.obj V)),
      P H ≫ R'.map l ≫ τ' = G.map τ ≫ etaleStructureSheafPullback g hS hT →
      Q H ≫ R'.map l₂ ≫ τ' = G₂.map τ ≫ etaleStructureSheafPullback g₂ hS hT →
      w ≫ Functor.OplaxMonoidal.δ K₂ A H ≫
        ((K₂.map b ≫ dualPullback hX hY k₂ V ≫ complexDualMap χ.inv) ⊗ₘ l₂) =
        Functor.OplaxMonoidal.δ K A H ≫ ((K.map b ≫ dualPullback hX hY k V) ⊗ₘ l) →
      z ≫ Q (A ⊗ H) = P (A ⊗ H) ≫ R'.map w →
      s ≫ P V = Q V ≫ R'.map χ.hom →
      z ≫ G₂.map Θ ≫ dualPullback hS hT g₂ (R.obj V) =
        G.map Θ ≫ dualPullback hS hT g (R.obj V) ≫ complexDualMap s := by
  intro K K₂ G G₂ R R' P Q Θ l l₂ χ w z s hp ha hw hz hs
  have h := bigJFixed_arm_trace_face p hX hS hY hT V H (K.obj V) H' b (Iso.refl _) l τ τ' hp
  have h₂ := bigJFixed_arm_trace_face a hX hS hY hT V H (K.obj V) H' b χ l₂ τ τ' ha
  dsimp only [K, K₂] at h h₂
  erw [Iso.refl_inv, complexDualMap_id, Category.comp_id, Iso.refl_hom,
    CategoryTheory.Functor.map_id, Category.comp_id] at h
  dsimp only [Θ, G, G₂, R, R', P, Q, K, K₂] at hz hs hw ⊢
  rw [h₂, ← Category.assoc, hz, Category.assoc, ← Category.assoc ((R(E[q,hT,hY])).map w),
    ← Functor.map_comp, hw, ← hs, complexDualMap_comp, ← Category.assoc _ (dualPullback ..), h]
  simp only [Category.assoc]
end HodgeAtoms.Stack
