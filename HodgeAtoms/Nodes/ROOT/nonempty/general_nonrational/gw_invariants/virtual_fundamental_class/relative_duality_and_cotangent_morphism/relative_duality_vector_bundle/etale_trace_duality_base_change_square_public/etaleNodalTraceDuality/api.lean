module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality
public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "Unit[" X "]" => Functor.obj (DerivedCategory.singleFunctor (Mod[X]) 0)
  (SheafOfModules.unit (ringCatSheaf (Ring[X])))
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

theorem EtaleTraceDualityBaseChangeSquareWith_def
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {q : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, q; f, g])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (A H : DerivedCategory.{u + 1} (Mod[X])) (A' H' : DerivedCategory.{u + 1} (Mod[Y]))
    (bundle : (L(E[k,hX,hY])).obj A ≅ A')
    (lineComparison : (L(E[k,hX,hY])).obj H ⟶ H')
    (trace : (R(E[f,hS,hX])).obj H ⟶ Unit[S])
    (trace' : (R(E[q,hT,hY])).obj H' ⟶ Unit[T]) :
    EtaleTraceDualityBaseChangeSquareWith sq hX hS hY hT A H A' H' bundle lineComparison trace trace' =
      (let gE := E[g,hS,hT]
       let kE := E[k,hX,hY]
       let fE := E[f,hS,hX]
       let qE := E[q,hT,hY]
       let G := L(gE)
       let K := L(kE)
       let F := R(fE)
       let F' := R(qE)
       letI := derivedSheafMonoidalClosedData (Ring[X])
       letI := derivedSheafMonoidalClosedData (Ring[S])
       letI := derivedSheafMonoidalClosedData (Ring[Y])
       letI := derivedSheafMonoidalClosedData (Ring[T])
       letI : G.Braided := pullback_symmetric_monoidal _ _ gE
       letI : K.Braided := pullback_symmetric_monoidal _ _ kE
       let Adual := (ihom A).obj (𝟙_ _)
       let Adual' := (ihom A').obj (𝟙_ _)
       let P := F.obj A
       let B := Adual ⊗ H
       let B' := Adual' ⊗ H'
       let coeff : K.obj B ⟶ B' := dualTensorTransport K bundle lineComparison
       let p : G.obj P ⟶ F'.obj A' :=
         nodalCartesianDerivedComparison sq hX hS hY hT A ≫ F'.map bundle.hom
       let b : G.obj (F.obj B) ⟶ F'.obj B' :=
         nodalCartesianDerivedComparison sq hX hS hY hT B ≫ F'.map coeff
       let internalDualComparison := (G.ihomComparison P).app (Unit[S]) ≫
         (ihom (G.obj P)).map (etaleStructureSheafPullback g hS hT)
       let directImageDualComparison :=
         (MonoidalClosed.internalHom.flip.obj (Unit[T])).map (Quiver.Hom.op p)
       let tracePairing := etaleNodalTraceDuality f hX hS A H trace
       let tracePairing' := etaleNodalTraceDuality q hY hT A' H' trace'
       IsIso lineComparison ∧ IsIso p ∧ IsIso b ∧ IsIso directImageDualComparison ∧
         IsIso internalDualComparison ∧
         G.map tracePairing ≫ internalDualComparison =
           b ≫ tracePairing' ≫ directImageDualComparison) := by
  rfl

/-- The étale trace pairing is contravariantly natural in its complex of coefficients. -/
theorem etaleNodalTraceDuality_naturality
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    {A₁ A₂ : DerivedCategory.{u+1} (Mod[X])} (φ : A₁ ⟶ A₂)
    (H : DerivedCategory.{u+1} (Mod[X]))
    (tr : (R(E[f,hS,hX])).obj H ⟶ Unit[S]) :
    letI := derivedSheafMonoidalClosedData (Ring[X])
    letI := derivedSheafMonoidalClosedData (Ring[S])
    (R(E[f,hS,hX])).map (((MonoidalClosed.pre φ).app (𝟙_ _)) ▷ H) ≫
        etaleNodalTraceDuality f hX hS A₁ H tr =
      etaleNodalTraceDuality f hX hS A₂ H tr ≫
        (MonoidalClosed.pre ((R(E[f,hS,hX])).map φ)).app Unit[S] := by
  letI := derivedSheafMonoidalClosedData (Ring[X])
  letI := derivedSheafMonoidalClosedData (Ring[S])
  let m := E[f,hS,hX]
  letI : (L(m)).Braided := pullback_symmetric_monoidal _ _ m
  unfold etaleNodalTraceDuality
  apply traceDualityMorphism_natural
  simp only [BraidedCategory.braiding_naturality_left_assoc,
    BraidedCategory.braiding_naturality_right_assoc,
    associator_inv_naturality_middle_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc]
  simp only [← comp_whiskerRight_assoc, comp_whiskerRight,
    MonoidalClosed.id_tensor_pre_app_comp_ev]

end HodgeAtoms
