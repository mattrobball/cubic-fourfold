module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_direct_image_comparison

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
attribute [local instance] _root_.Child1

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation:max "L(" m ")" => ringedToposTotalLeftPullback _ _ m

/-- The unit and counit equations for the change-of-topology derived mate. -/
@[blueprint "scheme_etale_zariski_derived_adjunction_compatibility"]
theorem schemeEtaleZariskiDerivedAdjunctionCompatibility {X S : Scheme.{u}} (f : X ⟶ S) :
    let hX : IsDeligneMumford (schemeStack X) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS : IsDeligneMumford (schemeStack S) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let fZ := zariskiLiftedRingedToposMorphism.{u,u + 1} f
    let fE := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
    let εX := etaleZariskiRingedToposMorphism X
    let εS := etaleZariskiRingedToposMorphism S
    let adjZ := (derivedPullbackDirectImageAdjunction _ _ fZ).derivedAdj
    let adjE := (derivedPullbackDirectImageAdjunction _ _ fE).derivedAdj
    let θ := schemeEtaleZariskiDerivedPullbackComparison f
    let b := schemeEtaleZariskiDerivedDirectImageComparison f
    (∀ K, L(εS).map (adjZ.unit.app K) ≫ b.app (L(fZ).obj K) =
      adjE.unit.app (L(εS).obj K) ≫ (unboundedTotalDirectImage fE).map (θ.inv.app K)) ∧
    (∀ A, L(fE).map (b.app A) ≫ adjE.counit.app (L(εX).obj A) =
      θ.inv.app ((unboundedTotalDirectImage fZ).obj A) ≫ L(εX).map (adjZ.counit.app A)) := by
  intro hX hS fZ fE εX εS adjZ adjE θ b
  let hAdjZ := (derivedPullbackDirectImageAdjunction _ _ fZ).derivedAdj
  let hAdjE := (derivedPullbackDirectImageAdjunction _ _ fE).derivedAdj
  have hAdjZ_mate_eq :
      (derivedPullbackDirectImageAdjunction
        (zariskiLiftedCommRingSheaf S).fst (zariskiLiftedCommRingSheaf X).fst fZ).derivedAdj = hAdjZ := rfl
  have hAdjE_mate_eq :
      (derivedPullbackDirectImageAdjunction
        (structureSheafCommRing (schemeStack S).toSchPseudofunctor)
        (structureSheafCommRing (schemeStack X).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (schemeStackMap f)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S))
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)))).derivedAdj = hAdjE := rfl
  have hAdjZ_node_eq : hAdjZ = adjZ := rfl
  have hAdjE_node_eq : hAdjE = adjE := rfl
  have hb : b = mateEquiv hAdjZ hAdjE θ.inv := by
    simp only [b, schemeEtaleZariskiDerivedDirectImageComparison, fZ,
      hAdjZ_mate_eq, hAdjE_mate_eq, hAdjZ_node_eq, hAdjE_node_eq, θ]
    rfl
  constructor
  · intro K
    rw [← hAdjZ_node_eq, ← hAdjE_node_eq, hb]
    exact unit_mateEquiv (G := L(εS)) (H := L(εX))
      (L₁ := L(fZ)) (L₂ := L(fE))
      (R₁ := unboundedTotalDirectImage fZ)
      (R₂ := unboundedTotalDirectImage fE) hAdjZ hAdjE θ.inv K
  · intro A
    rw [← hAdjZ_node_eq, ← hAdjE_node_eq, hb]
    exact mateEquiv_counit (G := L(εS)) (H := L(εX))
      (L₁ := L(fZ)) (L₂ := L(fE))
      (R₁ := unboundedTotalDirectImage fZ)
      (R₂ := unboundedTotalDirectImage fE) hAdjZ hAdjE θ.inv A

end HodgeAtoms.SchemeEtaleZariski
