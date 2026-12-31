module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_direct_image_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.canonical_projection_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_monoidal

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
attribute [local instance] _root_.Child1

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation:max "L(" m ")" => ringedToposTotalLeftPullback _ _ m

/-- The change-of-topology square for the two counit-adjoint projection maps. -/
@[blueprint "scheme_etale_zariski_projection_morphism_compatibility"]
theorem schemeEtaleZariskiProjectionMorphismCompatibility {X S : Scheme.{u}} (f : X ⟶ S) :
    let hX : IsDeligneMumford (schemeStack X) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS : IsDeligneMumford (schemeStack S) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let fZ := zariskiLiftedRingedToposMorphism.{u,u + 1} f
    let fE := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
    let εX := etaleZariskiRingedToposMorphism X
    let εS := etaleZariskiRingedToposMorphism S
    letI : L(εX).Braided := pullback_symmetric_monoidal _ _ εX
    letI : L(εS).Braided := pullback_symmetric_monoidal _ _ εS
    let θ := schemeEtaleZariskiDerivedPullbackComparison f
    let b := schemeEtaleZariskiDerivedDirectImageComparison f
    let γZ := (canonicalProjectionMorphism _ _ fZ).1
    let γE := (canonicalProjectionMorphism _ _ fE).1
    ∀ A K, L(εS).map (γZ A K) ≫ b.app (A ⊗ L(fZ).obj K) ≫
        (unboundedTotalDirectImage fE).map ((Functor.Monoidal.μIso L(εX) A (L(fZ).obj K)).inv ≫
          tensorHom (𝟙 (L(εX).obj A)) (θ.hom.app K)) =
      (Functor.Monoidal.μIso L(εS) ((unboundedTotalDirectImage fZ).obj A) K).inv ≫
        tensorHom (b.app A) (𝟙 (L(εS).obj K)) ≫ γE (L(εX).obj A) (L(εS).obj K) := by
  intro hX hS fZ fE εX εS θ b γZ γE A K
  letI : L(fZ).Braided := pullback_symmetric_monoidal _ _ fZ
  letI : L(fE).Braided := pullback_symmetric_monoidal _ _ fE
  letI : L(εX).Braided := pullback_symmetric_monoidal _ _ εX
  letI : L(εS).Braided := pullback_symmetric_monoidal _ _ εS
  letI : NatTrans.IsMonoidal θ.hom := by
    simpa [θ] using schemeEtaleZariskiDerivedPullback_monoidal f
  let adjZ := (derivedPullbackDirectImageAdjunction _ _ fZ).derivedAdj
  let adjE := (derivedPullbackDirectImageAdjunction _ _ fE).derivedAdj
  have htheta := NatTrans.IsMonoidal.tensor (τ := θ.hom)
    ((unboundedTotalDirectImage fZ).obj A) K
  let F := L(fZ) ⋙ L(εX)
  let G := L(εS) ⋙ L(fE)
  have hθiso :
      (Functor.Monoidal.μIso F ((unboundedTotalDirectImage fZ).obj A) K).trans
          (θ.app ((unboundedTotalDirectImage fZ).obj A ⊗ K)) =
        (tensorIso (θ.app ((unboundedTotalDirectImage fZ).obj A)) (θ.app K)).trans
          (Functor.Monoidal.μIso G ((unboundedTotalDirectImage fZ).obj A) K) := by
    apply Iso.ext
    change Functor.LaxMonoidal.μ F ((unboundedTotalDirectImage fZ).obj A) K ≫
        θ.hom.app ((unboundedTotalDirectImage fZ).obj A ⊗ K) =
      tensorHom (θ.hom.app ((unboundedTotalDirectImage fZ).obj A)) (θ.hom.app K) ≫
        Functor.LaxMonoidal.μ G ((unboundedTotalDirectImage fZ).obj A) K
    exact htheta
  have hthetaInv :
      (θ.app ((unboundedTotalDirectImage fZ).obj A ⊗ K)).inv ≫
          (Functor.Monoidal.μIso F ((unboundedTotalDirectImage fZ).obj A) K).inv =
        (Functor.Monoidal.μIso G ((unboundedTotalDirectImage fZ).obj A) K).inv ≫
          tensorHom (θ.app ((unboundedTotalDirectImage fZ).obj A)).inv (θ.app K).inv := by
    simpa only [F, G, Iso.trans_inv, MonoidalCategory.tensorIso_inv,
      Functor.Monoidal.μIso_inv] using congrArg (fun e => e.inv) hθiso
  have hcounitB:
      L(fE).map (b.app (A ⊗ L(fZ).obj K)) ≫
          adjE.counit.app (L(εX).obj (A ⊗ L(fZ).obj K)) =
        θ.inv.app ((unboundedTotalDirectImage fZ).obj (A ⊗ L(fZ).obj K)) ≫
          L(εX).map (adjZ.counit.app (A ⊗ L(fZ).obj K)) := by
    change L(fE).map ((mateEquiv adjZ adjE θ.inv).app (A ⊗ L(fZ).obj K)) ≫
        adjE.counit.app (L(εX).obj (A ⊗ L(fZ).obj K)) =
      θ.inv.app ((unboundedTotalDirectImage fZ).obj (A ⊗ L(fZ).obj K)) ≫
        L(εX).map (adjZ.counit.app (A ⊗ L(fZ).obj K))
    exact mateEquiv_counit (adj₁ := adjZ) (adj₂ := adjE) (α := θ.inv)
      (A ⊗ L(fZ).obj K)
  have hcounitA :
      L(fE).map (b.app A) ≫ adjE.counit.app (L(εX).obj A) =
        θ.inv.app ((unboundedTotalDirectImage fZ).obj A) ≫
          L(εX).map (adjZ.counit.app A) := by
    change L(fE).map ((mateEquiv adjZ adjE θ.inv).app A) ≫
        adjE.counit.app (L(εX).obj A) =
      θ.inv.app ((unboundedTotalDirectImage fZ).obj A) ≫
        L(εX).map (adjZ.counit.app A)
    exact mateEquiv_counit (adj₁ := adjZ) (adj₂ := adjE) (α := θ.inv) A
  have hprojZ :
      L(fZ).map (γZ A K) ≫ adjZ.counit.app (A ⊗ L(fZ).obj K) =
        (Functor.Monoidal.μIso L(fZ) ((unboundedTotalDirectImage fZ).obj A) K).inv ≫
          tensorHom (adjZ.counit.app A) (𝟙 (L(fZ).obj K)) := by
    calc
      _ = (adjZ.homEquiv _ _).symm (γZ A K) :=
        (adjZ.homEquiv_counit _ _ (γZ A K)).symm
      _ = _ := by simp [γZ, canonicalProjectionMorphism, adjZ]
  have hprojE :
      L(fE).map (γE (L(εX).obj A) (L(εS).obj K)) ≫
          adjE.counit.app (L(εX).obj A ⊗ L(fE).obj (L(εS).obj K)) =
        (Functor.Monoidal.μIso L(fE) ((unboundedTotalDirectImage fE).obj (L(εX).obj A))
          (L(εS).obj K)).inv ≫
          tensorHom (adjE.counit.app (L(εX).obj A))
            (𝟙 (L(fE).obj (L(εS).obj K))) := by
    calc
      _ = (adjE.homEquiv _ _).symm
          (γE (L(εX).obj A) (L(εS).obj K)) :=
        (adjE.homEquiv_counit _ _ (γE (L(εX).obj A) (L(εS).obj K))).symm
      _ = _ := by simp [γE, canonicalProjectionMorphism, adjE]
  apply (adjE.homEquiv _ _).symm.injective
  have htrans := adjE.homEquiv_naturality_right_symm
    (L(εS).map (γZ A K) ≫ b.app (A ⊗ L(fZ).obj K))
    ((Functor.Monoidal.μIso L(εX) A (L(fZ).obj K)).inv ≫
      tensorHom (𝟙 (L(εX).obj A)) (θ.hom.app K))
  rw [← Category.assoc (f := L(εS).map (γZ A K))
    (g := b.app (A ⊗ L(fZ).obj K))
    (h := (unboundedTotalDirectImage fE).map
      ((Functor.Monoidal.μIso L(εX) A (L(fZ).obj K)).inv ≫
        tensorHom (𝟙 (L(εX).obj A)) (θ.hom.app K)))]
  rw [htrans]
  simp only [Adjunction.homEquiv_symm_apply]
  simp only [Functor.map_comp]
  have hsplit :
      (L(fE).map (L(εS).map (γZ A K)) ≫
        L(fE).map (b.app (A ⊗ L(fZ).obj K))) ≫
          adjE.counit.app (L(εX).obj (A ⊗ L(fZ).obj K)) =
        L(fE).map (L(εS).map (γZ A K)) ≫
          (L(fE).map (b.app (A ⊗ L(fZ).obj K)) ≫
            adjE.counit.app (L(εX).obj (A ⊗ L(fZ).obj K))) := by
    exact Category.assoc _ _ _
  rw [hsplit]
  rw [hcounitB]
  have hprojE_comp :
      L(fE).map (γE (L(εX).obj A) (L(εS).obj K)) ≫
          adjE.counit.app (L(εX).obj A ⊗ (L(εS) ⋙ L(fE)).obj K) =
        (Functor.Monoidal.μIso L(fE) ((unboundedTotalDirectImage fE).obj (L(εX).obj A))
          (L(εS).obj K)).inv ≫
          tensorHom (adjE.counit.app (L(εX).obj A))
            (𝟙 ((L(εS) ⋙ L(fE)).obj K)) := by
    simpa only [Functor.comp_obj] using hprojE
  simp only [Category.assoc]
  conv_rhs => arg 2; arg 2; rw [hprojE_comp]
  have hnat :
      L(fE).map (L(εS).map (γZ A K)) ≫
          θ.inv.app ((unboundedTotalDirectImage fZ).obj (A ⊗ L(fZ).obj K)) =
        θ.inv.app ((unboundedTotalDirectImage fZ).obj A ⊗ K) ≫
          L(εX).map (L(fZ).map (γZ A K)) := by
    simpa [θ, fE, hX, hS, Functor.comp_map] using
      (schemeEtaleZariskiDerivedPullbackComparison f).inv.naturality (γZ A K)
  conv_lhs => rw [← Category.assoc]
  rw [hnat]
  have hprojZV :
      L(εX).map (L(fZ).map (γZ A K)) ≫
          L(εX).map (adjZ.counit.app (A ⊗ L(fZ).obj K)) =
        L(εX).map ((Functor.Monoidal.μIso L(fZ)
            ((unboundedTotalDirectImage fZ).obj A) K).inv ≫
          tensorHom (adjZ.counit.app A) (𝟙 (L(fZ).obj K))) := by
    rw [← Functor.map_comp, hprojZ]
  simp only [Category.assoc]
  conv_lhs => arg 2; rw [← Category.assoc]
  conv_lhs => arg 2; arg 1; rw [hprojZV]
  have hδV :
      L(εX).map (tensorHom (adjZ.counit.app A) (𝟙 (L(fZ).obj K))) ≫
          (Functor.Monoidal.μIso L(εX) A (L(fZ).obj K)).inv =
        (Functor.Monoidal.μIso L(εX)
            (L(fZ).obj ((unboundedTotalDirectImage fZ).obj A)) (L(fZ).obj K)).inv ≫
          tensorHom (L(εX).map (adjZ.counit.app A))
            (𝟙 (L(εX).obj (L(fZ).obj K))) := by
    simpa only [Functor.Monoidal.μIso_inv, MonoidalCategory.tensorHom_id,
      Functor.comp_obj, Functor.id_obj] using
      (Functor.OplaxMonoidal.δ_natural_left (L(εX)) (adjZ.counit.app A)
        (L(fZ).obj K)).symm
  rw [Functor.map_comp]
  have hδV₃ :
      L(εX).map ((Functor.Monoidal.μIso L(fZ)
          ((unboundedTotalDirectImage fZ).obj A) K).inv) ≫
        (L(εX).map (tensorHom (adjZ.counit.app A) (𝟙 (L(fZ).obj K))) ≫
          (Functor.Monoidal.μIso L(εX) A (L(fZ).obj K)).inv) =
      L(εX).map ((Functor.Monoidal.μIso L(fZ)
          ((unboundedTotalDirectImage fZ).obj A) K).inv) ≫
        ((Functor.Monoidal.μIso L(εX)
            (L(fZ).obj ((unboundedTotalDirectImage fZ).obj A)) (L(fZ).obj K)).inv ≫
          tensorHom (L(εX).map (adjZ.counit.app A))
            (𝟙 (L(εX).obj (L(fZ).obj K)))) := by
    rw [hδV]
  simp only [Category.assoc]
  conv_lhs => arg 2; arg 2; rw [← Category.assoc]
  conv_lhs => arg 2; rw [← Category.assoc]
  rw [hδV₃]
  have hμF :
      (Functor.Monoidal.μIso F ((unboundedTotalDirectImage fZ).obj A) K).inv =
        L(εX).map ((Functor.Monoidal.μIso L(fZ)
          ((unboundedTotalDirectImage fZ).obj A) K).inv) ≫
          (Functor.Monoidal.μIso L(εX)
            (L(fZ).obj ((unboundedTotalDirectImage fZ).obj A)) (L(fZ).obj K)).inv := by
    simp [F, Functor.Monoidal.μIso_inv]
  have hμG :
      (Functor.Monoidal.μIso G ((unboundedTotalDirectImage fZ).obj A) K).inv =
        L(fE).map ((Functor.Monoidal.μIso L(εS)
          ((unboundedTotalDirectImage fZ).obj A) K).inv) ≫
          (Functor.Monoidal.μIso L(fE)
            (L(εS).obj ((unboundedTotalDirectImage fZ).obj A)) (L(εS).obj K)).inv := by
    simp [G, Functor.Monoidal.μIso_inv]
  have hδT :
      L(fE).map (tensorHom (b.app A) (𝟙 (L(εS).obj K))) ≫
          (Functor.Monoidal.μIso L(fE)
            ((unboundedTotalDirectImage fE).obj (L(εX).obj A))
            (L(εS).obj K)).inv =
        (Functor.Monoidal.μIso L(fE)
            (L(εS).obj ((unboundedTotalDirectImage fZ).obj A)) (L(εS).obj K)).inv ≫
          tensorHom (L(fE).map (b.app A))
            (𝟙 (L(fE).obj (L(εS).obj K))) := by
    simpa only [Functor.Monoidal.μIso_inv, MonoidalCategory.tensorHom_id,
      Functor.comp_obj, Functor.id_obj] using
      (Functor.OplaxMonoidal.δ_natural_left (L(fE)) (b.app A) (L(εS).obj K)).symm
  have hinitial :
      θ.inv.app ((unboundedTotalDirectImage fZ).obj A ⊗ K) ≫
          (L(εX).map ((Functor.Monoidal.μIso L(fZ)
            ((unboundedTotalDirectImage fZ).obj A) K).inv) ≫
            (Functor.Monoidal.μIso L(εX)
              (L(fZ).obj ((unboundedTotalDirectImage fZ).obj A)) (L(fZ).obj K)).inv) =
        (Functor.Monoidal.μIso G ((unboundedTotalDirectImage fZ).obj A) K).inv ≫
          tensorHom (θ.app ((unboundedTotalDirectImage fZ).obj A)).inv (θ.app K).inv := by
    rw [← hμF]
    exact hthetaInv
  conv_lhs => arg 2; rw [← Category.assoc]
  conv_lhs => rw [← Category.assoc]
  rw [← Category.assoc]
  rw [hinitial]
  have hTensorCombined :
      tensorHom (θ.app ((unboundedTotalDirectImage fZ).obj A)).inv (θ.app K).inv ≫
          tensorHom (L(εX).map (adjZ.counit.app A))
            (𝟙 (L(εX).obj (L(fZ).obj K))) =
        tensorHom ((θ.app ((unboundedTotalDirectImage fZ).obj A)).inv ≫
          L(εX).map (adjZ.counit.app A)) (θ.app K).inv := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
    have hIdK :
        (θ.app K).inv ≫ 𝟙 (L(εX).obj (L(fZ).obj K)) = (θ.app K).inv := by
      exact Category.comp_id _
    rw [hIdK]
  have hTensorCancel :
      tensorHom (L(fE).map (b.app A) ≫ adjE.counit.app (L(εX).obj A)) (θ.app K).inv ≫
          tensorHom (𝟙 (L(εX).obj A)) (θ.hom.app K) =
        tensorHom (L(fE).map (b.app A) ≫ adjE.counit.app (L(εX).obj A))
          (𝟙 (G.obj K)) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
    have hIdA :
        (L(fE).map (b.app A) ≫ adjE.counit.app (L(εX).obj A)) ≫
            𝟙 (L(εX).obj A) =
          L(fE).map (b.app A) ≫ adjE.counit.app (L(εX).obj A) := by
      exact Category.comp_id _
    have hIsoK : (θ.app K).inv ≫ θ.hom.app K = 𝟙 (G.obj K) :=
      Iso.inv_hom_id _
    rw [hIdA, hIsoK]
  have hTensorFactor :
      tensorHom (L(fE).map (b.app A) ≫ adjE.counit.app (L(εX).obj A))
          (𝟙 (G.obj K)) =
        tensorHom (L(fE).map (b.app A)) (𝟙 (G.obj K)) ≫
          tensorHom (adjE.counit.app (L(εX).obj A)) (𝟙 (G.obj K)) := by
    symm
    have hId : 𝟙 (G.obj K) ≫ 𝟙 (G.obj K) = 𝟙 (G.obj K) := Category.id_comp _
    calc
      _ = tensorHom (L(fE).map (b.app A) ≫ adjE.counit.app (L(εX).obj A))
          (𝟙 (G.obj K) ≫ 𝟙 (G.obj K)) :=
        MonoidalCategory.tensorHom_comp_tensorHom
          (L(fE).map (b.app A)) (𝟙 (G.obj K))
          (adjE.counit.app (L(εX).obj A)) (𝟙 (G.obj K))
      _ = _ := by rw [hId]
  have hcounitAIso :
      (θ.app ((unboundedTotalDirectImage fZ).obj A)).inv ≫
          L(εX).map (adjZ.counit.app A) =
        L(fE).map (b.app A) ≫ adjE.counit.app (L(εX).obj A) := by
    change θ.inv.app ((unboundedTotalDirectImage fZ).obj A) ≫
        L(εX).map (adjZ.counit.app A) =
      L(fE).map (b.app A) ≫ adjE.counit.app (L(εX).obj A)
    exact hcounitA.symm
  have hTensorFold :
      (tensorHom (θ.app ((unboundedTotalDirectImage fZ).obj A)).inv (θ.app K).inv ≫
        tensorHom (L(εX).map (adjZ.counit.app A))
          (𝟙 (L(εX).obj (L(fZ).obj K)))) ≫
        tensorHom (𝟙 (L(εX).obj A)) (θ.hom.app K) =
      tensorHom (L(fE).map (b.app A)) (𝟙 (G.obj K)) ≫
        tensorHom (adjE.counit.app (L(εX).obj A)) (𝟙 (G.obj K)) := by
    rw [hTensorCombined, hcounitAIso, hTensorCancel, hTensorFactor]
  have hfoldWithMu :
      (((Functor.Monoidal.μIso G ((unboundedTotalDirectImage fZ).obj A) K).inv ≫
          tensorHom (θ.app ((unboundedTotalDirectImage fZ).obj A)).inv (θ.app K).inv) ≫
        tensorHom (L(εX).map (adjZ.counit.app A))
          (𝟙 (L(εX).obj (L(fZ).obj K)))) ≫
        tensorHom (𝟙 (L(εX).obj A)) (θ.hom.app K) =
      (Functor.Monoidal.μIso G ((unboundedTotalDirectImage fZ).obj A) K).inv ≫
        (tensorHom (L(fE).map (b.app A)) (𝟙 (G.obj K)) ≫
          tensorHom (adjE.counit.app (L(εX).obj A)) (𝟙 (G.obj K))) := by
    calc
      _ = (Functor.Monoidal.μIso G ((unboundedTotalDirectImage fZ).obj A) K).inv ≫
          ((tensorHom (θ.app ((unboundedTotalDirectImage fZ).obj A)).inv (θ.app K).inv ≫
            tensorHom (L(εX).map (adjZ.counit.app A))
              (𝟙 (L(εX).obj (L(fZ).obj K)))) ≫
            tensorHom (𝟙 (L(εX).obj A)) (θ.hom.app K)) := by
        simp only [Category.assoc]
      _ = _ := congrArg
        (fun q => (Functor.Monoidal.μIso G
          ((unboundedTotalDirectImage fZ).obj A) K).inv ≫ q) hTensorFold
  have hδTContext :
      (Functor.Monoidal.μIso L(fE)
          (L(εS).obj ((unboundedTotalDirectImage fZ).obj A)) (L(εS).obj K)).inv ≫
        (tensorHom (L(fE).map (b.app A)) (𝟙 (L(fE).obj (L(εS).obj K))) ≫
          tensorHom (adjE.counit.app (L(εX).obj A))
            (𝟙 (L(fE).obj (L(εS).obj K)))) =
      (L(fE).map (tensorHom (b.app A) (𝟙 (L(εS).obj K))) ≫
        (Functor.Monoidal.μIso L(fE)
          ((unboundedTotalDirectImage fE).obj (L(εX).obj A))
          (L(εS).obj K)).inv) ≫
        tensorHom (adjE.counit.app (L(εX).obj A))
          (𝟙 (L(fE).obj (L(εS).obj K))) := by
    calc
      _ = ((Functor.Monoidal.μIso L(fE)
            (L(εS).obj ((unboundedTotalDirectImage fZ).obj A)) (L(εS).obj K)).inv ≫
          tensorHom (L(fE).map (b.app A)) (𝟙 (L(fE).obj (L(εS).obj K)))) ≫
          tensorHom (adjE.counit.app (L(εX).obj A))
            (𝟙 (L(fE).obj (L(εS).obj K))) := by rw [← Category.assoc]
      _ = _ := congrArg
        (fun q => q ≫ tensorHom (adjE.counit.app (L(εX).obj A))
          (𝟙 (L(fE).obj (L(εS).obj K)))) hδT.symm
  have hafterFold :
      (Functor.Monoidal.μIso G ((unboundedTotalDirectImage fZ).obj A) K).inv ≫
          (tensorHom (L(fE).map (b.app A)) (𝟙 (G.obj K)) ≫
            tensorHom (adjE.counit.app (L(εX).obj A)) (𝟙 (G.obj K))) =
        L(fE).map ((Functor.Monoidal.μIso L(εS)
          ((unboundedTotalDirectImage fZ).obj A) K).inv) ≫
          L(fE).map (tensorHom (b.app A) (𝟙 (L(εS).obj K))) ≫
          (Functor.Monoidal.μIso L(fE)
            ((unboundedTotalDirectImage fE).obj (L(εX).obj A))
            (L(εS).obj K)).inv ≫
          tensorHom (adjE.counit.app (L(εX).obj A))
            (𝟙 (G.obj K)) := by
    rw [hμG]
    dsimp only [G]
    simp only [Category.assoc, Functor.comp_obj]
    rw [hδTContext]
    simp only [Category.assoc]
  rw [hfoldWithMu, hafterFold]

end HodgeAtoms.SchemeEtaleZariski
