module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.base_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api.relative_dm_cotangent_identity_descent_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.differential

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image


attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- The composite defining the universal cotangent morphism commutes with
changes in all three choices of smooth atlas. -/
theorem universalCotangentComposite_atlas (Y : SmoothProjectiveComplexVariety)
    {M U B C : StackInGroupoids.{0}} (p : StackInGroupoids.Hom M B)
    (q : StackInGroupoids.Hom C B) (π : StackInGroupoids.Hom U M)
    (p' : StackInGroupoids.Hom U C)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π.vcomp p) (p'.vcomp q))
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (hY : IsDeligneMumford (schemeStack Y.scheme)) (hS : IsDeligneMumford (schemeStack (Spec (.of ℂ))))
    (hp' : IsRepresentableWith (fun _ _ _ => True) p')
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom U (schemeStack Y.scheme))
    (eF : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := (schemeStack (Spec (.of ℂ))).toSchPseudofunctor))
      (F.vcomp (schemeStackMap Y.structureMap)) (p'.vcomp h))
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π) :
      let y := schemeStackMap Y.structureMap
      let D := (system.descent π hU hM hc).data
      let P := inducedEtaleRingedToposMorphism π hM hU
      let R : Der[U] ⥤ Der[M] := unboundedTotalDirectImage P
      let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism y hS hY).structureMap).1
      let FΩ := (modulePullback _ _ (inducedEtaleRingedToposMorphism F hY hU)).obj Ω
      let A : Der[U] := (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj FΩ
      let H : Der[U] := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj D.line
      let trace : R.obj H ⟶ 𝟙_ Der[M] :=
        @NodalTraceData.trace U M π hU hM tr D ≫ (etaleDerivedTensorUnitIso M).inv
      let I (a : SmoothAtlas B.toSchPseudofunctor) :=
        RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hM hB a
      let I' (a : SmoothAtlas C.toSchPseudofunctor) :=
        RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') hU hC a
      let K (a : SmoothAtlas B.toSchPseudofunctor) : Der[M] := (I a).cotangentObject hM hB
      let K' (a' : SmoothAtlas C.toSchPseudofunctor) : Der[U] := (I' a').cotangentObject hU hC
      let c a a' : (dmStackDerivedPullback π hM hU).obj (K a) ⟶ K' a' :=
        (RelativeDmCotangentDescent hM hU hB hC p p' π q e (I a) (I' a')).val
      let γ (a : SmoothAtlas B.toSchPseudofunctor) :=
        (canonicalProjectionMorphism (Ret[M]) (Ret[U])
          (inducedEtaleRingedToposMorphism π hM hU)).1 H (K a)
      let d b a' : A ⟶ K' a' := (smoothTargetRelativeDifferential Y.structureMap hY hS b
        hU hC p' hp' a' h F eF).val
      ∀ (hbc : ∀ a a', IsIso (c a a')) (hproj : ∀ a, IsIso (γ a)),
        let φ a a' b : R.obj (A ⊗ H) ⟶ K a :=
          @universalCotangentMorphismComposite U M π hU hM A H
            (K' a') (K a) (d b a') (c a a') (hbc a a')
            trace (hproj a)
        (∀ a a' b a₂ a₂' b₂,
          let c₂ := (@RelativeDmCotangentDescent M B M B hM hM hB hB p p
            (𝟙 M.toSchPseudofunctor) (𝟙 B.toSchPseudofunctor)
            (Pseudofunctor.StrongTrans.leftUnitor p ≪≫
              (Pseudofunctor.StrongTrans.rightUnitor p).symm)
            (I a) (I a₂) _ _).val
          let u := (dmDerivedPullbackIdentityIso M hM).inv.app (K a)
          IsIso (u ≫ c₂) ∧ φ a a' b ≫ u ≫ c₂ = φ a₂ a₂' b₂) := by
  intro y D P R Ω FΩ A H trace I I' K K' c γ d hbc hproj φ a a' b a₂ a₂' b₂ c₂ u
  have : IsIso c₂ := relativeDmCotangentIdentityDescent_isIso hM hB p (I a) (I a₂)
  have : IsIso (c a a') := hbc a a'
  have : IsIso (c a₂ a₂') := hbc a₂ a₂'
  refine ⟨IsIso.comp_isIso' (show IsIso u from inferInstance) (show IsIso c₂ from inferInstance), ?_⟩
  refine sqCompositePostcomp π hU hM A H (K' a') (K' a₂') (K a) (K a₂)
    (d b a') (d b₂ a₂') (c a a') (c a₂ a₂') (u ≫ c₂) (hproj a) (hproj a₂) trace ?_
  let u' := (dmDerivedPullbackIdentityIso U hU).inv.app (K' a')
  let c₂' := (RelativeDmCotangentDescent hU hU hC hC p' p'
    (𝟙 U.toSchPseudofunctor) (𝟙 C.toSchPseudofunctor)
    (Pseudofunctor.StrongTrans.leftUnitor p' ≪≫
      (Pseudofunctor.StrongTrans.rightUnitor p').symm) (I' a') (I' a₂')).val
  have hc : (dmStackDerivedPullback π hM hU).map (u ≫ c₂) ≫ c a₂ a₂' =
      c a a' ≫ u' ≫ c₂' :=
    (sqKeyCgenLeft hM hU hB hC (f := p) (f' := p') (g := π) (h := q)
      (e := e) (I a) (I a₂) (I' a₂')).trans
    (sqKeyCgenRight hM hU hB hC (f := p) (f' := p') (g := π) (h := q)
      (e := e) (I a) (I' a') (I' a₂')).symm
  have hd : d b a' ≫ u' ≫ c₂' = d b₂ a₂' :=
    sqDifferentialIndependence Y hY hS hU hC p' hp' h F eF b b₂ a' a₂'
  apply (cancel_mono (c a₂ a₂')).mp
  rw [Category.assoc, hc, Category.assoc, IsIso.inv_hom_id_assoc, hd,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end HodgeAtoms.Stack
