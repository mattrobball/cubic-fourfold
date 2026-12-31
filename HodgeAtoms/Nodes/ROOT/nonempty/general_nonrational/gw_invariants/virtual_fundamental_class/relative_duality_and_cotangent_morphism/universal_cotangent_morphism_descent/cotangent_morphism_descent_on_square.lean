module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.etale_single_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- The differential, inverse projection and trace define the same cotangent map
for every choice of the smooth atlases, after canonical comparison. -/
@[blueprint "cotangent_morphism_descent_on_square"]
def CotangentMorphismDescentOnSquare
    {Y S : Scheme.{u}} (y₀ : Y ⟶ S) [Smooth y₀]
    {M U B C : StackInGroupoids.{u}} (p : StackInGroupoids.Hom M B)
    (q : StackInGroupoids.Hom C B) (π : StackInGroupoids.Hom U M)
    (p' : StackInGroupoids.Hom U C)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π.vcomp p) (p'.vcomp q))
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (hY : IsDeligneMumford (schemeStack Y)) (hS : IsDeligneMumford (schemeStack S))
    (hp' : IsRepresentableWith (fun _ _ _ => True) p')
    (h : StackInGroupoids.Hom C (schemeStack S))
    (F : StackInGroupoids.Hom U (schemeStack Y))
    (eF : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      (F.vcomp (schemeStackMap y₀)) (p'.vcomp h))
    {tr : SchemeNodalTraceFamily.{u}} (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π) : Prop :=
  let y := schemeStackMap y₀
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
  let d b a' : A ⟶ K' a' := (smoothTargetRelativeDifferential y₀ hY hS b
    hU hC p' hp' a' h F eF).val
  EtaleSingleDualComparison F π hY hU hM Ω H (@NodalTraceData.trace U M π hU hM tr D) ∧
  ∃ (hbc : ∀ a a', IsIso (c a a')) (hproj : ∀ a, IsIso (γ a)),
    (∀ a, HasCotangentAffineRestrictions p hM (K a)) ∧
    let φ a a' b : R.obj (A ⊗ H) ⟶ K a :=
      @universalCotangentMorphismComposite U M π hU hM A H
        (K' a') (K a) (d b a') (c a a') (hbc a a')
        trace (hproj a)
    (∀ a a' b, UniversalCotangentMorphismBaseChange π hU hM p q p' e hB hC
      (I a) (I' a') system hc A (d b a') (c a a') (φ a a' b)) ∧
    (∀ a a' b a₂ a₂' b₂,
      let c₂ := (@RelativeDmCotangentDescent M B M B hM hM hB hB p p
        (𝟙 M.toSchPseudofunctor) (𝟙 B.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.leftUnitor p ≪≫
          (Pseudofunctor.StrongTrans.rightUnitor p).symm)
        (I a) (I a₂) _ _).val
      let u := (dmDerivedPullbackIdentityIso M hM).inv.app (K a)
      IsIso (u ≫ c₂) ∧ φ a a' b ≫ u ≫ c₂ = φ a₂ a₂' b₂)

end HodgeAtoms.Stack
