module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_ringed_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.ulift_module_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.section_map_comparison.etale_zariski_pullback_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.section_map_comparison.section_eq_to_iso_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
local notation "ε" X:arg => etaleZariskiRingedToposMorphism X

/-- Two families of equations with equal right sides are equivalent. -/
private theorem section_iff {ι : Type*} {κ β : ι → Type*} {l r₁ r₂ : ∀ i, κ i → β i}
    (h : ∀ i x, r₂ i x = r₁ i x) : (∀ i x, l i x = r₂ i x) ↔ ∀ i x, l i x = r₁ i x :=
  ⟨fun k i x => (k i x).trans (h i x), fun k i x => (k i x).trans (h i x).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The section equation of the degree-zero map condition, with its identifications of
underlying sheaves, is equivalent to the section equation without them. -/
theorem rawSection_iff {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))] [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))) (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (A : X.Modules) (B : Y.Modules)
    (a : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    (b : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L)) :
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hY := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)
    let η := inducedEtaleRingedToposMorphism (schemeStackMap r) hX hY
    let F := Sheaf.modulePullback (SmallRing X) (SmallRing Y) η
    let D := dmStackDerivedPullback (schemeStackMap r) hX hY
    ∀ (hLim : PreservesFiniteLimits F) (hColim : PreservesFiniteColimits F),
      letI := hLim
      letI := hColim
      let C := (DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))).objPreimage K
      let k := (DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))).objObjPreimageIso K
      let h := (Sheaf.ringedToposTotalLeftPullback_structures _ _ η).2.2.choose_spec C 0
      let θ : ((H₀).obj (D.obj K)) ≅ F.obj ((H₀).obj K) :=
        ((H₀).mapIso (D.mapIso k)).symm ≪≫ h.choose ≪≫
          F.mapIso (((DerivedCategory.homologyFunctorFactors (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) 0).app C).symm ≪≫ (H₀).mapIso k)
      let adj := Sheaf.modulePullbackDirectImageAdjunction _ _ η
      let rZ := zariskiLiftedRingedToposMorphism.{u, u + 1} r
      let ηTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying η)
      let εXTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying (ε X))
      let εYTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying (ε Y))
      let TX := SheafOfModules.toSheaf (ringCatSheaf (SmallRing X)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})
      let TY := SheafOfModules.toSheaf (ringCatSheaf (SmallRing Y)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})
      let commute := (schemeEtaleZariskiRingedSquare r).choose.toGeometricIso.beta
      ∀ μ : D.obj K ⟶ L,
        let m := adj.homEquiv _ _ (θ.inv ≫ (H₀).map μ)
        ∀ e : (Scheme.Modules.pullback r).obj A ⟶ B,
          (∀ (U : X.Opens) (x : A.val.obj (op U)),
            let V := (Opens.map r.base).obj U
            let opens : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
            let U' := op (opens.functor.obj U)
            let x₀ := a.hom.app (op U) (ULift.up x)
            let x₁ := (ε X).geometric.R.map (TX.map m)
              |>.hom.app U'
              ((εXTypes.app ((H₀).obj K)).hom.hom.app U' x₀)
            let x₂ := (ε X).geometric.R.map (ηTypes.hom.app ((H₀).obj L))
              |>.hom.app U' x₁
            let x₃ := (commute.inv.app (TY.obj ((H₀).obj L))).hom.app U' x₂
            let x₄ := rZ.geometric.R.map (εYTypes.inv.app ((H₀).obj L))
              |>.hom.app U' x₃
            ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U x) =
              b.inv.app (op V) x₄) ↔
          ∀ (U : X.Opens) (x : A.val.obj (op U)),
            let V := (Opens.map r.base).obj U
            let opens : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
            let U' := op (opens.functor.obj U)
            let x₀ := a.hom.app (op U) (ULift.up x)
            ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U x) =
              b.inv.app (op V) ((commute.inv.app (TY.obj ((H₀).obj L))).hom.app U'
                (((ε X).geometric.R.map (TX.map m)).hom.app U' x₀)) := by
  intro hX hY η F D hLim hColim C k h θ adj rZ ηTypes εXTypes εYTypes TX TY commute μ m
  generalize m = m'
  clear m μ adj θ h k C hColim hLim D F
  exact fun e => section_iff (fun U x => by
      refine congrArg _ ?_
      refine (eq_of_heq (map_eqToIso_inv_heq _ rZ.geometric.R _ _ _)).trans ?_
      refine congrArg _ ?_
      refine (eq_of_heq (map_eqToIso_hom_heq _ (ε X).geometric.R _ _ _)).trans ?_
      refine congrArg _ ?_
      exact eq_of_heq (sectionEqToIsoTransport _ _ _ _))

end HodgeAtoms.Stack
