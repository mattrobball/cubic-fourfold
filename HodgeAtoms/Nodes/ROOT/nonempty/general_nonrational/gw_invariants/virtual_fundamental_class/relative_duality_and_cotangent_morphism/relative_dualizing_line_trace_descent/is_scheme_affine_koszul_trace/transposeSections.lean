module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames
public import Mathlib.AlgebraicGeometry.Modules.Tilde
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrameSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.api
import StacksFrontier.AlgebraicGeometry.SectionsColimit.PullbackComp

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (pullback pushforward)
open Stacks.AlgebraicGeometry.SectionsColimit

namespace HodgeAtoms

universe u

/-- The frame `affineSelfFrame` sends the pulled back section of a function to its image. -/
theorem affineSelfFrame_section {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A') (a : A) :
    (moduleSpecΓFunctor.map (affineSelfFrame (Spec.map (CommRingCat.ofHom φ))).hom).hom
      ((moduleSpecΓFunctor.map
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (CommRingCat.ofHom φ))).unit.app _)).hom
          (((tilde.toTildeΓNatIso (R := CommRingCat.of A)).hom.app (ModuleCat.of A A)).hom a)) =
      ((tilde.toTildeΓNatIso (R := CommRingCat.of A')).hom.app (ModuleCat.of A' A')).hom (φ a) := by
  let g := Spec.map (CommRingCat.ofHom φ)
  have hF : (affineSelfFrame g).hom = (pullback g).map (tildeSelf (R := CommRingCat.of A)).hom ≫
      (Scheme.Modules.pullbackObjUnitIso g).hom ≫ (tildeSelf (R := CommRingCat.of A')).inv := by
    rw [affineSelfFrame_eq]
    rfl
  refine (congr(ModuleCat.Hom.hom (moduleSpecΓFunctor.map $hF) _)).trans ?_
  exact specSections_comp_three _ _ _ _ (moduleSpecΓ_map_pullback_map_unit_apply g _ _)
    (pullbackObjUnitIso_section (CommRingCat.ofHom φ) a) (specSections_hom_inv tildeSelf _)

/-- A map from the pullback of the sheaf of a module that is given on sections by a map of modules
factors through the transposed comparison of restriction of scalars with direct image. -/
theorem pullback_tilde_map_eq {R T : CommRingCat.{u}} (φ : R ⟶ T) {M : ModuleCat.{u} R}
    {N : ModuleCat.{u} T} (b : M ⟶ (ModuleCat.restrictScalars φ.hom).obj N)
    (e : (pullback (Spec.map φ)).obj ((tilde.functor R).obj M) ⟶ (tilde.functor T).obj N)
    (he : ∀ m : M, (moduleSpecΓFunctor.map e).hom ((moduleSpecΓFunctor.map
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app _)).hom
          ((tilde.toTildeΓNatIso.hom.app M).hom m)) = (tilde.toTildeΓNatIso.hom.app N).hom (b.hom m)) :
    e = (pullback (Spec.map φ)).map ((tilde.functor R).map b) ≫
      (pullback (Spec.map φ)).map
        (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward φ N).hom ≫
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).counit.app (tilde N) := by
  refine pullback_tilde_hom_ext (Spec.map φ) fun m ↦ (he m).trans (Eq.symm ?_)
  exact specSections_comp_two _ _ _
    ((moduleSpecΓ_map_pullback_map_unit_apply (Spec.map φ) _ _).trans
      (congrArg _ (moduleSpecΓ_map_tilde_map_apply b m)))
    (restrictScalarsTranspose_section φ N (b.hom m))

/-- The transposed comparison of restriction of scalars with direct image is natural. -/
theorem restrictScalarsTranspose_natural {R T : CommRingCat.{u}} (φ : R ⟶ T) {N N' : ModuleCat.{u} T}
    (g : N ⟶ N') :
    (pullback (Spec.map φ)).map ((tilde.functor R).map ((ModuleCat.restrictScalars φ.hom).map g)) ≫
      (pullback (Spec.map φ)).map
        (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward φ N').hom ≫
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).counit.app (tilde N') =
    ((pullback (Spec.map φ)).map
        (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward φ N).hom ≫
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).counit.app (tilde N)) ≫
        (tilde.functor T).map g := by
  have h := tildeRestrictScalarsIsoPushforward_natural φ g
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (((pullback (Spec.map φ)).map_comp _ _).symm.trans
    ((congrArg (pullback (Spec.map φ)).map h).trans ((pullback (Spec.map φ)).map_comp _ _)))).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((Scheme.Modules.pullbackPushforwardAdjunction
    (Spec.map φ)).counit.naturality ((tilde.functor T).map g))).trans ?_
  exact (Category.assoc _ _ _).symm

end HodgeAtoms
