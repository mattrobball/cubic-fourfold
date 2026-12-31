module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitComp.affineUnitSheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitComp.affineUnitSheaf.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineSections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrameSections
public import StacksFrontier.AlgebraicGeometry.SectionsColimit.PullbackComp

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pushforward)
open Stacks.AlgebraicGeometry.SectionsColimit

namespace HodgeAtoms

universe u

/-- The affine unit frame is the transpose of `affineUnitSheaf` under the
pullback--pushforward adjunction. -/
theorem affineUnitFrame_eq_transpose_affineUnitSheaf {B B' : Type u} [CommRing B] [CommRing B']
    (e : B ≃+* B') :
    (affineUnitFrame (Spec.map (CommRingCat.ofHom (e : B →+* B')))).hom =
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (e : B →+* B')))).map
          (affineUnitSheaf e) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction
          (Spec.map (CommRingCat.ofHom (e : B →+* B')))).counit.app
          ((tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B'))) := by
  have htranspose :
      (Scheme.Modules.pullbackPushforwardAdjunction
          (Spec.map (CommRingCat.ofHom (e : B →+* B')))).unit.app
          ((tilde.functor (CommRingCat.of B)).obj (ModuleCat.of B (ULift.{u} B))) ≫
        (Scheme.Modules.pushforward
            (Spec.map (CommRingCat.ofHom (e : B →+* B')))).map
          ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (e : B →+* B')))).map
              (affineUnitSheaf e) ≫
            (Scheme.Modules.pullbackPushforwardAdjunction
              (Spec.map (CommRingCat.ofHom (e : B →+* B')))).counit.app
              ((tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B')))) =
        affineUnitSheaf e := by
    have hsymm :
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (e : B →+* B')))).map
            (affineUnitSheaf e) ≫
          (Scheme.Modules.pullbackPushforwardAdjunction
            (Spec.map (CommRingCat.ofHom (e : B →+* B')))).counit.app
            ((tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B'))) =
        ((Scheme.Modules.pullbackPushforwardAdjunction
          (Spec.map (CommRingCat.ofHom (e : B →+* B')))).homEquiv
          ((tilde.functor (CommRingCat.of B)).obj (ModuleCat.of B (ULift.{u} B)))
          ((tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B')))).symm
            (affineUnitSheaf e) := by
      rw [Adjunction.homEquiv_symm_apply]
    rw [hsymm]
    change ((Scheme.Modules.pullbackPushforwardAdjunction
        (Spec.map (CommRingCat.ofHom (e : B →+* B')))).homEquiv _ _)
      (((Scheme.Modules.pullbackPushforwardAdjunction
        (Spec.map (CommRingCat.ofHom (e : B →+* B')))).homEquiv _ _).symm
          (affineUnitSheaf e)) = affineUnitSheaf e
    exact Equiv.apply_symm_apply _ _
  apply HodgeAtoms.pullback_tilde_hom_ext
    (Spec.map (CommRingCat.ofHom (e : B →+* B')))
  intro m
  have hleft := affineUnitFrame_section (e : B →+* B') m
  have hsec_transpose :
      (moduleSpecΓFunctor.map
        ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (e : B →+* B')))).map
            (affineUnitSheaf e) ≫
          (Scheme.Modules.pullbackPushforwardAdjunction
            (Spec.map (CommRingCat.ofHom (e : B →+* B')))).counit.app
            ((tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B'))))).hom
        ((moduleSpecΓFunctor.map
          ((Scheme.Modules.pullbackPushforwardAdjunction
            (Spec.map (CommRingCat.ofHom (e : B →+* B')))).unit.app
            ((tilde.functor (CommRingCat.of B)).obj (ModuleCat.of B (ULift.{u} B))))).hom
          (((tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app
            (ModuleCat.of B (ULift.{u} B))).hom m)) =
      (moduleSpecΓFunctor.map (affineUnitSheaf e)).hom
        (((tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app
          (ModuleCat.of B (ULift.{u} B))).hom m) := by
    have h1 : (moduleSpecΓFunctor.map
        ((Scheme.Modules.pullbackPushforwardAdjunction
            (Spec.map (CommRingCat.ofHom (e : B →+* B')))).unit.app
            ((tilde.functor (CommRingCat.of B)).obj (ModuleCat.of B (ULift.{u} B))) ≫
          (Scheme.Modules.pushforward
              (Spec.map (CommRingCat.ofHom (e : B →+* B')))).map
            ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (e : B →+* B')))).map
                (affineUnitSheaf e) ≫
              (Scheme.Modules.pullbackPushforwardAdjunction
                (Spec.map (CommRingCat.ofHom (e : B →+* B')))).counit.app
                ((tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B')))))).hom
        (((tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app
          (ModuleCat.of B (ULift.{u} B))).hom m) =
        (moduleSpecΓFunctor.map (affineUnitSheaf e)).hom
          (((tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app
            (ModuleCat.of B (ULift.{u} B))).hom m) :=
      congrArg (fun f => (moduleSpecΓFunctor.map f).hom
        (((tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app
          (ModuleCat.of B (ULift.{u} B))).hom m)) htranspose
    rw [moduleSpecΓ_map_unit_comp_apply₂
      (CommRingCat.ofHom (e : B →+* B')) (ModuleCat.of B (ULift.{u} B))
      ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (e : B →+* B')))).map
        (affineUnitSheaf e))
      ((Scheme.Modules.pullbackPushforwardAdjunction
        (Spec.map (CommRingCat.ofHom (e : B →+* B')))).counit.app
        ((tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B'))))
      (((tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app
        (ModuleCat.of B (ULift.{u} B))).hom m)] at h1
    exact h1
  refine hleft.trans ?_
  exact (moduleSpecΓ_map_affineUnitSheaf_apply e m).symm.trans hsec_transpose.symm

end HodgeAtoms
