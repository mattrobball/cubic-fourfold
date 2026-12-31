module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitComp.affineUnitSheaf
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitComp.affineUnitSheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineSections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrameSections
public import StacksFrontier.AlgebraicGeometry.ClosedImmersion.IdealSheafAffine
public import StacksFrontier.AlgebraicGeometry.SectionsColimit.PullbackComp

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pushforward)

namespace HodgeAtoms

universe u


@[simp]
theorem affineUnitLinearMap_apply {B B' : Type u} [CommRing B] [CommRing B']
    (e : B ≃+* B') (m : ModuleCat.of B (ULift.{u} B)) :
    (affineUnitLinearMap e).hom m = ULift.up (e m.down) := by
  simp only [affineUnitLinearMap]
  rfl

theorem pushforwardCompMap_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : X.Modules) :
    pushforwardCompMap f g M = (Scheme.Modules.pushforwardComp f g).hom.app M := by
  simp [pushforwardCompMap]

theorem pushforwardCongrHom_apply {X Y : Scheme.{u}} (f g : X ⟶ Y) (h : f = g)
    (M : X.Modules) :
    pushforwardCongrHom f g h M = (Scheme.Modules.pushforwardCongr h).hom.app M := by
  simp [pushforwardCongrHom]

/-- The composite `tilde η ≫ tildeRestrictScalarsIsoPushforward` acts on global sections by `η`. -/
theorem moduleSpecΓ_map_tilde_map_comp_tildeRestrictScalars
    {R S : CommRingCat.{u}} {M : ModuleCat.{u} R} {N : ModuleCat.{u} S}
    (φ : R ⟶ S) (η : M ⟶ (ModuleCat.restrictScalars (CommRingCat.Hom.hom φ)).obj N)
    (m : M) :
    (moduleSpecΓFunctor.map ((tilde.functor R).map η ≫
        (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward φ N).hom)).hom
      (((tilde.toTildeΓNatIso (R := R)).hom.app M).hom m) =
    ((tilde.toTildeΓNatIso (R := S)).hom.app N).hom (η.hom m) := by
  have hcomp := Stacks.ClosedImmersion.IdealSheafAffine.moduleSpecΓFunctor_map_comp_apply
    ((tilde.functor R).map η) (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward φ N).hom
    (((tilde.toTildeΓNatIso (R := R)).hom.app M).hom m)
  refine hcomp.trans ?_
  rw [Stacks.AlgebraicGeometry.SectionsColimit.moduleSpecΓ_map_tilde_map_apply]
  exact TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward_hom_toOpen φ N (η.hom m)

/-- On global sections, `affineUnitSheaf` sends the section attached to `m` to the section of the
lifted element `e m`. -/
theorem moduleSpecΓ_map_affineUnitSheaf_apply {B B' : Type u} [CommRing B] [CommRing B']
    (e : B ≃+* B') (m : ModuleCat.of B (ULift.{u} B)) :
    (moduleSpecΓFunctor.map (affineUnitSheaf e)).hom
        (((tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app (ModuleCat.of B (ULift.{u} B))).hom m) =
      ((tilde.toTildeΓNatIso (R := CommRingCat.of B')).hom.app (ModuleCat.of B' (ULift.{u} B'))).hom
        (ULift.up (e m.down)) := by
  change (moduleSpecΓFunctor.map
      ((tilde.functor (CommRingCat.of B)).map (affineUnitLinearMap e) ≫
        (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward
          (CommRingCat.ofHom (e : B →+* B')) (ModuleCat.of B' (ULift.{u} B'))).hom)).hom
      (((tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app (ModuleCat.of B (ULift.{u} B))).hom m) =
    ((tilde.toTildeΓNatIso (R := CommRingCat.of B')).hom.app (ModuleCat.of B' (ULift.{u} B'))).hom
      (ULift.up (e m.down))
  rw [moduleSpecΓ_map_tilde_map_comp_tildeRestrictScalars
    (CommRingCat.ofHom (e : B →+* B')) (affineUnitLinearMap e) m]
  rw [affineUnitLinearMap_apply]

end HodgeAtoms
