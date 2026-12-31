module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import StacksFrontier.AlgebraicGeometry.SectionsColimit.PullbackComp

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (pullback pushforward)
open Stacks.AlgebraicGeometry.SectionsColimit
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- A map out of the pullback of the sheaf of a module is determined by the pulled back sections. -/
theorem pullback_tilde_hom_ext {A C : CommRingCat.{u}} (f : Spec C ⟶ Spec A) {M : ModuleCat.{u} A}
    {Q : (Spec C).Modules} {p q : (pullback f).obj ((tilde.functor A).obj M) ⟶ Q}
    (h : ∀ m : M,
      (moduleSpecΓFunctor.map p).hom ((moduleSpecΓFunctor.map
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app _)).hom
          ((tilde.toTildeΓNatIso.hom.app M).hom m)) =
      (moduleSpecΓFunctor.map q).hom ((moduleSpecΓFunctor.map
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app _)).hom
          ((tilde.toTildeΓNatIso.hom.app M).hom m))) : p = q :=
  pullback_hom_ext f (Stacks.AlgebraicGeometry.SectionsColimit.tilde_hom_ext h)

/-- The transpose of the comparison of restriction of scalars with direct image sends a pulled back
section to the section itself. -/
theorem restrictScalarsTranspose_section {R T : CommRingCat.{u}} (φ : R ⟶ T) (N : ModuleCat.{u} T)
    (m : N) :
    (moduleSpecΓFunctor.map ((pullback (Spec.map φ)).map
          (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward φ N).hom ≫
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).counit.app (tilde N))).hom
      ((moduleSpecΓFunctor.map
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app _)).hom
          ((tilde.toTildeΓNatIso.hom.app ((ModuleCat.restrictScalars φ.hom).obj N)).hom m)) =
      (tilde.toTildeΓNatIso.hom.app N).hom m := by
  have h : (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app _ ≫
      (pushforward (Spec.map φ)).map ((pullback (Spec.map φ)).map
          (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward φ N).hom ≫
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).counit.app (tilde N)) =
      (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward φ N).hom := by
    rw [Functor.map_comp]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) ((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map φ)).unit.naturality _).symm).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map φ)).right_triangle_components _)).trans ?_
    exact Category.comp_id _
  refine (congr(ModuleCat.Hom.hom (moduleSpecΓFunctor.map $(h))
    ((tilde.toTildeΓNatIso.hom.app ((ModuleCat.restrictScalars φ.hom).obj N)).hom m))).trans ?_
  exact TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward_hom_toOpen φ N m

/-- The pullback of the structure sheaf sends the pulled back section of a function to its image. -/
theorem pullbackObjUnitIso_section {B B' : CommRingCat.{u}} (ψ : B ⟶ B') (b : B) :
    (moduleSpecΓFunctor.map (Scheme.Modules.pullbackObjUnitIso (Spec.map ψ)).hom).hom
      ((moduleSpecΓFunctor.map
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map ψ)).unit.app _)).hom
          ((moduleSpecΓFunctor.map (tildeSelf (R := B)).hom).hom
            ((tilde.toTildeΓNatIso.hom.app (ModuleCat.of B B)).hom b))) =
      (moduleSpecΓFunctor.map (tildeSelf (R := B')).hom).hom
            ((tilde.toTildeΓNatIso.hom.app (ModuleCat.of B' B')).hom (ψ.hom b)) := by
  have h := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom (Spec.map ψ)
  rw [Adjunction.homEquiv_unit] at h
  refine (congr(ModuleCat.Hom.hom (moduleSpecΓFunctor.map $(h)) _)).trans ?_
  exact congr($(Scheme.ΓSpecIso_inv_naturality ψ).hom b).symm

end HodgeAtoms
