module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.quotientBaseChange
public import StacksFrontier.AlgebraicGeometry.SectionsColimit.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (pullback)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- The pullback along a map of affine schemes of the sheaf of the ring, in the larger universe form
used by the affine Koszul trace condition, is the sheaf of the second ring. -/
noncomputable def affineUnitFrame {B B' : Type u} [CommRing B] [CommRing B']
    (g : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B)) :
    (pullback g).obj (tilde (ModuleCat.of B (ULift.{u} B))) ≅ tilde (ModuleCat.of B' (ULift.{u} B')) :=
  (pullback g).mapIso (tildeSelf.symm ≪≫ (tilde.functor (CommRingCat.of B)).mapIso
    (ULift.moduleEquiv.toModuleIso :
      ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).symm).symm ≪≫ Scheme.Modules.pullbackObjUnitIso g ≪≫ (tildeSelf.symm ≪≫ (tilde.functor (CommRingCat.of B')).mapIso
    (ULift.moduleEquiv.toModuleIso :
      ModuleCat.of B' (ULift.{u} B') ≅ ModuleCat.of B' B').symm)

/-- The frame `affineUnitFrame` in terms of the unit comparison of the pullback. -/
theorem affineUnitFrame_eq {B B' : Type u} [CommRing B] [CommRing B']
    (g : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B)) :
    affineUnitFrame g =
      (pullback g).mapIso (tildeSelf.symm ≪≫ (tilde.functor (CommRingCat.of B)).mapIso
        (ULift.moduleEquiv.toModuleIso :
          ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).symm).symm ≪≫ Scheme.Modules.pullbackObjUnitIso g ≪≫ (tildeSelf.symm ≪≫ (tilde.functor (CommRingCat.of B')).mapIso
        (ULift.moduleEquiv.toModuleIso :
          ModuleCat.of B' (ULift.{u} B') ≅ ModuleCat.of B' B').symm) := by
  unfold affineUnitFrame; rfl

/-- The pullback along a map of affine schemes of the sheaf of the ring is the sheaf of the second
ring. -/
noncomputable def affineSelfFrame {A A' : Type u} [CommRing A] [CommRing A']
    (j : Spec (CommRingCat.of A') ⟶ Spec (CommRingCat.of A)) :
    (pullback j).obj (tilde (ModuleCat.of A A)) ≅ tilde (ModuleCat.of A' A') :=
  (pullback j).mapIso tildeSelf ≪≫ Scheme.Modules.pullbackObjUnitIso j ≪≫ tildeSelf.symm

/-- The frame `affineSelfFrame` in terms of the unit comparison of the pullback. -/
theorem affineSelfFrame_eq {A A' : Type u} [CommRing A] [CommRing A']
    (j : Spec (CommRingCat.of A') ⟶ Spec (CommRingCat.of A)) :
    affineSelfFrame j =
      (pullback j).mapIso tildeSelf ≪≫ Scheme.Modules.pullbackObjUnitIso j ≪≫ tildeSelf.symm := by
  rw [affineSelfFrame]

/-- The pullback of the sheaf of `A ⧸ I` along a map of affine schemes maps to the sheaf of
`A' ⧸ I'`. -/
noncomputable def quotientSheafBaseChange {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    (I : Ideal A) (I' : Ideal A') (hI : I ≤ I'.comap φ) :
    (pullback (Spec.map (CommRingCat.ofHom φ))).obj
      ((tilde.functor (CommRingCat.of A)).obj (ModuleCat.of A (ULift.{u} (A ⧸ I)))) ⟶
    (tilde.functor (CommRingCat.of A')).obj (ModuleCat.of A' (ULift.{u} (A' ⧸ I'))) :=
  (Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso (CommRingCat.ofHom φ)).hom.app _ ≫
    (tilde.functor (CommRingCat.of A')).map (quotientSpanBaseChange φ I I' hI)

/-- For the extended ideal the comparison of `quotientSheafBaseChange` is an isomorphism. -/
theorem quotientSheafBaseChange_isIso {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    (I : Ideal A) (I' : Ideal A') (hI : I ≤ I'.comap φ) (h : I' = I.map φ) :
    IsIso (quotientSheafBaseChange φ I I' hI) := by
  have := quotientSpanBaseChange_isIso φ I I' hI h
  rw [quotientSheafBaseChange]
  infer_instance

end HodgeAtoms
