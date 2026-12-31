module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pushforward)

namespace HodgeAtoms

universe u

/-- The linear map underlying the affine unit comparison for a ring isomorphism `e : B ≃+* B'`:
it sends a lifted element `b` to the lifted element `e b`, viewing `ULift B'` as a `B`-module
through `e`. -/
noncomputable def affineUnitLinearMap {B B' : Type u} [CommRing B] [CommRing B']
    (e : B ≃+* B') :
    ModuleCat.of B (ULift.{u} B) ⟶
      (ModuleCat.restrictScalars (e : B →+* B')).obj (ModuleCat.of B' (ULift.{u} B')) :=
  letI : Module B (ULift.{u} B') := Module.compHom (ULift.{u} B') (e : B →+* B')
  ModuleCat.ofHom
    { toFun := fun x => ULift.up (e x.down)
      map_add' := by intro x y; apply ULift.ext; simp [map_add]
      map_smul' := by
        intro r x
        apply ULift.ext
        change e (r * x.down) = e r * e x.down
        rw [map_mul] }

/-- For an isomorphism of commutative rings `e : B ≃+* B'`, the comparison map from the sheaf of
the lifted ring `B` to the pushforward along `Spec e` of the sheaf of the lifted ring `B'`,
encoded through restriction of scalars. -/
noncomputable def affineUnitSheaf {B B' : Type u} [CommRing B] [CommRing B'] (e : B ≃+* B') :
    (tilde.functor (CommRingCat.of B)).obj (ModuleCat.of B (ULift.{u} B)) ⟶
      (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom (e : B →+* B')))).obj
        ((tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B'))) :=
  (tilde.functor (CommRingCat.of B)).map (affineUnitLinearMap e) ≫
    (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward
      (CommRingCat.ofHom (e : B →+* B')) (ModuleCat.of B' (ULift.{u} B'))).hom

/-- The comparison map between iterated pushforwards and the pushforward along a composite. -/
noncomputable def pushforwardCompMap {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : X.Modules) :
    (Scheme.Modules.pushforward g).obj ((Scheme.Modules.pushforward f).obj M) ⟶
      (Scheme.Modules.pushforward (f ≫ g)).obj M :=
  (Scheme.Modules.pushforwardComp f g).hom.app M

/-- The map between pushforwards along equal morphisms of schemes. -/
noncomputable def pushforwardCongrHom {X Y : Scheme.{u}} (f g : X ⟶ Y) (h : f = g)
    (M : X.Modules) :
    (Scheme.Modules.pushforward f).obj M ⟶ (Scheme.Modules.pushforward g).obj M :=
  (Scheme.Modules.pushforwardCongr h).hom.app M

end HodgeAtoms
