module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (pullback pullbackComp pullbackObjUnitIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- The restricted frame, written out. -/
theorem pullbackFrameRestrict_eq {V W Z : Scheme.{u}} (j : V ⟶ W) (a : W ⟶ Z)
    {M : Z.Modules} (e : (pullback a).obj M ≅ 𝟙_ W.Modules) :
    pullbackFrameRestrict j a e =
      ((pullbackComp j a).app M).symm ≪≫ (pullback j).mapIso e ≪≫ pullbackObjUnitIso j := by rfl

/-- The restricted frame after the comparison of pullbacks. -/
theorem pullbackComp_comp_frameRestrict {V W Z : Scheme.{u}} (j : V ⟶ W) (a : W ⟶ Z)
    {M : Z.Modules} (e : (pullback a).obj M ≅ 𝟙_ W.Modules) :
    (pullbackComp j a).hom.app M ≫ (pullbackFrameRestrict j a e).hom =
      (pullback j).map e.hom ≫ (pullbackObjUnitIso j).hom :=
  Iso.hom_inv_id_app_assoc (pullbackComp j a) M _

/-- The inverse of the restricted frame. -/
theorem pullbackFrameRestrict_inv {V W Z : Scheme.{u}} (j : V ⟶ W) (a : W ⟶ Z)
    {M : Z.Modules} (e : (pullback a).obj M ≅ 𝟙_ W.Modules) :
    (pullbackFrameRestrict j a e).inv =
      (pullbackObjUnitIso j).inv ≫ (pullback j).map e.inv ≫ (pullbackComp j a).hom.app M :=
  Category.assoc (pullbackObjUnitIso j).inv ((pullback j).map e.inv) ((pullbackComp j a).hom.app M)

/-- The restricted frame of a line, in terms of the restriction of frames in the structure sheaf. -/
theorem lineFrameRestrict_eq_frame {B B' : Type u} [CommRing B] [CommRing B'] {C : Scheme.{u}}
    (g : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B)) (k : Spec (CommRingCat.of B) ⟶ C)
    {L : C.Modules} (ℓ : (pullback k).obj L ≅ tilde (ModuleCat.of B (ULift.{u} B))) :
    lineFrameRestrict g k ℓ =
      pullbackFrameRestrict g k (ℓ ≪≫ (unitIsoTildeULift B).symm) ≪≫ unitIsoTildeULift B' := by rfl

/-- The restricted frame of the target line, in terms of the restriction of frames in the structure
sheaf. -/
theorem targetFrameRestrict_eq_frame {A A' : Type u} [CommRing A] [CommRing A'] {P : Scheme.{u}}
    (j : Spec (CommRingCat.of A') ⟶ Spec (CommRingCat.of A)) (a : Spec (CommRingCat.of A) ⟶ P)
    {T : P.Modules} (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A)) :
    targetFrameRestrict j a t = pullbackFrameRestrict j a (t ≪≫ tildeSelf) ≪≫ tildeSelf.symm := by rfl

/-- Composing with the inverse of an isomorphism and then with the isomorphism changes nothing. -/
theorem iso_trans_symm_trans {𝒞 : Type*} [Category 𝒞] {X Y Z : 𝒞} (x : X ≅ Y) (w : Z ≅ Y) :
    (x ≪≫ w.symm) ≪≫ w = x := by
  ext1
  simp

/-- The restricted frame of the target line as a frame in the structure sheaf. -/
theorem targetFrameRestrict_trans_tildeSelf {A A' : Type u} [CommRing A] [CommRing A'] {P : Scheme.{u}}
    (j : Spec (CommRingCat.of A') ⟶ Spec (CommRingCat.of A)) (a : Spec (CommRingCat.of A) ⟶ P)
    {T : P.Modules} (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A)) :
    targetFrameRestrict j a t ≪≫ tildeSelf = pullbackFrameRestrict j a (t ≪≫ tildeSelf) := by
  rw [targetFrameRestrict_eq_frame]
  exact iso_trans_symm_trans _ _

/-- The frame of the structure sheaf used by `IsSchemeAffineKoszulTrace`, written out. -/
theorem unitIsoTildeULift_eq (B : Type u) [CommRing B] :
    unitIsoTildeULift B = tildeSelf.symm ≪≫ (tilde.functor (CommRingCat.of B)).mapIso
      (ULift.moduleEquiv.toModuleIso :
        ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).symm := by rfl

end HodgeAtoms
