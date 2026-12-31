module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.terminal_iso
import Mathlib.LinearAlgebra.Isomorphisms
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "D(" X ")" => schemeStack_isDeligneMumford X
local notation "I(" X ")" => schemeEtaleObj X (𝟙 X)

set_option hygiene false in
set_option quotPrecheck false in
local notation "Ev(" U ")" =>
  SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison (schemeStack U)).inv ⋙
    SheafOfModules.evaluation (structureSheaf (schemeStack U).toSchPseudofunctor) (op (I(U)))

/-- Two quotient maps with the same kernel on the affine chart differ by
an isomorphism of their targets. -/
theorem affineObstruction_quotient_iso {U : Scheme.{u}} [IsAffine U]
    {X Y Z : SheafOfModules.{u + 1} (O(U))}
    (hX : X.IsQuasicoherent) (hY : Y.IsQuasicoherent) (hZ : Z.IsQuasicoherent)
    (f : X ⟶ Y) (g : X ⟶ Z)
    (hf : Function.Surjective (f.val.app (op (I(U)))))
    (hg : Function.Surjective (g.val.app (op (I(U)))))
    (hk : ∀ x, f.val.app (op (I(U))) x = 0 ↔ g.val.app (op (I(U))) x = 0) :
    ∃ e : Y ≅ Z, f ≫ e.hom = g := by
  let F := Ev(U)
  let a := (F.map f).hom
  let b := (F.map g).hom
  have h : LinearMap.ker a = LinearMap.ker b := Submodule.ext hk
  let c := a.quotKerEquivOfSurjective hf
  let d := b.quotKerEquivOfSurjective hg
  let i := c.symm.trans ((Submodule.quotEquivOfEq _ _ h).trans d)
  obtain ⟨e, he, _⟩ := (affineObstruction_terminal_iso hY hZ).2 i.toModuleIso
  refine ⟨e, (affineObstruction_terminal_iso hX hX).1 Z ?_⟩
  rw [F.map_comp, he]
  ext x
  change i (a x) = b x
  have hx : c.symm (a x) = Submodule.Quotient.mk x := c.symm_apply_apply (Submodule.Quotient.mk x)
  change d ((Submodule.quotEquivOfEq _ _ h) (c.symm (a x))) = b x
  rw [hx, Submodule.quotEquivOfEq_mk]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk b hg x

/-- Two inclusions with the same image on the affine chart differ by
an isomorphism of their sources. -/
theorem affineObstruction_subobject_iso {U : Scheme.{u}} [IsAffine U]
    {X Y Z : SheafOfModules.{u + 1} (O(U))}
    (hX : X.IsQuasicoherent) (hY : Y.IsQuasicoherent)
    (f : X ⟶ Z) (g : Y ⟶ Z)
    (hf : Function.Injective (f.val.app (op (I(U)))))
    (hg : Function.Injective (g.val.app (op (I(U)))))
    (hk : ∀ z, (∃ x, f.val.app (op (I(U))) x = z) ↔ ∃ y, g.val.app (op (I(U))) y = z) :
    ∃ e : X ≅ Y, e.hom ≫ g = f := by
  let F := Ev(U)
  let a := (F.map f).hom
  let b := (F.map g).hom
  have h : LinearMap.range a = LinearMap.range b := Submodule.ext hk
  let c := LinearEquiv.ofInjective a hf
  let d := LinearEquiv.ofInjective b hg
  let i := c.trans ((LinearEquiv.ofEq _ _ h).trans d.symm)
  obtain ⟨e, he, _⟩ := (affineObstruction_terminal_iso hX hY).2 i.toModuleIso
  refine ⟨e, (affineObstruction_terminal_iso hX hY).1 Z ?_⟩
  rw [F.map_comp, he]
  ext x
  change b (i x) = a x
  exact congrArg Subtype.val (d.apply_symm_apply (LinearEquiv.ofEq _ _ h (c x)))

end HodgeAtoms.Stack
