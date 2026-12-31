module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_differential_square
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj.api

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u
set_option quotPrecheck false
local notation "Mod(" A ")" => SheafOfModules (ringCatSheaf
  (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor A)))

set_option backward.isDefEq.respectTransparency false in
/-- An arrow comparison on the total spaces pulls back along a square of markings. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_marked_arrow"]
theorem forgettingCartier_marked_arrow {B X S W : StackInGroupoids.{u}}
    (hB : IsDeligneMumford B) (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) (hW : IsDeligneMumford W)
    (i : StackInGroupoids.Hom B X) (b : StackInGroupoids.Hom S B)
    (j : StackInGroupoids.Hom S W) (v : StackInGroupoids.Hom W X)
    (sq : @CategoryTheory.Iso (S.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (b.vcomp i) (j.vcomp v))
    {M N : Mod(X)} {P Q : Mod(W)} (f : M ⟶ N) (g : P ⟶ Q)
    (h : Nonempty (Arrow.mk ((dmModulePullback v hX hW).map f) ≅ Arrow.mk g)) :
    Nonempty (Arrow.mk ((dmModulePullback b hB hS).map
      ((dmModulePullback i hX hB).map f)) ≅ Arrow.mk ((dmModulePullback j hW hS).map g)) := by
  obtain ⟨e⟩ := h
  let a : dmModulePullback i hX hB ⋙ dmModulePullback b hB hS ≅
      dmModulePullback v hX hW ⋙ dmModulePullback j hW hS :=
    dmModulePullbackComp b i hS hB hX ≪≫ etalePullbackTwoIso hX hS sq ≪≫
      (dmModulePullbackComp j v hS hW hX).symm
  let τ := (dmModulePullback v hX hW).map f
  have t : Arrow.mk ((dmModulePullback b hB hS).map ((dmModulePullback i hX hB).map f)) ≅
      Arrow.mk ((dmModulePullback j hW hS).map τ) :=
    Arrow.isoMk' _ _ (a.app M) (a.app N) (a.hom.naturality f).symm
  have u : Arrow.mk ((dmModulePullback j hW hS).map τ) ≅
      Arrow.mk ((dmModulePullback j hW hS).map g) :=
    (dmModulePullback j hW hS).mapArrow.mapIso e
  exact ⟨t ≪≫ u⟩

end HodgeAtoms.Stack
