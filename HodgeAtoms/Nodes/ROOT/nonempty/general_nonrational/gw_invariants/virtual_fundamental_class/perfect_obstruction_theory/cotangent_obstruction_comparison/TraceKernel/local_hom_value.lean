module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.local_hom_sections

public section
namespace HodgeAtoms.Stack
open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open Functor.LaxMonoidal

universe u

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J CommRingCat.{u}}

/-- The section of `W ⊗ M` that corresponds to a map over `U` out of `N`
recovers the map: over any `h : Z ⟶ U`, contracting the restricted section with
a section of `N` gives the value of the map. -/
theorem localHom_sections_value
    (W N : SheafOfModules.{u} (ringCatSheaf R)) [ExactPairing W N]
    (M : SheafOfModules.{u} (ringCatSheaf R)) {U Z : C} (h : Z ⟶ U)
    (s : N.over U ⟶ M.over U) (n : N.val.obj (op Z)) :
    s.val.app (op (Over.mk h)) n =
      ((α_ N W M).inv ≫ ε_ W N ▷ M ≫ (λ_ M).hom).val.app (op Z)
        ((μ (SheafOfModules.forget (ringCatSheaf R)) N (W ⊗ M)).app (op Z)
          (n ⊗ₜ[R.obj.obj (op Z)]
            (W ⊗ M).val.map h.op ((exists_localHom_sections W N).choose M U s))) := by
  obtain ⟨-, -, hr, hc⟩ := (exists_localHom_sections W N).choose_spec
  let t : N.over Z ⟶ M.over Z :=
    N.ihomObjEquiv M Z (((ihom N).obj M).val.map h.op ((N.ihomObjEquiv M U).symm s))
  have ht : ∀ {Z' : C} (k : Z' ⟶ Z) (m : N.val.obj (op Z')),
      t.val.app (op (Over.mk k)) m = s.val.app (op (Over.mk (k ≫ h))) m := fun k m =>
    (SheafOfModules.ihomObjEquiv_map_app N M ((N.ihomObjEquiv M U).symm s) h k m).trans
      (congrArg (fun f : N.over U ⟶ M.over U => f.val.app (op (Over.mk (k ≫ h))) m)
        ((N.ihomObjEquiv M U).apply_symm_apply s))
  rw [hr M h s t ht, hc M Z t n]
  exact ((ht (𝟙 Z) n).trans (by rw [Category.id_comp])).symm

end HodgeAtoms.Stack
