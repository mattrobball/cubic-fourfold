module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Yoneda
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_projection_single

public section
open CategoryTheory Limits
namespace HodgeAtoms

/-- Transport adjoint character coproducts along a change of projection domain. -/
theorem coinductionMonomialTransport
    {C D E I : Type*} [Category* C] [Category* D] [Category* E]
    {P : C ⥤ D} {R : D ⥤ C} (a : P ⊣ R)
    {P' : C ⥤ E} {R' : E ⥤ C} (b : P' ⊣ R')
    (F : D ⥤ E) (ff : F.FullyFaithful) (e : P ⋙ F ≅ P') (Y : C)
    (s : I → (P.obj Y ⟶ P.obj Y))
    (hs : IsColimit (Cofan.mk (R.obj (P.obj Y)) fun i => a.homEquiv _ _ (s i))) :
    Nonempty (IsColimit (Cofan.mk (R'.obj (P'.obj Y)) fun i =>
      b.homEquiv _ _ (e.inv.app Y ≫ F.map (s i) ≫ e.hom.app Y))) := by
  let A := R.obj (P.obj Y)
  let B := R'.obj (P'.obj Y)
  let t (X : C) : (X ⟶ A) ≃ (X ⟶ B) :=
    (a.homEquiv X (P.obj Y)).symm.trans
      (ff.homEquiv.trans (((e.app X).homCongr (e.app Y)).trans (b.homEquiv X (P'.obj Y))))
  let u := t A (𝟙 A)
  have hu (X : C) (f : X ⟶ A) : f ≫ u = t X f := by
    have hn : P'.map f ≫ e.inv.app A = e.inv.app X ≫ F.map (P.map f) :=
      e.inv.naturality f
    change f ≫ b.homEquiv _ _ (e.inv.app A ≫ F.map ((a.homEquiv A (P.obj Y)).symm
      (𝟙 A)) ≫ e.hom.app Y) = b.homEquiv _ _ (e.inv.app X ≫
        F.map ((a.homEquiv X (P.obj Y)).symm f) ≫ e.hom.app Y)
    rw [← b.homEquiv_naturality_left, ← Category.assoc, hn, Category.assoc,
      ← Category.assoc (F.map (P.map f)), ← F.map_comp,
      ← a.homEquiv_naturality_left_symm, Category.comp_id]
  haveI : IsIso u := by
    apply isIso_of_yoneda_map_bijective
    intro X
    rw [show (fun f : X ⟶ A => f ≫ u) = (t X : (X ⟶ A) → (X ⟶ B)) from funext (hu X)]
    exact (t X).bijective
  refine nonempty_isColimit_cofan_of_iso _ hs (fun _ => Iso.refl Y) (asIso u) _ ?_
  intro i
  rw [Iso.refl_hom, Category.id_comp, asIso_hom, hu]
  change _ = b.homEquiv _ _ (e.inv.app Y ≫
    F.map ((a.homEquiv Y (P.obj Y)).symm (a.homEquiv _ _ (s i))) ≫ e.hom.app Y)
  rw [Equiv.symm_apply_apply]

end HodgeAtoms
