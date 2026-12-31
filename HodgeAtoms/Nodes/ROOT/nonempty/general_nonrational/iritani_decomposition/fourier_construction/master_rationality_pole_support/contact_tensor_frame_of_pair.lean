module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_section_of_unit_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_sections.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory
open Scheme.Modules Functor.Monoidal Functor.OplaxMonoidal

namespace HodgeAtoms.Stack

universe u

variable {Q : StackInGroupoids.{u}} {w y : Q.toSchPseudofunctor.CoGrothendieck}

/-- Transition of the ordinary module on a scheme test. -/
def contactTransIso (L : StackFiniteLocallyFreeModule Q) (a : w ⟶ y) :
    (pullback a.base).obj (L.pullback y).obj ≅ (L.pullback w).obj :=
  eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (L.pullback y)).symm ≪≫
    (Scheme.Modules.isFiniteLocallyFree w.base).ι.mapIso (stackFiniteLocallyFree_trans L a)

private theorem contactTensorTransition {U V : Scheme.{u}} (f : U ⟶ V)
    (A B : FiniteLocallyFreeSheaf V) (C D : FiniteLocallyFreeSheaf U)
    (r : (FiniteLocallyFreeSheaf.pullback f).obj A ≅ C)
    (s : (FiniteLocallyFreeSheaf.pullback f).obj B ≅ D) :
    (pullback f).map (μIso (Scheme.Modules.isFiniteLocallyFree V).ι A B).hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f (A ⊗ B)).symm ≫
      (stackProjectiveBundlePullbackTensorIso f A B).hom.hom ≫
      (Scheme.Modules.isFiniteLocallyFree U).ι.map (r.hom ⊗ₘ s.hom) =
    δ (pullback f) A.obj B.obj ≫
      ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f A).symm ≫ r.hom.hom) ⊗ₘ
       (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f B).symm ≫ s.hom.hom)) ≫
      (μIso (Scheme.Modules.isFiniteLocallyFree U).ι C D).hom := by
  rw [stackProjectiveBundlePullbackTensorIso_hom_hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [Functor.Monoidal.μIso_hom]
  rw [← Functor.LaxMonoidal.μ_natural (Scheme.Modules.isFiniteLocallyFree U).ι,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem contactTransIso_tensor (N M : StackFiniteLocallyFreeModule Q) (a : w ⟶ y) :
    let m : ∀ z : Q.toSchPseudofunctor.CoGrothendieck, (N.pullback z).obj ⊗ (M.pullback z).obj ≅
      ((stackFiniteLocallyFree_tensor N M).pullback z).obj :=
      fun z => μIso (Scheme.Modules.isFiniteLocallyFree z.base).ι (N.pullback z) (M.pullback z)
    (pullback a.base).map (m y).hom ≫ (contactTransIso (stackFiniteLocallyFree_tensor N M) a).hom =
      δ (pullback a.base) (N.pullback y).obj (M.pullback y).obj ≫
      ((contactTransIso N a).hom ⊗ₘ (contactTransIso M a).hom) ≫ (m w).hom := by
  intro m
  have t := stackFiniteLocallyFree_trans_tensor N M a
  have h := contactTensorTransition a.base (N.pullback y) (M.pullback y) (N.pullback w)
    (M.pullback w) (stackFiniteLocallyFree_trans N a) (stackFiniteLocallyFree_trans M a)
  dsimp only [contactTransIso, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom]
  rw [t]
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem contact_tensor_frame_of_pair (N M : StackFiniteLocallyFreeModule Q)
    (y : Q.toSchPseudofunctor.CoGrothendieck) (A : y.base.Modules)
    (e : 𝟙_ y.base.Modules ≅ (N.pullback y).obj ⊗ A) (d : A ≅ (M.pullback y).obj)
    (h : ∀ (w : Q.toSchPseudofunctor.CoGrothendieck) (a b : w ⟶ y),
      ∃ u : (pullback a.base).obj A ≅ (pullback b.base).obj A,
        (pullbackObjUnitIso a.base).inv ≫ (pullback a.base).map e.hom ≫
          δ (pullback a.base) (N.pullback y).obj A ≫ ((contactTransIso N a).hom ⊗ₘ u.hom) =
        (pullbackObjUnitIso b.base).inv ≫ (pullback b.base).map e.hom ≫
          δ (pullback b.base) (N.pullback y).obj A ≫ ((contactTransIso N b).hom ⊗ₘ 𝟙 _) ∧
        (pullback a.base).map d.hom ≫ (contactTransIso M a).hom =
          u.hom ≫ (pullback b.base).map d.hom ≫ (contactTransIso M b).hom) :
    let R := stackFiniteLocallyFree_tensor N M
    ∃ s : R.carrier.val.obj (op y),
      (∀ (w : Q.toSchPseudofunctor.CoGrothendieck) (a b : w ⟶ y),
        R.carrier.val.map a.op s = R.carrier.val.map b.op s) ∧
      ∀ (K : Type u) [Field K] (z : Q.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩)
        (a : (⟨Spec (CommRingCat.of K), z⟩ : Q.toSchPseudofunctor.CoGrothendieck) ⟶ y),
        R.carrier.val.map a.op s ≠ 0 := by
  intro R
  let m : ∀ z : Q.toSchPseudofunctor.CoGrothendieck, (N.pullback z).obj ⊗ (M.pullback z).obj ≅
      ((stackFiniteLocallyFree_tensor N M).pullback z).obj :=
      fun z => μIso (Scheme.Modules.isFiniteLocallyFree z.base).ι (N.pullback z) (M.pullback z)
  let c : 𝟙_ y.base.Modules ≅ (R.pullback y).obj :=
    e ≪≫ (Iso.refl _ ⊗ᵢ d) ≪≫ m y
  apply contact_section_of_unit_iso R y c
  intro w a b
  have formula (f : w ⟶ y) :
      (pullbackObjUnitIso f.base).inv ≫ (pullback f.base).map c.hom ≫ (contactTransIso R f).hom =
        (pullbackObjUnitIso f.base).inv ≫ (pullback f.base).map e.hom ≫
          δ (pullback f.base) (N.pullback y).obj A ≫
          ((contactTransIso N f).hom ⊗ₘ ((pullback f.base).map d.hom ≫ (contactTransIso M f).hom)) ≫
          (m w).hom := by
    have ht := contactTransIso_tensor N M f
    dsimp only [c, R, Iso.trans_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom, m]
    simp only [Functor.map_comp, Category.assoc]
    rw [ht, ← δ_natural_assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc, CategoryTheory.Functor.map_id, Category.id_comp]
  change (pullbackObjUnitIso a.base).inv ≫ (pullback a.base).map c.hom ≫ (contactTransIso R a).hom =
    (pullbackObjUnitIso b.base).inv ≫ (pullback b.base).map c.hom ≫ (contactTransIso R b).hom
  obtain ⟨u, he, hd⟩ := h w a b
  rw [formula a, formula b, hd]
  have hh := congrArg (fun v => v ≫
    (𝟙 (N.pullback w).obj ⊗ₘ ((pullback b.base).map d.hom ≫ (contactTransIso M b).hom)) ≫ (m w).hom) he
  simpa only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.id_comp] using hh

end HodgeAtoms.Stack
