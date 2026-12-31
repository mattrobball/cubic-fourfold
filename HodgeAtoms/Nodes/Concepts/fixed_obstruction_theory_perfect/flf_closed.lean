module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.dm_idempotent_subbundles
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.CategoryTheory.Retract
public import HodgeAtoms.Nodes.«change».«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- A categorical retract of a finite locally free module on a Deligne-Mumford stack is
finite locally free. -/
theorem isFiniteLocallyFree_of_retract_dm {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {A B : DifferentialStackModules X} (ρ : Retract A B)
    (hB : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) B) :
    SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) A := by
  let R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  let e : B ⟶ B := ρ.r ≫ ρ.i
  have he : e ≫ e = e := by
    dsimp [e]
    calc (ρ.r ≫ ρ.i) ≫ (ρ.r ≫ ρ.i)
        = ρ.r ≫ (ρ.i ≫ ρ.r) ≫ ρ.i := by simp only [Category.assoc]
      _ = ρ.r ≫ ρ.i := by rw [ρ.retract, Category.id_comp]
  have hImg : SheafOfModules.isFiniteLocallyFree R (Limits.image e) :=
    (HodgeAtoms.dmIdempotent_subbundles hX B hB e he).1
  let hom : A ⟶ Limits.image e := ρ.i ≫ Limits.factorThruImage e
  let inv : Limits.image e ⟶ A := Limits.image.ι e ≫ ρ.r
  have hom_inv : hom ≫ inv = 𝟙 A := by
    have h1 : (ρ.i ≫ Limits.factorThruImage e) ≫ (Limits.image.ι e ≫ ρ.r)
        = ρ.i ≫ ((Limits.factorThruImage e ≫ Limits.image.ι e) ≫ ρ.r) := by
      simp only [Category.assoc]
    rw [h1, Limits.image.fac]
    change ρ.i ≫ (ρ.r ≫ ρ.i) ≫ ρ.r = 𝟙 A
    rw [← Category.assoc ρ.i (ρ.r ≫ ρ.i) ρ.r, ← Category.assoc ρ.i ρ.r ρ.i,
      ρ.retract, Category.id_comp, ρ.retract]
  have hi : Limits.image.ι e ≫ e = Limits.image.ι e := by
    rw [← cancel_epi (Limits.factorThruImage e), ← Category.assoc, Limits.image.fac, he]
  have inv_hom : inv ≫ hom = 𝟙 (Limits.image e) := by
    rw [← cancel_mono (Limits.image.ι e)]
    calc (inv ≫ hom) ≫ Limits.image.ι e
        = Limits.image.ι e ≫ ρ.r ≫ ρ.i ≫ (Limits.factorThruImage e ≫ Limits.image.ι e) := by
          simp only [inv, hom, Category.assoc]
      _ = Limits.image.ι e ≫ ρ.r ≫ ρ.i ≫ e := by rw [Limits.image.fac]
      _ = Limits.image.ι e ≫ e ≫ e := by simp only [e, Category.assoc]
      _ = Limits.image.ι e ≫ e := by rw [he]
      _ = Limits.image.ι e := hi
      _ = 𝟙 (Limits.image e) ≫ Limits.image.ι e := by rw [Category.id_comp]
  let isoe : A ≅ Limits.image e := ⟨hom, inv, hom_inv, inv_hom⟩
  exact ⟨(SheafOfModules.isLocallyFree R).prop_of_iso isoe.symm hImg.1,
    (SheafOfModules.isFinitePresentation R).prop_of_iso isoe.symm hImg.2⟩

end HodgeAtoms
