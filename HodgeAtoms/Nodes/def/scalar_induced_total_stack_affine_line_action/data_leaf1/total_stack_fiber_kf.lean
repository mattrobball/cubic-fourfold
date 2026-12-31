module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

public section

open CategoryTheory Opposite Pseudofunctor
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe vc uc v u

/-- A morphism into a cartesian lift factors through the cartesian lift over its base arrow. -/
@[blueprint "total_stack_fiber_kf"]
theorem total_stack_fiber_kf {C : Type uc} [Category.{vc, uc} C]
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    {S : C} (b : X.obj ⟨op S⟩) {T : C} (u : T ⟶ S)
    (Yc : X.CoGrothendieck) (q : Yc ⟶ ⟨S, b⟩) (f : Yc ⟶
      Pseudofunctor.CoGrothendieck.domainCartesianLift b u)
    (hf : f ≫ cartesianLift (F := X) b u = q)
    (hbase : f.base ≫ u = q.base)
    [CategoryTheory.Functor.IsHomLift ((Pseudofunctor.CoGrothendieck.forget X))
      ((𝟙 Yc.base) ≫ q.base) q]
    [CategoryTheory.Functor.IsHomLift ((Pseudofunctor.CoGrothendieck.forget X))
      (f.base ≫ u) (cartesianLift (F := X) b q.base)] :
    f = Pseudofunctor.CoGrothendieck.homCartesianLift q.base (𝟙 Yc.base) q ≫
      Pseudofunctor.CoGrothendieck.homCartesianLift
        (a' := Pseudofunctor.CoGrothendieck.domainCartesianLift b q.base)
        u f.base (cartesianLift (F := X) b q.base) := by
  let k := Pseudofunctor.CoGrothendieck.homCartesianLift q.base (𝟙 Yc.base) q
  let h := Pseudofunctor.CoGrothendieck.homCartesianLift
    (a' := Pseudofunctor.CoGrothendieck.domainCartesianLift b q.base) u f.base
    (cartesianLift (F := X) b q.base)
  have hcart :
      ∀ {S' S : C} (b : X.obj ⟨op S⟩) (u : S' ⟶ S)
        (a' : X.CoGrothendieck) (g : a'.base ⟶ S') (φ' : a' ⟶ ⟨S, b⟩)
        [CategoryTheory.Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget X)
          (g ≫ u) φ'],
        Pseudofunctor.CoGrothendieck.homCartesianLift u g φ' ≫
          cartesianLift (F := X) b u = φ' := by
    intro S' S b u a' g φ' hφ'
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by
      have hbase : g ≫ u = φ'.base := by
        have hfac := CategoryTheory.IsHomLift.fac
          (Pseudofunctor.CoGrothendieck.forget X) (g ≫ u) φ'
        change g ≫ u = 𝟙 _ ≫ φ'.base ≫ 𝟙 _ at hfac
        rwa [Category.id_comp, Category.comp_id] at hfac
      simp [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, hbase])
      (by simp [← Cat.Hom₂.comp_app])
  have hk : k ≫ cartesianLift (F := X) b q.base = q := hcart b q.base Yc (𝟙 Yc.base) q
  have hh : h ≫ cartesianLift (F := X) b u = cartesianLift (F := X) b q.base :=
    hcart b u (Pseudofunctor.CoGrothendieck.domainCartesianLift b q.base) f.base
      (cartesianLift (F := X) b q.base)
  haveI hkLift : CategoryTheory.Functor.IsHomLift
      (Pseudofunctor.CoGrothendieck.forget X) (𝟙 Yc.base) k := by
    have hkbase : (Pseudofunctor.CoGrothendieck.forget X).map k = 𝟙 Yc.base := rfl
    rw [← hkbase]
    exact .map k
  haveI hhLift : CategoryTheory.Functor.IsHomLift
      (Pseudofunctor.CoGrothendieck.forget X) f.base h := by
    have hhbase : (Pseudofunctor.CoGrothendieck.forget X).map h = f.base := rfl
    rw [← hhbase]
    exact .map h
  letI : CategoryTheory.Functor.IsStronglyCartesian
      (Pseudofunctor.CoGrothendieck.forget X) u (cartesianLift (F := X) b u) :=
    Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift (F := X) b u
  haveI hq : CategoryTheory.Functor.IsHomLift
      (Pseudofunctor.CoGrothendieck.forget X) q.base q := by
    have hqbase : (Pseudofunctor.CoGrothendieck.forget X).map q = q.base := rfl
    rw [← hqbase]
    exact .map q
  haveI hq' : CategoryTheory.Functor.IsHomLift
      (Pseudofunctor.CoGrothendieck.forget X) (f.base ≫ u) q := by
    rw [hbase]
    exact hq
  haveI hf' : CategoryTheory.Functor.IsHomLift
      (Pseudofunctor.CoGrothendieck.forget X) f.base f := by
    have hfbase : (Pseudofunctor.CoGrothendieck.forget X).map f = f.base := rfl
    rw [← hfbase]
    exact .map f
  have hfactor : (k ≫ h) ≫ cartesianLift (F := X) b u = q := by
    calc
      (k ≫ h) ≫ cartesianLift (F := X) b u = k ≫ (h ≫ cartesianLift (F := X) b u) := by
        simp [Category.assoc]
      _ = k ≫ cartesianLift (F := X) b q.base := by rw [hh]
      _ = q := hk
  let m : Yc ⟶ Pseudofunctor.CoGrothendieck.domainCartesianLift b u :=
    CategoryTheory.Functor.IsStronglyCartesian.map
      (Pseudofunctor.CoGrothendieck.forget X) u (cartesianLift (F := X) b u)
      hbase.symm q
  have hm : f = m :=
    CategoryTheory.Functor.IsStronglyCartesian.map_uniq
      (Pseudofunctor.CoGrothendieck.forget X) u (cartesianLift (F := X) b u)
      hbase.symm q f hf
  have hkh : k ≫ h = m :=
    CategoryTheory.Functor.IsStronglyCartesian.map_uniq
      (Pseudofunctor.CoGrothendieck.forget X) u (cartesianLift (F := X) b u)
      hbase.symm q (k ≫ h) hfactor
  calc
    f = m := hm
    _ = k ≫ h := hkh.symm

end HodgeAtoms.Stack
