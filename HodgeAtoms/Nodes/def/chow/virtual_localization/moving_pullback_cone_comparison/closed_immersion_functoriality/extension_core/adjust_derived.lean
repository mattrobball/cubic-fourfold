module

public import Mathlib.Algebra.Homology.Double
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api

public section

set_option autoImplicit false

open CategoryTheory HomologicalComplex
open DerivedCategory (Q)

namespace HodgeAtoms.Stack

universe w w' w'' v v' v'' u u' u''

variable {A : Type u} {B : Type u'} {C : Type u''} [Category.{v} A] [Category.{v'} B] [Category.{v''} C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B] [HasDerivedCategory.{w''} C]
  (F : A ⥤ B) [F.Additive] (L : DerivedCategory A ⥤ DerivedCategory B)
  (α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (n : ℤ)

variable {F L α n}

theorem coneSpecialization_adjustDerived {X Y : A} {M : B} (d : X ⟶ Y)
    {χ : L.obj (Q.obj (double d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide))) ⟶
      (DerivedCategory.singleFunctor B (-1)).obj M}
    (γ : F.obj X ⟶ M)
    (hγ : RepresentsInDegree F L α (-1) (double d (by decide)) M χ
      (F.map (doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ))
    (t : F.obj Y ⟶ M) :
    RepresentsInDegree F L α (-1) (double d (by decide)) M χ
      (F.map (doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ (γ + F.map d ≫ t)) := by
  rw [representsInDegree_iff] at hγ ⊢
  obtain ⟨a, ha, he⟩ := hγ
  let h : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  let P := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (double d h)
  let S := (CochainComplex.singleFunctor B (-1)).obj M
  let e := singleObjXSelf (ComplexShape.up ℤ) (-1) M
  let v : P.X 0 ⟶ S.X (-1) := F.map (doubleXIso₁ d h (by decide)).hom ≫ t ≫ e.inv
  let s : ∀ i j : ℤ, P.X i ⟶ S.X j := fun i j =>
    if hi : i = 0 then
      if hj : j = -1 then eqToHom (congrArg P.X hi) ≫ v ≫ eqToHom (congrArg S.X hj.symm)
      else 0
    else 0
  have hs : Homotopy (Homotopy.nullHomotopicMap s) 0 := by
    apply Homotopy.nullHomotopy
    intro i j hij
    dsimp [s]
    split_ifs with hi hj
    · subst i j
      exact (hij h).elim
    all_goals rfl
  refine ⟨a + Homotopy.nullHomotopicMap s, ?_, ?_⟩
  · rw [Q.map_add, DerivedCategory.Q_map_eq_of_homotopy _ hs, Q.map_zero, add_zero]
    exact ha
  · rw [Preadditive.comp_add, he, HomologicalComplex.add_f_apply, Preadditive.add_comp]
    congr 1
    change _ = (dNext (-1) s + prevD (-1) s) ≫ e.hom
    rw [dNext_eq _ h, prevD_eq _ (show (ComplexShape.up ℤ).Rel (-2) (-1) by decide)]
    have h0 : s (-1) (-2) = 0 := by simp [s]
    have h1 : s 0 (-1) = v := by simp [s]
    rw [h0, h1, Limits.zero_comp, add_zero]
    change _ = (F.map ((double d h).d (-1) 0) ≫ v) ≫ e.hom
    simp [double_d d h (by decide), v, F.map_comp, Category.assoc]

end HodgeAtoms.Stack
