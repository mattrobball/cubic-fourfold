module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu11_isomorphism
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor.api
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import Mathlib.Data.Finsupp.Interval

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open scoped TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

theorem projectiveTwistChartAlgebra :
    let A : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let S_X := (Proj A).sheaf
    let F1 : (Proj A).Modules := Proj.twistingSheaf A 1
    let F2 : (Proj A).Modules := Proj.twistingSheaf A 2
    let F3 : (Proj A).Modules := Proj.twistingSheaf A 3
    let F12 : (Proj A).Modules := TauCeti.SheafOfModules.tensorProduct S_X F1 F1
    let F21 : (Proj A).Modules := TauCeti.SheafOfModules.tensorProduct S_X F2 F1
    let F123 : (Proj A).Modules := TauCeti.SheafOfModules.tensorProduct S_X F12 F1
    let σX := fun (Q S' : (Proj A).Modules) (W : (Proj A).Opens)
        (s : Γ(Q, W)) (t : Γ(S', W)) =>
      ((((Q.tensorUnderlyingIso S').hom ≫
        (TauCeti.SheafOfModules.tensorProductIso S_X Q S').inv).val.app (op W)).hom
        (AlgebraicGeometry.Scheme.Modules.tmulRight Q t s) :
        Γ(TauCeti.SheafOfModules.tensorProduct S_X Q S', W))
    let e11 := @CategoryTheory.asIso _ _ _ _
      (serreTwistMultiplication A (1 : ℤ) (1 : ℤ)) mu11_isomorphism
    let c11_1 : F123 ⟶ F21 :=
      (TauCeti.SheafOfModules.tensorProductCongrLeft S_X (N := F1) e11).hom
    let m21 : F21 ⟶ F3 := serreTwistMultiplication A (2 : ℤ) (1 : ℤ)
    let μ3 : F123 ⟶ F3 := c11_1 ≫ m21
    let σ1 : ∀ i : Fin 6, Γ(F1, Proj.basicOpen A (MvPolynomial.X i)) := fun i =>
      F1.presheaf.map (homOfLE le_top).op
        (AlgebraicGeometry.Proj.toTwistingSheaf A (j := 1) rfl ⊤ ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i⟩)
    let σ3 : ∀ i : Fin 6, Γ(F3, Proj.basicOpen A (MvPolynomial.X i)) := fun i =>
      F3.presheaf.map (homOfLE le_top).op
        (AlgebraicGeometry.Proj.toTwistingSheaf A (j := 3) rfl ⊤
          ⟨MvPolynomial.X i ^ 3, (MvPolynomial.isHomogeneous_X ℂ i).pow 3⟩)
    ∀ i : Fin 6,
      (μ3.val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
          (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
            (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i)) =
        σ3 i := by
  intro A S_X F1 F2 F3 F12 F21 F123 σX e11 c11_1 m21 μ3 σ1 σ3 i
  have hσXmod (Q S' : (Proj A).Modules) (W : (Proj A).Opens) (x : Γ(Q, W))
      (y : Γ(S', W)) :
      σX Q S' W x y =
        («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
          (Proj A) Q S').2 W x y := by
    rw [moduleTensor_apply]
    exact Scheme.Modules.tensorUnderlyingIso_hom_comp_app_tmulRight Q
      (TauCeti.SheafOfModules.tensorProductIso (Proj A).sheaf Q S').inv y x
  have serrePure (n m : ℤ) (W : (Proj A).Opens)
      (a : Γ(Proj.twistingSheaf A n, W)) (b : Γ(Proj.twistingSheaf A m, W)) :
      ((serreTwistMultiplication A n m).val.app (op W)).hom
          ((«def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
            (Proj A) (Proj.twistingSheaf A n) (Proj.twistingSheaf A m)).2 W a b) =
        Proj.twistingSheaf.mul A W n m a b := by
    let P := PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := (Proj A).sheaf.obj)
        (Proj.twistingSheaf A n).val (Proj.twistingSheaf A m).val
    let F := PresheafOfModules.sheafification (R := (Proj A).ringCatSheaf)
      (𝟙 (Proj A).ringCatSheaf.obj)
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (Proj A).ringCatSheaf.obj)
    let G := SheafOfModules.forget (Proj A).ringCatSheaf ⋙
      PresheafOfModules.restrictScalars (𝟙 (Proj A).ringCatSheaf.obj)
    let μ := Proj.twistingSheaf.tensorPresheafHom A n m
    let μSheaf := F.map μ ≫
      (TauCeti.SheafOfModules.sheafificationIso (Proj A).ringCatSheaf _).hom
    have hunit : adj.unit.app P ≫ G.map μSheaf = μ := by
      apply (adj.unit_comp_map_eq_iff _ _).2
      exact congrArg (fun g => F.map μ ≫ g)
        (TauCeti.SheafOfModules.sheafificationIso_hom (Proj A).ringCatSheaf _)
    have htransport : ∀ (T : (Proj A).Modules) (e : F.obj P = T) (z : P.obj (op W)),
        Scheme.Modules.Hom.app (X := Proj A) (eqToHom e.symm ≫ μSheaf) W
            (Scheme.Modules.Hom.app (X := Proj A) (eqToHom e) W
              ((adj.unit.app P).app (op W) z)) =
          μ.app (op W) z := by
      rintro T rfl z
      exact congrArg (fun g => g.app (op W) z) hunit
    let z : P.obj (op W) := a ⊗ₜ b
    refine (htransport _ _ z).trans ?_
    exact (Proj.twistingSheaf.tensorPresheafHom_app_apply (𝒜 := A) n m W z).trans rfl
  have hσ1_eq : ∀ i : Fin 6,
      Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i)
        ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ i))
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i))
        le_rfl = σ1 i := by
    intro i
    apply Proj.twistingSheaf.ext
    intro x
    rw [Proj.twistingSheaf.chartGenerator_apply]
    change Localization.mk ((MvPolynomial.X i : MvPolynomial (Fin 6) ℂ) ^ 1)
        ⟨(MvPolynomial.X i) ^ 0, _⟩ =
      Localization.mk (MvPolynomial.X i : MvPolynomial (Fin 6) ℂ) 1
    simp only [pow_one, pow_zero]
    rfl
  have hσ3_eq : ∀ i : Fin 6,
      Proj.twistingSheaf.chartGenerator 3 (MvPolynomial.X i)
        ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ i))
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i))
        le_rfl = σ3 i := by
    intro i
    apply Proj.twistingSheaf.ext
    intro x
    rw [Proj.twistingSheaf.chartGenerator_apply]
    change Localization.mk ((MvPolynomial.X i : MvPolynomial (Fin 6) ℂ) ^ 3)
        ⟨(MvPolynomial.X i) ^ 0, _⟩ =
      Localization.mk ((MvPolynomial.X i : MvPolynomial (Fin 6) ℂ) ^ 3) 1
    simp only [pow_zero]
    rfl
  have hmulframe : ∀ i : Fin 6,
      Proj.twistingSheaf.mul A (Proj.basicOpen A (MvPolynomial.X i)) 2 1
          (Proj.twistingSheaf.mul A (Proj.basicOpen A (MvPolynomial.X i)) 1 1
            (σ1 i) (σ1 i)) (σ1 i) = σ3 i := by
    intro i
    have hin : Proj.twistingSheaf.mul A (Proj.basicOpen A (MvPolynomial.X i)) 1 1
          (σ1 i) (σ1 i) =
        Proj.twistingSheaf.chartGenerator 2 (MvPolynomial.X i)
          ((MvPolynomial.mem_homogeneousSubmodule 1 _).2
            (MvPolynomial.isHomogeneous_X ℂ i))
          (Proj.basicOpen A (MvPolynomial.X i)) le_rfl := by
      rw [← hσ1_eq i]
      exact Proj.twistingSheaf.mul_chartGenerator 1 (MvPolynomial.X i) _ _ le_rfl 1
    rw [hin, ← hσ1_eq i, ← hσ3_eq i]
    exact Proj.twistingSheaf.mul_chartGenerator 1 (MvPolynomial.X i) _ _ le_rfl 2
  have hc11 : ∀ (W : (Proj A).Opens) (p : Γ(F12, W)) (s : Γ(F1, W)),
      (c11_1.val.app (op W)).hom (σX F12 F1 W p s) =
        σX F2 F1 W (((serreTwistMultiplication A 1 1).val.app (op W)).hom p) s := by
    intro W p s
    have hcancel : ∀ w : ((PresheafOfModules.sheafification
          (𝟙 (Proj A).ringCatSheaf.obj)).obj (F12.val ⊗ F1.val)).val.obj (op W),
        ((TauCeti.SheafOfModules.tensorProductIso S_X F12 F1).hom.val.app
            (op W)).hom
          (((TauCeti.SheafOfModules.tensorProductIso S_X F12 F1).inv.val.app
            (op W)).hom w) = w := by
      intro w
      have hc : ((((TauCeti.SheafOfModules.tensorProductIso S_X F12 F1).inv ≫
            (TauCeti.SheafOfModules.tensorProductIso S_X F12 F1).hom).val.app
          (op W)).hom w) =
        ((TauCeti.SheafOfModules.tensorProductIso S_X F12 F1).hom.val.app (op W)).hom
          (((TauCeti.SheafOfModules.tensorProductIso S_X F12 F1).inv.val.app
            (op W)).hom w) := rfl
      rw [← hc, Iso.inv_hom_id]
      simp only [SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.hom_id,
        LinearMap.id_apply]
    letI : Module ((Proj A).sheaf.obj.obj (op W)) Γ(F1, W) :=
      inferInstanceAs (Module ((Proj A).ringCatSheaf.obj.obj (op W)) (F1.val.obj (op W)))
    letI : Module ((Proj A).sheaf.obj.obj (op W)) Γ(F12, W) :=
      inferInstanceAs (Module ((Proj A).ringCatSheaf.obj.obj (op W)) (F12.val.obj (op W)))
    letI : Module ((Proj A).sheaf.obj.obj (op W)) Γ(F2, W) :=
      inferInstanceAs (Module ((Proj A).ringCatSheaf.obj.obj (op W)) (F2.val.obj (op W)))
    have hwhisk : ((e11.hom.val ▷ F1.val).app (op W)).hom (p ⊗ₜ s) =
        ((e11.hom.val.app (op W)).hom p) ⊗ₜ s := by
      exact ModuleCat.MonoidalCategory.tensorHom_tmul _ _ _ _
    have hnat2 : (((PresheafOfModules.sheafification
            (𝟙 (Proj A).ringCatSheaf.obj)).map (e11.hom.val ▷ F1.val)).val.app
          (op W)).hom
        ((((PresheafOfModules.sheafificationAdjunction
            (𝟙 (Proj A).ringCatSheaf.obj)).unit.app (F12.val ⊗ F1.val)).app (op W)).hom
          (p ⊗ₜ s)) =
        ((((PresheafOfModules.sheafificationAdjunction
            (𝟙 (Proj A).ringCatSheaf.obj)).unit.app (F2.val ⊗ F1.val)).app (op W))).hom
          (((e11.hom.val.app (op W)).hom p) ⊗ₜ s) := by
      have hnat := congrArg (fun m => (m.app (op W)).hom (p ⊗ₜ s))
        ((PresheafOfModules.sheafificationAdjunction
          (𝟙 (Proj A).ringCatSheaf.obj)).unit.naturality (e11.hom.val ▷ F1.val))
      have hnat' : (((PresheafOfModules.sheafification
              (𝟙 (Proj A).ringCatSheaf.obj)).map (e11.hom.val ▷ F1.val)).val.app
            (op W)).hom
          ((((PresheafOfModules.sheafificationAdjunction
              (𝟙 (Proj A).ringCatSheaf.obj)).unit.app (F12.val ⊗ F1.val)).app
            (op W)).hom (p ⊗ₜ s)) =
          ((((PresheafOfModules.sheafificationAdjunction
              (𝟙 (Proj A).ringCatSheaf.obj)).unit.app
              ((Proj.twistingSheaf A (1 + 1)).val ⊗ F1.val)).app (op W))).hom
            (((e11.hom.val ▷ F1.val).app (op W)).hom (p ⊗ₜ s)) := hnat.symm
      rw [hwhisk] at hnat'
      exact hnat'
    have hcong : c11_1 =
        (TauCeti.SheafOfModules.tensorProductIso S_X F12 F1).hom ≫
          (PresheafOfModules.sheafification (𝟙 (Proj A).ringCatSheaf.obj)).map
            (e11.hom.val ▷ F1.val) ≫
          (TauCeti.SheafOfModules.tensorProductIso S_X F2 F1).inv :=
      TauCeti.SheafOfModules.tensorProductCongrLeft_hom S_X e11
    calc (c11_1.val.app (op W)).hom (σX F12 F1 W p s)
        = ((TauCeti.SheafOfModules.tensorProductIso S_X F2 F1).inv.val.app (op W)).hom
            ((((PresheafOfModules.sheafification
                (𝟙 (Proj A).ringCatSheaf.obj)).map (e11.hom.val ▷ F1.val)).val.app
              (op W)).hom
              ((((PresheafOfModules.sheafificationAdjunction
                  (𝟙 (Proj A).ringCatSheaf.obj)).unit.app (F12.val ⊗ F1.val)).app
                (op W)).hom (p ⊗ₜ s))) := by
          rw [hσXmod F12 F1 W p s, moduleTensor_apply, hcong]
          let φmap : ((PresheafOfModules.sheafification
                (𝟙 (Proj A).ringCatSheaf.obj)).obj (F12.val ⊗ F1.val)).val.obj (op W) →
              ((PresheafOfModules.sheafification
                (𝟙 (Proj A).ringCatSheaf.obj)).obj
                ((Proj.twistingSheaf A (1 + 1)).val ⊗ F1.val)).val.obj (op W) :=
            fun z => (((PresheafOfModules.sheafification
                (𝟙 (Proj A).ringCatSheaf.obj)).map (e11.hom.val ▷ F1.val)).val.app
              (op W)).hom z
          exact congrArg (fun z =>
            ((TauCeti.SheafOfModules.tensorProductIso S_X F2 F1).inv.val.app (op W)).hom
              (φmap z)) (hcancel _)
      _ = ((TauCeti.SheafOfModules.tensorProductIso S_X F2 F1).inv.val.app (op W)).hom
            ((((PresheafOfModules.sheafificationAdjunction
                (𝟙 (Proj A).ringCatSheaf.obj)).unit.app (F2.val ⊗ F1.val)).app
              (op W)).hom (((e11.hom.val.app (op W)).hom p) ⊗ₜ s)) := by rw [hnat2]
      _ = σX F2 F1 W (((serreTwistMultiplication A 1 1).val.app (op W)).hom p) s := by
          rw [hσXmod F2 F1 W (((serreTwistMultiplication A 1 1).val.app (op W)).hom p) s]
          exact (moduleTensor_apply (Proj A) F2 F1 W
            (((serreTwistMultiplication A 1 1).val.app (op W)).hom p) s).symm
  have hμframe : ∀ i : Fin 6,
      (μ3.val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
          (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
            (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i)) =
        σ3 i := by
    intro i
    have step1 : (μ3.val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
          (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
            (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)) (σ1 i)) =
        ((serreTwistMultiplication A 2 1).val.app
            (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
            ((c11_1.val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
              (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
                (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i))
                (σ1 i))) := by
      dsimp only [μ3, m21]
      rfl
    have step3 : ((serreTwistMultiplication A 2 1).val.app
            (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
            ((c11_1.val.app (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
              (σX F12 F1 (Proj.basicOpen A (MvPolynomial.X i))
                (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i))
                (σ1 i))) =
        ((serreTwistMultiplication A 2 1).val.app
            (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
            (σX F2 F1 (Proj.basicOpen A (MvPolynomial.X i))
              (((serreTwistMultiplication A 1 1).val.app
                  (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
                (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)))
              (σ1 i)) := by
      congr 1
      exact hc11 _ _ _
    have step2 : ((serreTwistMultiplication A 2 1).val.app
            (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
            (σX F2 F1 (Proj.basicOpen A (MvPolynomial.X i))
              (((serreTwistMultiplication A 1 1).val.app
                  (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
                (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)))
              (σ1 i)) =
        Proj.twistingSheaf.mul A (Proj.basicOpen A (MvPolynomial.X i)) 2 1
          (((serreTwistMultiplication A 1 1).val.app
              (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
            (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)))
          (σ1 i) := by
      rw [hσXmod F2 F1 (Proj.basicOpen A (MvPolynomial.X i))
        (((serreTwistMultiplication A 1 1).val.app
            (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
          (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i))) (σ1 i)]
      exact serrePure 2 1 _ _ _
    have step4 : Proj.twistingSheaf.mul A (Proj.basicOpen A (MvPolynomial.X i)) 2 1
          (((serreTwistMultiplication A 1 1).val.app
              (op (Proj.basicOpen A (MvPolynomial.X i)))).hom
            (σX F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)))
          (σ1 i) =
        Proj.twistingSheaf.mul A (Proj.basicOpen A (MvPolynomial.X i)) 2 1
          (Proj.twistingSheaf.mul A (Proj.basicOpen A (MvPolynomial.X i)) 1 1
            (σ1 i) (σ1 i)) (σ1 i) :=
      congrArg (fun z => Proj.twistingSheaf.mul A (Proj.basicOpen A (MvPolynomial.X i)) 2 1
          z (σ1 i))
        (by
          rw [hσXmod F1 F1 (Proj.basicOpen A (MvPolynomial.X i)) (σ1 i) (σ1 i)]
          exact serrePure 1 1 _ _ _)
    exact ((step1.trans step3).trans step2).trans (step4.trans (hmulframe i))
  exact hμframe i


end HodgeAtoms
