module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.ModuleCat.Basic
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
import TauCeti.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.EpiMono

public section

open CategoryTheory Limits Opposite HomologicalComplex

namespace HodgeAtoms.PseudoTorsor

universe w

/-! General cochain-cycle class machinery for cochain complexes of abelian
groups, moved here from `cech_delta_comparison/api.lean`. -/

lemma uliftZMultiples_symm_comp {A B : AddCommGrpCat.{w}} (f : A ⟶ B) (a : A) :
    (AddCommGrpCat.uliftZMultiplesAddEquiv B).symm (f a) =
      (AddCommGrpCat.uliftZMultiplesAddEquiv A).symm a ≫ f := by
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv B).injective
  rw [AddEquiv.apply_symm_apply, AddCommGrpCat.uliftZMultiplesAddEquiv_comp,
    AddCommGrpCat.uliftZMultiplesAddEquiv_apply_eq,
    AddCommGrpCat.uliftZMultiplesAddEquiv_symm_apply_one]

lemma uliftZMultiples_symm_comp_eq_zero {A B : AddCommGrpCat.{w}}
    (f : A ⟶ B) (a : A) (ha : f a = 0) :
    (AddCommGrpCat.uliftZMultiplesAddEquiv A).symm a ≫ f = 0 := by
  rw [← uliftZMultiples_symm_comp f a, ha, map_zero]

noncomputable def cochainCycleClass
    (K : CochainComplex AddCommGrpCat.{w} ℕ) (n : ℕ) (z : K.X n)
    (hz : K.d n (n + 1) z = 0) : K.homology n :=
  AddCommGrpCat.uliftZMultiplesAddEquiv (K.homology n)
    (K.liftCycles' ((AddCommGrpCat.uliftZMultiplesAddEquiv (K.X n)).symm z) (n + 1)
      (by simp)
      (uliftZMultiples_symm_comp_eq_zero (K.d n (n + 1)) z hz) ≫ K.homologyπ n)

lemma cochainCycleClass_eq_homologyπ
    (K : CochainComplex AddCommGrpCat.{w} ℕ) (n : ℕ) (z : K.X n)
    (hz : K.d n (n + 1) z = 0) :
    cochainCycleClass K n z hz =
      K.homologyπ n
        (K.liftCycles' ((AddCommGrpCat.uliftZMultiplesAddEquiv (K.X n)).symm z) (n + 1)
          (by simp)
          (uliftZMultiples_symm_comp_eq_zero (K.d n (n + 1)) z hz) ⟨1⟩) := by
  unfold cochainCycleClass
  rw [AddCommGrpCat.uliftZMultiplesAddEquiv_apply_eq]
  rfl

lemma cochainCycleClass_add_one
    (K : CochainComplex AddCommGrpCat.{w} ℕ) {z₁ z₂ : K.X 1}
    (hz₁ : K.d 1 2 z₁ = 0) (hz₂ : K.d 1 2 z₂ = 0)
    (hz : K.d 1 2 (z₁ + z₂) = 0) :
    cochainCycleClass K 1 (z₁ + z₂) hz =
      cochainCycleClass K 1 z₁ hz₁ + cochainCycleClass K 1 z₂ hz₂ := by
  rw [cochainCycleClass_eq_homologyπ, cochainCycleClass_eq_homologyπ,
    cochainCycleClass_eq_homologyπ]
  have hsymm : (AddCommGrpCat.uliftZMultiplesAddEquiv (K.X 1)).symm (z₁ + z₂) =
      (AddCommGrpCat.uliftZMultiplesAddEquiv (K.X 1)).symm z₁ +
        (AddCommGrpCat.uliftZMultiplesAddEquiv (K.X 1)).symm z₂ :=
    map_add _ _ _
  have hcyc :
      K.liftCycles' ((AddCommGrpCat.uliftZMultiplesAddEquiv (K.X 1)).symm (z₁ + z₂)) 2
          (by simp)
          (uliftZMultiples_symm_comp_eq_zero (K.d 1 2) (z₁ + z₂) hz) =
        K.liftCycles' ((AddCommGrpCat.uliftZMultiplesAddEquiv (K.X 1)).symm z₁) 2
            (by simp) (uliftZMultiples_symm_comp_eq_zero (K.d 1 2) z₁ hz₁) +
          K.liftCycles' ((AddCommGrpCat.uliftZMultiplesAddEquiv (K.X 1)).symm z₂) 2
            (by simp) (uliftZMultiples_symm_comp_eq_zero (K.d 1 2) z₂ hz₂) := by
    apply (cancel_mono (K.iCycles 1)).1
    rw [Preadditive.add_comp, HomologicalComplex.liftCycles_i,
      HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i]
    exact hsymm
  rw [hcyc, AddCommGrpCat.hom_add_apply]
  exact map_add (K.homologyπ 1).hom _ _

lemma d_comp_d_apply_zero
    (K : CochainComplex AddCommGrpCat.{w} ℕ) (u : K.X 0) :
    K.d 1 2 (K.d 0 1 u) = 0 := by
  have h := ConcreteCategory.congr_hom (K.d_comp_d 0 1 2) u
  rw [ConcreteCategory.comp_apply, AddCommGrpCat.zero_apply] at h
  exact h

lemma cochainCycleClass_one_eq_zero_of_eq_d
    (K : CochainComplex AddCommGrpCat.{w} ℕ) (u : K.X 0) :
    cochainCycleClass K 1 (K.d 0 1 u) (d_comp_d_apply_zero K u) = 0 := by
  rw [cochainCycleClass_eq_homologyπ]
  let k : AddCommGrpCat.of (ULift.{w} ℤ) ⟶ K.X 1 :=
    (AddCommGrpCat.uliftZMultiplesAddEquiv (K.X 1)).symm (K.d 0 1 u)
  have hk : k = (AddCommGrpCat.uliftZMultiplesAddEquiv (K.X 0)).symm u ≫ K.d 0 1 :=
    uliftZMultiples_symm_comp (K.d 0 1) u
  have hzero :
      K.liftCycles' k 2 (by simp)
        (uliftZMultiples_symm_comp_eq_zero (K.d 1 2) (K.d 0 1 u)
          (d_comp_d_apply_zero K u)) ≫ K.homologyπ 1 = 0 := by
    have h := K.liftCycles_homologyπ_eq_zero_of_boundary (i := 1) k 2 (by simp)
      ((AddCommGrpCat.uliftZMultiplesAddEquiv (K.X 0)).symm u) hk
    simpa using h
  change ((K.liftCycles' k 2 (by simp) _) ≫ K.homologyπ 1) ⟨1⟩ = 0
  rw [hzero]
  rfl

lemma cochainCycleClass_congr
    (K : CochainComplex AddCommGrpCat.{w} ℕ) {n : ℕ} {z w : K.X n} (hzw : z = w)
    (hz : K.d n (n + 1) z = 0) (hw : K.d n (n + 1) w = 0) :
    cochainCycleClass K n z hz = cochainCycleClass K n w hw := by
  subst hzw
  rfl

lemma cochainCycleClass_add_eq_zero_of_eq_d
    (K : CochainComplex AddCommGrpCat.{w} ℕ) {z₁ z₂ : K.X 1}
    (hz₁ : K.d 1 2 z₁ = 0) (hz₂ : K.d 1 2 z₂ = 0)
    (u : K.X 0) (h : K.d 0 1 u = z₁ + z₂) :
    cochainCycleClass K 1 z₁ hz₁ + cochainCycleClass K 1 z₂ hz₂ = 0 := by
  have hdu : K.d 1 2 (K.d 0 1 u) = 0 := d_comp_d_apply_zero K u
  have hz : K.d 1 2 (z₁ + z₂) = 0 := by
    rw [← h]
    exact hdu
  have hsum := cochainCycleClass_add_one K hz₁ hz₂ hz
  rw [← hsum]
  have hb : cochainCycleClass K 1 (z₁ + z₂) hz = 0 :=
    (cochainCycleClass_congr K h.symm hz hdu).trans
      (cochainCycleClass_one_eq_zero_of_eq_d K u)
  exact hb

lemma map_cycle_condition
    (K L : CochainComplex AddCommGrpCat.{w} ℕ) (φ : K ⟶ L) (n : ℕ)
    (z : K.X n) (hz : K.d n (n + 1) z = 0) :
    L.d n (n + 1) (φ.f n z) = 0 := by
  have h := ConcreteCategory.congr_hom (φ.comm n (n + 1)) z
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hz] at h
  rw [h]
  exact map_zero _

lemma cochainCycleClass_map
    (K L : CochainComplex AddCommGrpCat.{w} ℕ) (φ : K ⟶ L) (n : ℕ)
    (z : K.X n) (hz : K.d n (n + 1) z = 0) :
    cochainCycleClass L n (φ.f n z) (map_cycle_condition K L φ n z hz) =
    homologyMap φ n (cochainCycleClass K n z hz) := by
  rw [cochainCycleClass_eq_homologyπ, cochainCycleClass_eq_homologyπ]
  have hsymm : (AddCommGrpCat.uliftZMultiplesAddEquiv (L.X n)).symm (φ.f n z) =
      ((AddCommGrpCat.uliftZMultiplesAddEquiv (K.X n)).symm z) ≫ φ.f n :=
    uliftZMultiples_symm_comp (φ.f n) z
  have hlift :
      L.liftCycles' ((AddCommGrpCat.uliftZMultiplesAddEquiv (L.X n)).symm (φ.f n z))
          (n + 1) (by simp)
          (uliftZMultiples_symm_comp_eq_zero (L.d n (n + 1)) (φ.f n z)
            (map_cycle_condition K L φ n z hz)) =
        K.liftCycles' ((AddCommGrpCat.uliftZMultiplesAddEquiv (K.X n)).symm z)
            (n + 1) (by simp)
            (uliftZMultiples_symm_comp_eq_zero (K.d n (n + 1)) z hz) ≫ cyclesMap φ n := by
    apply (cancel_mono (L.iCycles n)).1
    rw [HomologicalComplex.liftCycles_i, Category.assoc,
      HomologicalComplex.cyclesMap_i, ← Category.assoc,
      HomologicalComplex.liftCycles_i]
    exact hsymm
  rw [hlift, ConcreteCategory.comp_apply]
  exact (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality φ n)
    ((K.liftCycles' ((AddCommGrpCat.uliftZMultiplesAddEquiv (K.X n)).symm z)
      (n + 1) (by simp)
      (uliftZMultiples_symm_comp_eq_zero (K.d n (n + 1)) z hz)) ⟨1⟩)).symm

lemma cochainCycleClass_map_apply
    (K L : CochainComplex AddCommGrpCat.{w} ℕ) (φ : K ⟶ L) (n : ℕ)
    (z : K.X n) (hz : K.d n (n + 1) z = 0) :
    homologyMap φ n (cochainCycleClass K n z hz) =
      cochainCycleClass L n (φ.f n z) (map_cycle_condition K L φ n z hz) :=
  (cochainCycleClass_map K L φ n z hz).symm

lemma forget_mapHomologyIso_cycle
    (L : CochainComplex (ModuleCat.{w} ℤ) ℕ) (n : ℕ) (φ : L.X n)
    (hφL : (L.d n (n + 1)).hom φ = 0)
    (hφK : (((forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj L).d n (n + 1) φ = 0) :
    let F := forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}
    let Kf := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj L
    let S := (shortComplexFunctor (ModuleCat.{w} ℤ) (ComplexShape.up ℕ) n).obj L
    (S.mapHomologyIso F).hom (cochainCycleClass Kf n φ hφK) =
      L.moduleCatKerHomologyClass (n := n) (m := n + 1) (by simp) ⟨φ, hφL⟩ := by
  intro F Kf S
  let yK : Kf.cycles n :=
    (Kf.liftCycles' ((AddCommGrpCat.uliftZMultiplesAddEquiv (Kf.X n)).symm φ) (n + 1)
      (by simp)
      (uliftZMultiples_symm_comp_eq_zero (Kf.d n (n + 1)) φ hφK)) ⟨1⟩
  let zM : L.cycles n := L.moduleCatCyclesMk φ (n + 1) (by simp) hφL
  have hcoch : cochainCycleClass Kf n φ hφK = (S.map F).homologyπ yK := by
    rw [cochainCycleClass_eq_homologyπ]
    rfl
  have hzy_inv : yK = (S.mapCyclesIso F).inv zM := by
    have hinj : Function.Injective ((S.map F).iCycles) :=
      (AddCommGrpCat.mono_iff_injective _).mp inferInstance
    apply hinj
    have h1 : ((S.mapCyclesIso F).inv ≫ (S.map F).iCycles) = F.map S.iCycles :=
      ShortComplex.mapCyclesIso_inv_comp_iCycles S F
    have h3 : ((S.map F).iCycles) yK = φ := by
      change Kf.iCycles n yK = φ
      dsimp only [yK]
      rw [← ConcreteCategory.comp_apply, HomologicalComplex.liftCycles_i]
      exact AddCommGrpCat.uliftZMultiplesAddEquiv_symm_apply_one (G := Kf.X n) φ
    have h4 : ((S.map F).iCycles) ((S.mapCyclesIso F).inv zM) = φ := by
      have h2 := ConcreteCategory.congr_hom h1 zM
      rw [ConcreteCategory.comp_apply] at h2
      rw [h2]
      change L.iCycles n zM = φ
      dsimp only [zM]
      exact HomologicalComplex.iCycles_moduleCatCyclesMk (K := L) (n := n) (x := φ)
        (m := n + 1) (hm := by simp) (hx := hφL)
    exact h3.trans h4.symm
  have hzy : (S.mapCyclesIso F).hom yK = zM := by
    rw [hzy_inv]
    exact Iso.inv_hom_id_apply (S.mapCyclesIso F) zM
  have hπ_apply : (S.mapHomologyIso F).hom ((S.map F).homologyπ yK) =
      F.map S.homologyπ ((S.mapCyclesIso F).hom yK) := by
    have h := ConcreteCategory.congr_hom
      (ShortComplex.homologyπ_comp_mapHomologyIso_hom (S := S) (F := F)) yK
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
    exact h
  have hker : L.homologyπ n (L.moduleCatCyclesMk φ (n + 1) (by simp) hφL) =
      L.moduleCatKerHomologyClass (n := n) (m := n + 1) (by simp) ⟨φ, hφL⟩ := by
    symm
    have hcycles : L.moduleCatCyclesToKer (n := n) (n + 1)
        (L.moduleCatCyclesMk φ (n + 1) (by simp) hφL) = ⟨φ, hφL⟩ := by
      apply Subtype.ext
      change (L.moduleCatCyclesToKer (n := n) (n + 1)
        (L.moduleCatCyclesMk φ (n + 1) (by simp) hφL) : L.X n) = φ
      rw [HomologicalComplex.coe_moduleCatCyclesToKer]
      exact HomologicalComplex.iCycles_moduleCatCyclesMk (K := L) (n := n) (x := φ)
        (m := n + 1) (hm := by simp) (hx := hφL)
    rw [← hcycles]
    exact HomologicalComplex.moduleCatKerHomologyClass_moduleCatCyclesToKer L
      (n := n) (m := n + 1) (by simp)
      (L.moduleCatCyclesMk φ (n + 1) (by simp) hφL)
  rw [hcoch, hπ_apply, hzy]
  change L.homologyπ n zM =
    L.moduleCatKerHomologyClass (n := n) (m := n + 1) (by simp) ⟨φ, hφL⟩
  exact hker

end HodgeAtoms.PseudoTorsor