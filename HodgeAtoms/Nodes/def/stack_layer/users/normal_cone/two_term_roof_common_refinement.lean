module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.two_term_quasi_isomorphism_invariance_homotopy_independence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
import StacksFrontier.Algebra.Homology.Embedding.TruncLEDegreewise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f

noncomputable section

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w t

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}]

set_option linter.unusedSectionVars false

set_option backward.isDefEq.respectTransparency false in
theorem arrowHomotopy_of_chainHomotopy
    (a b : Arrow (Sheaf J AddCommGrpCat.{w}))
    (φ ψ : a ⟶ b)
    (h : Homotopy ((cochainDoubleFunctor (Sheaf J AddCommGrpCat.{w}) 0).map φ)
        ((cochainDoubleFunctor (Sheaf J AddCommGrpCat.{w}) 0).map ψ)) :
    ∃ k : a.right ⟶ b.left,
      a.hom ≫ k = ψ.left - φ.left ∧ k ≫ b.hom = ψ.right - φ.right := by
  let D := cochainDoubleFunctor (Sheaf J AddCommGrpCat.{w}) 0
  let i0a : (D.obj a).X 0 ≅ a.left :=
    HomologicalComplex.doubleXIso₀ a.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
  let i1a : (D.obj a).X 1 ≅ a.right :=
    HomologicalComplex.doubleXIso₁ a.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
      (by decide)
  let i0b : (D.obj b).X 0 ≅ b.left :=
    HomologicalComplex.doubleXIso₀ b.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
  let i1b : (D.obj b).X 1 ≅ b.right :=
    HomologicalComplex.doubleXIso₁ b.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
      (by decide)
  let k0 : a.right ⟶ b.left := i1a.inv ≫ h.hom 1 0 ≫ i0b.hom
  refine ⟨-k0, ?_, ?_⟩
  · have hcomm := h.comm 0
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by decide),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)] at hcomm
    have hdb : (D.obj b).d (-1) 0 = 0 :=
      HomologicalComplex.double_d_eq_zero₀ (f := b.hom) (hi₀₁ :=
        (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) (-1) 0 (by norm_num)
    rw [hdb, comp_zero, add_zero] at hcomm
    have hda : (D.obj a).d 0 1 =
        i0a.hom ≫ a.hom ≫ i1a.inv :=
      HomologicalComplex.double_d a.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by decide)
    have hφ : (D.map φ).f 0 = i0a.hom ≫ φ.left ≫ i0b.inv := by
      simpa only [i0a, i0b] using
        (HodgeAtoms.cochainDoubleFunctor_map_f0 (C := Sheaf J AddCommGrpCat.{w}) 0 φ)
    have hψ : (D.map ψ).f 0 = i0a.hom ≫ ψ.left ≫ i0b.inv := by
      simpa only [i0a, i0b] using
        (HodgeAtoms.cochainDoubleFunctor_map_f0 (C := Sheaf J AddCommGrpCat.{w}) 0 ψ)
    rw [hφ, hψ, hda] at hcomm
    have h1 := congrArg (fun t => t ≫ i0b.hom) hcomm
    have h1' := (cancel_mono i0b.hom).1 h1
    have hX : (i0a.hom ≫ a.hom ≫ i1a.inv) ≫ h.hom 1 0 =
        i0a.hom ≫ (a.hom ≫ i1a.inv ≫ h.hom 1 0) := by
      simp only [Category.assoc]
    have hY : i0a.hom ≫ ψ.left ≫ i0b.inv = i0a.hom ≫ (ψ.left ≫ i0b.inv) := by
      simp only [Category.assoc]
    rw [hX, hY] at h1'
    have hcomb := Preadditive.comp_add _ _ _ i0a.hom
      (a.hom ≫ i1a.inv ≫ h.hom 1 0) (ψ.left ≫ i0b.inv)
    rw [← hcomb] at h1'
    have h2 : φ.left ≫ i0b.inv =
        a.hom ≫ i1a.inv ≫ h.hom 1 0 + ψ.left ≫ i0b.inv :=
      (cancel_epi i0a.hom).1 (by simpa only [Category.assoc] using h1')
    have hk0 : (a.hom ≫ k0) ≫ i0b.inv = a.hom ≫ i1a.inv ≫ h.hom 1 0 := by
      dsimp [k0]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hcomb2 := Preadditive.add_comp _ _ _ (a.hom ≫ k0) ψ.left i0b.inv
    have h3 : φ.left ≫ i0b.inv = (a.hom ≫ k0 + ψ.left) ≫ i0b.inv := by
      rw [h2, ← hk0]
      simpa only [Category.assoc] using hcomb2.symm
    have hφ' : φ.left = a.hom ≫ k0 + ψ.left := (cancel_mono i0b.inv).1 h3
    have hmain : a.hom ≫ k0 = φ.left - ψ.left := by
      rw [hφ']; abel
    rw [Preadditive.comp_neg, hmain]; abel
  · have hcomm := h.comm 1
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 1 2 by decide),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by decide)] at hcomm
    have hda12 : (D.obj a).d 1 2 = 0 :=
      HomologicalComplex.double_d_eq_zero₁ (f := a.hom) (hi₀₁ :=
        (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) 1 2 (by norm_num)
    rw [hda12, zero_comp, zero_add] at hcomm
    have hdb : (D.obj b).d 0 1 =
        i0b.hom ≫ b.hom ≫ i1b.inv :=
      HomologicalComplex.double_d b.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by decide)
    have hφ : (D.map φ).f 1 = i1a.hom ≫ φ.right ≫ i1b.inv := by
      simpa only [i1a, i1b] using
        (HodgeAtoms.cochainDoubleFunctor_map_f1_zero (C := Sheaf J AddCommGrpCat.{w}) φ)
    have hψ : (D.map ψ).f 1 = i1a.hom ≫ ψ.right ≫ i1b.inv := by
      simpa only [i1a, i1b] using
        (HodgeAtoms.cochainDoubleFunctor_map_f1_zero (C := Sheaf J AddCommGrpCat.{w}) ψ)
    rw [hφ, hψ, hdb] at hcomm
    have h1 := congrArg (fun t => t ≫ i1b.hom) hcomm
    have h1' := (cancel_mono i1b.hom).1 h1
    have hk : i1a.hom ≫ k0 = h.hom 1 0 ≫ i0b.hom := by
      dsimp [k0]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have hfirst : h.hom 1 0 ≫ i0b.hom ≫ b.hom ≫ i1b.inv =
        i1a.hom ≫ (k0 ≫ b.hom ≫ i1b.inv) := by
      have hh := congrArg (fun t => t ≫ (b.hom ≫ i1b.inv)) hk.symm
      simpa only [Category.assoc] using hh
    have hsecond : i1a.hom ≫ ψ.right ≫ i1b.inv =
        i1a.hom ≫ (ψ.right ≫ i1b.inv) := by
      simp only [Category.assoc]
    rw [hfirst, hsecond] at h1'
    have hcomb := Preadditive.comp_add _ _ _ i1a.hom
      (k0 ≫ b.hom ≫ i1b.inv) (ψ.right ≫ i1b.inv)
    rw [← hcomb] at h1'
    have h2 : φ.right ≫ i1b.inv =
        k0 ≫ b.hom ≫ i1b.inv + ψ.right ≫ i1b.inv :=
      (cancel_epi i1a.hom).1 (by simpa only [Category.assoc] using h1')
    have hcomb2 := Preadditive.add_comp _ _ _ (k0 ≫ b.hom) ψ.right i1b.inv
    have h3 : φ.right ≫ i1b.inv = (k0 ≫ b.hom + ψ.right) ≫ i1b.inv := by
      rw [h2]
      simpa only [Category.assoc] using hcomb2.symm
    have hφ' : φ.right = k0 ≫ b.hom + ψ.right := (cancel_mono i1b.inv).1 h3
    have hmain : k0 ≫ b.hom = φ.right - ψ.right := by
      rw [hφ']; abel
    rw [Preadditive.neg_comp, hmain]; abel

theorem homotopy_of_twoTerm_component
    (K L : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ)
    [K.IsStrictlyGE 0] [K.IsStrictlyLE 1]
    [L.IsStrictlyGE 0] [L.IsStrictlyLE 1]
    {f g : K ⟶ L} (k : K.X 1 ⟶ L.X 0)
    (h0 : f.f 0 = K.d 0 1 ≫ k + g.f 0)
    (h1 : f.f 1 = k ≫ L.d 0 1 + g.f 1) :
    Nonempty (Homotopy f g) := by
  classical
  let H : ∀ i j, K.X i ⟶ L.X j := fun i j =>
    if hi : i = 1 then if hj : j = 0 then
      eqToHom (congrArg K.X hi) ≫ k ≫ eqToHom (congrArg L.X hj.symm)
    else 0 else 0
  refine ⟨{ hom := H, zero := ?_, comm := ?_ }⟩
  · intro i j hij
    dsimp [H]
    split_ifs with hi hj
    · subst i; subst j
      exact (hij (by decide)).elim
    all_goals rfl
  · intro i
    by_cases hi1 : i = 1
    · subst i
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 1 2 by decide),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by decide)]
      have hK12 : K.d 1 2 = 0 :=
        (show IsZero (K.X 2) from
          K.isZero_of_isStrictlyLE 1 2 (by norm_num)).eq_of_tgt _ 0
      have hH21 : H 2 1 = 0 := by simp [H]
      have hH10 : H 1 0 = k := by simp [H]
      rw [hK12, zero_comp, zero_add, hH10]
      exact h1
    · by_cases hi0 : i = 0
      · subst i
        rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by decide),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)]
        have hLm10 : L.d (-1) 0 = 0 :=
          (show IsZero (L.X (-1)) from
            L.isZero_of_isStrictlyGE 0 (-1) (by norm_num)).eq_of_src _ 0
        have hH0m1 : H 0 (-1) = 0 := by simp [H]
        have hH10 : H 1 0 = k := by simp [H]
        rw [hH0m1, zero_comp, add_zero, hH10]
        exact h0
      · have hzK : IsZero (K.X i) := by
          rcases lt_or_gt_of_ne hi0 with hi | hi
          · exact K.isZero_of_isStrictlyGE 0 i hi
          · exact K.isZero_of_isStrictlyLE 1 i (by omega)
        exact hzK.eq_of_src _ _

theorem pushforward_agreement_of_arrowHomotopy
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {r d : Arrow (Sheaf J AddCommGrpCat.{w})} {φ ψ : r ⟶ d}
    (k : r.right ⟶ d.left)
    (hk0 : r.hom ≫ k = ψ.left - φ.left)
    (hk1 : k ≫ d.hom = ψ.right - φ.right) :
    ∃ (η : Pseudofunctor.StrongTrans
        (abelianQuotientStack J r.left r.right r.hom)
        (abelianQuotientStack J d.left d.right d.hom))
      (η' : Pseudofunctor.StrongTrans
        (abelianQuotientStack J r.left r.right r.hom)
        (abelianQuotientStack J d.left d.right d.hom)),
      (∀ U : C, η.app ⟨op U⟩ =
        ((let restrict := J.overPullback AddCommGrpCat U
          QuotientObject.pushforward (J := J.over U) (restrict.map φ.left) (restrict.map φ.right)
            (restrict.map_commSq (CommSq.mk φ.w.symm)).w)).toCatHom) ∧
      (∀ U : C, η'.app ⟨op U⟩ =
        ((let restrict := J.overPullback AddCommGrpCat U
          QuotientObject.pushforward (J := J.over U) (restrict.map ψ.left) (restrict.map ψ.right)
            (restrict.map_commSq (CommSq.mk ψ.w.symm)).w)).toCatHom) ∧
      ∃ Γ : Pseudofunctor.StrongTrans.Modification η η',
        ∀ X, IsIso (Γ.app X) := by
  obtain ⟨η, hη, η', hη', Γ, hΓ⟩ :=
    twoTermQuasiIsomorphism_invariance_homotopy_independence
      (J := J) φ.left φ.right φ.w.symm ψ.left ψ.right ψ.w.symm k hk0 hk1
  exact ⟨η, η', hη, hη', Γ, hΓ⟩

set_option backward.isDefEq.respectTransparency false in
theorem exists_common_refinement_of_two_roofs
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]
    (a b r₁ r₂ : Arrow (Sheaf J AddCommGrpCat.{w}))
    (l₁ : r₁ ⟶ a) (m₁ : r₁ ⟶ b) (l₂ : r₂ ⟶ a) (m₂ : r₂ ⟶ b)
    (hl₁ : IsIso (DerivedCategory.Q.map
      ((cochainDoubleFunctor (Sheaf J AddCommGrpCat.{w}) 0).map l₁)))
    (hl₂ : IsIso (DerivedCategory.Q.map
      ((cochainDoubleFunctor (Sheaf J AddCommGrpCat.{w}) 0).map l₂)))
    (hclass :
      let Q := DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})
      let D := cochainDoubleFunctor (Sheaf J AddCommGrpCat.{w}) 0
      inv (Q.map (D.map l₁)) ≫ Q.map (D.map m₁) =
        inv (Q.map (D.map l₂)) ≫ Q.map (D.map m₂)) :
    ∃ (r : Arrow (Sheaf J AddCommGrpCat.{w})) (u₁ : r ⟶ r₁) (u₂ : r ⟶ r₂),
      IsIso (DerivedCategory.Q.map
        ((cochainDoubleFunctor (Sheaf J AddCommGrpCat.{w}) 0).map (u₂ ≫ l₂))) ∧
      (∃ k : r.right ⟶ a.left,
        r.hom ≫ k = (u₁ ≫ l₁).left - (u₂ ≫ l₂).left ∧
        k ≫ a.hom = (u₁ ≫ l₁).right - (u₂ ≫ l₂).right) ∧
      (∃ k : r.right ⟶ b.left,
        r.hom ≫ k = (u₁ ≫ m₁).left - (u₂ ≫ m₂).left ∧
        k ≫ b.hom = (u₁ ≫ m₁).right - (u₂ ≫ m₂).right) := by
  let Ab := Sheaf J AddCommGrpCat.{w}
  let D : Arrow Ab ⥤ CochainComplex Ab ℤ := cochainDoubleFunctor Ab 0
  let Q : CochainComplex Ab ℤ ⥤ DerivedCategory Ab := DerivedCategory.Q (C := Ab)
  let π : CochainComplex Ab ℤ ⥤ HomotopyCategory Ab (ComplexShape.up ℤ) :=
    HomotopyCategory.quotient Ab (ComplexShape.up ℤ)
  let Wq := HomotopyCategory.quasiIso Ab (ComplexShape.up ℤ)
  have strictGE : ∀ r : Arrow Ab, (D.obj r).IsStrictlyGE 0 := by
    intro r
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    change IsZero ((HomologicalComplex.double r.hom
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)).X i)
    exact HomologicalComplex.isZero_double_X (f := r.hom)
      (hi₀₁ := (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) i (by omega) (by omega)
  have strictLE : ∀ r : Arrow Ab, (D.obj r).IsStrictlyLE 1 := by
    intro r
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    change IsZero ((HomologicalComplex.double r.hom
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)).X i)
    exact HomologicalComplex.isZero_double_X (f := r.hom)
      (hi₀₁ := (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) i (by omega) (by omega)
  have exactAt_of_zero_X : ∀ (K : CochainComplex Ab ℤ) (i : ℤ),
      IsZero (K.X i) → K.ExactAt i := by
    intro K i h
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact ShortComplex.isZero_homology_of_isZero_X₂ (K.sc i) h
  have cohomGE : ∀ r : Arrow Ab, (D.obj r).IsGE 0 := by
    intro r
    rw [CochainComplex.isGE_iff]
    intro i hi
    apply exactAt_of_zero_X
    haveI := strictGE r
    exact (D.obj r).isZero_of_isStrictlyGE 0 i hi
  have cohomLE : ∀ r : Arrow Ab, (D.obj r).IsLE 1 := by
    intro r
    rw [CochainComplex.isLE_iff]
    intro i hi
    apply exactAt_of_zero_X
    haveI := strictLE r
    exact (D.obj r).isZero_of_isStrictlyLE 1 i hi
  haveI ha_ge : (D.obj a).IsStrictlyGE 0 := strictGE a
  haveI ha_le : (D.obj a).IsStrictlyLE 1 := strictLE a
  haveI hb_ge : (D.obj b).IsStrictlyGE 0 := strictGE b
  haveI hb_le : (D.obj b).IsStrictlyLE 1 := strictLE b
  haveI hr1_ge : (D.obj r₁).IsStrictlyGE 0 := strictGE r₁
  haveI hr1_le : (D.obj r₁).IsStrictlyLE 1 := strictLE r₁
  haveI hr2_ge : (D.obj r₂).IsStrictlyGE 0 := strictGE r₂
  haveI hr2_le : (D.obj r₂).IsStrictlyLE 1 := strictLE r₂
  have hqW : Wq (π.map (D.map l₁)) := by
    have hq' : QuasiIso (D.map l₁) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso Ab (D.map l₁)).mp hl₁
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff (D.map l₁)).mpr hq'
  let φOre : Wq.LeftFraction (π.obj (D.obj r₂)) (π.obj (D.obj r₁)) :=
    { Y' := π.obj (D.obj a), f := π.map (D.map l₂), s := π.map (D.map l₁), hs := hqW }
  obtain ⟨ψ, hψ⟩ := φOre.exists_rightFraction
  obtain ⟨Z, hZ⟩ : ∃ K : CochainComplex Ab ℤ, π.obj K = ψ.X' :=
    HomotopyCategory.quotient_obj_surjective ψ.X'
  let s' : π.obj Z ⟶ π.obj (D.obj r₂) := eqToHom hZ ≫ ψ.s
  let f' : π.obj Z ⟶ π.obj (D.obj r₁) := eqToHom hZ ≫ ψ.f
  have hs' : s' ≫ π.map (D.map l₂) = f' ≫ π.map (D.map l₁) := by
    dsimp [s', f']
    calc
      (eqToHom hZ ≫ ψ.s) ≫ π.map (D.map l₂)
          = eqToHom hZ ≫ (ψ.s ≫ π.map (D.map l₂)) := Category.assoc _ _ _
      _ = eqToHom hZ ≫ (ψ.f ≫ π.map (D.map l₁)) := by rw [hψ]
      _ = (eqToHom hZ ≫ ψ.f) ≫ π.map (D.map l₁) := (Category.assoc _ _ _).symm
  obtain ⟨sZ, hsZ⟩ := π.map_surjective s'
  obtain ⟨gZ, hgZ⟩ := π.map_surjective f'
  have hπeq : π.map (sZ ≫ D.map l₂) = π.map (gZ ≫ D.map l₁) := by
    rw [π.map_comp, π.map_comp, hsZ, hgZ]
    exact hs'
  have hHomZ : Homotopy (sZ ≫ D.map l₂) (gZ ≫ D.map l₁) :=
    HomotopyCategory.homotopyOfEq _ _ hπeq
  have hZisoW : Wq (eqToHom hZ) := by intro i; infer_instance
  have hsZW : Wq (π.map sZ) := by
    rw [hsZ]
    dsimp [s']
    exact Wq.comp_mem _ _ hZisoW ψ.hs
  have hsZQuasi : QuasiIso sZ :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff sZ).mp hsZW
  have hsZQiso : IsIso (Q.map sZ) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso Ab sZ).mpr hsZQuasi
  have hZLE : Z.IsLE 1 := by
    rw [CochainComplex.isLE_iff]
    intro i hi
    haveI : QuasiIso sZ := hsZQuasi
    haveI : QuasiIsoAt sZ i := hsZQuasi.quasiIsoAt i
    rw [exactAt_iff_of_quasiIsoAt sZ i]
    apply exactAt_of_zero_X
    haveI := strictLE r₂
    exact (D.obj r₂).isZero_of_isStrictlyLE 1 i hi
  have hZGE : Z.IsGE 0 := by
    rw [CochainComplex.isGE_iff]
    intro i hi
    haveI : QuasiIso sZ := hsZQuasi
    haveI : QuasiIsoAt sZ i := hsZQuasi.quasiIsoAt i
    rw [exactAt_iff_of_quasiIsoAt sZ i]
    apply exactAt_of_zero_X
    haveI := strictGE r₂
    exact (D.obj r₂).isZero_of_isStrictlyGE 0 i hi
  let V : CochainComplex Ab ℤ := Z.truncLE 1
  haveI hZLEI : Z.IsLE 1 := hZLE
  haveI hVstrictLE : V.IsStrictlyLE 1 := inferInstance
  haveI hQι : QuasiIso (Z.ιTruncLE 1) := inferInstance
  have hVGE : V.IsGE 0 := by
    rw [CochainComplex.isGE_iff]
    intro i hi
    haveI : QuasiIsoAt (Z.ιTruncLE 1) i := hQι.quasiIsoAt i
    rw [exactAt_iff_of_quasiIsoAt (Z.ιTruncLE 1) i]
    exact (CochainComplex.isGE_iff (K := Z) 0).mp hZGE i hi
  haveI hVGEI : V.IsGE 0 := hVGE
  haveI hQπV : QuasiIso (V.πTruncGE 0) := inferInstance
  let N : CochainComplex Ab ℤ := V.truncGE 0
  haveI hNGE : N.IsStrictlyGE 0 := inferInstance
  haveI hNLE : N.IsStrictlyLE 1 := inferInstance
  let φ₂ : V ⟶ D.obj r₂ := Z.ιTruncLE 1 ≫ sZ
  let F₂ : N ⟶ D.obj r₂ :=
    V.truncGEMap φ₂ 0 ≫ inv ((D.obj r₂).πTruncGE 0)
  have hF₂ : V.πTruncGE 0 ≫ F₂ = φ₂ := by
    dsimp [F₂]
    rw [← Category.assoc, CochainComplex.πTruncGE_naturality φ₂ 0,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hF₂' : V.πTruncGE 0 ≫ F₂ = Z.ιTruncLE 1 ≫ sZ := by
    simpa only [φ₂] using hF₂
  have hφ₂_q : QuasiIso φ₂ := by
    dsimp [φ₂]
    haveI : QuasiIso sZ := hsZQuasi
    infer_instance
  have hF₂_q : QuasiIso F₂ := by
    haveI : QuasiIso (V.πTruncGE 0 ≫ F₂) := by rw [hF₂]; exact hφ₂_q
    exact quasiIso_of_comp_left (V.πTruncGE 0) F₂
  let φ₁ : V ⟶ D.obj r₁ := Z.ιTruncLE 1 ≫ gZ
  let F₁ : N ⟶ D.obj r₁ :=
    V.truncGEMap φ₁ 0 ≫ inv ((D.obj r₁).πTruncGE 0)
  have hF₁ : V.πTruncGE 0 ≫ F₁ = φ₁ := by
    dsimp [F₁]
    rw [← Category.assoc, CochainComplex.πTruncGE_naturality φ₁ 0,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hF₁' : V.πTruncGE 0 ≫ F₁ = Z.ιTruncLE 1 ≫ gZ := by
    simpa only [φ₁] using hF₁
  let F' : N ⟶ D.obj a := F₂ ≫ D.map l₂
  let G' : N ⟶ D.obj a := F₁ ≫ D.map l₁
  have hV : Homotopy (V.πTruncGE 0 ≫ F') (V.πTruncGE 0 ≫ G') := by
    have h0 := hHomZ.compLeft (Z.ιTruncLE 1)
    have e₂ : Z.ιTruncLE 1 ≫ (sZ ≫ D.map l₂) =
        V.πTruncGE 0 ≫ F' := by
      calc
        Z.ιTruncLE 1 ≫ (sZ ≫ D.map l₂)
            = (Z.ιTruncLE 1 ≫ sZ) ≫ D.map l₂ := (Category.assoc _ _ _).symm
        _ = (V.πTruncGE 0 ≫ F₂) ≫ D.map l₂ := by rw [← hF₂']
        _ = V.πTruncGE 0 ≫ F' := Category.assoc _ _ _
    have e₁ : Z.ιTruncLE 1 ≫ (gZ ≫ D.map l₁) =
        V.πTruncGE 0 ≫ G' := by
      calc
        Z.ιTruncLE 1 ≫ (gZ ≫ D.map l₁)
            = (Z.ιTruncLE 1 ≫ gZ) ≫ D.map l₁ := (Category.assoc _ _ _).symm
        _ = (V.πTruncGE 0 ≫ F₁) ≫ D.map l₁ := by rw [← hF₁']
        _ = V.πTruncGE 0 ≫ G' := Category.assoc _ _ _
    rw [e₂, e₁] at h0
    exact h0
  haveI hVπ1 : IsIso ((V.πTruncGE 0).f 1) :=
    Stacks.CochainComplex.isIso_πTruncGE_f_of_lt (K := V) 0 1 (by norm_num)
  let kJ : N.X 1 ⟶ (D.obj a).X 0 := inv ((V.πTruncGE 0).f 1) ≫ hV.hom 1 0
  have hA1kJ : (V.πTruncGE 0).f 1 ≫ kJ = hV.hom 1 0 := by
    dsimp [kJ]
    rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  have hVc0 := hV.comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by decide),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)] at hVc0
  have hdba0 : (D.obj a).d (-1) 0 = 0 :=
    HomologicalComplex.double_d_eq_zero₀ (f := a.hom) (hi₀₁ :=
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) (-1) 0 (by norm_num)
  rw [hdba0, comp_zero, add_zero] at hVc0
  simp only [HomologicalComplex.comp_f] at hVc0
  have hN0 : F'.f 0 = N.d 0 1 ≫ kJ + G'.f 0 := by
    have hAcomm := HomologicalComplex.Hom.comm (V.πTruncGE 0) 0 1
    have hmiddle : V.d 0 1 ≫ hV.hom 1 0 =
        (V.πTruncGE 0).f 0 ≫ N.d 0 1 ≫ kJ := by
      calc
        V.d 0 1 ≫ hV.hom 1 0
            = V.d 0 1 ≫ ((V.πTruncGE 0).f 1 ≫ kJ) := by rw [hA1kJ]
        _ = (V.d 0 1 ≫ (V.πTruncGE 0).f 1) ≫ kJ := (Category.assoc _ _ _).symm
        _ = ((V.πTruncGE 0).f 0 ≫ N.d 0 1) ≫ kJ := by rw [hAcomm]
        _ = (V.πTruncGE 0).f 0 ≫ N.d 0 1 ≫ kJ := Category.assoc _ _ _
    haveI hEpiV0 : Epi ((V.πTruncGE 0).f 0) :=
      HomologicalComplex.instEpiFπTruncGE V (ComplexShape.embeddingUpIntGE 0) 0
    apply (cancel_epi ((V.πTruncGE 0).f 0)).1
    have hdist := Preadditive.comp_add _ _ _ ((V.πTruncGE 0).f 0)
      (N.d 0 1 ≫ kJ) (G'.f 0)
    calc
      (V.πTruncGE 0).f 0 ≫ F'.f 0
          = V.d 0 1 ≫ hV.hom 1 0 + (V.πTruncGE 0).f 0 ≫ G'.f 0 := hVc0
      _ = (V.πTruncGE 0).f 0 ≫ N.d 0 1 ≫ kJ +
            (V.πTruncGE 0).f 0 ≫ G'.f 0 := by rw [hmiddle]
      _ = (V.πTruncGE 0).f 0 ≫ (N.d 0 1 ≫ kJ + G'.f 0) := hdist.symm
  have hVc1 := hV.comm 1
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 1 2 by decide),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by decide)] at hVc1
  have hVd12 : V.d 1 2 = 0 :=
    (show IsZero (V.X 2) from
      V.isZero_of_isStrictlyLE 1 2 (by norm_num)).eq_of_tgt _ 0
  rw [hVd12, zero_comp, zero_add] at hVc1
  simp only [HomologicalComplex.comp_f] at hVc1
  have hN1 : F'.f 1 = kJ ≫ (D.obj a).d 0 1 + G'.f 1 := by
    apply (cancel_epi ((V.πTruncGE 0).f 1)).1
    have hdist := Preadditive.comp_add _ _ _ ((V.πTruncGE 0).f 1)
      (kJ ≫ (D.obj a).d 0 1) (G'.f 1)
    calc
      (V.πTruncGE 0).f 1 ≫ F'.f 1
          = hV.hom 1 0 ≫ (D.obj a).d 0 1 +
              (V.πTruncGE 0).f 1 ≫ G'.f 1 := hVc1
      _ = ((V.πTruncGE 0).f 1 ≫ kJ) ≫ (D.obj a).d 0 1 +
              (V.πTruncGE 0).f 1 ≫ G'.f 1 := by rw [hA1kJ]
      _ = (V.πTruncGE 0).f 1 ≫ (kJ ≫ (D.obj a).d 0 1) +
              (V.πTruncGE 0).f 1 ≫ G'.f 1 := by simp only [Category.assoc]
      _ = (V.πTruncGE 0).f 1 ≫ (kJ ≫ (D.obj a).d 0 1 + G'.f 1) := hdist.symm
  obtain ⟨hN_l⟩ := homotopy_of_twoTerm_component N (D.obj a) kJ hN0 hN1
  let r₃ : Arrow Ab := Arrow.mk (N.d 0 1)
  let eR : D.obj r₃ ⟶ N :=
    HomologicalComplex.mkHomFromDouble (f := N.d 0 1)
      (hi₀₁ := (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) (h := by decide)
      (K := N) (φ₀ := 𝟙 (N.X 0)) (φ₁ := 𝟙 (N.X 1))
      (by simp)
      (by
        intro k hk
        have hk2 : k = 2 := by simpa using hk.symm
        subst hk2
        have hzero : IsZero (N.X 2) := N.isZero_of_isStrictlyLE 1 2 (by norm_num)
        have hd0 : N.d 1 2 = 0 := hzero.eq_of_tgt _ 0
        rw [hd0, comp_zero])
  let i0r₃ : (D.obj r₃).X 0 ≅ r₃.left :=
    HomologicalComplex.doubleXIso₀ (N.d 0 1)
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
  let i1r₃ : (D.obj r₃).X 1 ≅ r₃.right :=
    HomologicalComplex.doubleXIso₁ (N.d 0 1)
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by decide)
  let i0r₂ : (D.obj r₂).X 0 ≅ r₂.left :=
    HomologicalComplex.doubleXIso₀ r₂.hom
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
  let i1r₂ : (D.obj r₂).X 1 ≅ r₂.right :=
    HomologicalComplex.doubleXIso₁ r₂.hom
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by decide)
  let i0r₁ : (D.obj r₁).X 0 ≅ r₁.left :=
    HomologicalComplex.doubleXIso₀ r₁.hom
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
  let i1r₁ : (D.obj r₁).X 1 ≅ r₁.right :=
    HomologicalComplex.doubleXIso₁ r₁.hom
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by decide)
  have heR0 : eR.f 0 = i0r₃.hom := by
    dsimp [eR, i0r₃]
    rw [HomologicalComplex.mkHomFromDouble_f₀, Category.comp_id]
  have heR1 : eR.f 1 = i1r₃.hom := by
    dsimp [eR, i1r₃]
    rw [HomologicalComplex.mkHomFromDouble_f₁, Category.comp_id]
  let u₂ : r₃ ⟶ r₂ :=
    Arrow.homMk
      (F₂.f 0 ≫ i0r₂.hom)
      (F₂.f 1 ≫ i1r₂.hom)
      (by
        have hc := F₂.comm 0 1
        have hd : (D.obj r₂).d 0 1 = i0r₂.hom ≫ r₂.hom ≫ i1r₂.inv :=
          HomologicalComplex.double_d r₂.hom
            (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by decide)
        have h1 : F₂.f 0 ≫ (D.obj r₂).d 0 1 ≫ i1r₂.hom =
            N.d 0 1 ≫ F₂.f 1 ≫ i1r₂.hom := by
          rw [← Category.assoc, F₂.comm 0 1, Category.assoc]
        calc
          (F₂.f 0 ≫ i0r₂.hom) ≫ r₂.hom
              = F₂.f 0 ≫ (D.obj r₂).d 0 1 ≫ i1r₂.hom := by
                    rw [hd]
                    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          _ = N.d 0 1 ≫ F₂.f 1 ≫ i1r₂.hom := h1
          _ = r₃.hom ≫ F₂.f 1 ≫ i1r₂.hom := rfl)
  let u₁ : r₃ ⟶ r₁ :=
    Arrow.homMk
      (F₁.f 0 ≫ i0r₁.hom)
      (F₁.f 1 ≫ i1r₁.hom)
      (by
        have hc := F₁.comm 0 1
        have hd : (D.obj r₁).d 0 1 = i0r₁.hom ≫ r₁.hom ≫ i1r₁.inv :=
          HomologicalComplex.double_d r₁.hom
            (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by decide)
        have h1 : F₁.f 0 ≫ (D.obj r₁).d 0 1 ≫ i1r₁.hom =
            N.d 0 1 ≫ F₁.f 1 ≫ i1r₁.hom := by
          rw [← Category.assoc, F₁.comm 0 1, Category.assoc]
        calc
          (F₁.f 0 ≫ i0r₁.hom) ≫ r₁.hom
              = F₁.f 0 ≫ (D.obj r₁).d 0 1 ≫ i1r₁.hom := by
                    rw [hd]
                    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          _ = N.d 0 1 ≫ F₁.f 1 ≫ i1r₁.hom := h1
          _ = r₃.hom ≫ F₁.f 1 ≫ i1r₁.hom := rfl)
  have hmap_u₂ : D.map u₂ = eR ≫ F₂ := by
    apply HomologicalComplex.from_double_hom_ext
      (f := N.d 0 1) (hi₀₁ := (show (ComplexShape.up ℤ).Rel 0 1 from rfl))
    · rw [HodgeAtoms.cochainDoubleFunctor_map_f0]
      change i0r₃.hom ≫ u₂.left ≫ i0r₂.inv = (eR ≫ F₂).f 0
      rw [HomologicalComplex.comp_f, heR0]
      have hu : u₂.left = F₂.f 0 ≫ i0r₂.hom := rfl
      rw [hu]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · rw [HodgeAtoms.cochainDoubleFunctor_map_f1_zero]
      change i1r₃.hom ≫ u₂.right ≫ i1r₂.inv = (eR ≫ F₂).f 1
      rw [HomologicalComplex.comp_f, heR1]
      have hu : u₂.right = F₂.f 1 ≫ i1r₂.hom := rfl
      rw [hu]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hmap_u₁ : D.map u₁ = eR ≫ F₁ := by
    apply HomologicalComplex.from_double_hom_ext
      (f := N.d 0 1) (hi₀₁ := (show (ComplexShape.up ℤ).Rel 0 1 from rfl))
    · rw [HodgeAtoms.cochainDoubleFunctor_map_f0]
      change i0r₃.hom ≫ u₁.left ≫ i0r₁.inv = (eR ≫ F₁).f 0
      rw [HomologicalComplex.comp_f, heR0]
      have hu : u₁.left = F₁.f 0 ≫ i0r₁.hom := rfl
      rw [hu]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · rw [HodgeAtoms.cochainDoubleFunctor_map_f1_zero]
      change i1r₃.hom ≫ u₁.right ≫ i1r₁.inv = (eR ≫ F₁).f 1
      rw [HomologicalComplex.comp_f, heR1]
      have hu : u₁.right = F₁.f 1 ≫ i1r₁.hom := rfl
      rw [hu]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hul : Homotopy (D.map (u₂ ≫ l₂)) (D.map (u₁ ≫ l₁)) := by
    have h0 := hN_l.compLeft eR
    have e₂ : D.map (u₂ ≫ l₂) = eR ≫ F' := by
      rw [Functor.map_comp, hmap_u₂, Category.assoc]
    have e₁ : D.map (u₁ ≫ l₁) = eR ≫ G' := by
      rw [Functor.map_comp, hmap_u₁, Category.assoc]
    rw [e₂, e₁]
    exact h0
  have hclass' : inv (Q.map (D.map l₁)) ≫ Q.map (D.map m₁) =
      inv (Q.map (D.map l₂)) ≫ Q.map (D.map m₂) := hclass
  have hF_l : Q.map F₂ ≫ Q.map (D.map l₂) =
      Q.map F₁ ≫ Q.map (D.map l₁) := by
    have h := DerivedCategory.Q_map_eq_of_homotopy (C := Ab) hN_l
    simpa only [F', G', Functor.map_comp] using h
  have hF_m : Q.map F₂ ≫ Q.map (D.map m₂) =
      Q.map F₁ ≫ Q.map (D.map m₁) := by
    let L₁ := Q.map (D.map l₁)
    let L₂ := Q.map (D.map l₂)
    let M₁ := Q.map (D.map m₁)
    let M₂ := Q.map (D.map m₂)
    have hFL : Q.map F₂ ≫ L₂ = Q.map F₁ ≫ L₁ := hF_l
    have hC : inv L₁ ≫ M₁ = inv L₂ ≫ M₂ := hclass'
    have hcancel2 : ((Q.map F₂ ≫ L₂) ≫ inv L₂) = Q.map F₂ := by
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    have hcancel1 : ((Q.map F₁ ≫ L₁) ≫ inv L₁) = Q.map F₁ := by
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    calc
      Q.map F₂ ≫ M₂
          = ((Q.map F₂ ≫ L₂) ≫ inv L₂) ≫ M₂ := by rw [hcancel2]
      _ = ((Q.map F₁ ≫ L₁) ≫ inv L₂) ≫ M₂ := by rw [hFL]
      _ = (Q.map F₁ ≫ L₁) ≫ (inv L₂ ≫ M₂) := Category.assoc _ _ _
      _ = (Q.map F₁ ≫ L₁) ≫ (inv L₁ ≫ M₁) := by rw [← hC]
      _ = ((Q.map F₁ ≫ L₁) ≫ inv L₁) ≫ M₁ := (Category.assoc _ _ _).symm
      _ = Q.map F₁ ≫ M₁ := by rw [hcancel1]
  have hQm : Q.map (D.map (u₂ ≫ m₂)) = Q.map (D.map (u₁ ≫ m₁)) := by
    calc
      Q.map (D.map (u₂ ≫ m₂))
          = (Q.map eR ≫ Q.map F₂) ≫ Q.map (D.map m₂) := by
              rw [Functor.map_comp, Functor.map_comp, hmap_u₂, Functor.map_comp]
      _ = Q.map eR ≫ (Q.map F₂ ≫ Q.map (D.map m₂)) := Category.assoc _ _ _
      _ = Q.map eR ≫ (Q.map F₁ ≫ Q.map (D.map m₁)) := by rw [hF_m]
      _ = (Q.map eR ≫ Q.map F₁) ≫ Q.map (D.map m₁) := (Category.assoc _ _ _).symm
      _ = Q.map (D.map (u₁ ≫ m₁)) := by
              simp only [Functor.map_comp, hmap_u₁, Category.assoc]
  have hQh : (DerivedCategory.Qh (C := Ab)).map (π.map (D.map (u₂ ≫ m₂))) =
      (DerivedCategory.Qh (C := Ab)).map (π.map (D.map (u₁ ≫ m₁))) := by
    apply (cancel_mono ((DerivedCategory.quotientCompQhIso Ab).hom.app (D.obj b))).1
    rw [DerivedCategory.quotientCompQhIso_hom_naturality (D.map (u₂ ≫ m₂)),
      DerivedCategory.quotientCompQhIso_hom_naturality (D.map (u₁ ≫ m₁)), hQm]
  have hpre := (MorphismProperty.map_eq_iff_precomp
    (W := Wq) (L := DerivedCategory.Qh (C := Ab))
    (f₁ := π.map (D.map (u₂ ≫ m₂)))
    (f₂ := π.map (D.map (u₁ ≫ m₁)))).mp hQh
  obtain ⟨X0, s0, hs0W, hs0eq⟩ := hpre
  obtain ⟨Wc, hWc⟩ : ∃ K : CochainComplex Ab ℤ, π.obj K = X0 :=
    HomotopyCategory.quotient_obj_surjective X0
  let s0' : π.obj Wc ⟶ π.obj (D.obj r₃) := eqToHom hWc ≫ s0
  obtain ⟨tW, htW⟩ := π.map_surjective s0'
  have hs0'eq : s0' ≫ π.map (D.map (u₂ ≫ m₂)) =
      s0' ≫ π.map (D.map (u₁ ≫ m₁)) := by
    dsimp [s0']
    rw [Category.assoc, Category.assoc, hs0eq]
  have hπW : π.map (tW ≫ D.map (u₂ ≫ m₂)) =
      π.map (tW ≫ D.map (u₁ ≫ m₁)) := by
    rw [π.map_comp, π.map_comp, htW]
    exact hs0'eq
  have hHomW : Homotopy (tW ≫ D.map (u₂ ≫ m₂))
      (tW ≫ D.map (u₁ ≫ m₁)) :=
    HomotopyCategory.homotopyOfEq _ _ hπW
  have hWcIsoW : Wq (eqToHom hWc) := by intro i; infer_instance
  have hs0'W : Wq s0' := by
    dsimp [s0']
    exact Wq.comp_mem _ _ hWcIsoW hs0W
  have htWW : Wq (π.map tW) := by rw [htW]; exact hs0'W
  have hWcQuasi : QuasiIso tW :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff tW).mp htWW
  haveI hr3_ge : (D.obj r₃).IsStrictlyGE 0 := strictGE r₃
  haveI hr3_le : (D.obj r₃).IsStrictlyLE 1 := strictLE r₃
  have hWcLE : Wc.IsLE 1 := by
    rw [CochainComplex.isLE_iff]
    intro i hi
    haveI : QuasiIso tW := hWcQuasi
    haveI : QuasiIsoAt tW i := hWcQuasi.quasiIsoAt i
    rw [exactAt_iff_of_quasiIsoAt tW i]
    apply exactAt_of_zero_X
    haveI := hr3_le
    exact (D.obj r₃).isZero_of_isStrictlyLE 1 i hi
  have hWcGE : Wc.IsGE 0 := by
    rw [CochainComplex.isGE_iff]
    intro i hi
    haveI : QuasiIso tW := hWcQuasi
    haveI : QuasiIsoAt tW i := hWcQuasi.quasiIsoAt i
    rw [exactAt_iff_of_quasiIsoAt tW i]
    apply exactAt_of_zero_X
    haveI := hr3_ge
    exact (D.obj r₃).isZero_of_isStrictlyGE 0 i hi
  let V₂ : CochainComplex Ab ℤ := Wc.truncLE 1
  haveI hWcLEI : Wc.IsLE 1 := hWcLE
  haveI hV₂strictLE : V₂.IsStrictlyLE 1 := inferInstance
  haveI hQι₂ : QuasiIso (Wc.ιTruncLE 1) := inferInstance
  have hV₂GE : V₂.IsGE 0 := by
    rw [CochainComplex.isGE_iff]
    intro i hi
    haveI : QuasiIsoAt (Wc.ιTruncLE 1) i := hQι₂.quasiIsoAt i
    rw [exactAt_iff_of_quasiIsoAt (Wc.ιTruncLE 1) i]
    exact (CochainComplex.isGE_iff (K := Wc) 0).mp hWcGE i hi
  haveI hV₂GEI : V₂.IsGE 0 := hV₂GE
  haveI hQπV₂ : QuasiIso (V₂.πTruncGE 0) := inferInstance
  let N₂ : CochainComplex Ab ℤ := V₂.truncGE 0
  haveI hN₂GE : N₂.IsStrictlyGE 0 := inferInstance
  haveI hN₂LE : N₂.IsStrictlyLE 1 := inferInstance
  let ψt : V₂ ⟶ D.obj r₃ := Wc.ιTruncLE 1 ≫ tW
  let tN' : N₂ ⟶ D.obj r₃ :=
    V₂.truncGEMap ψt 0 ≫ inv ((D.obj r₃).πTruncGE 0)
  have htN' : V₂.πTruncGE 0 ≫ tN' = ψt := by
    dsimp [tN']
    rw [← Category.assoc, CochainComplex.πTruncGE_naturality ψt 0,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hψt_q : QuasiIso ψt := by
    dsimp [ψt]
    haveI : QuasiIso tW := hWcQuasi
    infer_instance
  have htN'_q : QuasiIso tN' := by
    haveI : QuasiIso (V₂.πTruncGE 0 ≫ tN') := by rw [htN']; exact hψt_q
    exact quasiIso_of_comp_left (V₂.πTruncGE 0) tN'
  let ψ₂m : V₂ ⟶ D.obj b := Wc.ιTruncLE 1 ≫ (tW ≫ D.map (u₂ ≫ m₂))
  let ψ₁m : V₂ ⟶ D.obj b := Wc.ιTruncLE 1 ≫ (tW ≫ D.map (u₁ ≫ m₁))
  let G₂m : N₂ ⟶ D.obj b :=
    V₂.truncGEMap ψ₂m 0 ≫ inv ((D.obj b).πTruncGE 0)
  let G₁m : N₂ ⟶ D.obj b :=
    V₂.truncGEMap ψ₁m 0 ≫ inv ((D.obj b).πTruncGE 0)
  have hG₂m : V₂.πTruncGE 0 ≫ G₂m = ψ₂m := by
    dsimp [G₂m]
    rw [← Category.assoc, CochainComplex.πTruncGE_naturality ψ₂m 0,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hG₁m : V₂.πTruncGE 0 ≫ G₁m = ψ₁m := by
    dsimp [G₁m]
    rw [← Category.assoc, CochainComplex.πTruncGE_naturality ψ₁m 0,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hV₂hom : Homotopy (V₂.πTruncGE 0 ≫ G₂m) (V₂.πTruncGE 0 ≫ G₁m) := by
    have h := hHomW.compLeft (Wc.ιTruncLE 1)
    have e₂ : Wc.ιTruncLE 1 ≫ (tW ≫ D.map (u₂ ≫ m₂)) =
        V₂.πTruncGE 0 ≫ G₂m := by
      simpa only [ψ₂m] using hG₂m.symm
    have e₁ : Wc.ιTruncLE 1 ≫ (tW ≫ D.map (u₁ ≫ m₁)) =
        V₂.πTruncGE 0 ≫ G₁m := by
      simpa only [ψ₁m] using hG₁m.symm
    rw [e₂, e₁] at h
    exact h
  haveI hV₂π1 : IsIso ((V₂.πTruncGE 0).f 1) :=
    Stacks.CochainComplex.isIso_πTruncGE_f_of_lt (K := V₂) 0 1 (by norm_num)
  let km : N₂.X 1 ⟶ (D.obj b).X 0 := inv ((V₂.πTruncGE 0).f 1) ≫ hV₂hom.hom 1 0
  have hA₂1km : (V₂.πTruncGE 0).f 1 ≫ km = hV₂hom.hom 1 0 := by
    dsimp [km]
    rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  have hV₂c0 := hV₂hom.comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by decide),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)] at hV₂c0
  have hdbb0 : (D.obj b).d (-1) 0 = 0 :=
    HomologicalComplex.double_d_eq_zero₀ (f := b.hom) (hi₀₁ :=
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) (-1) 0 (by norm_num)
  rw [hdbb0, comp_zero, add_zero] at hV₂c0
  simp only [HomologicalComplex.comp_f] at hV₂c0
  have hN₂0 : G₂m.f 0 = N₂.d 0 1 ≫ km + G₁m.f 0 := by
    have hAcomm := HomologicalComplex.Hom.comm (V₂.πTruncGE 0) 0 1
    have hmiddle : V₂.d 0 1 ≫ hV₂hom.hom 1 0 =
        (V₂.πTruncGE 0).f 0 ≫ N₂.d 0 1 ≫ km := by
      calc
        V₂.d 0 1 ≫ hV₂hom.hom 1 0
            = V₂.d 0 1 ≫ ((V₂.πTruncGE 0).f 1 ≫ km) := by rw [hA₂1km]
        _ = (V₂.d 0 1 ≫ (V₂.πTruncGE 0).f 1) ≫ km := (Category.assoc _ _ _).symm
        _ = ((V₂.πTruncGE 0).f 0 ≫ N₂.d 0 1) ≫ km := by rw [hAcomm]
        _ = (V₂.πTruncGE 0).f 0 ≫ N₂.d 0 1 ≫ km := Category.assoc _ _ _
    haveI hEpiV₂0 : Epi ((V₂.πTruncGE 0).f 0) :=
      HomologicalComplex.instEpiFπTruncGE V₂ (ComplexShape.embeddingUpIntGE 0) 0
    apply (cancel_epi ((V₂.πTruncGE 0).f 0)).1
    have hdist := Preadditive.comp_add _ _ _ ((V₂.πTruncGE 0).f 0)
      (N₂.d 0 1 ≫ km) (G₁m.f 0)
    calc
      (V₂.πTruncGE 0).f 0 ≫ G₂m.f 0
          = V₂.d 0 1 ≫ hV₂hom.hom 1 0 + (V₂.πTruncGE 0).f 0 ≫ G₁m.f 0 := hV₂c0
      _ = (V₂.πTruncGE 0).f 0 ≫ N₂.d 0 1 ≫ km +
            (V₂.πTruncGE 0).f 0 ≫ G₁m.f 0 := by rw [hmiddle]
      _ = (V₂.πTruncGE 0).f 0 ≫ (N₂.d 0 1 ≫ km + G₁m.f 0) := hdist.symm
  have hV₂c1 := hV₂hom.comm 1
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 1 2 by decide),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by decide)] at hV₂c1
  have hV₂d12 : V₂.d 1 2 = 0 :=
    (show IsZero (V₂.X 2) from
      V₂.isZero_of_isStrictlyLE 1 2 (by norm_num)).eq_of_tgt _ 0
  rw [hV₂d12, zero_comp, zero_add] at hV₂c1
  simp only [HomologicalComplex.comp_f] at hV₂c1
  have hN₂1 : G₂m.f 1 = km ≫ (D.obj b).d 0 1 + G₁m.f 1 := by
    apply (cancel_epi ((V₂.πTruncGE 0).f 1)).1
    have hdist := Preadditive.comp_add _ _ _ ((V₂.πTruncGE 0).f 1)
      (km ≫ (D.obj b).d 0 1) (G₁m.f 1)
    calc
      (V₂.πTruncGE 0).f 1 ≫ G₂m.f 1
          = hV₂hom.hom 1 0 ≫ (D.obj b).d 0 1 +
              (V₂.πTruncGE 0).f 1 ≫ G₁m.f 1 := hV₂c1
      _ = ((V₂.πTruncGE 0).f 1 ≫ km) ≫ (D.obj b).d 0 1 +
              (V₂.πTruncGE 0).f 1 ≫ G₁m.f 1 := by rw [hA₂1km]
      _ = (V₂.πTruncGE 0).f 1 ≫ (km ≫ (D.obj b).d 0 1) +
              (V₂.πTruncGE 0).f 1 ≫ G₁m.f 1 := by simp only [Category.assoc]
      _ = (V₂.πTruncGE 0).f 1 ≫ (km ≫ (D.obj b).d 0 1 + G₁m.f 1) := hdist.symm
  obtain ⟨hN_m⟩ := homotopy_of_twoTerm_component N₂ (D.obj b) km hN₂0 hN₂1
  have hG₂_eq : tN' ≫ D.map (u₂ ≫ m₂) = G₂m := by
    haveI : Epi (V₂.πTruncGE 0) :=
      HomologicalComplex.instEpiπTruncGE V₂ (ComplexShape.embeddingUpIntGE 0)
    apply (cancel_epi (V₂.πTruncGE 0)).1
    rw [← Category.assoc, htN']
    have hlhs : ψt ≫ D.map (u₂ ≫ m₂) = ψ₂m := by
      dsimp [ψt, ψ₂m]
      simp only [Category.assoc]
    rw [hlhs, hG₂m]
  have hG₁_eq : tN' ≫ D.map (u₁ ≫ m₁) = G₁m := by
    haveI : Epi (V₂.πTruncGE 0) :=
      HomologicalComplex.instEpiπTruncGE V₂ (ComplexShape.embeddingUpIntGE 0)
    apply (cancel_epi (V₂.πTruncGE 0)).1
    rw [← Category.assoc, htN']
    have hlhs : ψt ≫ D.map (u₁ ≫ m₁) = ψ₁m := by
      dsimp [ψt, ψ₁m]
      simp only [Category.assoc]
    rw [hlhs, hG₁m]
  let r₄ : Arrow Ab := Arrow.mk (N₂.d 0 1)
  let eR₂ : D.obj r₄ ⟶ N₂ :=
    HomologicalComplex.mkHomFromDouble (f := N₂.d 0 1)
      (hi₀₁ := (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) (h := by decide)
      (K := N₂) (φ₀ := 𝟙 (N₂.X 0)) (φ₁ := 𝟙 (N₂.X 1))
      (by simp)
      (by
        intro k hk
        have hk2 : k = 2 := by simpa using hk.symm
        subst hk2
        have hzero : IsZero (N₂.X 2) := N₂.isZero_of_isStrictlyLE 1 2 (by norm_num)
        have hd0 : N₂.d 1 2 = 0 := hzero.eq_of_tgt _ 0
        rw [hd0, comp_zero])
  let i0r₄ : (D.obj r₄).X 0 ≅ r₄.left :=
    HomologicalComplex.doubleXIso₀ (N₂.d 0 1)
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
  let i1r₄ : (D.obj r₄).X 1 ≅ r₄.right :=
    HomologicalComplex.doubleXIso₁ (N₂.d 0 1)
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by decide)
  have heR₂0 : eR₂.f 0 = i0r₄.hom := by
    dsimp [eR₂, i0r₄]
    rw [HomologicalComplex.mkHomFromDouble_f₀, Category.comp_id]
  have heR₂1 : eR₂.f 1 = i1r₄.hom := by
    dsimp [eR₂, i1r₄]
    rw [HomologicalComplex.mkHomFromDouble_f₁, Category.comp_id]
  let v : r₄ ⟶ r₃ :=
    Arrow.homMk
      (tN'.f 0 ≫ i0r₃.hom)
      (tN'.f 1 ≫ i1r₃.hom)
      (by
        have hc := tN'.comm 0 1
        have hd : (D.obj r₃).d 0 1 = i0r₃.hom ≫ r₃.hom ≫ i1r₃.inv :=
          HomologicalComplex.double_d r₃.hom
            (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by decide)
        have h1 : tN'.f 0 ≫ (D.obj r₃).d 0 1 ≫ i1r₃.hom =
            N₂.d 0 1 ≫ tN'.f 1 ≫ i1r₃.hom := by
          rw [← Category.assoc, tN'.comm 0 1, Category.assoc]
        calc
          (tN'.f 0 ≫ i0r₃.hom) ≫ r₃.hom
              = tN'.f 0 ≫ (D.obj r₃).d 0 1 ≫ i1r₃.hom := by
                    rw [hd]
                    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          _ = N₂.d 0 1 ≫ tN'.f 1 ≫ i1r₃.hom := h1
          _ = r₄.hom ≫ tN'.f 1 ≫ i1r₃.hom := rfl)
  have hmap_v : D.map v = eR₂ ≫ tN' := by
    apply HomologicalComplex.from_double_hom_ext
      (f := N₂.d 0 1) (hi₀₁ := (show (ComplexShape.up ℤ).Rel 0 1 from rfl))
    · rw [HodgeAtoms.cochainDoubleFunctor_map_f0]
      change i0r₄.hom ≫ v.left ≫ i0r₃.inv = (eR₂ ≫ tN').f 0
      rw [HomologicalComplex.comp_f, heR₂0]
      have hv : v.left = tN'.f 0 ≫ i0r₃.hom := rfl
      rw [hv]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · rw [HodgeAtoms.cochainDoubleFunctor_map_f1_zero]
      change i1r₄.hom ≫ v.right ≫ i1r₃.inv = (eR₂ ≫ tN').f 1
      rw [HomologicalComplex.comp_f, heR₂1]
      have hv : v.right = tN'.f 1 ≫ i1r₃.hom := rfl
      rw [hv]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let w₂ : r₄ ⟶ r₂ := v ≫ u₂
  let w₁ : r₄ ⟶ r₁ := v ≫ u₁
  have hul' : Homotopy (D.map (w₂ ≫ l₂)) (D.map (w₁ ≫ l₁)) := by
    have h := hul.compLeft (D.map v)
    have e₂ : D.map v ≫ D.map (u₂ ≫ l₂) = D.map (w₂ ≫ l₂) := by
      dsimp [w₂]
      rw [← Functor.map_comp]
      simp only [Category.assoc]
    have e₁ : D.map v ≫ D.map (u₁ ≫ l₁) = D.map (w₁ ≫ l₁) := by
      dsimp [w₁]
      rw [← Functor.map_comp]
      simp only [Category.assoc]
    rw [e₂, e₁] at h
    exact h
  have hE₂m : eR₂ ≫ G₂m = D.map (w₂ ≫ m₂) := by
    rw [← hG₂_eq]
    calc
      eR₂ ≫ tN' ≫ D.map (u₂ ≫ m₂)
          = (eR₂ ≫ tN') ≫ D.map (u₂ ≫ m₂) := (Category.assoc _ _ _).symm
      _ = D.map v ≫ D.map (u₂ ≫ m₂) := by rw [← hmap_v]
      _ = D.map (w₂ ≫ m₂) := by
            dsimp [w₂]
            rw [← Functor.map_comp]
            simp only [Category.assoc]
  have hE₁m : eR₂ ≫ G₁m = D.map (w₁ ≫ m₁) := by
    rw [← hG₁_eq]
    calc
      eR₂ ≫ tN' ≫ D.map (u₁ ≫ m₁)
          = (eR₂ ≫ tN') ≫ D.map (u₁ ≫ m₁) := (Category.assoc _ _ _).symm
      _ = D.map v ≫ D.map (u₁ ≫ m₁) := by rw [← hmap_v]
      _ = D.map (w₁ ≫ m₁) := by
            dsimp [w₁]
            rw [← Functor.map_comp]
            simp only [Category.assoc]
  have hm' : Homotopy (D.map (w₂ ≫ m₂)) (D.map (w₁ ≫ m₁)) := by
    have h := hN_m.compLeft eR₂
    rw [hE₂m, hE₁m] at h
    exact h
  have isZero_double (r : Arrow Ab) (i : ℤ) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
      IsZero ((D.obj r).X i) := by
    change IsZero ((HomologicalComplex.double r.hom
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)).X i)
    exact HomologicalComplex.isZero_double_X (f := r.hom)
      (hi₀₁ := (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) i hi0 hi1
  have h_eR_iso : IsIso eR := by
    haveI hcomp : ∀ i, IsIso (eR.f i) := by
      intro i
      by_cases hi0 : i = 0
      · subst i; rw [heR0]; infer_instance
      by_cases hi1 : i = 1
      · subst i; rw [heR1]; infer_instance
      · have hS : IsZero ((D.obj r₃).X i) := isZero_double r₃ i hi0 hi1
        have hT : IsZero (N.X i) := by
          rcases lt_or_gt_of_ne hi0 with hi | hi
          · exact N.isZero_of_isStrictlyGE 0 i hi
          · exact N.isZero_of_isStrictlyLE 1 i (by omega)
        exact hS.isIso hT (eR.f i)
    exact HomologicalComplex.Hom.isIso_of_components eR
  have h_eR₂_iso : IsIso eR₂ := by
    haveI hcomp : ∀ i, IsIso (eR₂.f i) := by
      intro i
      by_cases hi0 : i = 0
      · subst i; rw [heR₂0]; infer_instance
      by_cases hi1 : i = 1
      · subst i; rw [heR₂1]; infer_instance
      · have hS : IsZero ((D.obj r₄).X i) := isZero_double r₄ i hi0 hi1
        have hT : IsZero (N₂.X i) := by
          rcases lt_or_gt_of_ne hi0 with hi | hi
          · exact N₂.isZero_of_isStrictlyGE 0 i hi
          · exact N₂.isZero_of_isStrictlyLE 1 i (by omega)
        exact hS.isIso hT (eR₂.f i)
    exact HomologicalComplex.Hom.isIso_of_components eR₂
  have hw₂ : D.map w₂ = eR₂ ≫ tN' ≫ eR ≫ F₂ := by
    dsimp [w₂]
    rw [Functor.map_comp, hmap_v, hmap_u₂]
    simp only [Category.assoc]
  have hleftIso : IsIso (Q.map (D.map (w₂ ≫ l₂))) := by
    rw [Functor.map_comp (self := D), Functor.map_comp (self := Q), hw₂]
    simp only [Functor.map_comp]
    haveI : IsIso (Q.map eR₂) := by
      rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
      exact (inferInstance : QuasiIso eR₂)
    haveI : IsIso (Q.map tN') :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso Ab tN').mpr htN'_q
    haveI : IsIso (Q.map eR) := by
      rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
      exact (inferInstance : QuasiIso eR)
    haveI : IsIso (Q.map F₂) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso Ab F₂).mpr hF₂_q
    haveI : IsIso (Q.map (D.map l₂)) := hl₂
    infer_instance
  refine ⟨r₄, w₁, w₂, hleftIso, ?_, ?_⟩
  · exact arrowHomotopy_of_chainHomotopy r₄ a (w₂ ≫ l₂) (w₁ ≫ l₁) hul'
  · exact arrowHomotopy_of_chainHomotopy r₄ b (w₂ ≫ m₂) (w₁ ≫ m₁) hm' 

set_option backward.isDefEq.respectTransparency false in
theorem pushforwards_agree_of_roof_common_refinement
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]
    (a b r₁ r₂ : Arrow (Sheaf J AddCommGrpCat.{w}))
    (l₁ : r₁ ⟶ a) (m₁ : r₁ ⟶ b) (l₂ : r₂ ⟶ a) (m₂ : r₂ ⟶ b)
    (hl₁ : IsIso (DerivedCategory.Q.map
      ((cochainDoubleFunctor (Sheaf J AddCommGrpCat.{w}) 0).map l₁)))
    (hl₂ : IsIso (DerivedCategory.Q.map
      ((cochainDoubleFunctor (Sheaf J AddCommGrpCat.{w}) 0).map l₂)))
    (hclass :
      let Q := DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})
      let D := cochainDoubleFunctor (Sheaf J AddCommGrpCat.{w}) 0
      inv (Q.map (D.map l₁)) ≫ Q.map (D.map m₁) =
        inv (Q.map (D.map l₂)) ≫ Q.map (D.map m₂)) :
    ∃ (r : Arrow (Sheaf J AddCommGrpCat.{w})) (u₁ : r ⟶ r₁) (u₂ : r ⟶ r₂),
      IsIso (DerivedCategory.Q.map
        ((cochainDoubleFunctor (Sheaf J AddCommGrpCat.{w}) 0).map (u₂ ≫ l₂))) ∧
      (∃ (η : Pseudofunctor.StrongTrans
          (abelianQuotientStack J r.left r.right r.hom)
          (abelianQuotientStack J a.left a.right a.hom))
        (η' : Pseudofunctor.StrongTrans
          (abelianQuotientStack J r.left r.right r.hom)
          (abelianQuotientStack J a.left a.right a.hom)),
        (∀ U : C, η.app ⟨op U⟩ =
          ((let restrict := J.overPullback AddCommGrpCat U
            QuotientObject.pushforward (J := J.over U)
              (restrict.map (u₂ ≫ l₂).left) (restrict.map (u₂ ≫ l₂).right)
              (restrict.map_commSq (CommSq.mk (u₂ ≫ l₂).w.symm)).w)).toCatHom) ∧
        (∀ U : C, η'.app ⟨op U⟩ =
          ((let restrict := J.overPullback AddCommGrpCat U
            QuotientObject.pushforward (J := J.over U)
              (restrict.map (u₁ ≫ l₁).left) (restrict.map (u₁ ≫ l₁).right)
              (restrict.map_commSq (CommSq.mk (u₁ ≫ l₁).w.symm)).w)).toCatHom) ∧
        ∃ Γ : Pseudofunctor.StrongTrans.Modification η η',
          ∀ X, IsIso (Γ.app X)) ∧
      (∃ (η : Pseudofunctor.StrongTrans
          (abelianQuotientStack J r.left r.right r.hom)
          (abelianQuotientStack J b.left b.right b.hom))
        (η' : Pseudofunctor.StrongTrans
          (abelianQuotientStack J r.left r.right r.hom)
          (abelianQuotientStack J b.left b.right b.hom)),
        (∀ U : C, η.app ⟨op U⟩ =
          ((let restrict := J.overPullback AddCommGrpCat U
            QuotientObject.pushforward (J := J.over U)
              (restrict.map (u₂ ≫ m₂).left) (restrict.map (u₂ ≫ m₂).right)
              (restrict.map_commSq (CommSq.mk (u₂ ≫ m₂).w.symm)).w)).toCatHom) ∧
        (∀ U : C, η'.app ⟨op U⟩ =
          ((let restrict := J.overPullback AddCommGrpCat U
            QuotientObject.pushforward (J := J.over U)
              (restrict.map (u₁ ≫ m₁).left) (restrict.map (u₁ ≫ m₁).right)
              (restrict.map_commSq (CommSq.mk (u₁ ≫ m₁).w.symm)).w)).toCatHom) ∧
        ∃ Γ : Pseudofunctor.StrongTrans.Modification η η',
          ∀ X, IsIso (Γ.app X)) := by
  obtain ⟨r, u₁, u₂, hleft, hkl, hkm⟩ :=
    exists_common_refinement_of_two_roofs a b r₁ r₂ l₁ m₁ l₂ m₂ hl₁ hl₂ hclass
  obtain ⟨kl, hkl0, hkl1⟩ := hkl
  obtain ⟨km, hkm0, hkm1⟩ := hkm
  have hpl := pushforward_agreement_of_arrowHomotopy
    (J := J) (r := r) (d := a) (φ := u₂ ≫ l₂) (ψ := u₁ ≫ l₁) kl hkl0 hkl1
  have hpm := pushforward_agreement_of_arrowHomotopy
    (J := J) (r := r) (d := b) (φ := u₂ ≫ m₂) (ψ := u₁ ≫ m₁) km hkm0 hkm1
  exact ⟨r, u₁, u₂, hleft, hpl, hpm⟩


end HodgeAtoms.Stack
