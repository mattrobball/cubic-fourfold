module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.last.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.last.koszulDifferentialLast
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.last.extendShift

public section

open CategoryTheory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The map from the Koszul complex of `r_1, …, r_c, t` to the shift of the Koszul complex of `r` given
by contraction with the last coordinate: its formula in every degree, and its effect on top values. -/
theorem exists_koszulCochain_last {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) (t : A) :
    ∃ δ : koszulCochain (Fin.snoc r t : Fin (c + 1) → A) ⟶ (koszulCochain r)⟦(1 : ℤ)⟧,
      (∀ k : ℕ,
        (koszulCochainXIso (Fin.snoc r t : Fin (c + 1) → A) (k := k + 1) (n := -((k + 1 : ℕ) : ℤ)) rfl).inv ≫
          δ.f (-((k + 1 : ℕ) : ℤ)) ≫
          ((koszulCochain r).shiftFunctorObjXIso 1 (-((k + 1 : ℕ) : ℤ)) (-(k : ℤ)) (by omega)).hom ≫
          (koszulCochainXIso r (k := k) (n := -(k : ℤ)) rfl).hom =
        (ModuleCat.ofHom (exteriorPower.map k (LinearMap.funLeft A A Fin.castSucc) ∘ₗ
            TauCeti.koszulDifferential (LinearMap.proj (Fin.last c)) k) :
          (TauCeti.koszulComplex (dotProductEquiv A (Fin (c + 1)) (Fin.snoc r t))).X (k + 1) ⟶
            (TauCeti.koszulComplex (dotProductEquiv A (Fin c) r)).X k)) ∧
      ∀ (T : ModuleCat.{u} A)
        (q : koszulCochain r ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A) (-(c : ℤ))).obj T),
        koszulTopValue (Fin.snoc r t : Fin (c + 1) → A) (δ ≫ q⟦(1 : ℤ)⟧' ≫
          ((CochainComplex.singleFunctors (ModuleCat.{u} A)).shiftIso 1 (-((c + 1 : ℕ) : ℤ)) (-(c : ℤ))
            (by omega)).hom.app T) = (-1 : A) ^ c • koszulTopValue r q := by
  classical
  set s : Fin (c + 1) → A := Fin.snoc r t with hs
  let φ : Module.Dual A (Fin (c + 1) → A) := dotProductEquiv A (Fin (c + 1)) s
  let ψ : Module.Dual A (Fin c → A) := dotProductEquiv A (Fin c) r
  let i : (Fin (c + 1) → A) →ₗ[A] (Fin c → A) := LinearMap.funLeft A A Fin.castSucc
  let l : (Fin (c + 1) → A) →ₗ[A] A := LinearMap.proj (Fin.last c)
  let e : (ComplexShape.down ℕ).Embedding (ComplexShape.up ℤ) :=
    ComplexShape.embeddingDownNat
  let Ks : CochainComplex (ModuleCat.{u} A) ℤ := (TauCeti.koszulComplex φ).extend e
  let Kr : CochainComplex (ModuleCat.{u} A) ℤ := (TauCeti.koszulComplex ψ).extend e
  have hφ : φ = ψ ∘ₗ i + t • l := by
    ext x
    simp only [φ, ψ, i, l, s]
    simp [dotProductEquiv_apply_apply, dotProduct, Fin.sum_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last]
  let a : ∀ k : ℕ,
      (TauCeti.koszulComplex φ).X (k + 1) ⟶ (TauCeti.koszulComplex ψ).X k :=
    fun k => ModuleCat.ofHom (exteriorPower.map k i ∘ₗ TauCeti.koszulDifferential l k)
  have ha : ∀ k : ℕ,
      (TauCeti.koszulComplex φ).d (k + 2) (k + 1) ≫ a k =
        - (a (k + 1) ≫ (TauCeti.koszulComplex ψ).d (k + 1) k) := by
    intro k
    rw [TauCeti.koszulComplex_d, TauCeti.koszulComplex_d]
    change ModuleCat.ofHom (TauCeti.koszulDifferential φ (k + 1)) ≫
        ModuleCat.ofHom (exteriorPower.map k i ∘ₗ TauCeti.koszulDifferential l k) =
      - (ModuleCat.ofHom (exteriorPower.map (k + 1) i ∘ₗ
          TauCeti.koszulDifferential l (k + 1)) ≫
        ModuleCat.ofHom (TauCeti.koszulDifferential ψ k))
    rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
    have hneg : - ModuleCat.ofHom (TauCeti.koszulDifferential ψ k ∘ₗ
        (exteriorPower.map (k + 1) i ∘ₗ TauCeti.koszulDifferential l (k + 1))) =
        ModuleCat.ofHom (-(TauCeti.koszulDifferential ψ k ∘ₗ
          (exteriorPower.map (k + 1) i ∘ₗ TauCeti.koszulDifferential l (k + 1)))) := by
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_neg, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
    rw [hneg]
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
    rw [koszulDifferential_comp_last i l ψ φ t hφ k]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, neg_neg]
  obtain ⟨δ₀, hδ₀⟩ := exists_extend_shift_map
    (TauCeti.koszulComplex φ) (TauCeti.koszulComplex ψ) a ha
  have h_s : koszulCochain s = Ks := koszulCochain_eq s
  have h_r : koszulCochain r = Kr := koszulCochain_eq r
  let e_s : koszulCochain s ≅ Ks := eqToIso h_s
  let e_r : koszulCochain r ≅ Kr := eqToIso h_r
  let e_r_shift : (koszulCochain r)⟦(1 : ℤ)⟧ ≅ Kr⟦(1 : ℤ)⟧ :=
    eqToIso (congrArg (fun K : CochainComplex (ModuleCat.{u} A) ℤ => K⟦(1 : ℤ)⟧) h_r)
  let δ : koszulCochain s ⟶ (koszulCochain r)⟦(1 : ℤ)⟧ :=
    e_s.hom ≫ δ₀ ≫ e_r_shift.inv
  have hXIsoC : ∀ {K₁ K₂ : CochainComplex (ModuleCat.{u} A) ℤ} (h : K₁ = K₂)
      {p q : ℤ} (hpq : p = q),
      K₁.XIsoOfEq hpq =
        eqToIso (congrArg (fun K : CochainComplex (ModuleCat.{u} A) ℤ => K.X p) h) ≪≫
        K₂.XIsoOfEq hpq ≪≫
        eqToIso (congrArg (fun K : CochainComplex (ModuleCat.{u} A) ℤ => K.X q) h).symm := by
    intro K₁ K₂ h p q hpq
    subst K₂
    simp [HomologicalComplex.XIsoOfEq_rfl]
  have h_src_f : ∀ n : ℤ,
      (e_s.hom).f n = eqToHom (congrArg (fun K : CochainComplex (ModuleCat.{u} A) ℤ => K.X n) h_s) := by
    intro n
    rw [show e_s.hom = eqToHom h_s from CategoryTheory.eqToIso.hom h_s]
    exact HomologicalComplex.eqToHom_f h_s n
  have h_sh_inv_f : ∀ n : ℤ,
      (e_r_shift.inv).f n =
        eqToHom (congrArg (fun K : CochainComplex (ModuleCat.{u} A) ℤ => K.X (n + 1)) h_r).symm := by
    intro n
    change (eqToHom (congrArg (fun K : CochainComplex (ModuleCat.{u} A) ℤ => K⟦(1 : ℤ)⟧) h_r).symm).f n = _
    rw [HomologicalComplex.eqToHom_f]
  have hbridgeL : ∀ k : ℕ,
      (koszulCochainXIso s (k := k + 1) (n := -((k + 1 : ℕ) : ℤ)) rfl).inv ≫
        (e_s.hom).f (-((k + 1 : ℕ) : ℤ)) =
      ((TauCeti.koszulComplex φ).extendXIso e
        (i' := -((k + 1 : ℕ) : ℤ)) (i := k + 1) (by rfl)).inv := by
    intro k
    rw [koszulCochainXIso_eq, Iso.trans_inv]
    simp only [Category.assoc]
    rw [CategoryTheory.eqToIso.inv, h_src_f, CategoryTheory.eqToHom_trans,
      CategoryTheory.eqToHom_refl, Category.comp_id]
  have hbridgeR : ∀ k : ℕ,
      (e_r_shift.inv).f (-((k + 1 : ℕ) : ℤ)) ≫
        ((koszulCochain r).shiftFunctorObjXIso 1 (-((k + 1 : ℕ) : ℤ)) (-(k : ℤ)) (by omega)).hom ≫
        (koszulCochainXIso r (k := k) (n := -(k : ℤ)) rfl).hom =
      (CochainComplex.shiftFunctorObjXIso Kr 1 (-((k + 1 : ℕ) : ℤ)) (-(k : ℤ)) (by omega)).hom ≫
        ((TauCeti.koszulComplex ψ).extendXIso e
          (i' := -(k : ℤ)) (i := k) (by rfl)).hom := by
    intro k
    let p := -((k + 1 : ℕ) : ℤ)
    let q := -(k : ℤ)
    have hpq : p + 1 = q := by omega
    have hF : (koszulCochain r).shiftFunctorObjXIso 1 p q (by omega) =
        (koszulCochain r).XIsoOfEq hpq := rfl
    have hKrF : (CochainComplex.shiftFunctorObjXIso Kr 1 p q (by omega)).hom =
        (Kr.XIsoOfEq hpq).hom := rfl
    rw [hF, hKrF, h_sh_inv_f p]
    have hExp := hXIsoC h_r hpq
    rw [hExp, Iso.trans_hom, Iso.trans_hom]
    rw [koszulCochainXIso_eq, Iso.trans_hom]
    simp only [Category.assoc, CategoryTheory.eqToIso.hom,
      CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_refl,
      Category.comp_id]
    rw [HomologicalComplex.XIsoOfEq, CategoryTheory.eqToIso.hom]
    dsimp only [ψ, e, Kr]
    simp only [Category.assoc, CategoryTheory.eqToHom_trans_assoc]
  have hcomp : ∀ k : ℕ,
      (koszulCochainXIso s (k := k + 1) (n := -((k + 1 : ℕ) : ℤ)) rfl).inv ≫
        δ.f (-((k + 1 : ℕ) : ℤ)) ≫
        ((koszulCochain r).shiftFunctorObjXIso 1 (-((k + 1 : ℕ) : ℤ)) (-(k : ℤ)) (by omega)).hom ≫
        (koszulCochainXIso r (k := k) (n := -(k : ℤ)) rfl).hom = a k := by
    intro k
    rw [show δ.f (-((k + 1 : ℕ) : ℤ)) =
        (e_s.hom).f (-((k + 1 : ℕ) : ℤ)) ≫ δ₀.f (-((k + 1 : ℕ) : ℤ)) ≫
          (e_r_shift.inv).f (-((k + 1 : ℕ) : ℤ)) from by
      simp [δ]]
    calc
      (koszulCochainXIso s (k := k + 1) (n := -((k + 1 : ℕ) : ℤ)) rfl).inv ≫
          ((e_s.hom).f (-((k + 1 : ℕ) : ℤ)) ≫ δ₀.f (-((k + 1 : ℕ) : ℤ)) ≫
            (e_r_shift.inv).f (-((k + 1 : ℕ) : ℤ))) ≫
          ((koszulCochain r).shiftFunctorObjXIso 1 (-((k + 1 : ℕ) : ℤ)) (-(k : ℤ)) (by omega)).hom ≫
          (koszulCochainXIso r (k := k) (n := -(k : ℤ)) rfl).hom =
        ((koszulCochainXIso s (k := k + 1) (n := -((k + 1 : ℕ) : ℤ)) rfl).inv ≫
          (e_s.hom).f (-((k + 1 : ℕ) : ℤ))) ≫ δ₀.f (-((k + 1 : ℕ) : ℤ)) ≫
          ((e_r_shift.inv).f (-((k + 1 : ℕ) : ℤ)) ≫
            ((koszulCochain r).shiftFunctorObjXIso 1 (-((k + 1 : ℕ) : ℤ)) (-(k : ℤ)) (by omega)).hom ≫
            (koszulCochainXIso r (k := k) (n := -(k : ℤ)) rfl).hom) := by
        simp only [Category.assoc]
      _ = a k := by
        rw [hbridgeL k, hbridgeR k]
        dsimp only [Ks, Kr, e, a, i, l, φ, ψ]
        exact hδ₀ k
  refine ⟨δ, ?_, ?_⟩
  · intro k
    simpa [a, i, l, φ, ψ, s] using hcomp k
  · intro T q
    let n : ℤ := -((c + 1 : ℕ) : ℤ)
    let m : ℤ := -(c : ℤ)
    let F : ((koszulCochain r)⟦(1 : ℤ)⟧).X n ≅ (koszulCochain r).X m :=
      (koszulCochain r).shiftFunctorObjXIso 1 n m (by dsimp [n, m]; omega)
    let Is : (koszulCochain s).X n ≅ (TauCeti.koszulComplex φ).X (c + 1) :=
      koszulCochainXIso s (k := c + 1) (n := n) (by rfl)
    let Ir : (koszulCochain r).X m ≅ (TauCeti.koszulComplex ψ).X c :=
      koszulCochainXIso r (k := c) (n := m) (by rfl)
    let Jnat : ((CochainComplex.singleFunctor (ModuleCat.{u} A) m).obj T)⟦(1 : ℤ)⟧ ⟶
        (CochainComplex.singleFunctor (ModuleCat.{u} A) n).obj T :=
      ((CochainComplex.singleFunctors (ModuleCat.{u} A)).shiftIso 1 n m
        (by dsimp [n, m]; omega)).hom.app T
    rw [koszulTopValue_eq (r := s) (T := T)
        (q := δ ≫ q⟦(1 : ℤ)⟧' ≫ Jnat),
      koszulTopValue_eq (r := r) (T := T) (q := q)]
    change ((Is.inv ≫ (δ ≫ q⟦(1 : ℤ)⟧' ≫ Jnat).f n ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n T).hom)
          (exteriorPower.ιMulti A (c + 1) (fun j ↦ Pi.single j 1))) =
      (-1 : A) ^ c • (((Ir.inv ≫ q.f m ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) m T).hom))
          (exteriorPower.ιMulti A c (fun j ↦ Pi.single j 1)))
    have hsingle :
        (((CochainComplex.singleFunctor (ModuleCat.{u} A) m).obj T).XIsoOfEq
            (by dsimp [n, m]; omega : n + 1 = m)).inv ≫
          Jnat.f n ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n T).hom =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) m T).hom := by
      dsimp only [Jnat, n, m]
      simp [HomologicalComplex.XIsoOfEq, HomologicalComplex.singleObjXSelf,
        HomologicalComplex.singleObjXIsoOfEq, CochainComplex.singleFunctors,
        CategoryTheory.eqToIso_trans, CategoryTheory.eqToHom_trans]
    have hFnat : F.inv ≫ (q⟦(1 : ℤ)⟧').f n ≫ Jnat.f n ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n T).hom =
        q.f m ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) m T).hom := by
      have hFdef : F = (koszulCochain r).XIsoOfEq
          (by dsimp [n, m]; omega : n + 1 = m) := rfl
      have hqs : (q⟦(1 : ℤ)⟧').f n = q.f (n + 1) := rfl
      rw [hqs, hFdef, ← Category.assoc]
      rw [← HomologicalComplex.XIsoOfEq_inv_naturality q
        (by dsimp [n, m]; omega : n + 1 = m)]
      simp only [Category.assoc]
      rw [hsingle]
    have hcompc : Is.inv ≫ δ.f n ≫ F.hom ≫ Ir.hom = a c := by
      dsimp only [Is, Ir, F, n, m]
      exact hcomp c
    have hEq1 : Is.inv ≫ δ.f n = a c ≫ Ir.inv ≫ F.inv := by
      calc
        Is.inv ≫ δ.f n =
            (Is.inv ≫ δ.f n ≫ F.hom ≫ Ir.hom) ≫ Ir.inv ≫ F.inv := by
              simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
                Category.comp_id]
        _ = _ := by
          rw [hcompc]
    have hq'f : (δ ≫ q⟦(1 : ℤ)⟧' ≫ Jnat).f n =
        δ.f n ≫ (q⟦(1 : ℤ)⟧').f n ≫ Jnat.f n := by
      simp [HomologicalComplex.comp_f]
    have hmap : Is.inv ≫ (δ ≫ q⟦(1 : ℤ)⟧' ≫ Jnat).f n ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n T).hom =
        a c ≫ (Ir.inv ≫ q.f m ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) m T).hom) := by
      rw [hq'f]
      simp only [Category.assoc]
      rw [← Category.assoc, hEq1]
      simp only [Category.assoc]
      rw [hFnat]
    have htop_eval :
        a c (exteriorPower.ιMulti A (c + 1) (fun j ↦ Pi.single j 1)) =
        (-1 : A) ^ c • exteriorPower.ιMulti A c (fun j ↦ Pi.single j 1) := by
      change (exteriorPower.map c i ∘ₗ TauCeti.koszulDifferential l c)
        (exteriorPower.ιMulti A (c + 1) (fun j : Fin (c + 1) ↦ Pi.single j 1)) = _
      rw [LinearMap.comp_apply, TauCeti.koszulDifferential_ιMulti]
      rw [Finset.sum_eq_single (Fin.last c)]
      · have hl : l (Pi.single (Fin.last c : Fin (c + 1)) (1 : A)) = 1 := by
          simp [l, LinearMap.proj]
        have hfam : (Fin.last c).removeNth
              (fun j : Fin (c + 1) ↦ (Pi.single j (1 : A) : Fin (c + 1) → A)) =
            fun j : Fin c ↦
              (Pi.single (j.castSucc : Fin (c + 1)) (1 : A) : Fin (c + 1) → A) := by
          funext j
          simp [Fin.removeNth_apply]
        rw [hl, mul_one, Fin.val_last, hfam]
        rw [map_smul, exteriorPower.map_apply_ιMulti]
        congr 1
        apply congrArg (exteriorPower.ιMulti A c)
        funext j k
        simp [i, LinearMap.funLeft, Pi.single_apply, Fin.castSucc_inj]
      · intro b _ hb
        simp [l, LinearMap.proj, Pi.single_apply, Ne.symm hb]
      · intro hnot
        simp at hnot
    rw [hmap]
    change (Ir.inv ≫ q.f m ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) m T).hom)
        (a c (exteriorPower.ιMulti A (c + 1) (fun j ↦ Pi.single j 1))) =
      (-1 : A) ^ c • (((Ir.inv ≫ q.f m ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) m T).hom))
          (exteriorPower.ιMulti A c (fun j ↦ Pi.single j 1)))
    rw [htop_eval]
    exact (ModuleCat.Hom.hom (Ir.inv ≫ q.f m ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) m T).hom)).map_smul
        ((-1 : A) ^ c) (exteriorPower.ιMulti A c (fun j ↦ Pi.single j 1))

end HodgeAtoms
