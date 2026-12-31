module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- Abstract chart splitting for the ambient Euler sequence: in a preadditive
category, if morphisms are identified, via isomorphisms with coproducts of copies
of one object `O_U`, with the column formula `eᵢ - mulU i ≫ eⱼ` (for `i ≠ j`)
and the row formula given by `mulU`, and `mulU j = 𝟙`, then the two morphisms
compose to zero and form a split short complex. Extracted from the
`h152-parent.txt` checkpoint (credit `opencode-1215-ktr6` and `agy-1208-spn4`). -/
theorem eulerChartSplitting {C : Type 1} [Category.{0, 1} C] [Preadditive C] (j : Fin 6)
    {O_U M₁ M₂ M₃ : C}
    [HasCoproduct (fun _ : {i : Fin 6 // i ≠ j} => O_U)]
    [HasCoproduct (fun _ : Fin 6 => O_U)]
    (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃)
    (e1 : (∐ fun (_ : {i : Fin 6 // i ≠ j}) => O_U) ≅ M₁)
    (e2 : (∐ fun (_ : Fin 6) => O_U) ≅ M₂)
    (e3 : O_U ≅ M₃)
    (mulU : Fin 6 → (O_U ⟶ O_U))
    (hmulU_j : mulU j = 𝟙 O_U)
    (hf : e1.hom ≫ f ≫ e2.inv = Sigma.desc fun i : {i : Fin 6 // i ≠ j} =>
      Sigma.ι (fun _ : Fin 6 => O_U) i.1 -
        mulU i.1 ≫ Sigma.ι (fun _ : Fin 6 => O_U) j)
    (hg : e2.hom ≫ g ≫ e3.inv = Sigma.desc mulU) :
    ∃ (hzero : f ≫ g = 0), Nonempty (ShortComplex.mk f g hzero).Splitting := by
  let ρ_c : (∐ fun (_ : {i : Fin 6 // i ≠ j}) => O_U) ⟶ (∐ fun (_ : Fin 6) => O_U) :=
    Sigma.desc fun i =>
      Sigma.ι (fun _ : Fin 6 => O_U) i.1 - mulU i.1 ≫ Sigma.ι (fun _ : Fin 6 => O_U) j
  let ε_c : (∐ fun (_ : Fin 6) => O_U) ⟶ O_U := Sigma.desc mulU
  have hcomp_c : ρ_c ≫ ε_c = 0 := by
    apply Sigma.hom_ext; intro i
    dsimp only [ρ_c, ε_c]
    rw [← Category.assoc, Sigma.ι_comp_desc, Preadditive.sub_comp, Sigma.ι_comp_desc,
      Category.assoc, Sigma.ι_comp_desc, hmulU_j, Category.comp_id, sub_self, Limits.comp_zero]
  let r_c : (∐ fun (_ : Fin 6) => O_U) ⟶ (∐ fun (_ : {i : Fin 6 // i ≠ j}) => O_U) :=
    Sigma.desc fun k => if h : k = j then 0 else
      Sigma.ι (fun _ : {i : Fin 6 // i ≠ j} => O_U) ⟨k, h⟩
  let s_c : O_U ⟶ (∐ fun (_ : Fin 6) => O_U) := Sigma.ι (fun _ : Fin 6 => O_U) j
  have hρr : ρ_c ≫ r_c = 𝟙 _ := by
    apply Sigma.hom_ext; intro i
    dsimp only [ρ_c, r_c]
    rw [← Category.assoc, Sigma.ι_comp_desc, Preadditive.sub_comp, Sigma.ι_comp_desc,
      Category.assoc, Sigma.ι_comp_desc]
    simp only [i.2, ↓reduceDIte, Limits.comp_zero, sub_zero, Category.comp_id]
  have hsε : s_c ≫ ε_c = 𝟙 _ := by
    dsimp only [s_c, ε_c]; rw [Sigma.ι_comp_desc, hmulU_j]
  have hdecomp : r_c ≫ ρ_c + ε_c ≫ s_c = 𝟙 _ := by
    apply Sigma.hom_ext; intro k
    rw [Preadditive.comp_add, Category.comp_id]
    dsimp only [r_c, ρ_c, ε_c, s_c]
    rw [← Category.assoc, Sigma.ι_comp_desc, ← Category.assoc, Sigma.ι_comp_desc]
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceDIte, Limits.zero_comp, zero_add, hmulU_j, Category.id_comp]
    · simp only [hkj, ↓reduceDIte, Sigma.ι_comp_desc, sub_add_cancel]
  have hzero : f ≫ g = 0 := by
    apply (cancel_epi e1.hom).mp
    apply (cancel_mono e3.inv).mp
    calc (e1.hom ≫ (f ≫ g)) ≫ e3.inv
        = (e1.hom ≫ f ≫ e2.inv) ≫ (e2.hom ≫ g ≫ e3.inv) := by
            simp only [Category.assoc, e2.inv_hom_id_assoc]
      _ = ρ_c ≫ ε_c := by rw [hf, hg]
      _ = 0 := hcomp_c
      _ = (e1.hom ≫ 0) ≫ e3.inv := by simp
  let C_chart : ShortComplex C := ShortComplex.mk ρ_c ε_c hcomp_c
  let C_res : ShortComplex C := ShortComplex.mk f g hzero
  let eC : C_chart ≅ C_res :=
    ShortComplex.isoMk e1 e2 e3
      (by dsimp only [C_chart, C_res, ρ_c]; rw [← hf, Category.assoc, Category.assoc, e2.inv_hom_id, Category.comp_id])
      (by dsimp only [C_chart, C_res, ε_c]; rw [← hg, Category.assoc, Category.assoc, e3.inv_hom_id, Category.comp_id])
  let split_c : C_chart.Splitting :=
    { r := r_c, s := s_c, f_r := hρr, s_g := hsε, id := hdecomp }
  exact ⟨hzero, ⟨split_c.ofIso eC⟩⟩

/-- Compatibility of the evaluation chart arrow with the coproduct frame:
transporting the evaluation formula through the isomorphisms `iOver`, `iCot`,
`uIso` and `ellOv` gives the row of maps `uIso.hom ≫ E.map (mulOver k) ≫ uIso.inv`.
Extracted from the `h152-parent.txt` checkpoint
(credit `opencode-1215-ktr6` and `agy-1208-spn4`). -/
theorem eulerChartEvalCompat {C₀ C D : Type 1} [Category.{0, 1} C₀] [Category.{0, 1} C]
    [Category.{0, 1} D] [HasCoproductsOfShape (Fin 6) D]
    (V : C₀ ⥤ C) (E : C ⥤ D) (W : C₀ ⥤ D) (α : V ⋙ E ≅ W)
    {T O : C₀} [HasCoproductsOfShape (Fin 6) C₀] [HasCoproductsOfShape (Fin 6) C]
    {O_U : D}
    (ε : (∐ fun (_ : Fin 6) => T) ⟶ O)
    (iOver : V.obj (∐ fun (_ : Fin 6) => T) ≅ (∐ fun (_ : Fin 6) => V.obj T))
    (hiOver_k : ∀ k : Fin 6,
      V.map (Sigma.ι (fun _ : Fin 6 => T) k) ≫ iOver.hom =
        Sigma.ι (fun _ : Fin 6 => V.obj T) k)
    (iCot : (∐ fun (_ : Fin 6) => E.obj (V.obj T)) ≅ W.obj (∐ fun (_ : Fin 6) => T))
    (hiCot_k : ∀ k : Fin 6,
      Sigma.ι (fun _ : Fin 6 => E.obj (V.obj T)) k ≫ iCot.hom =
        (α.app T).hom ≫ W.map (Sigma.ι (fun _ : Fin 6 => T) k))
    (uIso : O_U ≅ E.obj (V.obj O))
    (ellOv : V.obj O ≅ V.obj T)
    (mulOver : Fin 6 → (V.obj O ⟶ V.obj O))
    (hEval : (E.mapIso iOver.symm ≪≫ α.app (∐ fun _ : Fin 6 => T)).hom ≫
        W.map ε ≫ (α.app O).inv =
      E.map (Sigma.desc fun k : Fin 6 => ellOv.inv ≫ mulOver k)) :
    ((Sigma.mapIso (fun _ => uIso ≪≫ E.mapIso ellOv)) ≪≫ iCot).hom ≫
        W.map ε ≫ (uIso ≪≫ α.app O).inv =
      Sigma.desc fun k => uIso.hom ≫ E.map (mulOver k) ≫ uIso.inv := by
  let iEval := E.mapIso iOver.symm ≪≫ α.app (∐ fun _ : Fin 6 => T)
  let ellIso := uIso ≪≫ E.mapIso ellOv
  have hiCot_eval : ∀ k : Fin 6,
      Sigma.ι (fun _ : Fin 6 => E.obj (V.obj T)) k ≫ iCot.hom =
        E.map (Sigma.ι (fun _ : Fin 6 => V.obj T) k) ≫ iEval.hom := by
    intro k
    rw [hiCot_k k]
    dsimp only [iEval, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [← Category.assoc, ← E.map_comp]
    have hk : Sigma.ι (fun _ : Fin 6 => V.obj T) k ≫ iOver.inv =
        V.map (Sigma.ι (fun _ : Fin 6 => T) k) := by
      have h1 : (V.map (Sigma.ι (fun _ : Fin 6 => T) k) ≫ iOver.hom) ≫ iOver.inv =
          Sigma.ι (fun _ : Fin 6 => V.obj T) k ≫ iOver.inv := congrArg (· ≫ iOver.inv) (hiOver_k k)
      exact h1.symm.trans (by rw [Category.assoc, iOver.hom_inv_id, Category.comp_id])
    rw [hk]
    exact (α.hom.naturality (Sigma.ι (fun _ : Fin 6 => T) k)).symm
  have hiCot_eval2 : ∀ (k : Fin 6) {Z : D} (h : W.obj (∐ fun _ : Fin 6 => T) ⟶ Z),
      Sigma.ι (fun _ : Fin 6 => E.obj (V.obj T)) k ≫ iCot.hom ≫ h =
        E.map (Sigma.ι (fun _ : Fin 6 => V.obj T) k) ≫ iEval.hom ≫ h := by
    intro k Z h
    rw [← Category.assoc, hiCot_eval k, Category.assoc]
  have hEval2 : ∀ {Z : D} (h : E.obj (V.obj O) ⟶ Z),
      iEval.hom ≫ W.map ε ≫ (α.app O).inv ≫ h =
        E.map (Sigma.desc fun k : Fin 6 => ellOv.inv ≫ mulOver k) ≫ h := by
    intro Z h
    dsimp only [iEval]
    rw [← Category.assoc, ← Category.assoc, Category.assoc _ (W.map ε), hEval]
  apply Sigma.hom_ext; intro k
  simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Category.assoc,
    Sigma.ι_mapIso_hom_assoc, hiCot_eval2, hEval2, Sigma.ι_comp_desc]
  simp only [← CategoryTheory.Functor.map_comp_assoc]
  rw [show ellOv.hom ≫ (Sigma.ι (fun _ : Fin 6 => V.obj T) k ≫
        Sigma.desc (fun k : Fin 6 => ellOv.inv ≫ mulOver k)) = mulOver k from by
      rw [Sigma.ι_comp_desc, ← Category.assoc, ellOv.hom_inv_id, Category.id_comp]]

/-- Compatibility of the cotangent chart arrow with the coproduct frame:
transporting the cotangent formula through `e1`, `iCot`, `uIso` and `ellOv`
gives the column formula `eᵢ - mulU i ≫ eⱼ`, where
`mulU i = uIso.hom ≫ E.map (mulOver i) ≫ uIso.inv`.
Extracted from the `h152-parent.txt` checkpoint
(credit `opencode-1215-ktr6` and `agy-1208-spn4`). -/
theorem eulerChartCotCompat {C D : Type 1} [Category.{0, 1} C] [Category.{0, 1} D]
    [Preadditive D] [HasCoproductsOfShape (Fin 6) D]
    (E : C ⥤ D) (j : Fin 6)
    {O_ov T_ov : C} {O_U Ω_res S_res : D}
    [HasCoproduct (fun _ : {i : Fin 6 // i ≠ j} => O_U)]
    (ρ_res : Ω_res ⟶ S_res)
    (e1 : (∐ fun (_ : {i : Fin 6 // i ≠ j}) => O_U) ≅ Ω_res)
    (iCot : (∐ fun (_ : Fin 6) => E.obj T_ov) ≅ S_res)
    (uIso : O_U ≅ E.obj O_ov)
    (ellOv : O_ov ≅ T_ov)
    (mulOver : Fin 6 → (O_ov ⟶ O_ov))
    (hCot : ρ_res ≫ iCot.inv =
      e1.inv ≫ Sigma.desc fun i : {i : Fin 6 // i ≠ j} =>
        uIso.hom ≫
          (E.map ellOv.hom ≫ Sigma.ι (fun _ : Fin 6 => E.obj T_ov) i.1 -
          E.map (mulOver i.1) ≫ E.map ellOv.hom ≫ Sigma.ι (fun _ : Fin 6 => E.obj T_ov) j)) :
    e1.hom ≫ ρ_res ≫ ((Sigma.mapIso (fun _ => uIso ≪≫ E.mapIso ellOv)) ≪≫ iCot).inv =
      Sigma.desc fun i : {i : Fin 6 // i ≠ j} =>
        Sigma.ι (fun _ : Fin 6 => O_U) i.1 -
          (uIso.hom ≫ E.map (mulOver i.1) ≫ uIso.inv) ≫ Sigma.ι (fun _ : Fin 6 => O_U) j := by
  let ellIso := uIso ≪≫ E.mapIso ellOv
  let mulU (k : Fin 6) := uIso.hom ≫ E.map (mulOver k) ≫ uIso.inv
  dsimp only [Iso.trans_inv]
  rw [← Category.assoc ρ_res, hCot, ← Category.assoc, ← Category.assoc e1.hom, e1.hom_inv_id,
    Category.id_comp]
  apply Sigma.hom_ext; intro i
  rw [← Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc, Category.assoc,
    Preadditive.sub_comp, Preadditive.comp_sub]
  have hell : uIso.hom ≫ E.map ellOv.hom = ellIso.hom := rfl
  congr 1
  · calc uIso.hom ≫ (E.map ellOv.hom ≫ Sigma.ι (fun _ : Fin 6 => E.obj T_ov) i.1) ≫
            (Sigma.mapIso (fun _ => ellIso)).inv
        = ellIso.hom ≫ Sigma.ι (fun _ : Fin 6 => E.obj T_ov) i.1 ≫
            (Sigma.mapIso (fun _ => ellIso)).inv := by
            simp only [← hell, Category.assoc]
      _ = Sigma.ι (fun _ : Fin 6 => O_U) i.1 := by
            simp only [Sigma.ι_mapIso_inv, Iso.hom_inv_id_assoc]
  · calc uIso.hom ≫ (E.map (mulOver i.1) ≫ E.map ellOv.hom ≫
            Sigma.ι (fun _ : Fin 6 => E.obj T_ov) j) ≫ (Sigma.mapIso (fun _ => ellIso)).inv
        = mulU i.1 ≫ ellIso.hom ≫ Sigma.ι (fun _ : Fin 6 => E.obj T_ov) j ≫
            (Sigma.mapIso (fun _ => ellIso)).inv := by
            dsimp only [mulU]
            simp only [Category.assoc, ← hell, Iso.inv_hom_id_assoc]
      _ = mulU i.1 ≫ Sigma.ι (fun _ : Fin 6 => O_U) j := by
            simp only [Sigma.ι_mapIso_inv, Iso.hom_inv_id_assoc]

end HodgeAtoms
