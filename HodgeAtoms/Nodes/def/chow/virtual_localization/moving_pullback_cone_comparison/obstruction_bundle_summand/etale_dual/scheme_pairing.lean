module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_tensor_nat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_tensor_nat.api
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Dual

public section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The value of the evaluation of a bundle on two sections, as a map out of the bundle. -/
theorem flfEval_sections_eq_comp_left {T : Scheme.{u}} (E : FiniteLocallyFreeSheaf T)
    (s : 𝟙_ T.Modules ⟶ E.dual.obj) (t : 𝟙_ T.Modules ⟶ E.obj) :
    (λ_ (𝟙_ T.Modules)).inv ≫ (t ⊗ₘ s) ≫ flfEval E =
      t ≫ (ρ_ E.obj).inv ≫ E.obj ◁ s ≫ flfEval E := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.unitors_inv_equal, Category.assoc,
    MonoidalCategory.rightUnitor_inv_naturality_assoc]

/-- The value of the evaluation of a bundle on two sections, as a map out of the dual. -/
theorem flfEval_sections_eq_comp_right {T : Scheme.{u}} (E : FiniteLocallyFreeSheaf T)
    (s : 𝟙_ T.Modules ⟶ E.dual.obj) (t : 𝟙_ T.Modules ⟶ E.obj) :
    (λ_ (𝟙_ T.Modules)).inv ≫ (t ⊗ₘ s) ≫ flfEval E =
      s ≫ (λ_ E.dual.obj).inv ≫ t ▷ E.dual.obj ≫ flfEval E := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc,
    MonoidalCategory.leftUnitor_inv_naturality_assoc]

/-- The evaluation of a bundle does not change when a bundle isomorphism is applied to the section
of the bundle and the inverse of its dual to the section of the dual. -/
theorem flfEval_iso {T : Scheme.{u}} {A B : FiniteLocallyFreeSheaf T} (e : A ≅ B) :
    (e.hom.hom ⊗ₘ (FiniteLocallyFreeSheaf.dualFunctor.mapIso e.op).symm.hom.hom) ≫ flfEval B =
      flfEval A := by
  have h : (B.obj ◁ (FiniteLocallyFreeSheaf.dualFunctor.map e.inv.op).hom) ≫ flfEval B =
      (e.inv.hom ▷ A.dual.obj) ≫ flfEval A := by
    rw [flfEval_eq, flfEval_eq]
    simp only [FiniteLocallyFreeSheaf.dualFunctor_map_hom, eqToHom_refl,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact MonoidalClosed.id_tensor_pre_app_comp_ev e.inv.hom (𝟙_ T.Modules)
  have he : e.hom.hom ≫ e.inv.hom = 𝟙 A.obj := congrArg (fun k => k.hom) e.hom_inv_id
  have h1 : (e.hom.hom ⊗ₘ (FiniteLocallyFreeSheaf.dualFunctor.mapIso e.op).symm.hom.hom) =
      e.hom.hom ▷ A.dual.obj ≫ B.obj ◁ (FiniteLocallyFreeSheaf.dualFunctor.map e.inv.op).hom :=
    MonoidalCategory.tensorHom_def _ _
  refine (congrArg (· ≫ flfEval B) h1).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (e.hom.hom ▷ A.dual.obj ≫ ·) h).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [← MonoidalCategory.comp_whiskerRight, he, MonoidalCategory.id_whiskerRight,
    Category.id_comp]

/-- A lax monoidal functor carries the product of two sections to the product of their images. -/
theorem laxMonoidal_map_sections {C D : Type*} [Category C] [Category D] [MonoidalCategory C]
    [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal] {A B : C} (t : 𝟙_ C ⟶ A) (s : 𝟙_ C ⟶ B) :
    (λ_ (𝟙_ D)).inv ≫ ((Functor.LaxMonoidal.ε F ≫ F.map t) ⊗ₘ (Functor.LaxMonoidal.ε F ≫ F.map s)) ≫
        Functor.LaxMonoidal.μ F A B =
      Functor.LaxMonoidal.ε F ≫ F.map ((λ_ (𝟙_ C)).inv ≫ (t ⊗ₘ s)) := by
  have h : (λ_ (𝟙_ D)).inv ≫ (Functor.LaxMonoidal.ε F ⊗ₘ Functor.LaxMonoidal.ε F) ≫
      Functor.LaxMonoidal.μ F (𝟙_ C) (𝟙_ C) =
      Functor.LaxMonoidal.ε F ≫ F.map (λ_ (𝟙_ C)).inv := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc,
      ← MonoidalCategory.leftUnitor_inv_naturality_assoc, Functor.LaxMonoidal.left_unitality_inv]
  rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, Functor.LaxMonoidal.μ_natural,
    Functor.map_comp]
  simpa only [Category.assoc] using congrArg (· ≫ F.map (t ⊗ₘ s)) h

/-- Evaluation of a bundle on sections commutes with pullback of sections. -/
theorem flfEval_sections_pullback {T' T : Scheme.{u}} (f : T' ⟶ T)
    (E : FiniteLocallyFreeSheaf T) (E' : FiniteLocallyFreeSheaf T')
    (e : (FiniteLocallyFreeSheaf.pullback f).obj E ≅ E')
    (s : 𝟙_ T.Modules ⟶ E.dual.obj) (t : 𝟙_ T.Modules ⟶ E.obj) :
    (λ_ (𝟙_ T'.Modules)).inv ≫
        (((Scheme.Modules.pullbackObjUnitIso f).inv ≫ (Scheme.Modules.pullback f).map t ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f E).symm ≫ e.hom.hom) ⊗ₘ
          ((Scheme.Modules.pullbackObjUnitIso f).inv ≫ (Scheme.Modules.pullback f).map s ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f E.dual).symm ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso f E ≪≫
              (FiniteLocallyFreeSheaf.dualFunctor.mapIso e.op).symm).hom.hom)) ≫ flfEval E' =
      (Scheme.Modules.pullbackObjUnitIso f).inv ≫
        (Scheme.Modules.pullback f).map ((λ_ (𝟙_ T.Modules)).inv ≫ (t ⊗ₘ s) ≫ flfEval E) ≫
          (Scheme.Modules.pullbackObjUnitIso f).hom := by
  have h3 := laxMonoidal_map_sections (Scheme.Modules.pullback f) t s
  rw [Scheme.Modules.pullback_ε] at h3
  have hs : (FiniteLocallyFreeSheaf.pullbackDualIso f E ≪≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso e.op).symm).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackDualIso f E).hom.hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso e.op).symm.hom.hom := rfl
  have hsplit : ∀ {a a₁ a₂ a₃ b b₁ b₂ b₃ : T'.Modules} (p : a ⟶ a₁) (p' : a₁ ⟶ a₂) (p'' : a₂ ⟶ a₃)
      (q : b ⟶ b₁) (q' : b₁ ⟶ b₂) (q'' : b₂ ⟶ b₃),
      ((p ≫ p' ≫ p'') ⊗ₘ (q ≫ q' ≫ q'')) = (p ⊗ₘ q) ≫ (p' ⊗ₘ q') ≫ (p'' ⊗ₘ q'') := by
    intros
    simp only [MonoidalCategory.tensorHom_comp_tensorHom]
  have h4 := flfEval_pullbackDualIso f E
  have h5 := flfEval_iso e
  rw [hs]
  have e1 : (((Scheme.Modules.pullbackObjUnitIso f).inv ≫ (Scheme.Modules.pullback f).map t ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f E).symm ≫ e.hom.hom) ⊗ₘ
          ((Scheme.Modules.pullbackObjUnitIso f).inv ≫ (Scheme.Modules.pullback f).map s ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f E.dual).symm ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso f E).hom.hom ≫
              (FiniteLocallyFreeSheaf.dualFunctor.mapIso e.op).symm.hom.hom)) =
      (((Scheme.Modules.pullbackObjUnitIso f).inv ≫ (Scheme.Modules.pullback f).map t) ⊗ₘ
        ((Scheme.Modules.pullbackObjUnitIso f).inv ≫ (Scheme.Modules.pullback f).map s)) ≫
      ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f E).symm) ⊗ₘ
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f E.dual).symm ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso f E).hom.hom)) ≫
      (e.hom.hom ⊗ₘ (FiniteLocallyFreeSheaf.dualFunctor.mapIso e.op).symm.hom.hom) := by
    refine Eq.trans ?_ (hsplit _ _ _ _ _ _)
    simp only [Category.assoc]
  refine (congrArg (fun k => (λ_ (𝟙_ T'.Modules)).inv ≫ k ≫ flfEval E') e1).trans ?_
  simp only [Category.assoc]
  refine (congrArg (fun k => (λ_ (𝟙_ T'.Modules)).inv ≫ _ ≫ _ ≫ k) h5).trans ?_
  refine (congrArg (fun k => (λ_ (𝟙_ T'.Modules)).inv ≫ _ ≫ k) h4).trans ?_
  have h6 := congrArg (· ≫ (Scheme.Modules.pullback f).map (flfEval E) ≫
    (Scheme.Modules.pullbackObjUnitIso f).hom) h3
  simp only [Category.assoc, Functor.map_comp] at h6 ⊢
  exact h6

/-- On a free bundle, maps to the structure sheaf are determined by, and can be prescribed on, a
basis of the global sections. -/
theorem bijective_hom_unit_of_basis {T : Scheme.{u}} (E : T.Modules) {I : Type u} [Finite I]
    (e : E ≅ SheafOfModules.free I) {n : ℕ} (b : Fin n → Γ(E, ⊤))
    (hb : Function.Bijective (fun c : Fin n → Γ(T, ⊤) => ∑ i, c i • b i)) :
    Function.Bijective (fun h : E ⟶ 𝟙_ T.Modules => fun i => h.app ⊤ (b i)) := by
  classical
  let P := 𝟙_ T.Modules
  let g : I → Γ(E, ⊤) := fun i =>
    e.inv.app ⊤ (TauCeti.SheafOfModules.freeBasis (R := T.sheaf) I (op ⊤) i)
  let a : (E ⟶ P) ≃ (I → Γ(P, ⊤)) :=
    ((e.homCongr (Iso.refl P)).trans (SheafOfModules.freeHomEquiv P)).trans
      (Equiv.piCongrRight fun _ => P.sectionsEquivTop)
  have ha (f : E ⟶ P) (i : I) : a f i = f.app ⊤ (g i) := by
    change P.sectionsEquivTop (P.freeHomEquiv (e.inv ≫ f ≫ 𝟙 P) i) = _
    refine (congrArg (fun k => P.sectionsEquivTop (P.freeHomEquiv (e.inv ≫ k) i))
      (Category.comp_id f)).trans ?_
    rw [SheafOfModules.freeHomEquiv_apply, Scheme.Modules.sectionsEquivTop_apply]
    exact congrArg (fun z => f.app ⊤ (e.inv.app ⊤ z))
      (TauCeti.SheafOfModules.freeBasis_apply (R := T.sheaf) I (op ⊤) i).symm
  -- linearity of the value of a map on a combination of the basis
  have hlin (f : E ⟶ P) (c : Fin n → Γ(T, ⊤)) :
      f.app ⊤ (∑ i, c i • b i) = ∑ i, c i • f.app ⊤ (b i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => Scheme.Modules.Hom.app_smul f (c i) (b i)
  have hext (f f' : E ⟶ P) (h : ∀ i, f.app ⊤ (b i) = f'.app ⊤ (b i)) (x : Γ(E, ⊤)) :
      f.app ⊤ x = f'.app ⊤ x := by
    obtain ⟨c, rfl⟩ := hb.2 x
    exact (hlin f c).trans ((Finset.sum_congr rfl fun i _ => congrArg (c i • ·) (h i)).trans
      (hlin f' c).symm)
  refine ⟨fun f f' h => ?_, fun v => ?_⟩
  · apply a.injective
    funext i
    rw [ha, ha]
    exact hext f f' (fun k => congrFun h k) (g i)
  · let B : (Fin n → Γ(T, ⊤)) ≃ₗ[Γ(T, ⊤)] Γ(E, ⊤) :=
      LinearEquiv.ofBijective (Fintype.linearCombination Γ(T, ⊤) b) hb
    let l : Γ(E, ⊤) →ₗ[Γ(T, ⊤)] Γ(P, ⊤) :=
      (Fintype.linearCombination Γ(T, ⊤) v).comp B.symm.toLinearMap
    have hl (i : Fin n) : l (b i) = v i := by
      have h1 : B (Pi.single i 1) = b i := by
        change Fintype.linearCombination Γ(T, ⊤) b (Pi.single i 1) = b i
        rw [Fintype.linearCombination_apply_single, one_smul]
      change Fintype.linearCombination Γ(T, ⊤) v (B.symm (b i)) = v i
      rw [← h1, B.symm_apply_apply, Fintype.linearCombination_apply_single, one_smul]
    let f : E ⟶ P := a.symm fun i => l (g i)
    have hf (i : I) : f.app ⊤ (g i) = l (g i) := by
      rw [← ha]
      exact congrFun (a.apply_symm_apply _) i
    let lf : Γ(E, ⊤) →ₗ[Γ(T, ⊤)] Γ(P, ⊤) :=
      { toFun := fun x => f.app ⊤ x
        map_add' := fun x y => map_add _ x y
        map_smul' := fun c x => Scheme.Modules.Hom.app_smul f c x }
    let ei : Γ((SheafOfModules.free I : T.Modules), ⊤) →ₗ[Γ(T, ⊤)] Γ(E, ⊤) :=
      { toFun := fun x => e.inv.app ⊤ x
        map_add' := fun x y => map_add _ x y
        map_smul' := fun c x => Scheme.Modules.Hom.app_smul e.inv c x }
    have hfl : lf.comp ei = l.comp ei :=
      (TauCeti.SheafOfModules.freeBasis (R := T.sheaf) I (op ⊤)).ext fun i => hf i
    refine ⟨f, funext fun i => ?_⟩
    have h2 : e.inv.app ⊤ (e.hom.app ⊤ (b i)) = b i :=
      congrArg (fun k => k.app ⊤ (b i)) e.hom_inv_id
    have h3 := LinearMap.congr_fun hfl (e.hom.app ⊤ (b i))
    change f.app ⊤ (e.inv.app ⊤ (e.hom.app ⊤ (b i))) = l (e.inv.app ⊤ (e.hom.app ⊤ (b i))) at h3
    rw [h2] at h3
    exact h3.trans (hl i)

/-- On a free bundle, pairing with a basis of the global sections identifies the sections of the
dual with the families of functions. -/
theorem bijective_flfEval_sections_of_basis {T : Scheme.{u}} (E : FiniteLocallyFreeSheaf T)
    {I : Type u} [Finite I] (e : E.obj ≅ SheafOfModules.free I) {n : ℕ} (b : Fin n → Γ(E.obj, ⊤))
    (hb : Function.Bijective (fun c : Fin n → Γ(T, ⊤) => ∑ i, c i • b i)) :
    Function.Bijective (fun s : 𝟙_ T.Modules ⟶ E.dual.obj => fun i =>
      (𝟙_ T.Modules).unitHomEquivTop
        ((λ_ (𝟙_ T.Modules)).inv ≫ ((E.obj.unitHomEquivTop.symm (b i)) ⊗ₘ s) ≫ flfEval E)) := by
  let q : (𝟙_ T.Modules ⟶ E.dual.obj) → (E.obj ⟶ 𝟙_ T.Modules) := fun s =>
    (ρ_ E.obj).inv ≫ E.obj ◁ s ≫ flfEval E
  have hq : Function.Bijective q := by
    constructor
    · intro s s' h
      apply flf_dual_hom_ext E
      exact (cancel_epi (ρ_ E.obj).inv).mp h
    · intro h
      refine ⟨MonoidalClosed.curry ((ρ_ E.obj).hom ≫ h) ≫
        eqToHom (FiniteLocallyFreeSheaf.dual_obj E).symm, ?_⟩
      have hdef : ∀ s, q s = (ρ_ E.obj).inv ≫ E.obj ◁ s ≫ flfEval E := fun _ => rfl
      rw [hdef, Iso.inv_comp_eq, flfEval_eq, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  convert (bijective_hom_unit_of_basis E.obj e b hb).comp hq using 1
  funext s i
  rw [flfEval_sections_eq_comp_left]
  refine (Scheme.Modules.unitHomEquivTop_comp _ _ _).trans ?_
  exact congrArg (fun z => (q s).app ⊤ z) (E.obj.unitHomEquivTop.apply_symm_apply (b i))

end HodgeAtoms.Stack
