module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.dual_sum_projections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_bundles.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.marked_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.isZero_ihom_of_isZero
import StacksFrontier.AlgebraicGeometry.Spaces.DualizingUniqueness.Uniqueness
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory Limits
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false
open TauCeti.AlgebraicGeometry Scheme.Modules
set_option quotPrecheck false

/-- The two tangent and two normal weights index the moving weights without repetition. -/
theorem seidelFourWeightEquiv (k c₁ c₂ : ℤ) (hk : k = -1 ∨ k = 1)
    (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) (h₃ : c₁ - k * c₂ ≠ 0)
    (h₄ : c₁ - 2 * k * c₂ ≠ 0) (h₅ : c₁ + k * c₂ ≠ 0) :
    ∃ e : (Fin 2 ⊕ Fin 2) ≃ seidelSectionWeightSet k c₁ c₂,
      (∀ m, (e (.inl m)).val = if m = 0 then c₂ else -c₂) ∧
      (∀ m, (e (.inr m)).val = if m = 0 then k * c₁ else k * c₁ - c₂) := by
  let f : (Fin 2 ⊕ Fin 2) → seidelSectionWeightSet k c₁ c₂
    | .inl m => ⟨if m = 0 then c₂ else -c₂, mem_seidelSectionWeightSet.mpr (by split <;> tauto)⟩
    | .inr m => ⟨if m = 0 then k * c₁ else k * c₁ - c₂,
        mem_seidelSectionWeightSet.mpr (by split <;> tauto)⟩
  have sep : k * c₁ ≠ c₂ ∧ k * c₁ ≠ -c₂ ∧ k * c₁ ≠ 2 * c₂ ∧ k * c₁ ≠ 0 := by
    rcases hk with rfl | rfl <;> norm_num at * <;> omega
  have inj : Function.Injective f := by
    rintro (m|m) (n|n) he <;> have hv := congrArg Subtype.val he <;>
      fin_cases m <;> fin_cases n <;> first | rfl | (norm_num [f] at hv; omega)
  have sur : Function.Surjective f := by
    intro w
    rcases mem_seidelSectionWeightSet.mp w.property with h|h|h|h
    · exact ⟨.inl 0, Subtype.ext h.symm⟩
    · exact ⟨.inl 1, Subtype.ext h.symm⟩
    · exact ⟨.inr 0, Subtype.ext h.symm⟩
    · exact ⟨.inr 1, Subtype.ext h.symm⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩, fun _ => rfl, fun _ => rfl⟩

/-- Combining the marked tangent and normal arrows with the fixed cotangent arrow
gives the equivariant marked evaluations on the full dual moving bundle and the
fixed summand. The componentwise simultaneous lifting condition implies all the
evaluation tests for this sum. -/
theorem seidelFourWeightAssembly {F Y P : Scheme.{0}} {Wt : Finset ℤ}
    (V : Wt → FiniteLocallyFreeSheaf F) (k c₁ c₂ : ℤ) (hk : k = -1 ∨ k = 1)
    (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) (h₃ : c₁ - k * c₂ ≠ 0)
    (h₄ : c₁ - 2 * k * c₂ ≠ 0) (h₅ : c₁ + k * c₂ ≠ 0)
    (σ : ℤ → Γ(F, ⊤)) (Ω : Y.Modules) (i : Fin 2 → (F ⟶ Y)) (R : F.Modules)
    (Φ : ∀ m, (Scheme.Modules.pullback (i m)).obj Ω ⟶ (Scheme.Modules.pullback (i m)).obj Ω)
    (z : Fin 2 → (S ⟶ P)) (C : (S ⟶ F) → (P ⟶ Y) → Prop) :
    let B := seidelSectionBundle V k c₁ c₂
    let K := (biproduct B).dual.obj
    let τ := (MonoidalClosed.pre (biproduct.map (fun v => (ObjectProperty.homMk
      (globalSectionsSmul (B v).obj (σ v.val)) : B v ⟶ B v))).hom).app (𝟙_ F.Modules)
    let Z := fun m => (Scheme.Modules.pullback (i m)).obj Ω
    ∃ N : F.Modules, ((∃ j : Wt, j.val = k ∧ Nonempty (N ≅ (V j).dual.obj)) ∨ IsZero N) ∧
    ∀ (a : ∀ m, 𝟙_ F.Modules ⟶ Z m) (l : ∀ m, N ⟶ Z m) (b : R ⟶ Z 0),
      (∀ m, globalSectionsSmul _ (σ (if m = 0 then c₂ else -c₂)) ≫ a m ≫ Φ m = a m) →
      (∀ m, globalSectionsSmul _ (σ (if m = 0 then k * c₁ else k * c₁ - c₂)) ≫ l m ≫ Φ m = l m) →
      b ≫ Φ 0 = b →
      (∀ (x : S ⟶ F) (c : P ⟶ Y), C x c → ∀ h : ∀ m, x ≫ i m = z m ≫ c,
        let T := Scheme.Modules.pullback x
        let U := 𝟙_ (S).Modules
        ∀ (f : Fin 2 → (T.obj (𝟙_ F.Modules) ⟶ U)) (g : Fin 2 → (T.obj N ⟶ U)) (w : T.obj R ⟶ U),
        ∃ y : (Scheme.Modules.pullback c).obj Ω ⟶ 𝟙_ P.Modules,
          let d := fun m => (Scheme.Modules.pullbackComp x (i m)).hom.app Ω ≫
            (pullbackCongr (h m)).hom.app Ω ≫ (Scheme.Modules.pullbackComp (z m) c).inv.app Ω ≫
            (Scheme.Modules.pullback (z m)).map y ≫ (pullbackObjUnitIso (z m)).hom
          (∀ m, T.map (a m) ≫ d m = f m) ∧
          (∀ m, T.map (l m) ≫ d m = g m) ∧ T.map b ≫ d 0 = w) →
      ∃ L : ∀ m, (K ⊞ R) ⟶ Z m, (∀ m, biprod.map τ (𝟙 R) ≫ L m ≫ Φ m = L m) ∧
        ∀ x c, C x c → seidelEvaluationTests Ω i (K ⊞ R) L x c z := by
  classical
  intro B K τ Z
  obtain ⟨e,et,en⟩ := seidelFourWeightEquiv k c₁ c₂ hk h₁ h₂ h₃ h₄ h₅
  let D := fun j : Fin 2 ⊕ Fin 2 => (B (e j)).dual.obj
  let N := D (.inr 0)
  have hn : ∀ m, ¬((e (.inr m)).val = c₂ ∨ (e (.inr m)).val = -c₂) := by
    intro m h
    rcases h with h|h
    · have he := e.injective (show e (.inr m) = e (.inl 0) from Subtype.ext (h.trans (et 0).symm))
      cases he
    · have he := e.injective (show e (.inr m) = e (.inl 1) from Subtype.ext (h.trans (et 1).symm))
      cases he
  have ht : ∀ m, Nonempty (D (.inl m) ≅ 𝟙_ F.Modules) := by
    intro m
    have h : (e (.inl m)).val = c₂ ∨ (e (.inl m)).val = -c₂ := by
      rw [et]; split <;> simp
    dsimp only [D,B]
    rw [seidelSectionBundle_tangent V k c₁ c₂ _ h, FiniteLocallyFreeSheaf.free_obj]
    let u : SheafOfModules.free (R := F.ringCatSheaf) PUnit ≅ (𝟙_ F.Modules) :=
      TauCeti.SheafOfModules.freePUnitIsoUnit _
    exact ⟨(MonoidalClosed.internalHom.mapIso u.symm.op).app (𝟙_ F.Modules) ≪≫
      MonoidalClosed.unitIsoSelf _⟩
  have hn' : ∀ m, D (.inr m) = N := by
    intro m
    dsimp only [N,D,B]
    by_cases h : k ∈ Wt
    · rw [seidelSectionBundle_normal V k c₁ c₂ _ (hn m) h,
        seidelSectionBundle_normal V k c₁ c₂ _ (hn 0) h]
    · rw [seidelSectionBundle_zero V k c₁ c₂ _ (hn m) h,
        seidelSectionBundle_zero V k c₁ c₂ _ (hn 0) h]
  refine ⟨N, ?_, ?_⟩
  · dsimp only [N,D,B]
    by_cases h : k ∈ Wt
    · rw [seidelSectionBundle_normal V k c₁ c₂ _ (hn 0) h]
      exact .inl ⟨⟨k,h⟩,rfl,⟨Iso.refl _⟩⟩
    · right
      rw [seidelSectionBundle_zero V k c₁ c₂ _ (hn 0) h,
        FiniteLocallyFreeSheaf.free_obj]
      exact isZero_ihom_of_isZero Stacks.SheafOfModules.isZero_free_pEmpty _
  intro a l b ha hl hb lift
  obtain ⟨r,q,hq,hr⟩ := seidelDualSumProjections B (fun v => σ v.val)
  let u := fun m => (ht m).some
  let v := fun m => eqToIso (hn' m)
  let L : ∀ m j, D j ⟶ Z m := fun m j => match j with
    | .inl n => if m = n then (u n).hom ≫ a m else 0
    | .inr n => if m = n then (v n).hom ≫ l m else 0
  let b' : ∀ m, R ⟶ Z m := fun m => if h : m = 0 then h.symm ▸ b else 0
  let r' : ∀ j, K ⟶ D j := fun j => r (e j)
  have hq' : ∑ j, r' j ≫ q (e j) = 𝟙 K :=
    (e.sum_comp (fun w => r w ≫ q w)).trans hq
  refine ⟨fun m => biprod.fst ≫ (∑ j, r' j ≫ L m j) + biprod.snd ≫ b' m, ?_, ?_⟩
  · intro m
    refine seidelMarkedSumAction r' τ (Φ m)
      (fun j => globalSectionsSmul (D j) (σ (e j).val)) (fun j => hr (e j)) (L m) (b' m) ?_ ?_
    · rintro (n|n)
      · by_cases he : m = n
        · subst n
          simp only [L,et,↓reduceIte,Category.assoc]
          rw [globalSectionsSmul_naturality_assoc, ha]
        · simp [L,he]
      · by_cases he : m = n
        · subst n
          simp only [L,en,↓reduceIte,Category.assoc]
          rw [globalSectionsSmul_naturality_assoc, hl]
        · simp [L,he]
    · by_cases h : m = 0
      · subst m; exact hb
      · simp [b',h]
  · intro x c hc
    refine seidelMarkedSumTests r' Ω i x c z (fun j => q (e j)) hq' L b' ?_
    intro h φ ψ
    let T := Scheme.Modules.pullback x
    obtain ⟨y,hy,hy',hyw⟩ := lift x c hc h
      (fun m => T.map (u m).inv ≫ φ (.inl m))
      (fun m => T.map (v m).inv ≫ φ (.inr m)) ψ
    refine ⟨y, ?_⟩
    intro d
    constructor
    · rintro (n|n)
      · rw [Finset.sum_eq_single_of_mem n (Finset.mem_univ n) (fun m _ hm => by simp [L,hm])]
        simp only [L, ↓reduceIte, Functor.map_comp, Category.assoc]
        rw [hy n, ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
      · rw [Finset.sum_eq_single_of_mem n (Finset.mem_univ n) (fun m _ hm => by simp [L,hm])]
        simp only [L, ↓reduceIte, Functor.map_comp, Category.assoc]
        rw [hy' n, ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0) (fun m _ hm => by simp [b',hm])]
      exact hyw

end HodgeAtoms
