module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Triangulated.Triangulated
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.fiber_comparison
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.base_fiber

public section

open CategoryTheory Pretriangulated Limits

universe u v

namespace HodgeAtoms.Stack

private theorem obstructionTriangle_of_fiber_map
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
    {F G E D P K L M R A : DerivedCategory C}
    {u : E ⟶ D} {i : F ⟶ E}
    {j : G ⟶ D} {r : D ⟶ R} {t : R ⟶ P} {p : P ⟶ G⟦(1 : ℤ)⟧}
    {φ : F ⟶ L} {ψ : G ⟶ M} {c : L ⟶ M} {d : M ⟶ R}
    {b : P ⟶ M⟦(1 : ℤ)⟧} {k : M ⟶ K⟦(1 : ℤ)⟧}
    {m : K⟦(1 : ℤ)⟧ ⟶ L⟦(1 : ℤ)⟧}
    {l : A ⟶ G} {z : K⟦(1 : ℤ)⟧ ⟶ A⟦(1 : ℤ)⟧} {ρ : A ⟶ L}
    (mix : Triangle.mk j (r ≫ t) p ∈ distTriang _)
    (curve : Triangle.mk t b (-(shiftFunctor _ (1 : ℤ)).map d) ∈ distTriang _)
    (base : Triangle.mk k m (-(shiftFunctor _ (1 : ℤ)).map c) ∈ distTriang _)
    (absT : Triangle.mk l (ψ ≫ k) z ∈ distTriang _)
    (x₀ : F ⟶ G) (hx₀ : x₀ ≫ j = i ≫ u)
    (hiso : IsIso ((DerivedCategory.homologyFunctor C (-1)).map x₀))
    (square : φ ≫ c ≫ d = i ≫ u ≫ r) (hψ : ψ ≫ d = j ≫ r)
    (hp : p ≫ (shiftFunctor _ (1 : ℤ)).map ψ = b)
    (hρ : ρ ≫ c = l ≫ ψ) (hz : z ≫ (shiftFunctor _ (1 : ℤ)).map ρ = m)
    (hφ₀ : IsIso ((DerivedCategory.homologyFunctor C 0).map φ))
    (hρ₀ : IsIso ((DerivedCategory.homologyFunctor C 0).map ρ))
    (hP : IsZero ((DerivedCategory.homologyFunctor C (-2)).obj P))
    (hK : ∀ n : ℤ, n ≠ -1 → IsZero ((DerivedCategory.homologyFunctor C n).obj (K⟦(1 : ℤ)⟧)))
    (hF : ∀ n : ℤ, n ≠ 0 → n ≠ -1 → IsZero ((DerivedCategory.homologyFunctor C n).obj F))
    (hG : ∀ n : ℤ, n ≠ 0 → n ≠ -1 → IsZero ((DerivedCategory.homologyFunctor C n).obj G)) :
    ∃ (q : F ⟶ G) (y : K⟦(1 : ℤ)⟧ ⟶ F⟦(1 : ℤ)⟧),
      Triangle.mk q (ψ ≫ k) y ∈ distTriang _ ∧
      φ ≫ c = q ≫ ψ ∧ y ≫ (shiftFunctor _ (1 : ℤ)).map φ = m ∧ q ≫ j = i ≫ u := by
  let S := shiftFunctor (DerivedCategory C) (1 : ℤ)
  have correct {X Y Z T V : DerivedCategory C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ S.obj X}
      {α : X ⟶ T} {β : T ⟶ V} {γ : V ⟶ Z} {δ : Z ⟶ S.obj T}
      (h₁ : Triangle.mk f g h ∈ distTriang _)
      (h₂ : Triangle.mk γ δ (-S.map β) ∈ distTriang _)
      (out : h ≫ S.map α = δ)
      (x : F ⟶ X) (y : F ⟶ T) (err : y ≫ β = x ≫ α ≫ β) :
      ∃ x' : F ⟶ X, x' ≫ f = x ≫ f ∧ x' ≫ α = y := by
    let ε := y - x ≫ α
    have he : S.map ε ≫ (-S.map β) = 0 := by
      rw [Preadditive.comp_neg, ← Functor.map_comp]
      simp [ε, Preadditive.sub_comp, err]
    obtain ⟨v, hv⟩ := Triangle.coyoneda_exact₃ _ h₂ (S.map ε) he
    let t' := S.preimage (v ≫ h)
    have ht : S.map t' = v ≫ h := S.map_preimage _
    have htf : t' ≫ f = 0 := by
      apply S.map_injective
      have hzero : h ≫ S.map f = 0 := comp_distTriang_mor_zero₃₁ _ h₁
      rw [Functor.map_comp, ht, Category.assoc, hzero, comp_zero, Functor.map_zero]
    have hta : t' ≫ α = ε := by
      apply S.map_injective
      rw [Functor.map_comp, ht, Category.assoc, out]
      exact hv.symm
    refine ⟨x + t', ?_, ?_⟩
    · rw [Preadditive.add_comp, htf, add_zero]
    · rw [Preadditive.add_comp, hta]
      exact add_sub_cancel _ _
  obtain ⟨q, hq, hqψ⟩ := correct mix curve hp x₀ (φ ≫ c) (by
    rw [Category.assoc, square, hψ, ← Category.assoc x₀, hx₀, Category.assoc])
  have hqj : q ≫ j = i ≫ u := hq.trans hx₀
  have zero : q ≫ ψ ≫ k = 0 := by
    rw [← Category.assoc, hqψ, Category.assoc]
    have hc : c ≫ k = 0 := by
      apply S.map_injective
      have hv : (-S.map c) ≫ S.map k = 0 := comp_distTriang_mor_zero₃₁ _ base
      rw [Preadditive.neg_comp, ← Functor.map_comp, neg_eq_zero] at hv
      rw [hv, Functor.map_zero]
    rw [hc, comp_zero]
  obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ _ absT q zero
  obtain ⟨ξ, hξ, hξρ⟩ := correct absT base hz x φ (by
    rw [hρ, ← Category.assoc]
    exact hqψ.symm.trans (congrArg (· ≫ ψ) hx))
  have hξl : ξ ≫ l = q := hξ.trans hx.symm
  have iso : IsIso ξ := by
    rw [DerivedCategory.isIso_iff]
    intro n
    by_cases n0 : n = 0
    · subst n
      have e := congrArg (DerivedCategory.homologyFunctor C 0).map hξρ
      rw [Functor.map_comp] at e
      have : IsIso ((DerivedCategory.homologyFunctor C 0).map ξ ≫
          (DerivedCategory.homologyFunctor C 0).map ρ) := e.symm ▸ hφ₀
      exact IsIso.of_isIso_comp_right _ ((DerivedCategory.homologyFunctor C 0).map ρ)
    by_cases n1 : n = -1
    · subst n
      let H := DerivedCategory.homologyFunctor C (-1)
      have hm {X Y Z : DerivedCategory C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ S.obj X}
          (tr : Triangle.mk f g h ∈ distTriang _)
          (hZ : IsZero ((DerivedCategory.homologyFunctor C (-2)).obj Z)) : Mono (H.map f) :=
        (DerivedCategory.HomologySequence.exact₁ _ tr (-2) (-1) (by decide)).mono_g_iff.mpr
          (hZ.eq_of_src _ _)
      have : Mono (H.map l) := hm absT (hK _ (by decide))
      have : Mono (H.map j) := hm mix hP
      have eq : H.map ξ ≫ H.map l = H.map x₀ := by
        apply (cancel_mono (H.map j)).mp
        rw [← H.map_comp, hξl, ← H.map_comp, hq, H.map_comp]
      have : IsIso (H.map ξ ≫ H.map l) := by rw [eq]; exact hiso
      have : Epi (H.map l) := epi_of_epi (H.map ξ) _
      have : IsIso (H.map l) := isIso_of_mono_of_epi _
      exact IsIso.of_isIso_comp_right _ (H.map l)
    · have h₁ := hF n n0 n1
      have h₂ : IsZero ((DerivedCategory.homologyFunctor C n).obj A) := by
        have hm : Mono ((DerivedCategory.homologyFunctor C n).map l) :=
          (DerivedCategory.HomologySequence.exact₁ _ absT (n-1) n (by omega)).mono_g_iff.mpr
            ((hK (n-1) (by omega)).eq_of_src _ _)
        apply (IsZero.iff_id_eq_zero _).mpr
        apply (cancel_mono ((DerivedCategory.homologyFunctor C n).map l)).mp
        exact (hG n n0 n1).eq_of_tgt _ _
      rw [h₁.eq_of_src ((DerivedCategory.homologyFunctor C n).map ξ) (h₁.iso h₂).hom]
      infer_instance
  let e := asIso ξ
  refine ⟨q, z ≫ S.map e.inv, isomorphic_distinguished _ absT _ ?_, hqψ.symm, ?_, hqj⟩
  · refine Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
    · change q ≫ 𝟙 _ = ξ ≫ l
      rw [Category.comp_id, hξl]
    · simp
    · change (z ≫ S.map e.inv) ≫ S.map e.hom = 𝟙 _ ≫ z
      rw [Category.assoc, ← Functor.map_comp, e.inv_hom_id, S.map_id, Category.comp_id,
        Category.id_comp]
  · change (z ≫ S.map e.inv) ≫ S.map φ = m
    have ep : e.inv ≫ φ = ρ := (Iso.inv_comp_eq e).mpr hξρ.symm
    rw [Category.assoc, ← Functor.map_comp, ep]
    exact hz

/-- The coefficient triangle can have its own horizontal object. Only
its shifted degree minus two homology enters the octahedral comparison. -/
theorem obstructionTriangle_of_relative_independent
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
    {F G E D P J K L M R A : DerivedCategory C}
    {a : J ⟶ E} {u : E ⟶ D} {w : D ⟶ J⟦(1 : ℤ)⟧}
    {i : F ⟶ E} {s : E ⟶ P} {o : P ⟶ F⟦(1 : ℤ)⟧}
    {j : G ⟶ D} {r : D ⟶ R} {t : R ⟶ P} {p : P ⟶ G⟦(1 : ℤ)⟧}
    {φ : F ⟶ L} {ψ : G ⟶ M} {c : L ⟶ M} {d : M ⟶ R}
    {b : P ⟶ M⟦(1 : ℤ)⟧} {k : M ⟶ K⟦(1 : ℤ)⟧}
    {m : K⟦(1 : ℤ)⟧ ⟶ L⟦(1 : ℤ)⟧}
    {l : A ⟶ G} {z : K⟦(1 : ℤ)⟧ ⟶ A⟦(1 : ℤ)⟧} {ρ : A ⟶ L}
    (rel : Triangle.mk a u w ∈ distTriang _)
    (ord : Triangle.mk i s o ∈ distTriang _)
    (mix : Triangle.mk j (r ≫ t) p ∈ distTriang _)
    (curve : Triangle.mk t b (-(shiftFunctor _ (1 : ℤ)).map d) ∈ distTriang _)
    (base : Triangle.mk k m (-(shiftFunctor _ (1 : ℤ)).map c) ∈ distTriang _)
    (absT : Triangle.mk l (ψ ≫ k) z ∈ distTriang _)
    (comp : u ≫ r ≫ t = s) (edge : (DerivedCategory.homologyFunctor C (-1)).map w = 0)
    (square : φ ≫ c ≫ d = i ≫ u ≫ r) (hψ : ψ ≫ d = j ≫ r)
    (hp : p ≫ (shiftFunctor _ (1 : ℤ)).map ψ = b)
    (hρ : ρ ≫ c = l ≫ ψ) (hz : z ≫ (shiftFunctor _ (1 : ℤ)).map ρ = m)
    (hφ₀ : IsIso ((DerivedCategory.homologyFunctor C 0).map φ))
    (hρ₀ : IsIso ((DerivedCategory.homologyFunctor C 0).map ρ))
    (hP : IsZero ((DerivedCategory.homologyFunctor C (-2)).obj P))
    (hJ : IsZero ((DerivedCategory.homologyFunctor C (-2)).obj (J⟦(1 : ℤ)⟧)))
    (hK : ∀ n : ℤ, n ≠ -1 → IsZero ((DerivedCategory.homologyFunctor C n).obj (K⟦(1 : ℤ)⟧)))
    (hF : ∀ n : ℤ, n ≠ 0 → n ≠ -1 → IsZero ((DerivedCategory.homologyFunctor C n).obj F))
    (hG : ∀ n : ℤ, n ≠ 0 → n ≠ -1 → IsZero ((DerivedCategory.homologyFunctor C n).obj G)) :
    ∃ (q : F ⟶ G) (y : K⟦(1 : ℤ)⟧ ⟶ F⟦(1 : ℤ)⟧),
      Triangle.mk q (ψ ≫ k) y ∈ distTriang _ ∧
      φ ≫ c = q ≫ ψ ∧ y ≫ (shiftFunctor _ (1 : ℤ)).map φ = m ∧ q ≫ j = i ≫ u := by
  let S := shiftFunctor (DerivedCategory C) (1 : ℤ)
  let oct := Triangulated.someOctahedron' comp rel mix ord
  have hoct : Triangle.mk oct.m₃ (j ≫ w) (-S.map oct.m₁) ∈ distTriang _ :=
    rot_of_distTriang _ oct.mem
  let H := DerivedCategory.homologyFunctor C (-1)
  have : Mono (H.map oct.m₃) :=
    (DerivedCategory.HomologySequence.exact₁ _ hoct (-2) (-1) (by decide)).mono_g_iff.mpr
      (hJ.eq_of_src _ _)
  have : Epi (H.map oct.m₃) := by
    apply (DerivedCategory.HomologySequence.exact₂ _ hoct (-1)).epi_f_iff.mpr
    change H.map (j ≫ w) = 0
    rw [H.map_comp, edge, comp_zero]
  exact obstructionTriangle_of_fiber_map mix curve base absT oct.m₃ oct.comm₄
    (isIso_of_mono_of_epi _) square hψ hp hρ hz hφ₀ hρ₀ hP hK hF hG

/-- Compare ordinary and mixed fibers using only the cotangent square.
The boundary targets of the two prestable curves may be different. -/
theorem verticalObstructionSquare
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
    {F G E D P Q K L M R T : DerivedCategory C}
    {u : E ⟶ D} {i : F ⟶ E} {s : E ⟶ T} {t₀ : T ⟶ Q} {o : Q ⟶ F⟦(1 : ℤ)⟧}
    {a : L ⟶ T} {v : T ⟶ R}
    {j : G ⟶ D} {r : D ⟶ R} {t : R ⟶ P} {p : P ⟶ G⟦(1 : ℤ)⟧}
    {φ : F ⟶ L} {ψ : G ⟶ M} {c : L ⟶ M} {d : M ⟶ R}
    {b : P ⟶ M⟦(1 : ℤ)⟧} {k : M ⟶ K⟦(1 : ℤ)⟧}
    {m : K⟦(1 : ℤ)⟧ ⟶ L⟦(1 : ℤ)⟧}
    (ord : Triangle.mk i (s ≫ t₀) o ∈ distTriang _)
    (mix : Triangle.mk j (r ≫ t) p ∈ distTriang _)
    (curve : Triangle.mk t b (-(shiftFunctor _ (1 : ℤ)).map d) ∈ distTriang _)
    (cot : Triangle.mk c k m ∈ distTriang _)
    (zero : a ≫ t₀ = 0) (rel : u ≫ r = s ≫ v) (bc : c ≫ d = a ≫ v)
    (hφ : φ ≫ a = i ≫ s) (hψ : ψ ≫ d = j ≫ r)
    (hp : p ≫ (shiftFunctor _ (1 : ℤ)).map ψ = b)
    (hφ₀ : IsIso ((DerivedCategory.homologyFunctor C 0).map φ))
    (hψ₀ : IsIso ((DerivedCategory.homologyFunctor C 0).map ψ))
    (hψ₁ : Epi ((DerivedCategory.homologyFunctor C (-1)).map ψ))
    (hu : IsIso ((DerivedCategory.homologyFunctor C (-1)).map u))
    (hc : Epi ((DerivedCategory.homologyFunctor C (-1)).map c))
    (hv : Mono ((DerivedCategory.homologyFunctor C (-1)).map v))
    (hQ : IsZero ((DerivedCategory.homologyFunctor C (-2)).obj Q))
    (hP : IsZero ((DerivedCategory.homologyFunctor C (-2)).obj P))
    (hK : ∀ n : ℤ, n ≠ -1 → IsZero ((DerivedCategory.homologyFunctor C n).obj (K⟦(1 : ℤ)⟧)))
    (hF : ∀ n : ℤ, n ≠ 0 → n ≠ -1 → IsZero ((DerivedCategory.homologyFunctor C n).obj F))
    (hG : ∀ n : ℤ, n ≠ 0 → n ≠ -1 → IsZero ((DerivedCategory.homologyFunctor C n).obj G)) :
    ∃ (q : F ⟶ G) (y : K⟦(1 : ℤ)⟧ ⟶ F⟦(1 : ℤ)⟧),
      Triangle.mk q (ψ ≫ k) y ∈ distTriang _ ∧
      φ ≫ c = q ≫ ψ ∧ y ≫ (shiftFunctor _ (1 : ℤ)).map φ = m ∧ q ≫ j = i ≫ u := by
  have square : φ ≫ c ≫ d = i ≫ u ≫ r := by
    rw [bc, rel, ← Category.assoc, hφ, Category.assoc]
  have ht : d ≫ t = 0 := by
    have h := comp_distTriang_mor_zero₃₁ _ curve
    change (-(shiftFunctor _ (1 : ℤ)).map d) ≫ (shiftFunctor _ (1 : ℤ)).map t = 0 at h
    rw [Preadditive.neg_comp, ← Functor.map_comp, neg_eq_zero] at h
    exact (shiftFunctor _ (1 : ℤ)).map_injective (h.trans (Functor.map_zero _ _ _).symm)
  obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ _ mix (i ≫ u) (by
    change (i ≫ u) ≫ r ≫ t = 0
    rw [← Category.assoc (i ≫ u), Category.assoc i, ← square]
    simp [ht])
  have hxi : x ≫ j = i ≫ u := hx.symm
  let H := DerivedCategory.homologyFunctor C (-1)
  have hi : Mono (H.map i) :=
    (DerivedCategory.HomologySequence.exact₁ _ ord (-2) (-1) (by decide)).mono_g_iff.mpr
      (hQ.eq_of_src _ _)
  have hj : Mono (H.map j) :=
    (DerivedCategory.HomologySequence.exact₁ _ mix (-2) (-1) (by decide)).mono_g_iff.mpr
      (hP.eq_of_src _ _)
  have he : IsIso (H.map x) := by
    have h : H.map i ≫ H.map s ≫ H.map t₀ = 0 := by
      rw [← H.map_comp, ← H.map_comp, show i ≫ s ≫ t₀ = 0 from comp_distTriang_mor_zero₁₂ _ ord, H.map_zero]
    have ex := DerivedCategory.HomologySequence.exact₂ _ ord (-1)
    change (ShortComplex.mk (H.map i) (H.map (s ≫ t₀)) _).Exact at ex
    have transfer {f g : H.obj E ⟶ H.obj Q} (e : f = g) {w : H.map i ≫ f = 0}
        (h' : H.map i ≫ g = 0) (hx : (ShortComplex.mk (H.map i) f w).Exact) :
        (ShortComplex.mk (H.map i) g h').Exact := by subst g; exact hx
    exact verticalFiberComparisonIso (a := H.map a) (ψ := H.map ψ) (b := H.map d)
      hi hj hu hc hv h (transfer (H.map_comp s t₀) h ex)
      (by rw [← H.map_comp, zero, H.map_zero])
      (by rw [← H.map_comp, hxi, H.map_comp])
      (by rw [← H.map_comp, rel, H.map_comp])
      (by rw [← H.map_comp, bc, H.map_comp])
      (by rw [← H.map_comp, hψ, H.map_comp])
  obtain ⟨A, l, z, tr⟩ := distinguished_cocone_triangle₁ (ψ ≫ k)
  obtain ⟨ρ, hρ, hz, hρ₀⟩ := isoH0_of_changeBase tr cot hψ₀ hψ₁
  exact obstructionTriangle_of_fiber_map mix curve (rot_of_distTriang _ cot) tr x hxi he
    square hψ hp hρ hz hφ₀ hρ₀ hP hK hF hG

/-- If the relative triangle splits on degree minus one homology, the
octahedral comparison is invertible in that degree without identifying
the two global connecting maps. The horizontal fibre has the required
amplitude by exactness since the shifted base term lives in degree minus one. -/
theorem obstructionTriangle_of_relative_split
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
    {F G E D P K L M R A : DerivedCategory C}
    {a : K ⟶ E} {u : E ⟶ D} {w : D ⟶ K⟦(1 : ℤ)⟧}
    {i : F ⟶ E} {s : E ⟶ P} {o : P ⟶ F⟦(1 : ℤ)⟧}
    {j : G ⟶ D} {r : D ⟶ R} {t : R ⟶ P} {p : P ⟶ G⟦(1 : ℤ)⟧}
    {φ : F ⟶ L} {ψ : G ⟶ M} {c : L ⟶ M} {d : M ⟶ R}
    {b : P ⟶ M⟦(1 : ℤ)⟧} {k : M ⟶ K⟦(1 : ℤ)⟧}
    {m : K⟦(1 : ℤ)⟧ ⟶ L⟦(1 : ℤ)⟧}
    {l : A ⟶ G} {z : K⟦(1 : ℤ)⟧ ⟶ A⟦(1 : ℤ)⟧} {ρ : A ⟶ L}
    (rel : Triangle.mk a u w ∈ distTriang _)
    (ord : Triangle.mk i s o ∈ distTriang _)
    (mix : Triangle.mk j (r ≫ t) p ∈ distTriang _)
    (curve : Triangle.mk t b (-(shiftFunctor _ (1 : ℤ)).map d) ∈ distTriang _)
    (base : Triangle.mk k m (-(shiftFunctor _ (1 : ℤ)).map c) ∈ distTriang _)
    (absT : Triangle.mk l (ψ ≫ k) z ∈ distTriang _)
    (comp : u ≫ r ≫ t = s) (edge : (DerivedCategory.homologyFunctor C (-1)).map w = 0)
    (square : φ ≫ c ≫ d = i ≫ u ≫ r) (hψ : ψ ≫ d = j ≫ r)
    (hp : p ≫ (shiftFunctor _ (1 : ℤ)).map ψ = b)
    (hρ : ρ ≫ c = l ≫ ψ) (hz : z ≫ (shiftFunctor _ (1 : ℤ)).map ρ = m)
    (hφ₀ : IsIso ((DerivedCategory.homologyFunctor C 0).map φ))
    (hρ₀ : IsIso ((DerivedCategory.homologyFunctor C 0).map ρ))
    (hP : IsZero ((DerivedCategory.homologyFunctor C (-2)).obj P))
    (hK : ∀ n : ℤ, n ≠ -1 → IsZero ((DerivedCategory.homologyFunctor C n).obj (K⟦(1 : ℤ)⟧)))
    (hF : ∀ n : ℤ, n ≠ 0 → n ≠ -1 → IsZero ((DerivedCategory.homologyFunctor C n).obj F))
    (hG : ∀ n : ℤ, n ≠ 0 → n ≠ -1 → IsZero ((DerivedCategory.homologyFunctor C n).obj G)) :
    ∃ (q : F ⟶ G) (y : K⟦(1 : ℤ)⟧ ⟶ F⟦(1 : ℤ)⟧),
      Triangle.mk q (ψ ≫ k) y ∈ distTriang _ ∧
      φ ≫ c = q ≫ ψ ∧ y ≫ (shiftFunctor _ (1 : ℤ)).map φ = m ∧ q ≫ j = i ≫ u := by
  exact obstructionTriangle_of_relative_independent rel ord mix curve base absT comp edge
    square hψ hp hρ hz hφ₀ hρ₀ hP (hK _ (by decide)) hK hF hG

end HodgeAtoms.Stack
