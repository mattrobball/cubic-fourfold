module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic

import Mathlib.CategoryTheory.Filtered.Final
import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A limit-preserving marking condition holds after a sufficiently late transition. -/
@[blueprint "pullback_curve_iso_preserves_markings"]
theorem pullback_curve_iso_preserves_markings {I : Type u} [Category.{u} I] [IsCofiltered I]
    {D : I ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    {c : Cone D} (hc : IsLimit c) (i : I)
    {T₀ T₁ : Scheme.{u}} {n : ℕ}
    (P₀ : PointedPrestableFamily T₀ n) (P₁ : PointedPrestableFamily T₁ n)
    (h₀ : D.obj i ⟶ T₀) (h₁ : D.obj i ⟶ T₁)
    (j : I) (t : j ⟶ i)
    (b : (P₀.pullback (D.map t ≫ h₀)).total ≅ (P₁.pullback (D.map t ≫ h₁)).total)
    (hb : b.hom ≫ pullback.snd _ _ = pullback.snd _ _)
    (hMark : ∀ v, (P₀.pullback (c.π.app i ≫ h₀)).marking v ≫
      pullback.map P₀.toBase (c.π.app i ≫ h₀) P₀.toBase (D.map t ≫ h₀)
        (𝟙 _) (c.π.app j) (𝟙 _) (by simp)
        (by simpa only [Category.comp_id] using (c.w_assoc t h₀).symm) ≫
        b.hom ≫ pullback.fst _ _ = c.π.app i ≫ h₁ ≫ P₁.marking v) :
    ∃ (k : I) (f : k ⟶ j)
      (e : (P₀.pullback (D.map (f ≫ t) ≫ h₀)).total ≅
        (P₁.pullback (D.map (f ≫ t) ≫ h₁)).total),
      e.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      (∀ v, (P₀.pullback (D.map (f ≫ t) ≫ h₀)).marking v ≫ e.hom =
        (P₁.pullback (D.map (f ≫ t) ≫ h₁)).marking v) ∧
      pullback.map P₀.toBase (c.π.app i ≫ h₀) P₀.toBase (D.map (f ≫ t) ≫ h₀)
        (𝟙 _) (c.π.app k) (𝟙 _) (by simp)
        (by simpa only [Category.comp_id] using (c.w_assoc (f ≫ t) h₀).symm) ≫
          e.hom ≫ pullback.fst _ _ =
        pullback.map P₀.toBase (c.π.app i ≫ h₀) P₀.toBase (D.map t ≫ h₀)
          (𝟙 _) (c.π.app j) (𝟙 _) (by simp)
          (by simpa only [Category.comp_id] using (c.w_assoc t h₀).symm) ≫
            b.hom ≫ pullback.fst _ _ ∧
      ∃ l : pullback P₀.toBase (D.map (f ≫ t) ≫ h₀) ⟶
          pullback P₀.toBase (D.map t ≫ h₀),
        l ≫ pullback.fst _ _ = pullback.fst _ _ ∧
        l ≫ pullback.snd _ _ = pullback.snd _ _ ≫ D.map f ∧
        e.hom ≫ pullback.fst _ _ = l ≫ b.hom ≫ pullback.fst _ _ := by
  classical
  let g₀ := D.map t ≫ h₀
  let g₁ := D.map t ≫ h₁
  let p := pullback.snd P₁.toBase g₁
  let β : pullback P₀.toBase g₀ ⟶ pullback P₁.toBase g₁ := b.hom
  have hβ : β ≫ p = pullback.snd _ _ := hb
  let mark {S T : Scheme.{u}} (P : PointedPrestableFamily S n) (a : T ⟶ S) (v : Fin n) :
      T ⟶ pullback P.toBase a := (P.pullback a).marking v
  have mf {S T : Scheme.{u}} (P : PointedPrestableFamily S n) (a : T ⟶ S) (v : Fin n) :
      mark P a v ≫ pullback.fst _ _ = a ≫ P.marking v := P.pullback_marking_fst a v
  have ms {S T : Scheme.{u}} (P : PointedPrestableFamily S n) (a : T ⟶ S) (v : Fin n) :
      mark P a v ≫ pullback.snd _ _ = 𝟙 _ := P.pullback_marking_snd a v
  let x (v : Fin n) : D.obj j ⟶ pullback P₁.toBase g₁ := mark P₀ g₀ v ≫ β
  let y (v : Fin n) : D.obj j ⟶ pullback P₁.toBase g₁ := mark P₁ g₁ v
  have hx (v : Fin n) : x v ≫ p = 𝟙 _ := by
    dsimp only [x]
    rw [Category.assoc, hβ, ms]
  have hy (v : Fin n) : y v ≫ p = 𝟙 _ := P₁.pullback_marking_snd g₁ v
  let Q := pullback.map P₀.toBase (c.π.app i ≫ h₀) P₀.toBase g₀
    (𝟙 _) (c.π.app j) (𝟙 _) (by simp)
    (by simpa only [Category.comp_id] using (c.w_assoc t h₀).symm)
  have hxy (v : Fin n) : c.π.app j ≫ x v = c.π.app j ≫ y v := by
    have hm : mark P₀ (c.π.app i ≫ h₀) v ≫ Q =
        c.π.app j ≫ mark P₀ g₀ v := by
      apply pullback.hom_ext
      · simp [Q, mf, g₀]
      · simp [Q, ms]
        rw [← Category.assoc, ms, Category.id_comp]
    apply pullback.hom_ext
    · have H : mark P₀ (c.π.app i ≫ h₀) v ≫ Q ≫ β ≫
          pullback.fst _ _ = c.π.app i ≫ h₁ ≫ P₁.marking v := hMark v
      rw [← Category.assoc, hm, Category.assoc] at H
      simpa [x, y, mf, g₁] using H
    · exact (Category.assoc _ _ _).trans
        ((congrArg (c.π.app j ≫ ·) ((hx v).trans (hy v).symm)).trans (Category.assoc _ _ _).symm)
  -- Descend the equality of the two sections for each marking.
  have hstage (v : Fin n) : ∃ a : Over j, D.map a.hom ≫ x v = D.map a.hom ≫ y v := by
    let F : Over.mk (𝟙 (D.obj j)) ⟶ Over.mk p := Over.homMk (x v) (hx v)
    let G : Over.mk (𝟙 (D.obj j)) ⟶ Over.mk p := Over.homMk (y v) (hy v)
    have h : (Over.pullback (c.π.app j)).map F = (Over.pullback (c.π.app j)).map G := by
      rw [Over.pullback_map_eq_map_iff]
      change pullback.fst (𝟙 _) (c.π.app j) ≫ x v = pullback.fst (𝟙 _) (c.π.app j) ≫ y v
      have eq : pullback.fst (𝟙 _) (c.π.app j) = pullback.snd _ _ ≫ c.π.app j := by
        simpa using (pullback.condition (f := 𝟙 _) (g := c.π.app j))
      rw [eq, Category.assoc, Category.assoc, hxy]
    have : QuasiCompact (Over.mk (𝟙 (D.obj j))).hom := inferInstanceAs (QuasiCompact (𝟙 (D.obj j)))
    have : LocallyOfFiniteType (Over.mk p).hom :=
      inferInstanceAs (LocallyOfFiniteType (pullback.snd P₁.toBase g₁))
    obtain ⟨k, f, hf⟩ := hc.exists_overPullback_map_eq_map F G h
    rw [Over.pullback_map_eq_map_iff] at hf
    change pullback.fst (𝟙 _) (D.map f) ≫ x v = pullback.fst (𝟙 _) (D.map f) ≫ y v at hf
    refine ⟨Over.mk f, ?_⟩
    change D.map f ≫ x v = D.map f ≫ y v
    have h' : D.map f ≫ 𝟙 _ = 𝟙 _ ≫ D.map f := by simp
    simpa only [← Category.assoc, pullback.lift_fst] using
      congrArg (pullback.lift _ _ h' ≫ ·) hf
  -- Taking a lower bound in Over j makes all transition maps to j the same.
  choose a ha using hstage
  obtain ⟨w, hw⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image a)
  let f := w.hom
  have hstage' (v : Fin n) : D.map f ≫ x v = D.map f ≫ y v := by
    obtain ⟨m⟩ := hw (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩ : a v ∈ Finset.univ.image a)
    dsimp only [f]
    rw [← Over.w m, Functor.map_comp, Category.assoc, Category.assoc, ha v]
  let a₀ := D.map (f ≫ t) ≫ h₀
  let a₁ := D.map (f ≫ t) ≫ h₁
  obtain ⟨e, l, hl₀, hl₁, he₀, he₁⟩ :
      ∃ (e : pullback P₀.toBase a₀ ≅ pullback P₁.toBase a₁)
        (l : pullback P₀.toBase a₀ ⟶ pullback P₀.toBase g₀),
        l ≫ pullback.fst _ _ = pullback.fst _ _ ∧
        l ≫ pullback.snd _ _ = pullback.snd _ _ ≫ D.map f ∧
        e.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
        e.hom ≫ pullback.fst _ _ = l ≫ β ≫ pullback.fst _ _ := by
    rw [show a₀ = D.map f ≫ g₀ by simp [a₀, g₀], show a₁ = D.map f ≫ g₁ by simp [a₁, g₁]]
    have : IsIso β := Iso.isIso_hom b
    let q := pullback.map (pullback.snd P₀.toBase g₀) (D.map f) p (D.map f)
      β (𝟙 _) (𝟙 _) (by simp [hβ]) (by simp)
    refine ⟨(pullbackLeftPullbackSndIso P₀.toBase g₀ (D.map f)).symm ≪≫ asIso q ≪≫
        pullbackLeftPullbackSndIso P₁.toBase g₁ (D.map f),
      (pullbackLeftPullbackSndIso P₀.toBase g₀ (D.map f)).inv ≫ pullback.fst _ _, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp [q, p]
    · simp [q, p]
  refine ⟨w.left, f, e, he₀, ?_, ?_, l, hl₀, hl₁, he₁⟩
  · intro v
    change mark P₀ a₀ v ≫ e.hom = mark P₁ a₁ v
    have hm : mark P₀ a₀ v ≫ l = D.map f ≫ mark P₀ g₀ v := by
      apply pullback.hom_ext
      · rw [Category.assoc, hl₀]
        simp [mf, a₀, g₀]
      · rw [Category.assoc, hl₁]
        simp [ms]
        rw [← Category.assoc, ms, Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, he₁, ← Category.assoc, hm, Category.assoc,
        ← Category.assoc _ β, ← Category.assoc]
      change (D.map f ≫ x v) ≫ pullback.fst _ _ = _
      rw [hstage' v]
      simp [mf, y, a₁, g₁]
    · rw [Category.assoc, he₀]
      simp [ms]
  · let Qk := pullback.map P₀.toBase (c.π.app i ≫ h₀) P₀.toBase a₀
      (𝟙 _) (c.π.app w.left) (𝟙 _) (by simp)
      (by simpa only [Category.comp_id] using (c.w_assoc (f ≫ t) h₀).symm)
    have hQk : Qk ≫ l = Q := by
      apply pullback.hom_ext
      · rw [Category.assoc, hl₀]
        simp [Qk, Q]
      · rw [Category.assoc, hl₁]
        simp [Qk, Q]
    exact (congrArg (Qk ≫ ·) he₁).trans ((reassoc_of% hQk) (β ≫ pullback.fst _ _))

end HodgeAtoms.Stack
