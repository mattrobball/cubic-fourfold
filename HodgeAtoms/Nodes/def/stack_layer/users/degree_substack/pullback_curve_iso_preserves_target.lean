module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category
import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Once markings agree at a stage, target-map agreement also holds after refinement. -/
@[blueprint "pullback_curve_iso_preserves_target"]
theorem pullback_curve_iso_preserves_target {I : Type u} [Category.{u} I] [IsCofiltered I]
    {D : I ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    {c : Cone D} (hc : IsLimit c) (i : I)
    {S Y T₀ T₁ : Scheme.{u}} (sY : Y ⟶ S) [LocallyOfFiniteType sY]
    (s : D.obj i ⟶ S) (r₀ : T₀ ⟶ S) (r₁ : T₁ ⟶ S)
    {n : ℕ} (P₀ : PointedPrestableFamily T₀ n) (P₁ : PointedPrestableFamily T₁ n)
    (h₀ : D.obj i ⟶ T₀) (h₁ : D.obj i ⟶ T₁)
    (hs₀ : h₀ ≫ r₀ = s) (hs₁ : h₁ ≫ r₁ = s)
    (m₀ : P₀.total ⟶ Y) (m₁ : P₁.total ⟶ Y)
    (hm₀ : m₀ ≫ sY = P₀.toBase ≫ r₀) (hm₁ : m₁ ≫ sY = P₁.toBase ≫ r₁)
    (j : I) (t : j ⟶ i)
    (b : (P₀.pullback (D.map t ≫ h₀)).total ≅ (P₁.pullback (D.map t ≫ h₁)).total)
    (hb : b.hom ≫ pullback.snd _ _ = pullback.snd _ _)
    (j₁ : I) (u : j₁ ⟶ j)
    (b₁ : (P₀.pullback (D.map (u ≫ t) ≫ h₀)).total ≅
      (P₁.pullback (D.map (u ≫ t) ≫ h₁)).total)
    (hb₁ : b₁.hom ≫ pullback.snd _ _ = pullback.snd _ _)
    (hMark₁ : ∀ v, (P₀.pullback (D.map (u ≫ t) ≫ h₀)).marking v ≫ b₁.hom =
      (P₁.pullback (D.map (u ≫ t) ≫ h₁)).marking v)
    (hπ₁ :
      pullback.map P₀.toBase (c.π.app i ≫ h₀) P₀.toBase (D.map (u ≫ t) ≫ h₀)
          (𝟙 _) (c.π.app j₁) (𝟙 _) (by simp)
          (by simpa only [Category.comp_id] using (c.w_assoc (u ≫ t) h₀).symm) ≫
        b₁.hom ≫ pullback.fst _ _ =
      pullback.map P₀.toBase (c.π.app i ≫ h₀) P₀.toBase (D.map t ≫ h₀)
          (𝟙 _) (c.π.app j) (𝟙 _) (by simp)
          (by simpa only [Category.comp_id] using (c.w_assoc t h₀).symm) ≫
        b.hom ≫ pullback.fst _ _ ) :
    let Q₀ := pullback.map P₀.toBase (c.π.app i ≫ h₀) P₀.toBase (D.map t ≫ h₀)
      (𝟙 _) (c.π.app j) (𝟙 _) (by simp)
      (by simpa only [Category.comp_id] using (c.w_assoc t h₀).symm)
    Q₀ ≫ b.hom ≫ pullback.fst _ _ ≫ m₁ = pullback.fst _ _ ≫ m₀ →
    ∃ (k : I) (f : k ⟶ j)
      (e : (P₀.pullback (D.map (f ≫ t) ≫ h₀)).total ≅
        (P₁.pullback (D.map (f ≫ t) ≫ h₁)).total),
      e.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      (∀ v, (P₀.pullback (D.map (f ≫ t) ≫ h₀)).marking v ≫ e.hom =
        (P₁.pullback (D.map (f ≫ t) ≫ h₁)).marking v) ∧
      e.hom ≫ pullback.fst _ _ ≫ m₁ = pullback.fst _ _ ≫ m₀ ∧
      pullback.map P₀.toBase (c.π.app i ≫ h₀) P₀.toBase (D.map (f ≫ t) ≫ h₀)
        (𝟙 _) (c.π.app k) (𝟙 _) (by simp)
        (by simpa only [Category.comp_id] using (c.w_assoc (f ≫ t) h₀).symm) ≫
          e.hom ≫ pullback.fst _ _ =
        pullback.map P₀.toBase (c.π.app i ≫ h₀) P₀.toBase (D.map t ≫ h₀)
          (𝟙 _) (c.π.app j) (𝟙 _) (by simp)
          (by simpa only [Category.comp_id] using (c.w_assoc t h₀).symm) ≫
            b.hom ≫ pullback.fst _ _ ∧
      ∃ v : k ⟶ j₁, f = v ≫ u ∧
        ∃ l : pullback P₀.toBase (D.map (f ≫ t) ≫ h₀) ⟶
            pullback P₀.toBase (D.map (u ≫ t) ≫ h₀),
          l ≫ pullback.fst _ _ = pullback.fst _ _ ∧
          l ≫ pullback.snd _ _ = pullback.snd _ _ ≫ D.map v ∧
          e.hom ≫ pullback.fst _ _ = l ≫ b₁.hom ≫ pullback.fst _ _ := by
  intro Q₀ hlim
  let g₀ := D.map (u ≫ t) ≫ h₀
  let g₁ := D.map (u ≫ t) ≫ h₁
  let p := pullback.snd P₀.toBase g₀
  let z := D.map (u ≫ t) ≫ s
  let β : pullback P₀.toBase g₀ ⟶ pullback P₁.toBase g₁ := b₁.hom
  have hβ : β ≫ pullback.snd _ _ = p := hb₁
  let f := β ≫ pullback.fst P₁.toBase g₁ ≫ m₁
  let g := pullback.fst P₀.toBase g₀ ≫ m₀
  let Q₁ := pullback.map P₀.toBase (c.π.app i ≫ h₀) P₀.toBase g₀
    (𝟙 _) (c.π.app j₁) (𝟙 _) (by simp)
    (by simpa only [Category.comp_id] using (c.w_assoc (u ≫ t) h₀).symm)
  have hfg : Q₁ ≫ f = Q₁ ≫ g := by
    have hπ : Q₁ ≫ β ≫ pullback.fst _ _ = Q₀ ≫ b.hom ≫ pullback.fst _ _ := hπ₁
    have hs : Q₁ ≫ pullback.fst _ _ = pullback.fst _ _ := by simp [Q₁]
    have hx : Q₁ ≫ β ≫ pullback.fst _ _ ≫ m₁ = Q₀ ≫ b.hom ≫ pullback.fst _ _ ≫ m₁ :=
      (reassoc_of% hπ) m₁
    exact hx.trans (hlim.trans ((reassoc_of% hs) m₀).symm)
  -- Equalize the two arrows over the stage by descending their equality on the limit.
  have hf : f ≫ sY = p ≫ z := by
    dsimp only [f, p, z]
    rw [Category.assoc, Category.assoc, hm₁, pullback.condition_assoc,
      ← Category.assoc, hβ]
    simp only [g₁, p, Category.assoc, hs₁]
  have hg : g ≫ sY = p ≫ z := by
    dsimp only [g, p, z]
    rw [Category.assoc, hm₀, pullback.condition_assoc]
    simp only [g₀, Category.assoc, hs₀]
  let F : Over.mk p ⟶ Over.mk (pullback.snd sY z) :=
    Over.homMk (pullback.lift f p hf) (pullback.lift_snd _ _ _)
  let G : Over.mk p ⟶ Over.mk (pullback.snd sY z) :=
    Over.homMk (pullback.lift g p hg) (pullback.lift_snd _ _ _)
  have heq {U : Scheme.{u}} (w : U ⟶ D.obj j₁) :
      (Over.pullback w).map F = (Over.pullback w).map G ↔
        pullback.fst p w ≫ f = pullback.fst p w ≫ g := by
    rw [Over.pullback_map_eq_map_iff]
    change pullback.fst p w ≫ pullback.lift f p hf = pullback.fst p w ≫ pullback.lift g p hg ↔ _
    constructor
    · intro h
      simpa only [Category.assoc, pullback.lift_fst] using congrArg (· ≫ pullback.fst sY z) h
    · intro h
      apply pullback.hom_ext
      · rwa [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst]
      · simp only [Category.assoc, pullback.lift_snd]
  have hcmp : (Over.pullback (c.π.app j₁)).map F =
      (Over.pullback (c.π.app j₁)).map G := by
    apply (heq _).mpr
    let a := pullback.fst p (c.π.app j₁)
    let d := pullback.snd p (c.π.app j₁)
    have hw : a ≫ p = d ≫ c.π.app j₁ := pullback.condition
    let l := pullback.lift (a ≫ pullback.fst P₀.toBase g₀) d
      (show (a ≫ pullback.fst P₀.toBase g₀) ≫ P₀.toBase = d ≫ c.π.app i ≫ h₀ by
        rw [Category.assoc, pullback.condition, ← Category.assoc, hw, Category.assoc]
        simp only [g₀, c.w_assoc])
    have hQ : l ≫ Q₁ = a := by
      apply pullback.hom_ext
      · simp [l, Q₁]
      · simpa [l, Q₁] using hw.symm
    have H := congrArg (l ≫ ·) hfg
    exact ((reassoc_of% hQ) f).symm.trans (H.trans ((reassoc_of% hQ) g))
  have : QuasiCompact (Over.mk p).hom := inferInstanceAs (QuasiCompact (pullback.snd P₀.toBase g₀))
  have : LocallyOfFiniteType (Over.mk (pullback.snd sY z)).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd sY z))
  obtain ⟨k, v, hv⟩ := hc.exists_overPullback_map_eq_map F G hcmp
  -- Base change in the category of pointed families retains all markings at once.
  let B : P₀.pullback g₀ ≅ P₁.pullback g₁ := PointedPrestableFamily.isoMk b₁ hb₁ hMark₁
  let a₀ := D.map ((v ≫ u) ≫ t) ≫ h₀
  let a₁ := D.map ((v ≫ u) ≫ t) ≫ h₁
  obtain ⟨e, l, hl₀, hl₁, he⟩ :
      ∃ (e : P₀.pullback a₀ ≅ P₁.pullback a₁)
        (l : pullback P₀.toBase a₀ ⟶ pullback P₀.toBase g₀),
        l ≫ pullback.fst _ _ = pullback.fst _ _ ∧
        l ≫ p = pullback.snd _ _ ≫ D.map v ∧
        e.hom.hom ≫ pullback.fst _ _ = l ≫ b₁.hom ≫ pullback.fst _ _ := by
    rw [show a₀ = D.map v ≫ g₀ by simp [a₀, g₀], show a₁ = D.map v ≫ g₁ by simp [a₁, g₁]]
    refine ⟨(P₀.pullbackCompIso g₀ (D.map v)).symm ≪≫
        (PointedPrestableFamily.pullbackFunctor (D.map v)).mapIso B ≪≫
        P₁.pullbackCompIso g₁ (D.map v),
      (pullbackLeftPullbackSndIso P₀.toBase g₀ (D.map v)).inv ≫ pullback.fst _ _,
      ?_, ?_, ?_⟩
    · simp
    · simp [p]
    · erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
        PointedPrestableFamily.comp_hom, PointedPrestableFamily.comp_hom,
        PointedPrestableFamily.pullbackCompIso_inv_hom,
        PointedPrestableFamily.pullbackCompIso_hom_hom,
        PointedPrestableFamily.pullbackFunctor_map, PointedPrestableFamily.pullbackMap_hom]
      let δ : pullback P₀.toBase g₀ ⟶ pullback P₁.toBase g₁ := B.hom.hom
      have hδ : δ ≫ pullback.snd P₁.toBase g₁ = pullback.snd P₀.toBase g₀ :=
        B.hom.hom_comp_toBase
      have hδβ : δ = β := PointedPrestableFamily.isoMk_hom_hom
        (P := P₀.pullback g₀) (Q := P₁.pullback g₁) b₁ hb₁ hMark₁
      let δv := pullback.map (pullback.snd P₀.toBase g₀) (D.map v)
        (pullback.snd P₁.toBase g₁) (D.map v) δ (𝟙 _) (𝟙 _) (by simp [hδ]) (by simp)
      change ((pullbackLeftPullbackSndIso P₀.toBase g₀ (D.map v)).inv ≫ δv ≫
        (pullbackLeftPullbackSndIso P₁.toBase g₁ (D.map v)).hom) ≫
          pullback.fst P₁.toBase (D.map v ≫ g₁) =
        ((pullbackLeftPullbackSndIso P₀.toBase g₀ (D.map v)).inv ≫ pullback.fst _ _) ≫
          β ≫ pullback.fst _ _
      simp only [Category.assoc, pullbackLeftPullbackSndIso_hom_fst, δv,
        pullback.lift_fst_assoc, hδβ]
  refine ⟨k, v ≫ u, asIso e.hom.hom, e.hom.hom_comp_toBase,
    e.hom.marking_comp_hom, ?_, ?_, v, rfl, l, hl₀, hl₁, he⟩
  · have eq := congrArg (pullback.lift l (pullback.snd _ _) hl₁ ≫ ·) ((heq _).mp hv)
    have hpr := pullback.lift_fst l (pullback.snd _ _) hl₁
    have eq' : l ≫ f = l ≫ g :=
      ((reassoc_of% hpr) f).symm.trans (eq.trans ((reassoc_of% hpr) g))
    change e.hom.hom ≫ pullback.fst _ _ ≫ m₁ = _
    exact ((reassoc_of% he) m₁).trans (eq'.trans ((reassoc_of% hl₀) m₀))
  · let Qk := pullback.map P₀.toBase (c.π.app i ≫ h₀) P₀.toBase a₀
      (𝟙 _) (c.π.app k) (𝟙 _) (by simp)
      (by simpa only [Category.comp_id] using (c.w_assoc ((v ≫ u) ≫ t) h₀).symm)
    have hQk : Qk ≫ l = Q₁ := by
      apply pullback.hom_ext
      · rw [Category.assoc, hl₀]
        simp [Qk, Q₁]
      · change (Qk ≫ l) ≫ p = _
        rw [Category.assoc, hl₁]
        simp [Qk, Q₁]
    change Qk ≫ e.hom.hom ≫ pullback.fst _ _ = _
    exact (congrArg (Qk ≫ ·) he).trans
      (((reassoc_of% hQk) (β ≫ pullback.fst _ _)).trans hπ₁)

end HodgeAtoms.Stack
