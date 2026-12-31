module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.UnitTuple
import Mathlib.AlgebraicGeometry.Gluing

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.ProjectiveSpaceModuli
open Opposite
namespace HodgeAtoms

/-- Shear a morphism to projective space by the functions `c`: on coordinates it sends
`b i` to `b i + c i * b j`, and it is the identity wherever all `c i` pull back to `0`. -/
@[blueprint "HodgeAtoms.qrrProjectiveShear"]
theorem qrrProjectiveShear {m : ℕ} (j : Fin (m + 1)) {X : Scheme.{0}}
    (g : X ⟶ Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{0} m)
    (c : Fin (m + 1) → X.presheaf.obj (op ⊤)) (hc : c j = 0) :
    ∃ g' : X ⟶ Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{0} m,
      (∀ (T : Scheme.{0}) (p : T ⟶ X) (b : Fin (m + 1) → T.presheaf.obj (op ⊤))
        (hb : Ideal.span (Set.range b) = ⊤), p ≫ g = homOfCoords b hb →
        ∃ h, p ≫ g' = homOfCoords (fun i => b i + p.appTop (c i) * b j) h) ∧
      ∀ (T : Scheme.{0}) (p : T ⟶ X), (∀ i, p.appTop (c i) = 0) → p ≫ g' = p ≫ g := by
  -- The sheared tuple still spans the unit ideal: the `j` entry is unchanged and
  -- every old entry is a combination of the new ones.
  have shear_span : ∀ {T : Scheme.{0}} (b : Fin (m + 1) → T.presheaf.obj (op ⊤))
      (hb : Ideal.span (Set.range b) = ⊤) (d : Fin (m + 1) → T.presheaf.obj (op ⊤))
      (hd : d j = 0), Ideal.span (Set.range (fun i => b i + d i * b j)) = ⊤ := by
    intro T b hb d hd
    have hj : (fun i => b i + d i * b j) j = b j := by simp [hd]
    have hsub : Set.range b ⊆
        Ideal.span (Set.range (fun i => b i + d i * b j)) := by
      rintro _ ⟨i, rfl⟩
      have hmem : (fun i => b i + d i * b j) i ∈
          Ideal.span (Set.range (fun i => b i + d i * b j)) :=
        Ideal.subset_span ⟨i, rfl⟩
      have hmemj : (fun i => b i + d i * b j) j ∈
          Ideal.span (Set.range (fun i => b i + d i * b j)) :=
        Ideal.subset_span ⟨j, rfl⟩
      rw [hj] at hmemj
      have heq : b i = (b i + d i * b j) - d i * b j := by ring
      rw [heq]
      exact Ideal.sub_mem _ hmem (Ideal.mul_mem_left _ (d i) hmemj)
    have hle : Ideal.span (Set.range b) ≤
        Ideal.span (Set.range (fun i => b i + d i * b j)) :=
      Ideal.span_le.mpr hsub
    exact eq_top_iff.mpr (hb.symm.le.trans hle)
  -- Pullback of global sections along a composite, elementwise.
  have appTop_comp_apply : ∀ {T₁ T₂ T₃ : Scheme.{0}} (f : T₁ ⟶ T₂) (g₂ : T₂ ⟶ T₃)
      (a : T₃.presheaf.obj (op ⊤)), (f ≫ g₂).appTop a = f.appTop (g₂.appTop a) :=
    fun f g₂ a => rfl
  -- Pulling a shear back along a morphism shears the pulled-back tuple by pulled-back `d`.
  have pull_shear : ∀ {T₁ T₂ : Scheme.{0}} (f : T₁ ⟶ T₂)
      (b : Fin (m + 1) → T₂.presheaf.obj (op ⊤))
      (hb : Ideal.span (Set.range b) = ⊤) (d : Fin (m + 1) → T₂.presheaf.obj (op ⊤))
      (hd : d j = 0),
      f ≫ homOfCoords (fun i => b i + d i * b j) (shear_span b hb d hd) =
        homOfCoords (fun i => f.appTop (b i) + f.appTop (d i) * f.appTop (b j))
          (shear_span _ (span_range_appTop_comp f b hb) _
            (by rw [hd, map_zero])) := by
    intro T₁ T₂ f b hb d hd
    rw [comp_homOfCoords]
    congr 1
    funext i
    simp [map_add, map_mul]
  -- Shearing commutes with multiplying the whole tuple by a unit.
  have shear_unit : ∀ {T : Scheme.{0}} (b₁ b₂ : Fin (m + 1) → T.presheaf.obj (op ⊤))
      (d₁ d₂ : Fin (m + 1) → T.presheaf.obj (op ⊤))
      (h₁ : Ideal.span (Set.range (fun i => b₁ i + d₁ i * b₁ j)) = ⊤)
      (h₂ : Ideal.span (Set.range (fun i => b₂ i + d₂ i * b₂ j)) = ⊤)
      (hd : d₁ = d₂) (u : (↑(T.presheaf.obj (op ⊤)))ˣ) (hu : ∀ i, b₂ i = u * b₁ i),
      homOfCoords (fun i => b₁ i + d₁ i * b₁ j) h₁ =
        homOfCoords (fun i => b₂ i + d₂ i * b₂ j) h₂ := by
    intro T b₁ b₂ d₁ d₂ h₁ h₂ hd u hu
    subst hd
    rw [homOfCoords_eq_iff]
    exact ⟨u, fun i => by rw [hu i, hu j]; ring⟩
  -- Local coordinate data for `g` near every point.
  choose W hWmem _hWaff b hb hgb using
    fun x : X => exists_isAffineOpen_comp_eq_homOfCoords g x
  let 𝒰 : X.OpenCover := {
    I₀ := X, X i := (W i), f i := (W i).ι,
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun x ↦ ⟨x, by simpa using hWmem x⟩, inferInstance⟩ }
  have h𝒰f : ∀ x, 𝒰.f x = (W x).ι := fun x => rfl
  -- The local shears.
  let gs : ∀ x, 𝒰.X x ⟶ Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{0} m :=
    fun x => homOfCoords (fun i => b x i + (W x).ι.appTop (c i) * b x j)
      (shear_span _ (hb x) _ (by rw [hc, map_zero]))
  have gs_eq : ∀ x, gs x = homOfCoords (fun i => b x i + (W x).ι.appTop (c i) * b x j)
      (shear_span _ (hb x) _ (by rw [hc, map_zero])) := fun x => rfl
  -- The local shears agree on overlaps: both pull back to shears of tuples that
  -- differ by a unit, with the same pulled-back coefficients.
  have hover : ∀ x y, pullback.fst (𝒰.f x) (𝒰.f y) ≫ gs x =
      pullback.snd _ _ ≫ gs y := by
    intro x y
    show pullback.fst ((W x).ι) ((W y).ι) ≫ gs x = pullback.snd _ _ ≫ gs y
    rw [gs_eq x, gs_eq y,
      pull_shear (pullback.fst ((W x).ι) ((W y).ι)) (b x) (hb x)
        (fun i => (W x).ι.appTop (c i)) (by simp [hc]),
      pull_shear (pullback.snd ((W x).ι) ((W y).ι)) (b y) (hb y)
        (fun i => (W y).ι.appTop (c i)) (by simp [hc])]
    have hunit : homOfCoords
        (fun i => (pullback.fst ((W x).ι) ((W y).ι)).appTop (b x i))
        (span_range_appTop_comp _ _ (hb x)) =
        homOfCoords
        (fun i => (pullback.snd ((W x).ι) ((W y).ι)).appTop (b y i))
        (span_range_appTop_comp _ _ (hb y)) := by
      rw [← comp_homOfCoords (pullback.fst ((W x).ι) ((W y).ι)) (b x) (hb x),
        ← comp_homOfCoords (pullback.snd ((W x).ι) ((W y).ι)) (b y) (hb y),
        ← hgb x, ← hgb y,
        ← Category.assoc (pullback.fst ((W x).ι) ((W y).ι)),
        ← Category.assoc (pullback.snd ((W x).ι) ((W y).ι)), pullback.condition]
    obtain ⟨u, hu⟩ := (homOfCoords_eq_iff _ _ _ _).mp hunit
    have hcoef : (fun i => (pullback.fst ((W x).ι) ((W y).ι)).appTop
          ((W x).ι.appTop (c i))) =
        (fun i => (pullback.snd ((W x).ι) ((W y).ι)).appTop
          ((W y).ι.appTop (c i))) := by
      funext i
      rw [← appTop_comp_apply, ← appTop_comp_apply, pullback.condition]
    exact shear_unit _ _ _ _ _ _ hcoef u hu
  let g' := 𝒰.glueMorphisms gs hover
  have hg' : ∀ x, (W x).ι ≫ g' = gs x := fun x => 𝒰.ι_glueMorphisms gs hover x
  refine ⟨g', ?_, ?_⟩
  · intro T p bT hbT hp
    refine ⟨shear_span bT hbT (fun i => p.appTop (c i)) (by simp [hc]), ?_⟩
    apply Scheme.Cover.hom_ext (𝒰.pullback₁ p)
    intro x
    obtain ⟨x, hx⟩ : ∃ y : ↥X, y = x := ⟨x, rfl⟩
    subst hx
    have hcond : (𝒰.pullback₁ p).f x ≫ p =
        pullback.snd p ((W x).ι) ≫ (W x).ι :=
      pullback.condition (f := p) (g := (W x).ι)
    have hL : (𝒰.pullback₁ p).f x ≫ (p ≫ g') =
        pullback.snd p ((W x).ι) ≫ gs x :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g') hcond).trans
          ((Category.assoc _ _ _).trans (congrArg _ (hg' x))))
    rw [hL, gs_eq x,
      pull_shear (pullback.snd p ((W x).ι)) (b x) (hb x)
        (fun i => (W x).ι.appTop (c i)) (by simp [hc]),
      pull_shear ((𝒰.pullback₁ p).f x) bT hbT (fun i => p.appTop (c i))
        (by simp [hc])]
    have hunit : homOfCoords
        (fun i => (pullback.snd p ((W x).ι)).appTop (b x i))
        (span_range_appTop_comp _ _ (hb x)) =
        homOfCoords
        (fun i => ((𝒰.pullback₁ p).f x).appTop (bT i))
        (span_range_appTop_comp _ _ hbT) :=
      (comp_homOfCoords _ _ _).symm.trans
        ((congrArg _ (hgb x).symm).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ g) hcond.symm).trans
              ((Category.assoc _ _ _).trans
                ((congrArg _ hp).trans (comp_homOfCoords _ _ _))))))
    obtain ⟨u, hu⟩ := (homOfCoords_eq_iff _ _ _ _).mp hunit
    have hcoef : (fun i => (pullback.snd p ((W x).ι)).appTop
          ((W x).ι.appTop (c i))) =
        (fun i => ((𝒰.pullback₁ p).f x).appTop (p.appTop (c i))) := by
      funext i
      show (pullback.snd p ((W x).ι)).appTop ((W x).ι.appTop (c i)) =
        (pullback.fst p ((W x).ι)).appTop (p.appTop (c i))
      rw [← appTop_comp_apply, ← appTop_comp_apply, pullback.condition]
    exact shear_unit _ _ _ _ _ _ hcoef u hu
  · intro T p hp0
    apply Scheme.Cover.hom_ext (𝒰.pullback₁ p)
    intro x
    obtain ⟨x, hx⟩ : ∃ y : ↥X, y = x := ⟨x, rfl⟩
    subst hx
    have hcond : (𝒰.pullback₁ p).f x ≫ p =
        pullback.snd p ((W x).ι) ≫ (W x).ι :=
      pullback.condition (f := p) (g := (W x).ι)
    have hL : (𝒰.pullback₁ p).f x ≫ (p ≫ g') =
        pullback.snd p ((W x).ι) ≫ gs x :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g') hcond).trans
          ((Category.assoc _ _ _).trans (congrArg _ (hg' x))))
    have hR : (𝒰.pullback₁ p).f x ≫ (p ≫ g) =
        homOfCoords (fun i => (pullback.snd p ((W x).ι)).appTop (b x i))
          (span_range_appTop_comp _ _ (hb x)) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g) hcond).trans
          ((Category.assoc _ _ _).trans
            ((congrArg _ (hgb x)).trans (comp_homOfCoords _ _ _))))
    rw [hL, gs_eq x,
      pull_shear (pullback.snd p ((W x).ι)) (b x) (hb x)
        (fun i => (W x).ι.appTop (c i)) (by simp [hc]), hR]
    congr 1
    funext i
    have hci : (pullback.snd p ((W x).ι)).appTop ((W x).ι.appTop (c i)) = 0 := by
      rw [← appTop_comp_apply, ← pullback.condition, appTop_comp_apply, hp0 i,
        map_zero]
    rw [hci, zero_mul, add_zero]
end HodgeAtoms
end
