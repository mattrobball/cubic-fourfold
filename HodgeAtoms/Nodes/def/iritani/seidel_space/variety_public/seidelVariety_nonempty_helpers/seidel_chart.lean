module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_points
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
  MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AlgebraicGeometry Polynomial

namespace HodgeAtoms.SeidelVarietyHelpers

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "A1Over" => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])))

/-- The complex point of the affine line with a given coordinate. -/
def a1Pt (a : ℂ) : 𝟙_ (Over Sℂ) ⟶ A1Over :=
  a1Of (𝟙_ (Over Sℂ)) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv a)

theorem a1Coord_a1Pt (a : ℂ) : a1Coord (a1Pt a) = a := by
  have h : a1Coord (𝟙 (𝟙_ (Over Sℂ)) ≫ a1Pt a) = a := by
    rw [a1Coord_comp, a1Pt, a1Fun_a1Of]
    rw [ptEval_apply]
    exact (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.apply_symm_apply a
  rwa [Category.id_comp] at h

variable {k : ℤ} {Y : SmoothProjectiveComplexVariety} [ModObj (T₁).X Y.over]
  (G : SeidelGluedData k Y)

/-- The first chart of the glued variety, over `ℂ`. -/
def inlO : A1Over ⊗ Y.over ⟶ G.gluedOver :=
  Over.homMk (G.inl ≫ eqToHom G.gluedOver_left.symm) (by
    rw [Category.assoc, ← G.pi_over, ← Category.assoc, ← G.isPullback_0.w, Category.assoc,
      TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι_over]
    rfl)

/-- The second chart of the glued variety, over `ℂ`. -/
def inrO : A1Over ⊗ Y.over ⟶ G.gluedOver :=
  Over.homMk (G.inr ≫ eqToHom G.gluedOver_left.symm) (by
    rw [Category.assoc, ← G.pi_over, ← Category.assoc, ← G.isPullback_1.w, Category.assoc,
      TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι_over]
    rfl)

theorem isOpenImmersion_inlO : IsOpenImmersion (inlO G).left := by
  have := G.isOpen_inl
  change IsOpenImmersion (G.inl ≫ eqToHom G.gluedOver_left.symm)
  infer_instance

theorem isOpenImmersion_inrO : IsOpenImmersion (inrO G).left := by
  have := G.isOpen_inr
  change IsOpenImmersion (G.inr ≫ eqToHom G.gluedOver_left.symm)
  infer_instance

theorem range_inlO_union_inrO :
    Set.range (inlO G).left ∪ Set.range (inrO G).left = Set.univ := by
  have key : ∀ (E : Scheme.{0}) (h : G.glued = E) (x : E),
      x ∈ Set.range (G.inl ≫ eqToHom h) ∪ Set.range (G.inr ≫ eqToHom h) := by
    intro E h x
    subst h
    rw [eqToHom_refl, Category.comp_id, Category.comp_id, G.range_inl_union_inr]
    trivial
  exact Set.eq_univ_of_forall fun x => key _ G.gluedOver_left.symm x

theorem glue_condition : G.k0 ≫ inlO G = G.k1 ≫ inrO G := by
  apply Over.OverMorphism.ext
  change G.k0.left ≫ G.inl ≫ eqToHom _ = G.k1.left ≫ G.inr ≫ eqToHom _
  rw [← Category.assoc, G.isPullback_glue.w, Category.assoc]

/-- The point of the first chart with line coordinate `a` over `y`. -/
def ptInl (a : ℂ) (y : ComplexPoint Y.over) : 𝟙_ (Over Sℂ) ⟶ G.gluedOver :=
  lift (a1Pt a) y ≫ inlO G

/-- The point of the second chart with line coordinate `b` over `y`. -/
def ptInr (b : ℂ) (y : ComplexPoint Y.over) : 𝟙_ (Over Sℂ) ⟶ G.gluedOver :=
  lift (a1Pt b) y ≫ inrO G

theorem lift_a1Pt_inlO (a : ℂ) (y : ComplexPoint Y.over) :
    lift (a1Pt a) y ≫ inlO G = ptInl G a y := by
  rfl

theorem lift_a1Pt_inrO (a : ℂ) (y : ComplexPoint Y.over) :
    lift (a1Pt a) y ≫ inrO G = ptInr G a y := by
  rfl

theorem exists_factor_point {A E : Over Sℂ} (f : A ⟶ E) [IsOpenImmersion f.left]
    (e : 𝟙_ (Over Sℂ) ⟶ E) (z : Sℂ) (h : (e.left : Sℂ ⟶ E.left) z ∈ Set.range f.left) :
    ∃ p : 𝟙_ (Over Sℂ) ⟶ A, p ≫ f = e := by
  have hsub : Subsingleton ((𝟙_ (Over Sℂ)).left : Scheme.{0}) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have hr : Set.range (e.left : Sℂ ⟶ E.left) ⊆ Set.range f.left := by
    rintro _ ⟨w, rfl⟩
    rwa [Subsingleton.elim w z]
  let p : Sℂ ⟶ A.left := IsOpenImmersion.lift f.left e.left hr
  have hp : p ≫ f.left = e.left := IsOpenImmersion.lift_fac _ _ _
  have hw : p ≫ A.hom = 𝟙 Sℂ := by
    have hf : f.left ≫ E.hom = A.hom := Over.w f
    rw [← hf, ← Category.assoc, hp]
    exact Over.w e
  exact ⟨Over.homMk p hw, Over.OverMorphism.ext hp⟩

theorem exists_pt (e : 𝟙_ (Over Sℂ) ⟶ G.gluedOver) :
    (∃ a y, e = ptInl G a y) ∨ (∃ b y, e = ptInr G b y) := by
  have hdec : ∀ p : 𝟙_ (Over Sℂ) ⟶ A1Over ⊗ Y.over,
      p = lift (a1Pt (a1Coord (p ≫ fst _ _))) (p ≫ snd _ _) := by
    intro p
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst]
      exact a1_point_ext (a1Coord_a1Pt _).symm
    · rw [lift_snd]
  have hne : Nonempty (Sℂ : Scheme.{0}) := inferInstanceAs (Nonempty (PrimeSpectrum ℂ))
  obtain ⟨z⟩ := hne
  have hx : (e.left : Sℂ ⟶ G.gluedOver.left) z ∈
      Set.range (inlO G).left ∪ Set.range (inrO G).left := by
    rw [range_inlO_union_inrO]
    trivial
  rcases hx with hx | hx
  · have := isOpenImmersion_inlO G
    obtain ⟨p, hp⟩ := exists_factor_point (inlO G) e z hx
    exact Or.inl ⟨_, _, hp.symm.trans (congrArg (· ≫ inlO G) (hdec p))⟩
  · have := isOpenImmersion_inrO G
    obtain ⟨p, hp⟩ := exists_factor_point (inrO G) e z hx
    exact Or.inr ⟨_, _, hp.symm.trans (congrArg (· ≫ inrO G) (hdec p))⟩

theorem lift_a1Pt_injective {a a' : ℂ} {y y' : ComplexPoint Y.over}
    (h : lift (a1Pt a) y = (lift (a1Pt a') y' : 𝟙_ (Over Sℂ) ⟶ A1Over ⊗ Y.over)) :
    a = a' ∧ y = y' := by
  have h1 := congrArg (fun f => a1Coord (f ≫ fst _ _)) h
  have h2 := congrArg (· ≫ snd _ _) h
  simp only [lift_fst, a1Coord_a1Pt] at h1
  simp only [lift_snd] at h2
  exact ⟨h1, h2⟩

theorem ptInl_injective {a a' : ℂ} {y y' : ComplexPoint Y.over}
    (h : ptInl G a y = ptInl G a' y') : a = a' ∧ y = y' := by
  have := isOpenImmersion_inlO G
  have : Mono (inlO G) := Over.mono_of_mono_left _
  exact lift_a1Pt_injective ((cancel_mono (inlO G)).mp h)

theorem ptInr_injective {a a' : ℂ} {y y' : ComplexPoint Y.over}
    (h : ptInr G a y = ptInr G a' y') : a = a' ∧ y = y' := by
  have := isOpenImmersion_inrO G
  have : Mono (inrO G) := Over.mono_of_mono_left _
  exact lift_a1Pt_injective ((cancel_mono (inrO G)).mp h)

variable [MulAction ℂˣ (ComplexPoint Y.over)]

/-- The two charts identify the point `(s, y)` with `(s⁻¹, s ^ (-k) • y)`. -/
theorem ptInl_eq_ptInr_iff
    (hA : ∀ (g : 𝟙_ (Over Sℂ) ⟶ (T₁).X) (y : ComplexPoint Y.over),
      lift g y ≫ ModObj.smul (M := (T₁).X) (X := Y.over) =
        torusPt (ULift.{0} (Fin 1)) g ⟨0⟩ • y)
    (a b : ℂ) (y y' : ComplexPoint Y.over) :
    ptInl G a y = ptInr G b y' ↔
      ∃ s : ℂˣ, a = s ∧ b = (s⁻¹ : ℂˣ) ∧ y' = s ^ (-k) • y := by
  have hz : ∀ z : 𝟙_ (Over Sℂ) ⟶ (T₁).X ⊗ Y.over,
      z ≫ G.k0 = lift (a1Pt (torusPt (ULift.{0} (Fin 1)) (z ≫ fst _ _) ⟨0⟩ : ℂˣ)) (z ≫ snd _ _) ∧
      z ≫ G.k1 = lift (a1Pt ((torusPt (ULift.{0} (Fin 1)) (z ≫ fst _ _) ⟨0⟩)⁻¹ : ℂˣ))
        (torusPt (ULift.{0} (Fin 1)) (z ≫ fst _ _) ⟨0⟩ ^ (-k) • (z ≫ snd _ _ : ComplexPoint Y.over)) := by
    intro z
    constructor
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [lift_fst, Category.assoc, G.k0_fst, ← Category.assoc]
        refine a1_point_ext ?_
        rw [a1Coord_jT, a1Coord_a1Pt]
      · rw [lift_snd, Category.assoc, G.k0_snd]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [lift_fst, Category.assoc, G.k1_fst, ← Category.assoc, ← Category.assoc]
        refine a1_point_ext ?_
        rw [a1Coord_jT, a1Coord_a1Pt, torusPt_powEnd, zpow_neg_one]
      · rw [lift_snd, Category.assoc, G.k1_snd, ← Category.assoc]
        have h1 : z ≫ ((TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) (-k)).hom.hom ▷ Y.over) =
            lift ((z ≫ fst _ _) ≫ (TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) (-k)).hom.hom)
              (z ≫ snd _ _) := by
          refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
          · rw [lift_fst, Category.assoc, whiskerRight_fst, Category.assoc]
          · rw [lift_snd, Category.assoc, whiskerRight_snd]
        rw [h1, hA, torusPt_powEnd]
  constructor
  · intro h
    have h0 : (lift (a1Pt a) y : 𝟙_ (Over Sℂ) ⟶ A1Over ⊗ Y.over).left ≫ G.inl =
        (lift (a1Pt b) y' : 𝟙_ (Over Sℂ) ⟶ A1Over ⊗ Y.over).left ≫ G.inr := by
      have h' := congrArg Over.Hom.left h
      apply (cancel_mono (eqToHom G.gluedOver_left.symm)).mp
      rw [Category.assoc, Category.assoc]
      exact h'
    let z0 := G.isPullback_glue.lift _ _ h0
    have hz0 : z0 ≫ G.k0.left = (lift (a1Pt a) y : 𝟙_ (Over Sℂ) ⟶ A1Over ⊗ Y.over).left :=
      G.isPullback_glue.lift_fst _ _ _
    have hz1 : z0 ≫ G.k1.left = (lift (a1Pt b) y' : 𝟙_ (Over Sℂ) ⟶ A1Over ⊗ Y.over).left :=
      G.isPullback_glue.lift_snd _ _ _
    have hzw : z0 ≫ ((T₁).X ⊗ Y.over).hom = 𝟙 Sℂ := by
      have hk : G.k0.left ≫ (A1Over ⊗ Y.over).hom = ((T₁).X ⊗ Y.over).hom := Over.w G.k0
      rw [← hk, ← Category.assoc, hz0]
      exact Over.w (lift (a1Pt a) y : 𝟙_ (Over Sℂ) ⟶ A1Over ⊗ Y.over)
    let z : 𝟙_ (Over Sℂ) ⟶ (T₁).X ⊗ Y.over := Over.homMk z0 hzw
    have e0 : z ≫ G.k0 = lift (a1Pt a) y := Over.OverMorphism.ext hz0
    have e1 : z ≫ G.k1 = lift (a1Pt b) y' := Over.OverMorphism.ext hz1
    obtain ⟨ha, hy⟩ := lift_a1Pt_injective ((hz z).1.symm.trans e0)
    obtain ⟨hb, hy'⟩ := lift_a1Pt_injective ((hz z).2.symm.trans e1)
    exact ⟨_, ha.symm, hb.symm, by rw [← hy', ← hy]⟩
  · rintro ⟨s, rfl, rfl, rfl⟩
    let z : 𝟙_ (Over Sℂ) ⟶ (T₁).X ⊗ Y.over :=
      lift ((torusPt (ULift.{0} (Fin 1))).symm fun _ => s) y
    have hs : torusPt (ULift.{0} (Fin 1)) (z ≫ fst _ _) ⟨0⟩ = s := by
      rw [lift_fst, MulEquiv.apply_symm_apply]
    have hy : z ≫ snd _ _ = y := lift_snd _ _
    have e0 := (hz z).1
    have e1 := (hz z).2
    rw [hs, hy] at e0 e1
    change lift (a1Pt s) y ≫ inlO G = lift (a1Pt ((s⁻¹ : ℂˣ) : ℂ)) (s ^ (-k) • y) ≫ inrO G
    rw [← e0, ← e1, Category.assoc, Category.assoc, glue_condition]

end HodgeAtoms.SeidelVarietyHelpers
