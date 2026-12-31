module

public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.puncturedPlaneCoordinate
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.puncturedPlaneCoordinate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.puncturedPlaneCoordinate_surjective
import Mathlib.AlgebraicGeometry.Morphisms.Separated

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ev" => Scheme.ΓSpecIso (CommRingCat.of ℂ)

/-- The coordinates of a complex point of the punctured plane are not both zero. -/
theorem puncturedPlaneCoordinate_ne_zero (u : ComplexPoint puncturedPlane) :
    (fun i => puncturedPlaneCoordinate u i) ≠ 0 := by
  intro hzero
  let x : Sℂ := IsLocalRing.closedPoint ℂ
  have hmem : (u.left ≫ puncturedPlaneOpen.ι) x ∈ puncturedPlaneOpen := by
    have h := Set.mem_range_self (u.left x) (f := puncturedPlaneOpen.ι)
    rw [Scheme.Opens.range_ι] at h
    exact h
  have hmem' : (u.left ≫ puncturedPlaneOpen.ι) x ∈
      ⨆ j : ULift.{0} (Fin 2), (𝔸(ULift.{0} (Fin 2); Sℂ)).basicOpen (AffineSpace.coord Sℂ j) := hmem
  rw [TopologicalSpace.Opens.mem_iSup] at hmem'
  obtain ⟨j, hj⟩ := hmem'
  have h0 : (u.left ≫ puncturedPlaneOpen.ι).appTop (AffineSpace.coord Sℂ j) = 0 := by
    have h : (ev).hom ((u.left ≫ puncturedPlaneOpen.ι).appTop (AffineSpace.coord Sℂ j)) = 0 :=
      (puncturedPlaneCoordinate_def u j.down).symm.trans (congrFun hzero j.down)
    exact (ConcreteCategory.bijective_of_isIso (ev).hom).1 (h.trans (map_zero _).symm)
  have hpre : x ∈ (u.left ≫ puncturedPlaneOpen.ι) ⁻¹ᵁ
      ((𝔸(ULift.{0} (Fin 2); Sℂ)).basicOpen (AffineSpace.coord Sℂ j)) := hj
  rw [Scheme.preimage_basicOpen_top, h0, Scheme.basicOpen_zero] at hpre
  exact hpre

/-- The line without zero through a nonzero vector `v` is a smooth integral closed subscheme of the
punctured plane, whose complex points are the nonzero multiples of `v`. -/
theorem exists_orbit_closedImmersion (v : SeidelVector) :
    ∃ (G : Over Sℂ) (c : G ⟶ puncturedPlane), IsIntegral G.left ∧ Smooth G.hom ∧
      IsClosedImmersion c.left ∧ ∀ u : ComplexPoint puncturedPlane,
        (∃ t : ComplexPoint G, Point.map c t = u) ↔
          ∃ s : ℂˣ, ∀ i, puncturedPlaneCoordinate u i = (s : ℂ) * v.val i := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 2, v.val i ≠ 0 := by
    by_contra h
    push Not at h
    exact v.2 (funext h)
  let A₁ : Scheme.{0} := 𝔸(PUnit.{1}; Sℂ)
  let A₂ : Scheme.{0} := 𝔸(ULift.{0} (Fin 2); Sℂ)
  let p₁ : A₁ ⟶ Sℂ := 𝔸(PUnit.{1}; Sℂ) ↘ Sℂ
  let p₂ : A₂ ⟶ Sℂ := 𝔸(ULift.{0} (Fin 2); Sℂ) ↘ Sℂ
  let x : Γ(A₁, ⊤) := AffineSpace.coord Sℂ PUnit.unit
  let y (i : ULift.{0} (Fin 2)) : Γ(A₂, ⊤) := AffineSpace.coord Sℂ i
  let a : A₁ ⟶ A₂ := AffineSpace.homOfVector p₁ (fun i => p₁.appTop ((ev).inv (v.val i.down)) * x)
  let b : A₂ ⟶ A₁ := AffineSpace.homOfVector p₂
    (fun _ => p₂.appTop ((ev).inv (v.val i₀)⁻¹) * y ⟨i₀⟩)
  have ha : a ≫ p₂ = p₁ := AffineSpace.homOfVector_over _ _
  have hb : b ≫ p₁ = p₂ := AffineSpace.homOfVector_over _ _
  have hay (i) : a.appTop (y i) = p₁.appTop ((ev).inv (v.val i.down)) * x :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have hbx : b.appTop x = p₂.appTop ((ev).inv (v.val i₀)⁻¹) * y ⟨i₀⟩ :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have hconst {Z Z' : Scheme.{0}} (f : Z ⟶ Z') (q : Z' ⟶ Sℂ) (q' : Z ⟶ Sℂ) (h : f ≫ q = q')
      (s : Γ(Sℂ, ⊤)) : f.appTop (q.appTop s) = q'.appTop s := by
    subst h
    rw [Scheme.Hom.comp_appTop]
    rfl
  have hab : a ≫ b = 𝟙 A₁ := by
    refine AffineSpace.hom_ext ?_ (fun i => ?_)
    · change (a ≫ b) ≫ p₁ = 𝟙 A₁ ≫ p₁
      rw [Category.assoc, hb, ha, Category.id_comp]
    · change (a ≫ b).appTop x = (𝟙 A₁ : A₁ ⟶ A₁).appTop x
      have h1 : (a ≫ b).appTop x = a.appTop (b.appTop x) := by
        rw [Scheme.Hom.comp_appTop]
        rfl
      rw [h1, hbx, map_mul, hconst a p₂ p₁ ha, hay, ← mul_assoc, ← map_mul, ← map_mul]
      change p₁.appTop ((ev).inv ((v.val i₀)⁻¹ * v.val i₀)) * x = _
      rw [inv_mul_cancel₀ hi₀, map_one, map_one, one_mul]
      simp
  haveI : IsSeparated p₂ := inferInstanceAs (IsSeparated (𝔸(ULift.{0} (Fin 2); Sℂ) ↘ Sℂ))
  haveI : IsSeparated b := by
    haveI : IsSeparated (b ≫ p₁) := by rw [hb]; infer_instance
    exact IsSeparated.of_comp b p₁
  haveI : IsClosedImmersion (a ≫ b) := by rw [hab]; infer_instance
  haveI : IsClosedImmersion a := IsClosedImmersion.of_comp a b
  let G : Over Sℂ := Over.mk (pullback.snd puncturedPlaneOpen.ι a ≫ p₁)
  let c : G ⟶ puncturedPlane := Over.homMk (pullback.fst puncturedPlaneOpen.ι a) (by
    change pullback.fst puncturedPlaneOpen.ι a ≫ puncturedPlaneOpen.ι ≫ p₂ =
      pullback.snd puncturedPlaneOpen.ι a ≫ p₁
    rw [← Category.assoc, pullback.condition, Category.assoc, ha])
  have hpts (u : ComplexPoint puncturedPlane) :
      (∃ t : ComplexPoint G, Point.map c t = u) ↔
        ∃ s : ℂˣ, ∀ i, puncturedPlaneCoordinate u i = (s : ℂ) * v.val i := by
    constructor
    · rintro ⟨t, rfl⟩
      let t₁ : Sℂ ⟶ A₁ := t.left ≫ pullback.snd puncturedPlaneOpen.ι a
      have ht₁ : t₁ ≫ p₁ = 𝟙 Sℂ := (Category.assoc _ _ _).trans t.w
      have hu : (Point.map c t).left ≫ puncturedPlaneOpen.ι = t₁ ≫ a := by
        change (t.left ≫ pullback.fst puncturedPlaneOpen.ι a) ≫ puncturedPlaneOpen.ι =
          (t.left ≫ pullback.snd puncturedPlaneOpen.ι a) ≫ a
        rw [Category.assoc, pullback.condition, Category.assoc]
      let s : ℂ := (ev).hom (t₁.appTop x)
      have hs (i : Fin 2) : puncturedPlaneCoordinate (Point.map c t) i = s * v.val i := by
        rw [puncturedPlaneCoordinate_def, hu]
        have h1 : (t₁ ≫ a).appTop (y ⟨i⟩) = t₁.appTop (a.appTop (y ⟨i⟩)) := by
          rw [Scheme.Hom.comp_appTop]
          rfl
        change (ev).hom ((t₁ ≫ a).appTop (y ⟨i⟩)) = s * v.val i
        rw [h1, hay, map_mul, hconst t₁ p₁ (𝟙 Sℂ) ht₁, map_mul, mul_comm]
        congr 1
        simp
      have hs0 : s ≠ 0 := by
        intro h
        apply puncturedPlaneCoordinate_ne_zero (Point.map c t)
        funext i
        rw [hs, h, zero_mul]
        rfl
      exact ⟨Units.mk0 s hs0, hs⟩
    · rintro ⟨s, hs⟩
      let t₁ : Sℂ ⟶ A₁ := AffineSpace.homOfVector (𝟙 Sℂ) (fun _ => (ev).inv (s : ℂ))
      have ht₁ : t₁ ≫ p₁ = 𝟙 Sℂ := AffineSpace.homOfVector_over _ _
      have ht₁x : t₁.appTop x = (ev).inv (s : ℂ) := AffineSpace.homOfVector_appTop_coord _ _ _
      have hu : u.left ≫ puncturedPlaneOpen.ι = t₁ ≫ a := by
        refine AffineSpace.hom_ext ?_ (fun i => ?_)
        · change (u.left ≫ puncturedPlaneOpen.ι) ≫ p₂ = (t₁ ≫ a) ≫ p₂
          erw [Category.assoc, Category.assoc, ha, ht₁]
          exact u.w
        · change (u.left ≫ puncturedPlaneOpen.ι).appTop (y i) = (t₁ ≫ a).appTop (y i)
          have h1 : (t₁ ≫ a).appTop (y i) = t₁.appTop (a.appTop (y i)) := by
            rw [Scheme.Hom.comp_appTop]
            rfl
          apply (ConcreteCategory.bijective_of_isIso (ev).hom).1
          refine (puncturedPlaneCoordinate_def u i.down).symm.trans ?_
          rw [hs, h1, hay, map_mul, hconst t₁ p₁ (𝟙 Sℂ) ht₁, ht₁x, map_mul, mul_comm]
          congr 1 <;> simp
      let t : ComplexPoint G := Over.homMk (pullback.lift u.left t₁ hu) (by
        change pullback.lift u.left t₁ hu ≫ pullback.snd puncturedPlaneOpen.ι a ≫ p₁ = 𝟙 Sℂ
        erw [← Category.assoc, pullback.lift_snd, ht₁])
      refine ⟨t, Over.OverMorphism.ext ?_⟩
      exact pullback.lift_fst _ _ _
  haveI : IsClosedImmersion (pullback.fst puncturedPlaneOpen.ι a) := inferInstance
  haveI : Smooth p₁ := inferInstanceAs (Smooth (𝔸(PUnit.{1}; Sℂ) ↘ Sℂ))
  haveI : IsIntegral A₁ := inferInstanceAs (IsIntegral 𝔸(PUnit.{1}; Sℂ))
  refine ⟨G, c, ?_, inferInstanceAs (Smooth (pullback.snd puncturedPlaneOpen.ι a ≫ p₁)),
    inferInstanceAs (IsClosedImmersion (pullback.fst puncturedPlaneOpen.ι a)), hpts⟩
  obtain ⟨u, hu⟩ := puncturedPlaneCoordinate_surjective v
  obtain ⟨t, -⟩ := (hpts u).mpr ⟨1, fun i => by rw [← hu i, Units.val_one, one_mul]⟩
  haveI : Nonempty (pullback puncturedPlaneOpen.ι a : Scheme.{0}) :=
    ⟨t.left (IsLocalRing.closedPoint ℂ)⟩
  exact isIntegral_of_isOpenImmersion (X := pullback puncturedPlaneOpen.ι a) (pullback.snd puncturedPlaneOpen.ι a)

end HodgeAtoms
