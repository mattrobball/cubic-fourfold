module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_projected_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.horizontal_frame
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
open Scheme.Modules
local notation "S" => Spec (CommRingCat.of ℂ)
open SemiCartesianMonoidalCategory
set_option quotPrecheck false
local notation "L" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- At one endpoint, separate the base and fibre characters and obtain
horizontal, normal and fixed arrows with the indicated fibre restrictions. -/
theorem seidelEndMarkedLifts (F W E : SmoothProjectiveComplexVariety) [ModObj (T).X W.over]
    (s : F.over ⟶ W.over) (j : W.over ⟶ E.over)
    [IsClosedImmersion s.left] [IsClosedImmersion j.left] [IsClosedImmersion (s ≫ j).left]
    (hs : Stacks.AlgebraicGeometry.RegularIdealSheaf.IsH1RegularImmersion s.left)
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition W F s Wt V)
    (π : E.over ⟶ L) (n : Fin 2)
    (sq : IsPullback j.left W.structureMap π.left (scalingActionEndpoint (B := S) n).left)
    (u : E.over ⟶ E.over) (t : 𝟙_ (Over S) ⟶ (T).X) (b : ℂˣ) (k : ℤ) :
    letI : ModObj (T).X L := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    let z := (scalingActionEndpoint (B := S) n).left
    let a := (toUnit L ≫ ClosedPointAction.pointsEquiv.symm b) • (𝟙 L)
    let v := (toUnit W.over ≫ t) • (𝟙 W.over)
    let x := b.val ^ (if n = 0 then (1 : ℤ) else -1)
    let w := fun d : ℤ => (ClosedPointAction.pointsEquiv t).val ^ d
    let σ := fun y : ℂ => F.structureMap.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv y)
    x ≠ 1 → (∀ j : Wt, w j.val ≠ 1) → w k ≠ x →
    u.left ≫ π.left = π.left ≫ a.left → j.left ≫ u.left = v.left ≫ j.left →
    ∀ caW : s.left ≫ v.left = s.left,
    letI : W.scheme.Over S := ⟨W.structureMap⟩
    letI : E.scheme.Over S := ⟨E.structureMap⟩
    letI : F.scheme.Over S := ⟨F.structureMap⟩
    letI : (L).left.Over S := ⟨(L).hom⟩
    letI : v.left.IsOver S := ⟨v.w⟩
    letI : u.left.IsOver S := ⟨u.w⟩
    letI : j.left.IsOver S := ⟨j.w⟩
    letI : s.left.IsOver S := ⟨s.w⟩
    letI : π.left.IsOver S := ⟨π.w⟩
    let zW := conormalToPullbackDifferentialsMap F.scheme W.scheme W.structureMap s.left
    ∀ (K : F.scheme.Modules) (l : K ⟶ s.left.conormal.obj),
      l ≫ zW ≫ pointedCotangentMap _ _ v.left caW = globalSectionsSmul K (σ (w k)) ≫ l ≫ zW →
    let i := (s ≫ j).left
    let R := pointedCotangentMap s.left i j.left rfl
    let M := (pullback i).obj (E.scheme.relativeDifferentials ℂ)
    ∃ (caE : i ≫ u.left = i) (hi : i ≫ π.left = F.structureMap ≫ z)
      (e : 𝟙_ F.scheme.Modules ≅ (pullback (F.structureMap ≫ z)).obj ((L).left.relativeDifferentials ℂ))
      (m : K ⟶ M) (p : F.scheme.relativeDifferentials ℂ ⟶ M),
      let d := pointedCotangentMap i i u.left caE
      let h := e.hom ≫ pointedCotangentMap _ _ π.left hi
      h ≫ d = globalSectionsSmul _ (σ x) ≫ h ∧ h ≫ R = 0 ∧
      m ≫ d = globalSectionsSmul _ (σ (w k)) ≫ m ∧ m ≫ R = l ≫ zW ∧
      p ≫ d = p ∧ p ≫ R ≫ cotangentMap ℂ s.left = 𝟙 _ := by
  let : ModObj (T).X L := projectiveLineChartAction (k := ℂ) (index := Fin 1)
  intro z a v x w σ hx hw hk ha caJ caW
  let : W.scheme.Over S := ⟨W.structureMap⟩
  let : E.scheme.Over S := ⟨E.structureMap⟩
  let : F.scheme.Over S := ⟨F.structureMap⟩
  let : (L).left.Over S := ⟨(L).hom⟩
  let : v.left.IsOver S := ⟨v.w⟩
  let : u.left.IsOver S := ⟨u.w⟩
  let : j.left.IsOver S := ⟨j.w⟩
  let : s.left.IsOver S := ⟨s.w⟩
  let : π.left.IsOver S := ⟨π.w⟩
  let : a.left.IsOver S := ⟨a.w⟩
  intro zW K l hl i R M
  have hunit (c d : ℂ) (h : c ≠ d) : IsUnit (σ c - σ d) := by
    unfold σ
    rw [← map_sub, ← map_sub]
    exact ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)).map _).map _
  have hone : σ 1 = 1 := by simp only [σ, map_one]
  have hi : i ≫ π.left = F.structureMap ≫ z := by
    change (s.left ≫ j.left) ≫ π.left = _
    rw [Category.assoc, sq.w, ← Category.assoc, show s.left ≫ W.structureMap = F.structureMap from s.w]
  have caE : i ≫ u.left = i := by
    change (s.left ≫ j.left) ≫ u.left = _
    rw [Category.assoc, caJ, ← Category.assoc, caW]
    rfl
  obtain ⟨hz, ca, cb, ⟨e⟩, y, hy, he⟩ := seidelEndBaseCharacter n b
  rw [hy] at he
  have hB := (seidelEndFibreDifference W F s V hV t
    (caW.trans (Category.id_comp _).symm) (fun j => by
      have h := hunit _ _ (hw j)
      rw [hone] at h
      exact h)).1
  have hu := hunit _ _ hx
  rw [hone] at hu
  obtain ⟨⟨p, hp, hp'⟩, m, hm, hm'⟩ := seidelEndProjectedLifts F W E s j hs π.left z sq
    u v a.left ha ca cb _ he (caE.trans (Category.id_comp _).symm)
    (caW.trans (Category.id_comp _).symm) caJ hu hB K (σ (w k)) (hunit _ _ hk) l hl
  obtain ⟨f, hf⟩ := seidelEndBaseCotangent (scalingActionEndpoint (B := S) n) a ca cb e _ he
  have hza : z ≫ a.left = z := ca.trans (Category.id_comp _)
  have hfa : (F.structureMap ≫ z) ≫ a.left = F.structureMap ≫ z := by rw [Category.assoc, hza]
  obtain ⟨g, hg⟩ := seidelHorizontalFrame z a.left hza _ f hf F.structureMap hfa
  refine ⟨caE, hi, g, m, p, seidelHorizontalEigen i _ π.left hi u.left a.left caE hfa ha _ _ hg,
    ?_, hm', hm, hp', hp⟩
  have h0 := seidelHorizontalFibre s.left j.left π.left z F.structureMap W.structureMap
    (scalingActionEndpoint (B := S) n).w rfl s.w sq.w hi
  have hh : pointedCotangentMap i _ π.left hi ≫ R = 0 := h0
  rw [Category.assoc, hh, Limits.comp_zero]

end HodgeAtoms
