module
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.FiniteOrderBiproducts
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.plane_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_fibre_cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_translation
public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open SemiCartesianMonoidalCategory AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

attribute [local instance] pointVarietyAction
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "P" => puncturedPlane

variable {k : ℤ} {Y : SmoothProjectiveComplexVariety} [MulAction ℂˣ (ComplexPoint Y.over)]
open Scheme.Modules Stacks.AlgebraicGeometry.Scheme.Hom


set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "U" => 𝟙_ (S).Modules
attribute [local instance high] SubMulAction.mulAction

/-- A fibre functional with a compensating coefficient extends along the
constant section. Its marked values are computed by the fibre inclusions. -/
theorem seidelVerticalFunctional (E : SeidelVariety k Y) (E₀ : SeidelVariety k pointVariety)
    (f : E.variety.over ⟶ E₀.variety.over)
    (hf : ∀ v y, Point.map f (E.points (seidelMk k v y)) =
        E₀.points (seidelMk k v pointVarietyPoint))
    (p : ComplexPoint Y.over) (c : P₁ ⟶ E.variety.over)
    (hc : ∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
        E.points (seidelMk k v p)) :
    let B := (pullback p.left).obj (relativeDifferentials Y.over.hom)
    ∀ {J : Type} [Fintype J] (ι : J → (U ⟶ B)) (q : J → (B ⟶ U)),
      (∑ j, q j ≫ ι j = 𝟙 _) →
    ∀ (φ : B ⟶ U) (r : Γ((P).left, ⊤)),
    (∀ (u v : ComplexPoint P) (s : ℂˣ) (_ : puncturedPlaneVector v = s • puncturedPlaneVector u),
      ∃ (t : Y.over ⟶ Y.over) (_ : ∀ y : ComplexPoint Y.over, Point.map t y = (s ^ k : ℂˣ) • y)
        (ht : p.left ≫ t.left = p.left),
        pointedRelativeDifferential p.left p.left t.left Y.over.hom Y.over.hom (𝟙 S)
          (t.w.trans (Category.comp_id _).symm) ht ≫ φ ≫ globalSectionsSmul U (u.left.appTop r) =
          φ ≫ globalSectionsSmul U (v.left.appTop r)) →
    ∃ y : (pullback c.left).obj (relativeDifferentials f.left) ⟶ 𝟙_ (P₁).left.Modules,
      ∀ (u : ComplexPoint P) (x : ComplexPoint P₁)
        (_ : vectorToComplexPoint (n := 1) (puncturedPlaneVector u).val
          (puncturedPlaneVector u).property = x)
        (j : Y.over ⟶ E.variety.over)
        (_ : ∀ z : ComplexPoint Y.over, Point.map j z = E.points (seidelMk k (puncturedPlaneVector u) z)),
        ∃ (i : S ⟶ E₀.variety.scheme) (hi : j.left ≫ f.left = Y.over.hom ≫ i)
          (hd : p.left ≫ j.left = x.left ≫ c.left),
        (pullback x.left).map y ≫ (pullbackObjUnitIso x.left).hom =
          ((pullbackComp x.left c.left).app (relativeDifferentials f.left)).hom ≫
            pointedRelativeDifferential p.left _ j.left Y.over.hom f.left i hi hd ≫
              φ ≫ globalSectionsSmul U (u.left.appTop r) := by
  intro B J _ ι q hq φ r hr
  obtain ⟨π, e, hπ, he⟩ := seidelFibreCotangentComparison E E₀ f hf p c hc
  have h (u : ComplexPoint P) (b : S ⟶ E.variety.scheme) (hu : u.left ≫ π.left ≫ c.left = b)
      (hp : u.left ≫ (P).hom ≫ p.left = p.left)
      (j : Y.over ⟶ E.variety.over)
      (hj : ∀ z : ComplexPoint Y.over, Point.map j z = E.points (seidelMk k (puncturedPlaneVector u) z)) :
      ∃ (i : S ⟶ E₀.variety.scheme) (hi : j.left ≫ f.left = Y.over.hom ≫ i)
        (hd : p.left ≫ j.left = b), (pointedFrameValue e u.left hu hp).hom =
          pointedRelativeDifferential p.left b j.left _ _ i hi hd := by
    obtain ⟨i, hi, hd, _, eq⟩ := he u _ hj b hu
    refine ⟨i, hi, hd, ?_⟩
    rw [← cancel_epi ((pullbackComp u.left (π.left ≫ c.left) ≪≫ pullbackCongr hu).app _).hom,
      pointedFrameValue_hom]
    simpa only [Iso.app_hom, Iso.trans_hom, NatTrans.comp_app, Category.assoc] using eq
  have hcf : ∀ v : SeidelVector, Point.map (c ≫ f)
      (vectorToComplexPoint (n := 1) v.val v.property) =
      E₀.points (seidelMk k v pointVarietyPoint) := by
    intro v
    change Point.map f (Point.map c _) = _
    rw [hc,hf]
  have hqc := isQuasicoherent_relativeDifferentials f.left
  refine (seidelPlaneFunctional E₀ (c ≫ f) hcf π hπ c.left p.left _ _ e ι q hq φ r ?_).elim ?_
  · intro u v s hs b hu hv hp hp'
    obtain ⟨m, hm, htrans⟩ := seidelFibreTranslation E
    obtain ⟨t, ht, hpt, hφ⟩ := hr u v s hs
    obtain ⟨i, hi, hd, eu⟩ := h u b hu hp _ (hm _)
    obtain ⟨j, hj, hd', ev⟩ := h v b hv hp' _ (hm _)
    have heq : t ≫ m (puncturedPlaneVector v) = m (puncturedPlaneVector u) := by
      rw [hs]
      exact htrans _ s t ht
    have H := pointedRelativeDifferential_comp p.left p.left b t.left _ _ Y.over.hom Y.over.hom
      f.left (𝟙 S) j i (t.w.trans (Category.comp_id _).symm) hj hi hpt hd' hd
      (congrArg Over.Hom.left heq)
    rw [eu, ev, ← H, Category.assoc, hφ]
  · intro y hy
    refine ⟨y, ?_⟩
    intro u x hx j hj
    have hu : u.left ≫ π.left = x.left := congrArg Over.Hom.left ((hπ u).trans hx)
    have xu : u.left ≫ π.left ≫ c.left = x.left ≫ c.left := by rw [← Category.assoc, hu]
    have pu : u.left ≫ (P).hom ≫ p.left = p.left := by rw [← Category.assoc, u.w]; exact Category.id_comp _
    obtain ⟨i, hi, hd, eq⟩ := h u _ xu pu j hj
    refine ⟨i, hi, hd, (hy u x.left hu xu pu).trans ?_⟩
    rw [eq]

end HodgeAtoms
