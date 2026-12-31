module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_cotangent_frame
import StacksFrontier.AlgebraicGeometry.Variety.RationalPointsHomExt
import Mathlib.Analysis.Complex.Polynomial.Basic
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
/-- The pullback of the vertical cotangent to the plane of nonzero vectors
is the constant cotangent fibre. At each vector it is identified by the
differential of the corresponding fibre inclusion. -/
theorem seidelFibreCotangentComparison (E : SeidelVariety k Y) (E₀ : SeidelVariety k pointVariety)
    (f : E.variety.over ⟶ E₀.variety.over)
    (hf : ∀ v y, Point.map f (E.points (seidelMk k v y)) =
        E₀.points (seidelMk k v pointVarietyPoint))
    (p : ComplexPoint Y.over) (c : P₁ ⟶ E.variety.over)
    (hc : ∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
        E.points (seidelMk k v p)) :
    ∃ (π : P ⟶ P₁)
      (e : (pullback (π.left ≫ c.left)).obj (relativeDifferentials f.left) ≅
        (pullback ((P).hom ≫ p.left)).obj (relativeDifferentials Y.over.hom)),
      (∀ u : ComplexPoint P, u ≫ π = vectorToComplexPoint (n := 1)
        (puncturedPlaneVector u).val (puncturedPlaneVector u).property) ∧
      ∀ (u : ComplexPoint P) (m : Y.over ⟶ E.variety.over)
        (_ : ∀ y : ComplexPoint Y.over, Point.map m y =
          E.points (seidelMk k (puncturedPlaneVector u) y))
        (b : S ⟶ E.variety.scheme) (hb : u.left ≫ π.left ≫ c.left = b),
        ∃ (i : S ⟶ E₀.variety.scheme) (hm : m.left ≫ f.left = Y.over.hom ≫ i)
          (hd : p.left ≫ m.left = b) (hu : u.left ≫ (P).hom ≫ p.left = p.left),
        (pullback u.left).map e.hom ≫
          (pullbackComp u.left ((P).hom ≫ p.left)).hom.app _ ≫ (pullbackCongr hu).hom.app _ =
        (pullbackComp u.left (π.left ≫ c.left)).hom.app _ ≫ (pullbackCongr hb).hom.app _ ≫
          pointedRelativeDifferential p.left b m.left Y.over.hom f.left i hm hd := by
  obtain ⟨π, r, hπ, hsq, hσ⟩ := seidelPlaneSectionComparison E E₀ f hf p c hc
  let σ := lift (𝟙 P) (toUnit P ≫ p)
  have hl : IsPullback (snd P Y.over).left (fst P Y.over).left Y.over.hom (P).hom :=
    (IsPullback.of_hasPullback (P).hom Y.over.hom).flip
  have hy : σ.left ≫ E.quotient.left = π.left ≫ c.left :=
    congrArg Over.Hom.left hσ
  have hz : σ.left ≫ (snd P Y.over).left = (P).hom ≫ p.left := by
    have he : σ ≫ snd P Y.over = toUnit P ≫ p := lift_snd _ _
    have hu : (toUnit P).left = (P).hom := by
      simpa using (Over.w (toUnit P))
    exact (congrArg Over.Hom.left he).trans (congrArg (· ≫ p.left) hu)
  obtain ⟨e, he⟩ := cotangentFrameOfSpan (U := S) σ.left _ _ _ _ _ _ _ _ _ hsq hl hy hz
  refine ⟨π, e, hπ, ?_⟩
  intro u m hm b hb
  let s := lift (toUnit Y.over ≫ u) (𝟙 Y.over)
  have hu : u.left ≫ (P).hom ≫ p.left = p.left := by
    rw [← Category.assoc, u.w]
    exact Category.id_comp _
  have hs : s.left ≫ (fst P Y.over).left = Y.over.hom ≫ u.left := by
    have he : s ≫ fst P Y.over = toUnit Y.over ≫ u := lift_fst _ _
    have h : (toUnit Y.over).left = Y.over.hom := by simpa using Over.w (toUnit Y.over)
    exact (congrArg Over.Hom.left he).trans (congrArg (· ≫ u.left) h)
  have hsl : s.left ≫ (snd P Y.over).left = 𝟙 _ :=
    congrArg Over.Hom.left (show s ≫ snd P Y.over = 𝟙 _ from lift_snd _ _)
  have hsu (y : ComplexPoint Y.over) : y ≫ s = lift u y := by
    have h : y ≫ toUnit Y.over = 𝟙 _ := toUnit_unique _ _
    unfold s
    rw [comp_lift, ← Category.assoc, h, Category.id_comp, Category.comp_id]
  have hcs : p.left ≫ s.left = u.left ≫ σ.left := by
    have h : u ≫ toUnit P = 𝟙 _ := toUnit_unique _ _
    apply congrArg Over.Hom.left (show p ≫ s = u ≫ σ from ?_)
    rw [hsu, comp_lift, Category.comp_id, ← Category.assoc, h, Category.id_comp]
  have hsf : s.left ≫ E.quotient.left = m.left := by
    apply congrArg Over.Hom.left (show s ≫ E.quotient = m from ?_)
    have : IsReduced Y.over.left := inferInstanceAs (IsReduced Y.scheme)
    apply Stacks.Varieties.overHom_ext_of_points
    intro y
    rw [← Category.assoc, hsu, E.lift_quotient]
    exact (hm y).symm
  have hmf : m.left ≫ f.left = Y.over.hom ≫ u.left ≫ r.left := by
    rw [← hsf, Category.assoc, hsq.w, ← Category.assoc, hs, Category.assoc]
  have hd : p.left ≫ m.left = b := by
    rw [← hsf, ← Category.assoc, hcs, Category.assoc, hy, hb]
  exact ⟨_, hmf, hd, hu, he u.left _ b p.left rfl hb hu s.left u.left hs hsl hcs
    m.left _ hmf hsf hd⟩

end HodgeAtoms
