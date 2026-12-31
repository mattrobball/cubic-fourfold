module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_fibre_zero.api
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_fibre_zero.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_fibre_zero.chart_etale
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.affine_line
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.pullback_etale
import HodgeAtoms.Nodes.over_tensor_is_pullback
import TauCeti.CategoryTheory.Comma.Over

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory MonoidalCategory
  CartesianMonoidalCategory
open scoped MonObj AlgebraicGeometry Polynomial
open HodgeAtoms.SeidelVarietyHelpers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "A1Over" => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])))

/-- The tangent determinant of the Seidel variety restricts on the zero fibre to
the tangent determinant of the original variety. -/
theorem SeidelVariety.fibreZero_pullback_tangentDeterminant {k : ℤ}
    {Y : SmoothProjectiveComplexVariety} [ModObj (T₁).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) (action : IsRankOneTorusAction Y) :
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
        (Y.over.left ↘ Sℂ) := inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim E.variety.over.left)
        (E.variety.over.left ↘ Sℂ) :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim E.variety.over.left) E.variety.over.hom)
    ∃ j : Y.over ⟶ E.variety.over,
      (∀ y : ComplexPoint Y.over, Point.map j y =
        E.points (seidelFibreZero k (ComplexPoint Y.over) y)) ∧
      Nonempty ((InvertibleSheaf.pullback j.left).obj
          (tangentDeterminant (R := ℂ) (X := E.variety.over.left)
            (TopologicalSpace.dim E.variety.over.left)) ≅
        tangentDeterminant (R := ℂ) (X := Y.over.left) (TopologicalSpace.dim Y.over.left)) := by
  classical
  have hA : ∀ (g : 𝟙_ (Over Sℂ) ⟶ (T₁).X) (y : ComplexPoint Y.over),
      lift g y ≫ ModObj.smul (M := (T₁).X) (X := Y.over) =
        torusPt (ULift.{0} (Fin 1)) g ⟨0⟩ • y := by
    intro g y
    rw [torusPt_apply]
    exact (action g y).symm
  obtain ⟨e, he⟩ := exists_chartIso (k := k) (Y := Y) hA 0 1 (by decide)
  refine ⟨fibreZeroSection E e, map_fibreZeroSection E e he, ?_⟩
  let Z : Over Sℂ := A1Over ⊗ Y.over
  let p : Z ⟶ Y.over := snd A1Over Y.over
  let a : Z ⟶ A1Over := fst A1Over Y.over
  let z : Y.over ⟶ Z := lift (toUnit Y.over ≫ a1Pt 0) (𝟙 Y.over)
  let f : Z ⟶ E.variety.over := chartZeroSection E e
  let d := TopologicalSpace.dim Y.over.left
  have hY : SmoothOfRelativeDimension d Y.over.hom := inferInstance
  have hY' : SmoothOfRelativeDimension d (Y.over.left ↘ Sℂ) := hY
  have hL : SmoothOfRelativeDimension 1 (A1Over).hom := affineLine_smoothOfRelativeDimension
  have hL' : SmoothOfRelativeDimension 1 ((A1Over).left ↘ Sℂ) := hL
  have hp : SmoothOfRelativeDimension 1 p.left := by
    change SmoothOfRelativeDimension 1 (Limits.pullback.snd (A1Over).hom Y.over.hom)
    infer_instance
  have hZ : SmoothOfRelativeDimension (1 + d) Z.hom := by
    rw [← Over.w p]
    exact smoothOfRelativeDimension_comp 1 d p.left Y.over.hom
  have hZ' : SmoothOfRelativeDimension (1 + d) (Z.left ↘ Sℂ) := hZ
  have ha : a.left.IsOver Sℂ := ⟨Over.w a⟩
  have hb : p.left.IsOver Sℂ := ⟨Over.w p⟩
  have hf : Etale f.left := chartZeroSection_etale E e he
  obtain ⟨ep⟩ := tangentDeterminant_of_pullback_trivial_left (R := ℂ)
    a.left p.left (isPullback_overTensor A1Over Y.over) 1 d
    (tangentDeterminant_affineLine_trivial hL')
  have hz : z.left ≫ p.left = 𝟙 Y.over.left := by
    rw [← Over.comp_left, show z ≫ p = 𝟙 Y.over from lift_snd _ _, Over.id_left]
  let L := tangentDeterminant (R := ℂ) (X := Y.over.left) d
  have hzL : Nonempty ((InvertibleSheaf.pullback (z.left ≫ p.left)).obj L ≅ L) := by
    rw [hz]
    exact ⟨(InvertibleSheaf.pullbackId _).app L⟩
  obtain ⟨ez⟩ := hzL
  have aux (n : ℕ) (hn : n = 1 + d) [SmoothOfRelativeDimension n (E.variety.over.left ↘ Sℂ)] :
      Nonempty ((InvertibleSheaf.pullback (z.left ≫ f.left)).obj
        (tangentDeterminant (R := ℂ) (X := E.variety.over.left) n) ≅ L) := by
    subst n
    obtain ⟨ef⟩ := tangentDeterminant_pullback_etale ℂ f.left (Over.w f) (1 + d)
    exact ⟨((InvertibleSheaf.pullbackComp z.left f.left).app _).symm ≪≫
      (InvertibleSheaf.pullback z.left).mapIso (ef.symm ≪≫ ep) ≪≫
      (InvertibleSheaf.pullbackComp z.left p.left).app L ≪≫ ez⟩
  have hE : SmoothOfRelativeDimension (TopologicalSpace.dim E.variety.over.left)
      (E.variety.over.left ↘ Sℂ) := inferInstanceAs
        (SmoothOfRelativeDimension (TopologicalSpace.dim E.variety.over.left) E.variety.over.hom)
  exact aux _ (E.dim_eq.trans (Nat.add_comm d 1))

end HodgeAtoms
