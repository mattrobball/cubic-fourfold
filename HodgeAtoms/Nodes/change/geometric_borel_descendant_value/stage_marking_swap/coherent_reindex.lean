module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.reindex_helpers

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u r

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}

variable (A : TargetPresheafAction sY 𝒢) (n : ℕ)
  (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
  (σ : Equiv.Perm (Fin n))
  (hReindex : ∀ (U : LocallyDiscrete (Over S)ᵒᵖ) (η : (markedMapSlicePseudofunctor sY n).obj U),
    P.prop U η → P.prop U ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
  {a b c : Grothendieck (𝒢 ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)}

/-- The identity comparison for combined pullback and postcomposition on
a relabelled map has the original first projection as its curve map. -/
theorem markedMapActPullId_reindex_curve (a : Grothendieck (𝒢 ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))
    (x : P.fullsubcategory.obj ⟨a.base⟩) :
    ((markedMapActPullId A n a).hom.app
      ((markedMapReindexSliceApp sY n P σ hReindex ⟨a.base⟩).obj x).obj).iso.hom.hom.curve.hom =
      Limits.pullback.fst x.obj.of.obj.curve.toBase (𝟙 a.base.unop.left) := by
  simp only [markedMapActPullId]
  erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve,
    PointedPrestableFamily.pullbackIdIso_hom_hom]
  congr 1

/-- The composition comparison for combined pullback and postcomposition on
a relabelled map has the original iterated pullback comparison as its curve map. -/
theorem markedMapActPullComp_reindex_curve (f : a ⟶ b) (g : b ⟶ c)
    (x : P.fullsubcategory.obj ⟨a.base⟩) :
    ((markedMapActPullComp A n f g).hom.app
      ((markedMapReindexSliceApp sY n P σ hReindex ⟨a.base⟩).obj x).obj).iso.hom.hom.curve.hom =
      (x.obj.of.obj.curve.pullbackCompIso f.base.unop.left g.base.unop.left).inv.hom := by
  simp only [markedMapActPullComp]
  erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
  change ((((markedMapReindexSliceApp sY n P σ hReindex ⟨a.base⟩).obj x).obj.of.obj.curve.pullbackCompIso
    f.base.unop.left g.base.unop.left).inv.hom) = _
  erw [PointedPrestableFamily.pullbackCompIso_inv_hom, PointedPrestableFamily.pullbackCompIso_inv_hom]
  congr 2

end HodgeAtoms.Stack
