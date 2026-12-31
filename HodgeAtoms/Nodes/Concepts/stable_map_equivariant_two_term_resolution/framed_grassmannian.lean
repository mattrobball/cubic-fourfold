module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Recovery27.GrassmannianScheme
public import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffine
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.framed_minors
public import StacksFrontier.AlgebraicGeometry.Modules.FreeSheafMatrix
public import Mathlib.AlgebraicGeometry.AffineScheme
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffineLocal
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffineStability
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffineQuasiFinite
import StacksFrontier.AlgebraicGeometry.DerivedQCoh.OpenLift.ScalarTorsionSupport

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open Stacks.AlgebraicGeometry.Grassmannian Stacks.FreeSheafMatrix
namespace HodgeAtoms
universe u

attribute [local instance 10000] CategoryTheory.CategoryStruct.toQuiver
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
attribute [local implicit_reducible] CategoryTheory.Functor.sheafPushforwardContinuous
attribute [local implicit_reducible] SheafOfModules.unit PresheafOfModules.unit
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules.Hom
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules.pullback

/-- A quasi-affine map that factors through a monomorphism has quasi-affine first factor. -/
theorem quasiAffineHom_of_comp_mono {U C G : Scheme.{u}} (g : U ⟶ C) (c : C ⟶ G) [Mono c]
    (h : Stacks.AlgebraicGeometry.IsQuasiAffineHom (g ≫ c)) :
    Stacks.AlgebraicGeometry.IsQuasiAffineHom g := by
  have sq : IsPullback (𝟙 U) g (g ≫ c) c :=
    ⟨⟨by simp⟩, ⟨Limits.PullbackCone.IsLimit.mk _ (fun s => s.fst) (fun s => Category.comp_id _)
      (fun s => by rw [← cancel_mono c, Category.assoc]; exact s.condition)
      (fun s m h1 _ => by simpa using h1)⟩⟩
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := (@Stacks.AlgebraicGeometry.IsQuasiAffineHom : MorphismProperty Scheme.{u})) sq h

/-- Where the minor of the coordinates `ι` is invertible, the map to the Grassmannian lifts to
an affine scheme mapping monomorphically to the Grassmannian. -/
theorem exists_affine_mono_of_isIso_minor {U : Scheme.{u}} {k n : ℕ}
    (ι : Fin (n - k) ↪ Fin n) (f : U ⟶ scheme.{u} k n) (q : QuotientPresentation U k n)
    (hq : (functorData.{u} k n).objEquiv U ((schemeRepresentableBy k n).homEquiv f) = ⟦q⟧)
    (h : Epi (coordinateSubmap U k n ι ≫ q.map)) :
    ∃ (C : Scheme.{u}) (_ : IsAffine C) (g : U ⟶ C) (c : C ⟶ scheme.{u} k n) (_ : Mono c),
      g ≫ c = f := by
  let r := schemeRepresentableBy.{u} k n
  let c : coordinateChartScheme.{u} ι ⟶ scheme.{u} k n :=
    r.homEquiv.symm (coordinateChartPointsEquiv _ k n ι (𝟙 _)).val
  have hc : ∀ {T : Scheme.{u}} (g : T ⟶ coordinateChartScheme.{u} ι),
      r.homEquiv (g ≫ c) = (coordinateChartPointsEquiv T k n ι g).val := by
    intro T g
    have h1 := coordinateChartPointsEquiv_naturality g k n ι (𝟙 _)
    rw [Category.comp_id] at h1
    rw [r.homEquiv_comp, Equiv.apply_symm_apply, h1]
    rfl
  have hm : Mono c := ⟨fun a b hab => (coordinateChartPointsEquiv _ k n ι).injective
    (Subtype.ext ((hc a).symm.trans ((congrArg r.homEquiv hab).trans (hc b))))⟩
  let p : (coordinateChartSubfunctor.{u} k n ι).obj (op U) :=
    ⟨r.homEquiv f, (coordinateChartCondition_iff_epi k n ι U _ q hq).mpr h⟩
  refine ⟨_, inferInstance, (coordinateChartPointsEquiv U k n ι).symm p, c, hm, ?_⟩
  apply r.homEquiv.injective
  rw [hc, Equiv.apply_symm_apply]

/-- The restriction of a framed quotient to the open set where the minor of the coordinates `ι`
is invertible is surjective on those coordinates. -/
theorem epi_coordinates_of_isUnit_minor {X U : Scheme.{u}} (j : U ⟶ X) {k n : ℕ}
    (ι : Fin (n - k) ↪ Fin n) (q : QuotientPresentation X k n) (q' : QuotientPresentation U k n)
    (hq' : q.IsPullback j q')
    (e : q.target ≅ F X (n - k))
    (h : IsUnit (j.appTop.hom ((toMatrix (q.map ≫ e.hom)).submatrix id ι).det)) :
    Epi (coordinateSubmap U k n ι ≫ q'.map) := by
  obtain ⟨e', he'⟩ := hq'
  let φ : F X (n - k) ⟶ F X (n - k) := coordinateSubmap X k n ι ≫ q.map ≫ e.hom
  have hφ : toMatrix φ = (toMatrix (q.map ≫ e.hom)).submatrix id ι := by
    dsimp only [φ]
    rw [toMatrix_comp]
    have h1 := toMatrix_freeMap (X := X) (fun i : Fin (n - k) => ι i)
    have h2 : toMatrix (coordinateSubmap X k n ι) = _ := h1
    rw [h2]
    funext i l
    simp [Matrix.mul_apply]
  have h1 : IsIso ((pullbackFreeIso j (n - k)).inv ≫ (Scheme.Modules.pullback j).map φ ≫
      (pullbackFreeIso j (n - k)).hom) := by
    rw [isIso_iff_isUnit_det, freeSheafMatrix_pullback, hφ, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    exact h
  have h2 : IsIso ((Scheme.Modules.pullback j).map φ) := by
    have h3 : (Scheme.Modules.pullback j).map φ = (pullbackFreeIso j (n - k)).hom ≫
        ((pullbackFreeIso j (n - k)).inv ≫ (Scheme.Modules.pullback j).map φ ≫
          (pullbackFreeIso j (n - k)).hom) ≫ (pullbackFreeIso j (n - k)).inv := by simp
    rw [h3]
    infer_instance
  have h4 : coordinateSubmap U k n ι ≫ q'.map = (pullbackFreeIso j (n - k)).inv ≫
      (Scheme.Modules.pullback j).map φ ≫ (Scheme.Modules.pullback j).map e.inv ≫ e'.hom := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← coordinateSubmap_pullback_naturality,
      Category.assoc, ← he', ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    simp [φ]
  rw [h4]
  infer_instance

/-- A scheme with a quasi-affine map to a Grassmannian along which the universal quotient is
free is quasi-affine. -/
theorem quasiAffineOfFramedGrassmannian {X : Scheme.{u}} {k n : ℕ}
    (f : X ⟶ scheme.{u} k n) (hf : Stacks.AlgebraicGeometry.IsQuasiAffineHom f)
    (q : QuotientPresentation X k n)
    (hq : (functorData.{u} k n).objEquiv X ((schemeRepresentableBy k n).homEquiv f) = ⟦q⟧)
    (e : q.target ≅ SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin (n - k)))) :
    X.IsQuasiAffine := by
  have := q.map_epi
  have : Epi (q.map ≫ e.hom) := epi_comp _ _
  refine Stacks.AlgebraicGeometry.Scheme.IsQuasiAffine.of_isOpenCover_basicOpen X
    (fun ι : Fin (n - k) ↪ Fin n => ((toMatrix (q.map ≫ e.hom)).submatrix id ι).det)
    (freeSheafEpi_iSup_basicOpen_minors (q.map ≫ e.hom)) fun ι => ?_
  let j := (X.basicOpen ((toMatrix (q.map ≫ e.hom)).submatrix id ι).det).ι
  obtain ⟨q', hq', hp⟩ := (functorData.{u} k n).map_isPullback j q
  have hx : (functorData.{u} k n).objEquiv _ ((schemeRepresentableBy k n).homEquiv (j ≫ f)) =
      ⟦q'⟧ := by
    rw [((functorData.{u} k n).objEquiv X).symm_apply_eq.mpr hq.symm] at hq'
    exact (congrArg _ ((schemeRepresentableBy k n).homEquiv_comp j f)).trans hq'
  obtain ⟨C, _, g, c, _, hg⟩ := exists_affine_mono_of_isIso_minor ι (j ≫ f) q' hx
    (epi_coordinates_of_isUnit_minor j ι q q' hp e
      (Stacks.DerivedQCoh.isUnit_ι_appTop_basicOpen _))
  have hj : Stacks.AlgebraicGeometry.IsQuasiAffineHom j :=
    Stacks.AlgebraicGeometry.isQuasiAffineHom_of_isAffineHom j
  have hjf : Stacks.AlgebraicGeometry.IsQuasiAffineHom (j ≫ f) :=
    MorphismProperty.comp_mem
      (@Stacks.AlgebraicGeometry.IsQuasiAffineHom : MorphismProperty Scheme.{u}) j f hj hf
  have := quasiAffineHom_of_comp_mono g c (hg ▸ hjf)
  exact Stacks.AlgebraicGeometry.Scheme.IsQuasiAffine.of_isQuasiAffineHom g

end HodgeAtoms
