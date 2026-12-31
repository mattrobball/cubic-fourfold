module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Modules.FreeSheafMatrix
public import StacksFrontier.AlgebraicGeometry.Recovery27.PullbackFreeIso
import StacksFrontier.AlgebraicGeometry.Recovery27.Representable.ChartSubfunctors
import StacksFrontier.AlgebraicGeometry.SectionEpiAffine.Basic
import StacksFrontier.AlgebraicGeometry.SerreAffinenessCriterion.UnitIdealFromCover
import StacksFrontier.RingTheory.Smooth.JacobianCriterion
public import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.ResidueField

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
attribute [local implicit_reducible] Stacks.AlgebraicGeometry.Scheme.unitModule

/-- The matrix of a map of free modules of finite rank pulls back entrywise. -/
theorem freeSheafMatrix_pullback {S T : Scheme.{u}} (h : T ⟶ S) {a b : ℕ}
    (φ : F S a ⟶ F S b) :
    toMatrix ((pullbackFreeIso h a).inv ≫ (Scheme.Modules.pullback h).map φ ≫
        (pullbackFreeIso h b).hom) = (toMatrix φ).map h.appTop.hom := by
  obtain ⟨_, _⟩ := pullback_instances h
  funext i j
  have h1 : SheafOfModules.ιFree (R := T.ringCatSheaf) (ULift.up.{u} j) ≫
      (pullbackFreeIso h a).inv = (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso h).inv ≫
        (Scheme.Modules.pullback h).map (SheafOfModules.ιFree (ULift.up.{u} j)) := by
    have h0 := SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom
      h.toRingCatSheafHom (ULift.up j : ULift.{u} (Fin a))
    exact (Iso.comp_inv_eq _).mpr
      (((Iso.eq_inv_comp _).mpr h0.symm).trans (Category.assoc _ _ _).symm)
  have h2 := freeProjection_pullback h b i
  have h3 : SheafOfModules.ιFree (R := T.ringCatSheaf) (ULift.up.{u} j) ≫
      ((pullbackFreeIso h a).inv ≫ (Scheme.Modules.pullback h).map φ ≫
        (pullbackFreeIso h b).hom) ≫ Stacks.SheafOfModules.freeProjection (ULift.up.{u} i) =
      (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso h).inv ≫ (Scheme.Modules.pullback h).map
        (SheafOfModules.ιFree (ULift.up.{u} j) ≫ φ ≫
          Stacks.SheafOfModules.freeProjection (ULift.up.{u} i)) ≫
        (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso h).hom := by
    rw [Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
    rw [h2, ← Category.assoc, h1]
    simp only [Category.assoc]
  exact (congrArg unitEndValue h3).trans (unitEnd_pullback_global h _)

/-- A map from the structure sheaf is determined by its value at `1`, and every global section
is such a value. -/
theorem exists_unitHom_value {T : Scheme.{u}} (M : SheafOfModules.{u} T.ringCatSheaf)
    (s : M.val.obj (op ⊤)) :
    ∃ t : SheafOfModules.unit T.ringCatSheaf ⟶ M, (M.unitHomEquiv t).val (op ⊤) = s := by
  let σ : M.sections := PresheafOfModules.sectionsMk
    (fun U => M.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s) (by
      intro U V g
      change M.val.presheaf.map g (M.val.presheaf.map _ s) = M.val.presheaf.map _ s
      exact (ConcreteCategory.congr_hom (M.val.presheaf.map_comp _ g) s).symm)
  refine ⟨M.unitHomEquiv.symm σ, ?_⟩
  rw [Equiv.apply_symm_apply]
  change M.val.presheaf.map (𝟙 _) s = s
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- Over an affine scheme the matrix of a surjection of free modules of finite rank has a right
inverse. -/
theorem freeSheafEpi_exists_rightInverse {T : Scheme.{u}} [IsAffine T] {a b : ℕ}
    (ψ : F T a ⟶ F T b) [Epi ψ] :
    ∃ N : Matrix (Fin a) (Fin b) Γ(T, ⊤), toMatrix ψ * N = 1 := by
  have hs := Stacks.SectionEpiAffine.surjective_app_of_isAffineOpen T
    (M := F T a) (N := F T b) ψ ⊤ (isAffineOpen_top T)
  have key : ∀ j : ULift.{u} (Fin b), ∃ t : SheafOfModules.unit T.ringCatSheaf ⟶ F T a,
      t ≫ ψ = SheafOfModules.ιFree j := by
    intro j
    obtain ⟨s, hs⟩ := hs (((F T b).unitHomEquiv (SheafOfModules.ιFree j)).val (op ⊤))
    obtain ⟨t, ht⟩ := exists_unitHom_value (F T a) s
    refine ⟨t, (F T b).unitHomEquiv.injective ?_⟩
    apply PresheafOfModules.sections_ext
    intro U
    rw [← ((F T b).unitHomEquiv (t ≫ ψ)).property (homOfLE (show U.unop ≤ ⊤ from le_top)).op,
      ← ((F T b).unitHomEquiv (SheafOfModules.ιFree j)).property
        (homOfLE (show U.unop ≤ ⊤ from le_top)).op]
    congr 1
    rw [SheafOfModules.unitHomEquiv_comp_apply, ← hs, ← ht]
    rfl
  choose t ht using key
  let σ : F T b ⟶ F T a := Limits.Cofan.IsColimit.desc
    (SheafOfModules.isColimitFreeCofan (R := T.ringCatSheaf) _) t
  have hσ : σ ≫ ψ = 𝟙 _ := by
    refine Limits.Cofan.IsColimit.hom_ext
      (SheafOfModules.isColimitFreeCofan (R := T.ringCatSheaf) _) _ _ fun j => ?_
    have h1 : SheafOfModules.ιFree j ≫ σ = t j := Limits.Cofan.IsColimit.fac _ _ j
    change SheafOfModules.ιFree j ≫ σ ≫ ψ = SheafOfModules.ιFree j ≫ 𝟙 _
    rw [← Category.assoc, h1, ht, Category.comp_id]
  exact ⟨toMatrix σ, by rw [← toMatrix_comp, hσ, toMatrix_id]⟩

/-- The nonvanishing loci of the maximal minors of a surjection of free modules of finite rank
cover the scheme. -/
theorem freeSheafEpi_iSup_basicOpen_minors {X : Scheme.{u}} {a b : ℕ}
    (ψ : F X a ⟶ F X b) [Epi ψ] :
    ⨆ ι : Fin b ↪ Fin a, X.basicOpen (((toMatrix ψ).submatrix id ι).det) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  let h := X.fromSpecResidueField x
  have : IsLocalRing Γ(Spec (X.residueField x), ⊤) :=
    (Scheme.ΓSpecIso (X.residueField x)).symm.commRingCatIsoToRingEquiv.isLocalRing
  let ψ' := (pullbackFreeIso h a).inv ≫ (Scheme.Modules.pullback h).map ψ ≫
    (pullbackFreeIso h b).hom
  have : Epi ((Scheme.Modules.pullback h).map ψ) := pullback_preserves_epi h ψ inferInstance
  have : Epi ψ' := by dsimp only [ψ']; infer_instance
  obtain ⟨N, hN⟩ := freeSheafEpi_exists_rightInverse ψ'
  obtain ⟨ι, hι⟩ := Stacks.Smooth.JacobianCriterion.exists_isUnit_det_submatrix_of_mul_eq_one
    (toMatrix ψ').transpose N.transpose (by rw [← Matrix.transpose_mul, hN, Matrix.transpose_one])
  have hu : IsUnit (h.appTop.hom (((toMatrix ψ).submatrix id ι).det)) := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map,
      ← freeSheafMatrix_pullback h ψ, ← Matrix.det_transpose]
    exact hι
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨ι, ?_⟩
  have hx := Scheme.preimage_basicOpen_top h (((toMatrix ψ).submatrix id ι).det)
  have hy : IsLocalRing.closedPoint (X.residueField x) ∈
      h ⁻¹ᵁ X.basicOpen (((toMatrix ψ).submatrix id ι).det) := by
    rw [hx]
    have := (Spec (X.residueField x)).basicOpen_of_isUnit hu
    exact this.symm ▸ trivial
  have hz : h (IsLocalRing.closedPoint (X.residueField x)) = x :=
    Scheme.fromSpecResidueField_apply x _
  rw [← hz]
  exact hy

end HodgeAtoms
