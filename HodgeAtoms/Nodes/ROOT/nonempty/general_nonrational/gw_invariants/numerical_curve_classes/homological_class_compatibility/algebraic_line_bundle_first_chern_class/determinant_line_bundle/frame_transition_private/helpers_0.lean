module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import TauCeti.LinearAlgebra.ExteriorPower.Basis

public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.frame_transition.frame_matrix_existence_unique.frame_vectors_form_basis"]
theorem determinantLineBundleFrameVectorsFormBasis (Y : Scheme.{u}) (r : ℕ)
    (E : Y.Modules) (U V : Y.Opens) (f : V ⟶ U)
    (e : SheafOfModules.free (R := Y.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅ E.over U) :
    let E' : PresheafOfModulesOfCommRing.{u} Y.presheaf :=
      (Scheme.Modules.toPresheafOfModules Y).obj E
    let frameVector (k : Fin r) : E'.obj (.op V) :=
      e.hom.val.app (.op (Over.mk f))
        ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over U) (ULift.up k)).val.app
          (.op (Over.mk f))
          (1 : (Y.ringCatSheaf.over U).obj.obj (.op (Over.mk f))))
    ∃ b : Module.Basis (Fin r) (Y.presheaf.obj (.op V)) (E'.obj (.op V)),
      ∀ k, b k = frameVector k := by
  intro E' frameVector
  let R := Y.ringCatSheaf.over U
  let X : Over U := Over.mk f
  let F := SheafOfModules.evaluation R (.op X)
  let I := ULift.{u} (Fin r)
  let units : I → SheafOfModules R := fun _ => SheafOfModules.unit R
  let freeProdIso : SheafOfModules.free (R := R) I ≅ ∏ᶜ units :=
    (CategoryTheory.Limits.biproduct.isoCoproduct units).symm ≪≫
      CategoryTheory.Limits.biproduct.isoProduct units
  let evalProdIso : F.obj (∏ᶜ units) ≅ ∏ᶜ (fun i => F.obj (units i)) :=
    PreservesProduct.iso F units
  let freePiIso : F.obj (SheafOfModules.free (R := R) I) ≅
      ↧(∀ i : I, ↑(F.obj (units i))) :=
    F.mapIso freeProdIso ≪≫ evalProdIso ≪≫ ModuleCat.piIsoPi (fun i => F.obj (units i))
  let freeEquiv : ↑(F.obj (SheafOfModules.free (R := R) I)) ≃ₗ[
      R.obj.obj (.op X)] (I → R.obj.obj (.op X)) := freePiIso.toLinearEquiv
  let freeBasis : Module.Basis I (R.obj.obj (.op X))
      (↑(F.obj (SheafOfModules.free (R := R) I))) :=
    Module.Basis.ofEquivFun freeEquiv
  have hp (j : I) :
      freePiIso.hom ≫ ModuleCat.ofHom (LinearMap.proj j) =
        F.map (freeProdIso.hom ≫ Pi.π units j) := by
    simp only [freePiIso, evalProdIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
      ModuleCat.piIsoPi_hom_ker_subtype, PreservesProduct.iso_hom,
      piComparison_comp_π, Functor.map_comp]
  have h (i j : I) :
      SheafOfModules.ιFree (R := R) i ≫ freeProdIso.hom ≫ Pi.π units j =
        if i = j then 𝟙 _ else 0 := by
    change Sigma.ι units i ≫ (biproduct.isoCoproduct units).inv ≫
      (biproduct.isoProduct units).hom ≫ Pi.π units j = _
    rw [biproduct.isoCoproduct_inv, biproduct.isoProduct_hom,
      Sigma.ι_comp_desc_assoc, limit.lift_π]
    by_cases hij : i = j
    · subst hij
      change biproduct.ι units i ≫ biproduct.π units i = _
      rw [biproduct.ι_π_self]
      simp
      rfl
    · simp [hij]
  have freeBasis_ιFree (i : I) : freeBasis i =
      (SheafOfModules.ιFree (R := R) i).val.app (.op X)
        (1 : R.obj.obj (.op X)) := by
    rw [show freeBasis i = freeEquiv.symm (Pi.single i 1) by
      exact congrFun (Module.Basis.coe_ofEquivFun freeEquiv) i]
    apply freeEquiv.injective
    funext j
    have hj : (freeEquiv ((SheafOfModules.ιFree (R := R) i).val.app (.op X)
        (1 : R.obj.obj (.op X)))) j =
        (F.map (SheafOfModules.ιFree (R := R) i ≫ freeProdIso.hom ≫ Pi.π units j)).hom
          (1 : R.obj.obj (.op X)) := by
      rw [Functor.map_comp, ← hp]
      rfl
    rw [hj, h]
    split_ifs with hij
    · subst hij
      simp
      rfl
    · simp [hij]
      rfl
  let eEquiv := (F.mapIso e).toLinearEquiv
  let bI : Module.Basis I (R.obj.obj (.op X)) ((E.over U).val.obj (.op X)) :=
    freeBasis.map eEquiv
  let b : Module.Basis (Fin r) (Y.presheaf.obj (.op V)) (E'.obj (.op V)) :=
    bI.reindex Equiv.ulift
  refine ⟨b, ?_⟩
  intro k
  have h1 := Module.Basis.reindex_apply (freeBasis.map eEquiv) Equiv.ulift k
  have h2 := Module.Basis.map_apply freeBasis eEquiv (Equiv.ulift.symm k)
  rw [freeBasis_ιFree] at h2
  exact h1.trans h2







end HodgeAtoms
