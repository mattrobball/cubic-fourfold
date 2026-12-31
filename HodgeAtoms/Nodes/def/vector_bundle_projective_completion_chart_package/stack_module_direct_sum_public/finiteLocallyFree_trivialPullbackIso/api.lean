module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.pullbackTrivialObjIso_eq_unitIso
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_trivialPullbackIso
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import all HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_trivialPullbackIso

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}


theorem finiteLocallyFree_trivialPullbackIso_id (T : Scheme.{u}) :
    finiteLocallyFree_trivialPullbackIso (𝟙 T) =
      (FiniteLocallyFreeSheaf.pullbackId T).app
        ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T)) := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  simp only [finiteLocallyFree_trivialPullbackIso, ObjectProperty.isoMk_hom, Iso.trans_hom,
    eqToIso.hom, ObjectProperty.homMk_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom,
    Scheme.Modules.pullbackObjUnitIso_id, FiniteLocallyFreeSheaf.pullbackId_app_hom_hom,
    pullbackTrivialObjIso_eq_unitIso]
  let u := InvertibleSheaf.trivialObjIsoUnit T
  let F := Scheme.Modules.pullback (𝟙 T)
  let η := (Scheme.Modules.pullbackId T).hom
  have h : F.map u.hom ≫ η.app (MonoidalCategoryStruct.tensorUnit T.Modules) =
      η.app (InvertibleSheaf.trivial T).obj ≫ u.hom := by
    simpa [F, η] using (Scheme.Modules.pullbackId T).hom.naturality u.hom
  calc
    _ = (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T)
          ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))) ≫
        (F.map u.hom ≫ η.app (MonoidalCategoryStruct.tensorUnit T.Modules))) ≫ u.inv := by
          rfl
    _ = (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T)
          ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))) ≫
        (η.app (InvertibleSheaf.trivial T).obj ≫ u.hom)) ≫ u.inv := by rw [h]
    _ = _ := by simp [η, Category.assoc]

/-- For `f : T'' ⟶ T'` followed by `g : T' ⟶ T`, pullback along the composite
`f ≫ g` (the usual composite `g ∘ f`) agrees with the successive pullback transitions. -/
theorem finiteLocallyFree_trivialPullbackIso_comp {T'' T' T : Scheme.{u}}
    (f : T'' ⟶ T') (g : T' ⟶ T) :
    finiteLocallyFree_trivialPullbackIso (f ≫ g) =
      ((FiniteLocallyFreeSheaf.pullbackComp f g).symm.app _ ≪≫
        (FiniteLocallyFreeSheaf.pullback f).mapIso
          (finiteLocallyFree_trivialPullbackIso g)) ≪≫
        finiteLocallyFree_trivialPullbackIso f := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  simp only [finiteLocallyFree_trivialPullbackIso, ObjectProperty.isoMk_hom,
    Iso.trans_hom, Iso.symm_hom, Iso.app_hom, eqToIso.hom, ObjectProperty.homMk_hom,
    FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
    ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    Functor.mapIso_hom, Functor.map_comp, eqToHom_trans_assoc, eqToHom_refl,
    eqToHom_map, eqToHom_trans, Category.assoc, Category.id_comp,
    InvertibleSheaf.toFiniteLocallyFree, ObjectProperty.ιOfLE_obj_obj]
  rw [pullbackTrivialObjIso_comp]

















/-- Underlying inverse, including the final transport into the finite locally free pullback. -/
theorem finiteLocallyFree_trivialPullbackIso_inv_hom {T' T : Scheme.{u}} (f : T' ⟶ T) :
    (finiteLocallyFree_trivialPullbackIso f).inv.hom =
      (InvertibleSheaf.pullbackTrivialObjIso f).inv ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
          ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))).symm := by
  rfl

end HodgeAtoms.Stack
