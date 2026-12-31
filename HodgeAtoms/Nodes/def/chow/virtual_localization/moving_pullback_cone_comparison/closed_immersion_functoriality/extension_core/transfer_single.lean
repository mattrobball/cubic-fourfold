module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_transfer
public section
open CategoryTheory Limits CochainComplex DerivedCategory HomologicalComplex
namespace HodgeAtoms
variable {B B' : Type*} [Category* B] [Category* B'] [Abelian B] [Abelian B']
    (F : B ⥤ B') [F.Additive] {K L : CochainComplex B ℤ}
theorem coneSpecialization_transferSingle (f : K ⟶ L) {P : B} (g : L.X (-1) ⟶ P)
    (hg : ∀ i, (ComplexShape.up ℤ).Rel i (-1) → L.d i (-1) ≫ g = 0)
    (w : f ≫ mkHomToSingle g hg = 0) :
    let R := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let e := singleMapHomologicalComplex F (ComplexShape.up ℤ) (-1)
    ∃ (h : ∀ i, (ComplexShape.up ℤ).Rel i (-1) → (R.obj L).d i (-1) ≫ F.map g = 0)
      (w' : R.map f ≫ mkHomToSingle (F.map g) h = 0),
      R.map (mappingCone.descShortComplex (ShortComplex.mk f (mkHomToSingle g hg) w)) ≫
        e.hom.app P = (mappingCone.mapHomologicalComplexIso f F).hom ≫
          mappingCone.descShortComplex (ShortComplex.mk (R.map f) (mkHomToSingle (F.map g) h) w') := by
  intro R e
  have h : ∀ i, (ComplexShape.up ℤ).Rel i (-1) → (R.obj L).d i (-1) ≫ F.map g = 0 := by
    intro i hi
    change F.map _ ≫ _ = _
    rw [← F.map_comp,hg i hi,F.map_zero]
  have he : R.map (mkHomToSingle g hg) ≫ e.hom.app P = mkHomToSingle (F.map g) h := by
    ext n
    by_cases hn : n = -1
    · subst n
      simp [e,R,singleMapHomologicalComplex,mkHomToSingle_f,singleObjXSelf,singleObjXIsoOfEq]
      exact congrArg (fun z : F.obj P ⟶ F.obj P => F.map g ≫ z) (F.map_id P)
    · exact (isZero_single_obj_X (ComplexShape.up ℤ) (-1) (F.obj P) n hn).eq_of_tgt _ _
  have w' : R.map f ≫ mkHomToSingle (F.map g) h = 0 := by
    rw [← he, ← Category.assoc, ← R.map_comp,w,R.map_zero,zero_comp]
  refine ⟨h,w',?_⟩
  rw [coneSpecialization_transferDesc F f _ w,Category.assoc]
  apply congrArg (_ ≫ ·)
  ext n
  apply mappingCone.ext_from _ (n+1) n rfl
  · simp [R,mappingCone.descShortComplex]
  · simpa [R,mappingCone.descShortComplex] using
      congr_hom he n

end HodgeAtoms
