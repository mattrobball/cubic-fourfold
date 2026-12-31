module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.smoothSingle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.derived_homology_lift_iso_natural

public section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace HodgeAtoms.Stack.CotangentLocal

universe u
set_option backward.isDefEq.respectTransparency false

/-- The comparison from an exact pullback and the comparison given by pulling
back a normalized augmentation have the same effect on degree zero. -/
theorem smoothDegreeZero_homology
    {𝒜 ℬ : Type (u + 2)} [Category.{u + 1} 𝒜] [Category.{u + 1} ℬ]
    [Abelian 𝒜] [Abelian ℬ]
    [HasDerivedCategory.{u + 1} 𝒜] [HasDerivedCategory.{u + 1} ℬ]
    (F : 𝒜 ⥤ ℬ) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (D : DerivedCategory 𝒜 ⥤ DerivedCategory ℬ)
    (lift : F.mapDerivedCategory ⟶ D) [IsIso lift]
    (θPre : ∀ M : CochainComplex 𝒜 ℤ,
      (DerivedCategory.homologyFunctor ℬ 0).obj (D.obj (DerivedCategory.Q.obj M)) ≅
        F.obj (M.homology 0))
    (hθPre_eq : ∀ M : CochainComplex 𝒜 ℤ,
      (θPre M).hom =
        (DerivedCategory.homologyFunctor ℬ 0).map (inv (lift.app (DerivedCategory.Q.obj M))) ≫
          (DerivedCategory.homologyFunctor ℬ 0).map (F.mapDerivedCategoryFactors.hom.app M) ≫
          (DerivedCategory.homologyFunctorFactors ℬ 0).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
          ((M.sc 0).mapHomologyIso F).hom)
    (α : DerivedCategory.Q ⋙ D ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (hα : ∀ C, α.app C = inv (lift.app (DerivedCategory.Q.obj C)) ≫ F.mapDerivedCategoryFactors.hom.app C)
    (K : DerivedCategory 𝒜)
    (d : K ⟶ (DerivedCategory.singleFunctor 𝒜 0).obj ((DerivedCategory.homologyFunctor 𝒜 0).obj K))
    (hd : (DerivedCategory.homologyFunctor 𝒜 0).map d ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso 𝒜 0).hom.app _ = 𝟙 _) :
    let C := DerivedCategory.Q.objPreimage K
    let k := DerivedCategory.Q.objObjPreimageIso K
    let θK : (DerivedCategory.homologyFunctor ℬ 0).obj (D.obj K) ≅
        F.obj ((DerivedCategory.homologyFunctor 𝒜 0).obj K) :=
      ((DerivedCategory.homologyFunctor ℬ 0).mapIso (D.mapIso k)).symm ≪≫ θPre C ≪≫
        F.mapIso (((DerivedCategory.homologyFunctorFactors 𝒜 0).app C).symm ≪≫
          (DerivedCategory.homologyFunctor 𝒜 0).mapIso k)
    (DerivedCategory.homologyFunctor ℬ 0).map
        (D.map d ≫ derivedSingleCochainComparison F D α 0 _) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso ℬ 0).hom.app _ = θK.hom := by
  intro C k θK
  let θRaw (M : CochainComplex 𝒜 ℤ) :
      (DerivedCategory.homologyFunctor ℬ 0).obj (D.obj (DerivedCategory.Q.obj M)) ≅
        F.obj ((DerivedCategory.homologyFunctor 𝒜 0).obj (DerivedCategory.Q.obj M)) :=
    θPre M ≪≫ F.mapIso ((DerivedCategory.homologyFunctorFactors 𝒜 0).app M).symm
  have hθRaw_eq (M : CochainComplex 𝒜 ℤ) :
      (θRaw M).hom =
        (DerivedCategory.homologyFunctor ℬ 0).map (inv (lift.app (DerivedCategory.Q.obj M))) ≫
          (DerivedCategory.homologyFunctor ℬ 0).map (F.mapDerivedCategoryFactors.hom.app M) ≫
          (DerivedCategory.homologyFunctorFactors ℬ 0).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
          ((M.sc 0).mapHomologyIso F).hom ≫
          F.map ((DerivedCategory.homologyFunctorFactors 𝒜 0).inv.app M) := by
    simp only [θRaw, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_inv, CategoryTheory.Functor.mapIso_symm,
      hθPre_eq M, Category.assoc]
    rfl
  let A := DerivedCategory.homologyFunctor 𝒜 0
  let B := DerivedCategory.homologyFunctor ℬ 0
  let M := A.obj K
  let E := (CochainComplex.singleFunctor 𝒜 0).obj M
  let u := (DerivedCategory.singleFunctorCompHomologyFunctorIso 𝒜 0).hom.app M
  have hs : B.map (derivedSingleCochainComparison F D α 0 M) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso ℬ 0).hom.app _ =
      (θRaw E).hom ≫ F.map u := by
    rw [smoothSingle_homology, hθRaw_eq, hα]
    unfold u
    rw [Stacks.TopSingleProjection.singleFunctorCompHomologyFunctorIso_hom_app]
    simp only [B, E, CategoryTheory.Functor.map_comp, Category.assoc]
    rw [← F.map_comp_assoc, Iso.inv_hom_id_app]
    erw [F.map_id, Category.id_comp]
  have hn := derivedHomologyLiftIso_natural F D lift θRaw hθRaw_eq
    (M₁ := C) (M₂ := E) (k.hom ≫ d)
  have hK : θK.hom = B.map (D.map k.inv) ≫ (θRaw C).hom ≫ F.map (A.map k.hom) := by
    simp only [A, B, θK, θRaw, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv,
      CategoryTheory.Functor.map_comp, Category.assoc]
  rw [hK, B.map_comp, Category.assoc, hs]
  apply (cancel_epi (B.map (D.map k.hom))).mp
  rw [← Category.assoc, ← B.map_comp, ← D.map_comp, ← Category.assoc, hn,
    Category.assoc, ← F.map_comp, A.map_comp, Category.assoc, hd, Category.comp_id,
    ← B.map_comp_assoc, ← D.map_comp, Iso.hom_inv_id, D.map_id, B.map_id, Category.id_comp]
end HodgeAtoms.Stack.CotangentLocal
