module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu_app.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child7_module_braided
public import TauCeti.Algebra.Homology.Monoidal.Braiding

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option linter.style.haveILetI false

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- For every morphism of small ringed topoi φ : (Sh(D,K),S) → (Sh(C,J),R), the
tensor comparison morphism of the flat-term K-flat cochain pullback
flatKFlatCochainPullback commutes with the braidings on the flat-term K-flat
full subcategories of cochain complexes, which restrict the Koszul braidings of
the native cochain tensor. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child8_cochain_braided"]
theorem flatKFlatCochainPullbackBraided
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] :
    let PcR := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
    let PcS := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    letI : (flatKFlatCochainPullback R S φ).Monoidal :=
      flatKFlatCochainPullbackMonoidal R S φ
    ∀ X Y : PcR.FullSubcategory,
      Functor.LaxMonoidal.μ (flatKFlatCochainPullback R S φ) X Y ≫
        (flatKFlatCochainPullback R S φ).map (β_ X Y).hom =
      (β_ ((flatKFlatCochainPullback R S φ).obj X)
        ((flatKFlatCochainPullback R S φ).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (flatKFlatCochainPullback R S φ) Y X := by
  intro PcR PcS X Y
  let F := flatKFlatCochainPullback R S φ
  let G := modulePullback R S φ
  letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  letI : F.Monoidal := flatKFlatCochainPullbackMonoidal R S φ
  set_option linter.style.haveILetI false in
  letI : G.Monoidal := modulePullbackMonoidal R S φ
  set_option linter.style.haveILetI false in
  letI : G.Additive := flatKFlatCochainPullbackMuCommAdditiveAux R S φ
  have hμ : ∀ (A B : PcR.FullSubcategory) (m : ℤ),
      (Functor.LaxMonoidal.μ F A B).hom.f m =
        (flatKFlatCochainPullbackMu R S φ A B).hom.f m := by
    intro A B m
    rfl
  have hμapp : ∀ (A B : PcR.FullSubcategory) (m : ℤ),
      (flatKFlatCochainPullbackMu R S φ A B).hom.f m =
        flatKFlatCochainPullbackMuApp R S φ A B m :=
    by
      intro A B m
      erw [flatKFlatCochainPullbackMu_eq]
      rfl
  have hFm : ∀ {A B : PcR.FullSubcategory} (g : A ⟶ B) (m : ℤ),
      (F.map g).hom.f m = G.map (g.hom.f m) := fun _ _ => rfl
  have hβ {P : ObjectProperty (CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)}
      [P.IsMonoidal] (A B : P.FullSubcategory) :
      (β_ A B).hom.hom = (HomologicalComplex.tensorBraiding A.obj B.obj).hom := by
    have hmap := Functor.map_braiding P.ι A B
    simp only [ObjectProperty.ι_map, ObjectProperty.ι_μ, ObjectProperty.ι_δ,
      Category.id_comp, Category.comp_id, TauCeti.braiding_eq_tensorBraiding] at hmap
    exact hmap
  have hβS {P : ObjectProperty (CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ)}
      [P.IsMonoidal] (A B : P.FullSubcategory) :
      (β_ A B).hom.hom = (HomologicalComplex.tensorBraiding A.obj B.obj).hom := by
    have hmap := Functor.map_braiding P.ι A B
    simp only [ObjectProperty.ι_map, ObjectProperty.ι_μ, ObjectProperty.ι_δ,
      Category.id_comp, Category.comp_id, TauCeti.braiding_eq_tensorBraiding] at hmap
    exact hmap
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  simp only [ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f]
  rw [hμ, hμ, hμapp, hμapp, hFm, hβ X Y, hβS (F.obj X) (F.obj Y)]
  simp only [flatKFlatCochainPullbackMuApp_eq]
  erw [HomologicalComplex.ι_mapBifunctorDesc_assoc, Category.assoc]
  dsimp only [G]
  erw [← Functor.map_comp]
  rw [HomologicalComplex.ιTensorObj_tensorBraiding_hom_f,
    Functor.map_units_smul, Functor.map_comp]
  erw [Linear.comp_units_smul]
  erw [HomologicalComplex.ιTensorObj_tensorBraiding_hom_f_assoc]
  erw [Linear.units_smul_comp, Category.assoc, HomologicalComplex.ι_mapBifunctorDesc]
  erw [← Category.assoc, modulePullbackBraided R S φ (X.obj.X p) (Y.obj.X q), Category.assoc]

end CategoryTheory.Sheaf
