module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal Functor.Monoidal
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

private theorem moduleInverseImageAdd_apply
    (f : GeometricMorphism J K) (A : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf A)) (V : Dᵒᵖ) :
    let L := (moduleInverseImage f A).obj M
    letI : AddCommGroup (L.val.obj V) := moduleInverseImageAddCommGroup f A M V
    ∀ a b : L.val.obj V,
      a + b = (moduleInverseImageOperations f A M).1.hom.app V (a, b) := by
  intro L a b
  rfl

private theorem moduleInverseImageOperations_fst
    (f : GeometricMorphism J K) (A : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf A)) :
    let _ : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let _ : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let _ : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    let _ : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
    let X := (SheafOfModules.toSheaf (ringCatSheaf A) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj M
    let _ : AddGrpObj X := moduleSheafAdditiveObject A M
    let _ : AddGrpObj (f.L.obj X) := f.L.addGrpObjObj
    (moduleInverseImageOperations f A M).1 = AddMonObj.add (X := f.L.obj X) := by
  rfl

private theorem moduleInverseImageSmul_apply
    (f : GeometricMorphism J K) (A : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf A)) (V : Dᵒᵖ)
    (r : ((ringedInverseImage f).obj A).obj.obj V)
    (m : (f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj M)).obj.obj V) :
    letI := moduleInverseImageSectionModule f A M V
    r • m = (moduleInverseImageOperations f A M).2.2.2.hom.app V (r, m) := by
  rfl

private theorem moduleInverseImageOperations_scalar
    (f : GeometricMorphism J K) (A : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf A)) :
    let _ : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let _ : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let _ : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    let _ : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
    let X := (SheafOfModules.toSheaf (ringCatSheaf A) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj M
    let _ : AddGrpObj X := moduleSheafAdditiveObject A M
    let _ : AddGrpObj (f.L.obj X) := f.L.addGrpObjObj
    let e := (RingedToposMorphism.underlyingInverseImageIdentification f).app A
    (moduleInverseImageOperations f A M).2.2.2 =
      (e.inv ▷ f.L.obj X) ≫ Functor.LaxMonoidal.μ f.L
        ((sheafCompose J (forget CommRingCat.{w})).obj A) X ≫
        f.L.map (moduleSheafScalarAction A M) := by
  rfl

/-- A monoidal natural transformation to the identity intertwines the
transport of a map out of a tensor product. -/
private theorem tensor_map_comp_monoidalNatTrans
    {E : Type*} [Category E] [MonoidalCategory E]
    (F : E ⥤ E) [F.LaxMonoidal] (ε : F ⟶ 𝟭 E) [NatTrans.IsMonoidal ε]
    {A B Z : E} (m : A ⊗ B ⟶ Z) :
    (μ F A B ≫ F.map m) ≫ ε.app Z = (ε.app A ⊗ₘ ε.app B) ≫ m := by
  rw [Category.assoc, ε.naturality m, ← Category.assoc,
    NatTrans.IsMonoidal.tensor, Functor.id_map]
  change ((ε.app A ⊗ₘ ε.app B) ≫ 𝟙 _) ≫ m = _
  rw [Category.comp_id]

/-- For lax monoidal functors `G : E₁ ⥤ E₂` and `F : E₂ ⥤ E₃`, whiskering
`t` to the right of `F.obj (G.obj B)`, followed by the laxator of `F` and
`F.map` of the composite `(s ⊗ₘ 𝟙 (G.obj B))`, laxator of `G`, and
`G.map m`, equals tensoring `(t ≫ F.map s)` with the identity on
`F.obj (G.obj B)` and then composing the laxators of `F` and `G` and
`F.map (G.map m)`. -/
private theorem map_restricted_tensor_action
    {E₁ E₂ E₃ : Type*} [Category E₁] [Category E₂] [Category E₃]
    [MonoidalCategory E₁] [MonoidalCategory E₂] [MonoidalCategory E₃]
    (G : E₁ ⥤ E₂) (F : E₂ ⥤ E₃) [G.LaxMonoidal] [F.LaxMonoidal]
    {A B Z : E₁} {A' : E₂} {A'' : E₃}
    (s : A' ⟶ G.obj A) (t : A'' ⟶ F.obj A') (m : A ⊗ B ⟶ Z) :
    (t ▷ F.obj (G.obj B)) ≫ μ F A' (G.obj B) ≫
        F.map ((s ⊗ₘ 𝟙 (G.obj B)) ≫ μ G A B ≫ G.map m) =
      ((t ≫ F.map s) ⊗ₘ 𝟙 (F.obj (G.obj B))) ≫
        ((μ F (G.obj A) (G.obj B) ≫ F.map (μ G A B)) ≫ F.map (G.map m)) := by
  simp only [tensorHom_id, Functor.map_comp, comp_whiskerRight, Category.assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc]

/-- The ring adjunction and the geometric adjunction give the same counit
on the underlying scalar sheaf. -/
private theorem ringedUnit_comp_geometricCounit
    (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{w}) :
    let S := (ringedInverseImage f).obj R
    let SR := (sheafCompose K (forget CommRingCat.{w})).obj S
    let adjR := RingedToposMorphism.ringedInverseDirectAdjunction f
    let k := adjR.homEquiv R S (𝟙 S)
    let ρ := (sheafCompose J (forget CommRingCat.{w})).map k
    let e := (RingedToposMorphism.underlyingInverseImageIdentification f).app R
    (e.inv ≫ f.L.map ρ) ≫ f.adj.counit.app SR = 𝟙 SR := by
  intro S SR adjR k ρ e
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  have hid :
      (RingedToposMorphism.underlyingDirectImageIdentification f).inv.app S = 𝟙 _ :=
    rfl
  have hagr :=
    (RingedToposMorphism.ringedHomEquivalenceUnderlyingAgreement f R S).2 k
  have hround : (adjR.homEquiv R S).symm k = 𝟙 S :=
    (adjR.homEquiv R S).left_inv (𝟙 S)
  rw [hround] at hagr
  have hagr1 :=
    (congrArg (fun t => e.hom ≫ t)
      (Functor.map_id
        ((sheafCommRingEquivCommRingObj K).functor ⋙
          CommRingObjCat.forget (Sheaf K (Type w))) S)).symm.trans hagr
  have hagr2 := (Category.comp_id e.hom).symm.trans hagr1
  have hunit :
      ((sheafCommRingEquivCommRingObj J).functor ⋙
          CommRingObjCat.forget (Sheaf J (Type w))).map k ≫
        (RingedToposMorphism.underlyingDirectImageIdentification f).inv.app S =
      ((sheafCommRingEquivCommRingObj J).functor ⋙
          CommRingObjCat.forget (Sheaf J (Type w))).map k :=
    (congrArg (fun t =>
      ((sheafCommRingEquivCommRingObj J).functor ⋙
          CommRingObjCat.forget (Sheaf J (Type w))).map k ≫ t) hid).trans
      (Category.comp_id _)
  have hagr3 := hagr2.trans (congrArg (f.adj.homEquiv _ _).symm hunit)
  have hagr4 := hagr3.trans
    (Adjunction.homEquiv_counit f.adj
      (((sheafCommRingEquivCommRingObj J).functor ⋙
        CommRingObjCat.forget (Sheaf J (Type w))).obj R)
      (((sheafCommRingEquivCommRingObj K).functor ⋙
        CommRingObjCat.forget (Sheaf K (Type w))).obj S)
      (((sheafCommRingEquivCommRingObj J).functor ⋙
        CommRingObjCat.forget (Sheaf J (Type w))).map k))
  have hcancel := congrArg (fun t => e.inv ≫ t) hagr4
  exact ((e.inv_hom_id).symm.trans (hcancel.trans (Category.assoc _ _ _).symm)).symm

/-- The counit of a geometric morphism intertwines the transported addition
on the inverse image of a module direct image with the addition on the
original module. -/
private theorem moduleInverseImageCounit_addDiagram
    (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage f).obj R))) :
    let Y := (SheafOfModules.toSheaf (ringCatSheaf ((ringedInverseImage f).obj R)) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M
    let N := (moduleDirectImage { geometric := f, structureMap := 𝟙 _ }).obj M
    (moduleInverseImageOperations f R N).1 ≫ f.adj.counit.app Y =
      (f.adj.counit.app Y ⊗ₘ f.adj.counit.app Y) ≫
        (moduleSheafAdditiveObject ((ringedInverseImage f).obj R) M).add := by
  intro Y N
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  let : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
  let : PreservesFiniteProducts f.R := inferInstance
  let : PreservesFiniteProducts f.L := inferInstance
  let : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  let : f.R.Braided := Functor.Braided.ofChosenFiniteProducts f.R
  let ε := f.adj.counit
  have : NatTrans.IsMonoidal ε :=
    NatTrans.IsMonoidal.of_cartesianMonoidalCategory (f.R ⋙ f.L) (𝟭 _) ε
  let : AddGrpObj Y := moduleSheafAdditiveObject ((ringedInverseImage f).obj R) M
  let Xn := f.R.obj Y
  let : AddGrpObj Xn := moduleSheafAdditiveObject R N
  have hpush : AddMonObj.add (X := Xn) = (f.R.addGrpObjObj (G := Y)).add := by
    apply InducedCategory.hom_ext
    ext W z
    rfl
  have hadd :
      (moduleInverseImageOperations f R N).1 =
        μ (f.R ⋙ f.L) Y Y ≫ (f.R ⋙ f.L).map (AddMonObj.add (X := Y)) := by
    calc
      _ = μ f.L Xn Xn ≫ f.L.map (AddMonObj.add (X := Xn)) := by
        let : AddGrpObj (f.L.obj Xn) := f.L.addGrpObjObj
        exact moduleInverseImageOperations_fst f R N
      _ = μ f.L Xn Xn ≫ f.L.map (μ f.R Y Y ≫ f.R.map (AddMonObj.add (X := Y))) :=
        congrArg (fun t => μ f.L Xn Xn ≫ f.L.map t) hpush
      _ = (μ f.L Xn Xn ≫ f.L.map (μ f.R Y Y)) ≫ f.L.map (f.R.map (AddMonObj.add (X := Y))) := by
        rw [f.L.map_comp, Category.assoc]
      _ = _ := rfl
  have hcomm :
      (moduleInverseImageOperations f R N).1 ≫ ε.app Y =
        (ε.app Y ⊗ₘ ε.app Y) ≫ AddMonObj.add (X := Y) :=
    (congrArg (fun t => t ≫ ε.app Y) hadd).trans
      (tensor_map_comp_monoidalNatTrans (f.R ⋙ f.L) ε (AddMonObj.add (X := Y)))
  exact hcomm

/-- The geometric counit commutes with the transported scalar action. -/
private theorem moduleInverseImageCounit_smulDiagram
    (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage f).obj R))) :
    let S := (ringedInverseImage f).obj R
    let SR := (sheafCompose K (forget CommRingCat.{w})).obj S
    let Y := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M
    let N := (moduleDirectImage { geometric := f, structureMap := 𝟙 _ }).obj M
    (moduleInverseImageOperations f R N).2.2.2 ≫ f.adj.counit.app Y =
      (𝟙 SR ⊗ₘ f.adj.counit.app Y) ≫ moduleSheafScalarAction S M := by
  intro S SR Y N
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  let : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
  let : PreservesFiniteProducts f.R := inferInstance
  let : PreservesFiniteProducts f.L := inferInstance
  let : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  let : f.R.Braided := Functor.Braided.ofChosenFiniteProducts f.R
  let ε := f.adj.counit
  have : NatTrans.IsMonoidal ε :=
    NatTrans.IsMonoidal.of_cartesianMonoidalCategory (f.R ⋙ f.L) (𝟭 _) ε
  let actY : SR ⊗ Y ⟶ Y := moduleSheafScalarAction S M
  have hsmulDiag :
      ((μ f.L (f.R.obj SR) (f.R.obj Y) ≫ f.L.map (μ f.R SR Y)) ≫
          f.L.map (f.R.map actY)) ≫ ε.app Y =
        (ε.app SR ⊗ₘ ε.app Y) ≫ actY := by
    exact tensor_map_comp_monoidalNatTrans (f.R ⋙ f.L) ε actY
  let Xn := f.R.obj Y
  let P := moduleDirectImageOverDirectImageRing
    ({ geometric := f, structureMap := 𝟙 S } : RingedToposMorphism R S) M
  have hact :
      moduleSheafScalarAction ((ringedDirectImage f).obj S) P =
        μ f.R SR Y ≫ f.R.map actY := by
    apply InducedCategory.hom_ext
    ext W z
    rfl
  let adjR := RingedToposMorphism.ringedInverseDirectAdjunction f
  let k := adjR.homEquiv R S (𝟙 S)
  let BR := (sheafCompose J (forget CommRingCat.{w})).obj R
  let ρ : BR ⟶ f.R.obj SR := (sheafCompose J (forget CommRingCat.{w})).map k
  have hres :
      moduleSheafScalarAction R N =
        (ρ ⊗ₘ 𝟙 Xn) ≫ moduleSheafScalarAction ((ringedDirectImage f).obj S) P := by
    apply InducedCategory.hom_ext
    ext W z
    rfl
  let e : f.L.obj BR ≅ SR := (RingedToposMorphism.underlyingInverseImageIdentification f).app R
  let Z := f.L.obj Xn
  let actR := μ f.R SR Y ≫ f.R.map actY
  let φ := e.inv ≫ f.L.map ρ
  have htri : φ ≫ ε.app SR = 𝟙 SR :=
    ringedUnit_comp_geometricCounit f R
  let actComp :=
    (μ f.L (f.R.obj SR) (f.R.obj Y) ≫ f.L.map (μ f.R SR Y)) ≫ f.L.map (f.R.map actY)
  have hscal :
      (moduleInverseImageOperations f R N).2.2.2 =
        (e.inv ▷ Z) ≫ μ f.L BR Xn ≫ f.L.map (moduleSheafScalarAction R N) := by
    let : AddGrpObj Xn := moduleSheafAdditiveObject R N
    let : AddGrpObj (f.L.obj Xn) := f.L.addGrpObjObj
    exact moduleInverseImageOperations_scalar f R N
  have hN : moduleSheafScalarAction R N = (ρ ⊗ₘ 𝟙 Xn) ≫ actR :=
    hres.trans (congrArg (fun t => (ρ ⊗ₘ 𝟙 Xn) ≫ t) hact)
  have hform :
      (moduleInverseImageOperations f R N).2.2.2 = (φ ⊗ₘ 𝟙 Z) ≫ actComp := by
    rw [hscal, hN]
    exact map_restricted_tensor_action f.R f.L ρ e.inv actY
  calc
    _ = ((φ ⊗ₘ 𝟙 Z) ≫ actComp) ≫ ε.app Y :=
      congrArg (fun t : SR ⊗ Z ⟶ Z => t ≫ ε.app Y) hform
    _ = (φ ⊗ₘ 𝟙 Z) ≫ ((ε.app SR ⊗ₘ ε.app Y) ≫ actY) :=
      (Category.assoc _ _ _).trans (congrArg (fun t => (φ ⊗ₘ 𝟙 Z) ≫ t) hsmulDiag)
    _ = ((φ ≫ ε.app SR) ⊗ₘ (𝟙 Z ≫ ε.app Y)) ≫ actY :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun t => t ≫ actY) (tensorHom_comp_tensorHom φ (𝟙 Z) (ε.app SR) (ε.app Y)))
    _ = _ := by rw [htri, Category.id_comp]

set_option cleanup.letToHave false in
private theorem moduleInverseImageCounit_sectionAdd
    (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage f).obj R))) (V : Dᵒᵖ) :
    let Y := (SheafOfModules.toSheaf (ringCatSheaf ((ringedInverseImage f).obj R)) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M
    let L := (moduleInverseImage f R).obj
      ((moduleDirectImage { geometric := f, structureMap := 𝟙 _ }).obj M)
    let c : L.val.obj V → M.val.obj V := (f.adj.counit.app Y).hom.app V
    ∀ x y : L.val.obj V, c (x + y) = c x + c y := by
  intro Y L c
  let N := (moduleDirectImage { geometric := f, structureMap := 𝟙 _ }).obj M
  intro x y
  let addY := (moduleSheafAdditiveObject ((ringedInverseImage f).obj R) M).add
  let ε := f.adj.counit.app Y
  have hcomm := moduleInverseImageCounit_addDiagram f R M
  have happ := ConcreteCategory.congr_hom (CC := fun X => X)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hcomm) V) (x, y)
  have hleft : c (x + y) = ε.hom.app V ((moduleInverseImageOperations f R N).1.hom.app V (x, y)) :=
    congrArg c (moduleInverseImageAdd_apply f R N V x y)
  have hright : addY.hom.app V (ε.hom.app V x, ε.hom.app V y) = c x + c y := rfl
  exact hleft.trans (happ.trans hright)

set_option cleanup.letToHave false in
private theorem moduleInverseImageCounit_sectionSmul
    (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage f).obj R))) (V : Dᵒᵖ) :
    let Y := (SheafOfModules.toSheaf (ringCatSheaf ((ringedInverseImage f).obj R)) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M
    let L := (moduleInverseImage f R).obj
      ((moduleDirectImage { geometric := f, structureMap := 𝟙 _ }).obj M)
    let c : L.val.obj V → M.val.obj V := (f.adj.counit.app Y).hom.app V
    ∀ (r : (ringCatSheaf ((ringedInverseImage f).obj R)).obj.obj V) (x : L.val.obj V),
      c (r • x) = r • c x := by
  intro Y L c
  let N := (moduleDirectImage { geometric := f, structureMap := 𝟙 _ }).obj M
  intro r x
  have hsmul := moduleInverseImageSmul_apply f R N V r x
  have happ := ConcreteCategory.congr_hom (CC := fun X => X)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
      (moduleInverseImageCounit_smulDiagram f R M)) V) (r, x)
  let smulY := moduleSheafScalarAction ((ringedInverseImage f).obj R) M
  have hy : r • c x = smulY.hom.app V (r, c x) := rfl
  exact (congrArg c hsmul).trans (happ.trans hy.symm)

set_option cleanup.letToHave false in
/-- For a ringed-topos morphism φ and a sheaf of f⁻¹R-modules M, the sectionwise geometric counit map from the inverse image of the direct image of M to M preserves addition and f⁻¹R-scalar multiplication. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_counit_linearity"]
theorem moduleInverseImageDirectImageCounitLinearity
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage φ.geometric).obj R))) (V : Dᵒᵖ) :
    let Y := (SheafOfModules.toSheaf (ringCatSheaf ((ringedInverseImage φ.geometric).obj R)) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M
    let L := (moduleInverseImage φ.geometric R).obj
      ((moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ }).obj M)
    let c : L.val.obj V → M.val.obj V := (φ.geometric.adj.counit.app Y).hom.app V
    (∀ x y : L.val.obj V, c (x + y) = c x + c y) ∧
    (∀ (r : (ringCatSheaf ((ringedInverseImage φ.geometric).obj R)).obj.obj V) (x : L.val.obj V),
      c (r • x) = r • c x) := by
  intro Y L c
  exact ⟨moduleInverseImageCounit_sectionAdd φ.geometric R M V,
    moduleInverseImageCounit_sectionSmul φ.geometric R M V⟩

end CategoryTheory.Sheaf
