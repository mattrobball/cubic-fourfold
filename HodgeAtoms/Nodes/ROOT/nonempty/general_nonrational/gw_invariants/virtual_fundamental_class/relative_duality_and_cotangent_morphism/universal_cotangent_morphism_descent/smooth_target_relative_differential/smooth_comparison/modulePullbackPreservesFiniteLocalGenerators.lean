module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposModules
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedSite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullbackFiniteLocallyFree
import StacksFrontier.AlgebraicGeometry.Topologies.ModuleTypesIsoInvariance
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open CategoryTheory Opposite CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace HodgeAtoms.Stack

/-! ### Part 1: Comparing CartesianMonoidal transport with Limits.prod transport -/

section TransportCompare

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

private theorem prodComparison_eq_prodObjMk
    {C₁ C₂ : Type w} [Category.{w} C₁] [Category.{w} C₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    (Φ : Sheaf J₁ (Type w) ⥤ Sheaf J₂ (Type w)) [PreservesFiniteProducts Φ]
    (A B : Sheaf J₁ (Type w)) (U : C₂ᵒᵖ)
    (a : (Φ.obj A).obj.obj U) (b : (Φ.obj B).obj.obj U) :
    letI : @BraidedCategory (Sheaf J₁ (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf J₂ (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : Φ.Braided := Functor.Braided.ofChosenFiniteProducts Φ
    let e : A ⊗ B ⟶ A ⨯ B := prod.lift (fst A B) (snd A B)
    (Φ ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J₂ U).map e
      (show (Φ ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J₂ U).obj (A ⊗ B) from
        (μ Φ A B).hom.app U (show (Φ.obj A ⊗ Φ.obj B).obj.obj U from (a, b))) =
      Stacks.CategoryTheory.Functor.prodObjMk (P := Φ ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J₂ U) (A := A) (B := B) a b := by
  letI : @BraidedCategory (Sheaf J₁ (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J₂ (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : Φ.Braided := Functor.Braided.ofChosenFiniteProducts Φ
  let e : A ⊗ B ⟶ A ⨯ B := prod.lift (fst A B) (snd A B)
  haveI : PreservesFiniteProducts (Φ ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J₂ U) :=
    comp_preservesFiniteProducts Φ (Stacks.CategoryTheory.Sheaf.sectionsFunctor J₂ U)
  refine Stacks.CategoryTheory.Functor.prodObjMk_ext.{w} (P := Φ ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J₂ U) ?_ ?_
  · rw [Stacks.CategoryTheory.Functor.map_fst_prodObjMk (P := Φ ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J₂ U)]
    change ((Φ.map e ≫ Φ.map prod.fst).hom.app U)
      ((μ Φ A B).hom.app U (show (Φ.obj A ⊗ Φ.obj B).obj.obj U from (a, b))) = a
    rw [← Φ.map_comp, prod.lift_fst]
    have hfst : μ Φ A B ≫ Φ.map (fst A B) = fst (Φ.obj A) (Φ.obj B) := by
      simp [Functor.Monoidal.μ_fst]
    exact ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hfst) U)
      (show (Φ.obj A ⊗ Φ.obj B).obj.obj U from (a, b))
  · rw [Stacks.CategoryTheory.Functor.map_snd_prodObjMk (P := Φ ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J₂ U)]
    change ((Φ.map e ≫ Φ.map prod.snd).hom.app U)
      ((μ Φ A B).hom.app U (show (Φ.obj A ⊗ Φ.obj B).obj.obj U from (a, b))) = b
    rw [← Φ.map_comp, prod.lift_snd]
    have hsnd : μ Φ A B ≫ Φ.map (snd A B) = snd (Φ.obj A) (Φ.obj B) := by
      simp [Functor.Monoidal.μ_snd]
    exact ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hsnd) U)
      (show (Φ.obj A ⊗ Φ.obj B).obj.obj U from (a, b))

private theorem sectionsProdLift_eq_prodObjMk
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    (A B : Sheaf J (Type w)) (U : Cᵒᵖ) (a : A.obj.obj U) (b : B.obj.obj U) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map (prod.lift (fst A B) (snd A B))
      (show (A ⊗ B).obj.obj U from (a, b)) =
      Stacks.CategoryTheory.Functor.prodObjMk (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor J U) (A := A) (B := B) a b := by
  apply Stacks.CategoryTheory.Functor.prodObjMk_ext.{w} (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor J U)
  · exact (ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (prod.lift_fst (fst A B) (snd A B))) U)
      (show (A ⊗ B).obj.obj U from (a, b))).trans
      (Stacks.CategoryTheory.Functor.map_fst_prodObjMk (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor J U) a b).symm
  · exact (ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (prod.lift_snd (fst A B) (snd A B))) U)
      (show (A ⊗ B).obj.obj U from (a, b))).trans
      (Stacks.CategoryTheory.Functor.map_snd_prodObjMk (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor J U) a b).symm

private theorem ringTransport_operations_eq
    {C₁ C₂ : Type w} [Category.{w} C₁] [Category.{w} C₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    (Φ : Sheaf J₁ (Type w) ⥤ Sheaf J₂ (Type w)) [PreservesFiniteProducts Φ]
    (A : Sheaf J₁ CommRingCat.{w}) :
    letI : @BraidedCategory (Sheaf J₁ (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf J₂ (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : Φ.Braided := Functor.Braided.ofChosenFiniteProducts Φ
    let T := (finiteProductCommRingObjectTransport.1
      (Sheaf J₁ (Type w)) (Sheaf J₂ (Type w)) Φ).1
    let A_Hodge := ((Sheaf.sheafCommRingEquivCommRingObj J₁).functor ⋙ T ⋙
      (Sheaf.sheafCommRingEquivCommRingObj J₂).inverse).obj A
    let A_Stacks := Stacks.Sheaves.ToposPullback.pullbackRingSheaf J₂ Φ
      (Stacks.SheafOfModules.Tensor.ringSheaf A)
    ∃ e : ringCatSheaf A_Hodge ≅ A_Stacks,
      ∀ (U : C₂ᵒᵖ) (x : (ringCatSheaf A_Hodge).obj.obj U),
        (e.hom.hom.app U).hom x = x := by
  letI : @BraidedCategory (Sheaf J₁ (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J₂ (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : Φ.Braided := Functor.Braided.ofChosenFiniteProducts Φ
  let T := (finiteProductCommRingObjectTransport.1
    (Sheaf J₁ (Type w)) (Sheaf J₂ (Type w)) Φ).1
  let A_Hodge := ((Sheaf.sheafCommRingEquivCommRingObj J₁).functor ⋙ T ⋙
    (Sheaf.sheafCommRingEquivCommRingObj J₂).inverse).obj A
  let A_Stacks := Stacks.Sheaves.ToposPullback.pullbackRingSheaf J₂ Φ
    (Stacks.SheafOfModules.Tensor.ringSheaf A)
  let R₁ := ((Sheaf.sheafCommRingEquivCommRingObj J₁).functor.obj A).X
  letI : CommRingObj R₁ := ((Sheaf.sheafCommRingEquivCommRingObj J₁).functor.obj A).commRingObj
  have hadd_mor : prod.lift (fst R₁ R₁) (snd R₁ R₁) ≫
      Stacks.CategoryTheory.Sheaf.ringAddHom (Stacks.SheafOfModules.Tensor.ringSheaf A) =
      AddMonObj.add (X := R₁) := by
    ext U ⟨a, b⟩
    have h := Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_ringAddHom
      (Stacks.SheafOfModules.Tensor.ringSheaf A) U a b
    have hp := sectionsProdLift_eq_prodObjMk R₁ R₁ U a b
    change (Stacks.CategoryTheory.Sheaf.sectionsFunctor J₁ U).map
      (Stacks.CategoryTheory.Sheaf.ringAddHom (Stacks.SheafOfModules.Tensor.ringSheaf A))
      ((Stacks.CategoryTheory.Sheaf.sectionsFunctor J₁ U).map (prod.lift (fst R₁ R₁) (snd R₁ R₁))
        (show (Stacks.CategoryTheory.Sheaf.sectionsFunctor J₁ U).obj (R₁ ⊗ R₁) from (a, b))) =
      (show A.obj.obj U from a) + (show A.obj.obj U from b)
    rw [hp, h]
  have hmul_mor : prod.lift (fst R₁ R₁) (snd R₁ R₁) ≫
      Stacks.CategoryTheory.Sheaf.ringMulHom (Stacks.SheafOfModules.Tensor.ringSheaf A) =
      MonObj.mul (X := R₁) := by
    ext U ⟨a, b⟩
    have h := Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_ringMulHom
      (Stacks.SheafOfModules.Tensor.ringSheaf A) U a b
    have hp := sectionsProdLift_eq_prodObjMk R₁ R₁ U a b
    change (Stacks.CategoryTheory.Sheaf.sectionsFunctor J₁ U).map
      (Stacks.CategoryTheory.Sheaf.ringMulHom (Stacks.SheafOfModules.Tensor.ringSheaf A))
      ((Stacks.CategoryTheory.Sheaf.sectionsFunctor J₁ U).map (prod.lift (fst R₁ R₁) (snd R₁ R₁))
        (show (Stacks.CategoryTheory.Sheaf.sectionsFunctor J₁ U).obj (R₁ ⊗ R₁) from (a, b))) =
      (show A.obj.obj U from a) * (show A.obj.obj U from b)
    rw [hp, h]
  let ringEquivU (U : C₂ᵒᵖ) : (ringCatSheaf A_Hodge).obj.obj U ≃+* A_Stacks.obj.obj U :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun a b => by
        have hcomp := prodComparison_eq_prodObjMk Φ R₁ R₁ U a b
        have h1 := congrArg (fun f => (Φ.map f).hom.app U
          ((μ Φ R₁ R₁).hom.app U (show (Φ.obj R₁ ⊗ Φ.obj R₁).obj.obj U from (a, b)))) hmul_mor
        rw [Φ.map_comp] at h1
        exact h1.symm.trans (congrArg ((Φ ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J₂ U).map
          (Stacks.CategoryTheory.Sheaf.ringMulHom (Stacks.SheafOfModules.Tensor.ringSheaf A))) hcomp)
      map_add' := fun a b => by
        have hcomp := prodComparison_eq_prodObjMk Φ R₁ R₁ U a b
        have h1 := congrArg (fun f => (Φ.map f).hom.app U
          ((μ Φ R₁ R₁).hom.app U (show (Φ.obj R₁ ⊗ Φ.obj R₁).obj.obj U from (a, b)))) hadd_mor
        rw [Φ.map_comp] at h1
        exact h1.symm.trans (congrArg ((Φ ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J₂ U).map
          (Stacks.CategoryTheory.Sheaf.ringAddHom (Stacks.SheafOfModules.Tensor.ringSheaf A))) hcomp) }
  let hom : ringCatSheaf A_Hodge ⟶ A_Stacks :=
    { hom :=
        { app U := RingCat.ofHom (R := (ringCatSheaf A_Hodge).obj.obj U) (S := A_Stacks.obj.obj U)
            (ringEquivU U).toRingHom
          naturality {U V} g := by ext x; rfl } }
  let inv : A_Stacks ⟶ ringCatSheaf A_Hodge :=
    { hom :=
        { app U := RingCat.ofHom (R := A_Stacks.obj.obj U) (S := (ringCatSheaf A_Hodge).obj.obj U)
            (ringEquivU U).symm.toRingHom
          naturality {U V} g := by ext x; rfl } }
  refine ⟨{ hom := hom, inv := inv,
            hom_inv_id := by ext U x; rfl,
            inv_hom_id := by ext U x; rfl },
    fun U x => rfl⟩

@[blueprint "HodgeAtoms.Stack.modulePullback_iso_stacksPullback"]
theorem modulePullback_iso_stacksPullback
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S) :
    let X : Stacks.AlgebraicGeometry.RingedSite.{w, w, w} := ⟨D, K, S⟩
    let Y : Stacks.AlgebraicGeometry.RingedSite.{w, w, w} := ⟨C, J, R⟩
    ∃ (f : Stacks.Sheaves.RingedToposModules.RingedToposHom X Y),
      f.toToposHom.inverseImage = φ.geometric.L ∧
      HEq ((sheafCompose K (forget RingCat.{w})).map f.fSharpInverseImage)
        ((sheafCompose K (forget CommRingCat.{w})).map φ.structureMap) ∧
      (IsIso φ.structureMap → IsIso f.fSharpInverseImage) ∧
      Nonempty (Sheaf.modulePullback R S φ ≅ f.pullbackModules) := by
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteLimits φ.geometric.L := φ.geometric.preservesFiniteLimits
  letI : PreservesFiniteProducts φ.geometric.L := inferInstance
  letI : PreservesLimitsOfSize.{0, 0} φ.geometric.R := φ.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts φ.geometric.R := inferInstance
  letI : φ.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts φ.geometric.R
  let X : Stacks.AlgebraicGeometry.RingedSite.{w, w, w} := ⟨D, K, S⟩
  let Y : Stacks.AlgebraicGeometry.RingedSite.{w, w, w} := ⟨C, J, R⟩
  let toTopos : Stacks.MorphismOfTopoi X.Topos Y.Topos :=
    { pushforward := φ.geometric.R
      inverseImage := φ.geometric.L
      adj := φ.geometric.adj
      preservesFiniteLimits := φ.geometric.preservesFiniteLimits }
  obtain ⟨eL, heL⟩ := ringTransport_operations_eq φ.geometric.L R
  obtain ⟨eR, heR⟩ := ringTransport_operations_eq φ.geometric.R S
  let fSharpInv : Stacks.Sheaves.ToposPullback.pullbackRingSheaf K toTopos.inverseImage
        (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) ⟶
      Stacks.SheafOfModules.Tensor.ringSheaf X.O :=
    eL.inv ≫ (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap
  let a_dir : R ⟶ (Sheaf.ringedDirectImage φ.geometric).obj S :=
    (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv R S φ.structureMap
  let fSharpDir : Stacks.SheafOfModules.Tensor.ringSheaf Y.O ⟶
      Stacks.Sheaves.ToposPushforward.pushforwardRingSheaf toTopos
        (Stacks.SheafOfModules.Tensor.ringSheaf X.O) :=
    (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map a_dir ≫ eR.hom
  have hfSharp_adj :
      (sheafCompose Y.J (forget RingCat.{w})).map fSharpDir =
        toTopos.adj.homEquiv (Stacks.CategoryTheory.Sheaf.ringSheaf (Stacks.SheafOfModules.Tensor.ringSheaf Y.O))
          (Stacks.CategoryTheory.Sheaf.ringSheaf (Stacks.SheafOfModules.Tensor.ringSheaf X.O))
          ((sheafCompose X.J (forget RingCat.{w})).map fSharpInv) := by
    have hL_app : ∀ V y, ((sheafCompose K (forget RingCat.{w})).map eL.inv).hom.app V y = y := fun V y => by
      change (eL.inv.hom.app V).hom y = y
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom eL.inv_hom_id) V) y
      exact (heL V ((eL.inv.hom.app V).hom y)).symm.trans h1
    have h1 : (sheafCompose Y.J (forget RingCat.{w})).map fSharpDir =
        (sheafCompose J (forget CommRingCat.{w})).map a_dir := by
      ext V y; exact heR V _
    have h2 : (sheafCompose X.J (forget RingCat.{w})).map fSharpInv =
        (sheafCompose K (forget CommRingCat.{w})).map φ.structureMap := by
      ext V y
      exact congrArg ((φ.structureMap.hom.app V).hom) (hL_app V y)
    rw [h1, h2]
    letI : φ.geometric.L.Braided := Functor.Braided.ofChosenFiniteProducts φ.geometric.L
    let E₁ := Sheaf.sheafCommRingEquivCommRingObj J
    let E₂ := Sheaf.sheafCommRingEquivCommRingObj K
    let aT := finiteProductCommRingObjectTransport.2.2.2.2
      (Sheaf J (Type w)) (Sheaf K (Type w)) φ.geometric.L φ.geometric.R φ.geometric.adj
    have hheq := aT.2.1 (E₁.functor.obj R) (E₂.functor.obj S)
      (E₂.counitIso.inv.app ((finiteProductCommRingObjectTransport.1 _ _ φ.geometric.L).1.obj (E₁.functor.obj R)) ≫
        E₂.functor.map φ.structureMap)
    have heq := eq_of_heq hheq
    have ha_dir : (sheafCompose J (forget CommRingCat.{w})).map a_dir =
        ((aT.1.homEquiv (E₁.functor.obj R) (E₂.functor.obj S))
          (E₂.counitIso.inv.app
              ((finiteProductCommRingObjectTransport.1 (Sheaf J (Type w)) (Sheaf K (Type w))
                φ.geometric.L).1.obj (E₁.functor.obj R)) ≫
            E₂.functor.map φ.structureMap)).hom := by
      have hcomp : a_dir =
          E₁.unit.app R ≫ E₁.inverse.map
            ((aT.1.homEquiv (E₁.functor.obj R) (E₂.functor.obj S))
              (E₂.counitIso.inv.app
                  ((finiteProductCommRingObjectTransport.1 (Sheaf J (Type w)) (Sheaf K (Type w))
                    φ.geometric.L).1.obj (E₁.functor.obj R)) ≫
                E₂.functor.map φ.structureMap)) := by
        exact (Stacks.Adjunction.comp_homEquiv_apply _ _ _).trans
          ((Stacks.Adjunction.comp_homEquiv_apply _ _ _).trans rfl)
      rw [hcomp]; ext V y; rfl
    have hEq : eqToHom (congrArg (fun H => H.obj (E₁.functor.obj R))
          (finiteProductCommRingObjectTransport.1 (Sheaf J (Type w)) (Sheaf K (Type w)) φ.geometric.L).2).symm ≫
        (E₂.counitIso.inv.app ((finiteProductCommRingObjectTransport.1 _ _ φ.geometric.L).1.obj (E₁.functor.obj R)) ≫
          E₂.functor.map φ.structureMap).hom =
        (sheafCompose K (forget CommRingCat.{w})).map φ.structureMap := by
      rw [eqToHom_refl, Category.id_comp]
      ext V y; rfl
    exact ha_dir.trans (heq.trans (congrArg (toTopos.adj.homEquiv (Stacks.CategoryTheory.Sheaf.ringSheaf (Stacks.SheafOfModules.Tensor.ringSheaf Y.O))
      (Stacks.CategoryTheory.Sheaf.ringSheaf (Stacks.SheafOfModules.Tensor.ringSheaf X.O))) hEq))
  let f : Stacks.Sheaves.RingedToposModules.RingedToposHom X Y :=
    { toToposHom := toTopos
      fSharp := fSharpDir
      fSharpInverseImage := fSharpInv
      fSharp_adjunct := hfSharp_adj }
  have heLinv : ∀ V y, ((sheafCompose K (forget RingCat.{w})).map eL.inv).hom.app V y = y :=
    fun V y => by
      change (eL.inv.hom.app V).hom y = y
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom eL.inv_hom_id) V) y
      exact (heL V ((eL.inv.hom.app V).hom y)).symm.trans h1
  have hsharp : (sheafCompose K (forget RingCat.{w})).map f.fSharpInverseImage =
      (sheafCompose K (forget CommRingCat.{w})).map φ.structureMap := by
    ext V y
    exact congrArg ((φ.structureMap.hom.app V).hom) (heLinv V y)
  refine ⟨f, rfl, heq_of_eq hsharp, ?_, ?_⟩
  · intro h
    letI := h
    dsimp [f, fSharpInv]
    infer_instance
  let dirIsoObj (M : SheafOfModules.{w} (ringCatSheaf S)) :
      (Sheaf.moduleDirectImage φ).obj M ≅
        (Stacks.Sheaves.RingedToposModules.pushforwardModules f).obj M := by
    let XM := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M
    let SR := (sheafCompose K (forget CommRingCat.{w})).obj S
    letI : AddGrpObj XM := Sheaf.moduleSheafAdditiveObject S M
    have hadd_mor : prod.lift (fst XM XM) (snd XM XM) ≫
        Stacks.CategoryTheory.Sheaf.moduleAddHom (Stacks.SheafOfModules.Tensor.ringSheaf S) M =
        AddMonObj.add (X := XM) := by
      ext U ⟨a, b⟩
      have h := Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_moduleAddHom
        (Stacks.SheafOfModules.Tensor.ringSheaf S) M U a b
      have hp := sectionsProdLift_eq_prodObjMk XM XM U a b
      change (Stacks.CategoryTheory.Sheaf.sectionsFunctor K U).map
        (Stacks.CategoryTheory.Sheaf.moduleAddHom (Stacks.SheafOfModules.Tensor.ringSheaf S) M)
        ((Stacks.CategoryTheory.Sheaf.sectionsFunctor K U).map (prod.lift (fst XM XM) (snd XM XM))
          (show (Stacks.CategoryTheory.Sheaf.sectionsFunctor K U).obj (XM ⊗ XM) from (a, b))) =
        (show M.val.obj U from a) + (show M.val.obj U from b)
      rw [hp, h]
    have hsmul_mor : prod.lift (fst SR XM) (snd SR XM) ≫
        Stacks.CategoryTheory.Sheaf.moduleSMulHom (Stacks.SheafOfModules.Tensor.ringSheaf S) M =
        Sheaf.moduleSheafScalarAction S M := by
      ext U ⟨r, m⟩
      have h := Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_moduleSMulHom
        (Stacks.SheafOfModules.Tensor.ringSheaf S) M U r m
      have hp := sectionsProdLift_eq_prodObjMk SR XM U r m
      change (Stacks.CategoryTheory.Sheaf.sectionsFunctor K U).map
        (Stacks.CategoryTheory.Sheaf.moduleSMulHom (Stacks.SheafOfModules.Tensor.ringSheaf S) M)
        ((Stacks.CategoryTheory.Sheaf.sectionsFunctor K U).map (prod.lift (fst SR XM) (snd SR XM))
          (show (Stacks.CategoryTheory.Sheaf.sectionsFunctor K U).obj (SR ⊗ XM) from (r, m))) =
        (show S.obj.obj U from r) • (show M.val.obj U from m)
      rw [hp, h]
    let eqU (U : Cᵒᵖ) :
        ((Sheaf.moduleDirectImage φ).obj M).val.obj U ≃ₗ[(ringCatSheaf R).obj.obj U]
          ((Stacks.Sheaves.RingedToposModules.pushforwardModules f).obj M).val.obj U :=
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun a b => by
          have hcomp := prodComparison_eq_prodObjMk φ.geometric.R XM XM U a b
          have h1 := congrArg (fun g => (φ.geometric.R.map g).hom.app U
            ((μ φ.geometric.R XM XM).hom.app U
              (show (φ.geometric.R.obj XM ⊗ φ.geometric.R.obj XM).obj.obj U from (a, b)))) hadd_mor
          rw [φ.geometric.R.map_comp] at h1
          exact h1.symm.trans (congrArg ((φ.geometric.R ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map
            (Stacks.CategoryTheory.Sheaf.moduleAddHom (Stacks.SheafOfModules.Tensor.ringSheaf S) M)) hcomp)
        map_smul' := fun r x => by
          let M' : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O) := M
          have hsm := Stacks.Sheaves.RingedToposModules.pushforwardModules_smul f M' U r x
          have hr : (Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map
              ((sheafCompose J (forget RingCat.{w})).map f.fSharp) r =
              (a_dir.hom.app U).hom r := heR U ((a_dir.hom.app U).hom r)
          have hcomp := prodComparison_eq_prodObjMk φ.geometric.R SR XM U ((a_dir.hom.app U).hom r) x
          have h1 := congrArg (fun g => (φ.geometric.R.map g).hom.app U
            ((μ φ.geometric.R SR XM).hom.app U
              (show (φ.geometric.R.obj SR ⊗ φ.geometric.R.obj XM).obj.obj U from
                ((a_dir.hom.app U).hom r, x)))) hsmul_mor
          rw [φ.geometric.R.map_comp] at h1
          have h2 := h1.symm.trans (congrArg ((φ.geometric.R ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map
            (Stacks.CategoryTheory.Sheaf.moduleSMulHom (Stacks.SheafOfModules.Tensor.ringSheaf S) M)) hcomp)
          exact h2.trans (by rw [← hr]; exact hsm.symm) }
    exact (SheafOfModules.fullyFaithfulForget (ringCatSheaf R)).preimageIso
      (PresheafOfModules.isoMk (fun U => (eqU U).toModuleIso) (fun _ _ _ => by ext x; rfl))
  let eDir : Sheaf.moduleDirectImage φ ≅ Stacks.Sheaves.RingedToposModules.pushforwardModules f :=
    NatIso.ofComponents dirIsoObj (fun {M N} g => by
      apply (SheafOfModules.fullyFaithfulForget (ringCatSheaf R)).map_injective
      ext U x
      change (φ.geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).map g)).hom.app U x =
        (φ.geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).map g)).hom.app U x
      rfl)
  exact ⟨Adjunction.leftAdjointUniq (Sheaf.modulePullbackDirectImageAdjunction R S φ)
    ((Stacks.Sheaves.RingedToposModules.pullbackAdjPushforwardModules f).ofNatIsoRight eDir.symm)⟩

end TransportCompare

/-! ### Part 2: Bridging `LocalGeneratorsData` with `IsFiniteLocallyFreeOnSite` -/

private noncomputable def biproductUnitEvalEquiv
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} (n : ℕ) (U : Cᵒᵖ) :
    (⨁ (fun _ : Fin n => SheafOfModules.unit R)).val.obj U ≃ₗ[R.obj.obj U]
      (Fin n → R.obj.obj U) := by
  let B := ⨁ (fun _ : Fin n => SheafOfModules.unit R)
  refine
    { toFun := fun x k => ((biproduct.π (fun _ : Fin n => SheafOfModules.unit R) k).val.app U).hom x
      invFun := fun v => ∑ k : Fin n,
        ((biproduct.ι (fun _ : Fin n => SheafOfModules.unit R) k).val.app U).hom (v k)
      map_add' := fun x y => by ext k; exact map_add _ x y
      map_smul' := fun r x => by ext k; exact map_smul _ r x
      left_inv := fun x => by
        have hsum : ∑ k : Fin n,
            (biproduct.π (fun _ : Fin n => SheafOfModules.unit R) k) ≫
              (biproduct.ι (fun _ : Fin n => SheafOfModules.unit R) k) = 𝟙 B :=
          @biproduct.total _ _ _ _ _ (fun _ : Fin n => SheafOfModules.unit R) _
        have happ : (((∑ k : Fin n,
            (biproduct.π (fun _ : Fin n => SheafOfModules.unit R) k) ≫
              (biproduct.ι (fun _ : Fin n => SheafOfModules.unit R) k)).val.app U).hom) x = x :=
          congrArg (fun f : B ⟶ B => (f.val.app U).hom x) hsum
        have hval : ((∑ k : Fin n,
            (biproduct.π (fun _ : Fin n => SheafOfModules.unit R) k) ≫
              (biproduct.ι (fun _ : Fin n => SheafOfModules.unit R) k)).val.app U) =
            ∑ k : Fin n, ((biproduct.π (fun _ : Fin n => SheafOfModules.unit R) k ≫
              biproduct.ι (fun _ : Fin n => SheafOfModules.unit R) k).val.app U) := by
          let ev : SheafOfModules.{w} R ⥤ ModuleCat.{w} (R.obj.obj U) :=
            SheafOfModules.forget R ⋙ PresheafOfModules.evaluation R.obj U
          exact ev.map_sum _ Finset.univ
        have hlhs : ((∑ k : Fin n,
            (biproduct.π (fun _ : Fin n => SheafOfModules.unit R) k) ≫
              (biproduct.ι (fun _ : Fin n => SheafOfModules.unit R) k)).val.app U).hom x =
            ∑ k : Fin n, ((biproduct.ι (fun _ : Fin n => SheafOfModules.unit R) k).val.app U).hom
              (((biproduct.π (fun _ : Fin n => SheafOfModules.unit R) k).val.app U).hom x) := by
          rw [hval]
          change (∑ k : Fin n,
            ((biproduct.π (fun _ : Fin n => SheafOfModules.unit R) k).val.app U ≫
              (biproduct.ι (fun _ : Fin n => SheafOfModules.unit R) k).val.app U)).hom x = _
          simp
        exact hlhs.symm.trans happ
      right_inv := fun v => by
        ext j
        dsimp only
        rw [map_sum]
        rw [Finset.sum_eq_single j]
        · have hdiag := biproduct.ι_π_self (fun _ : Fin n => SheafOfModules.unit R) j
          exact congrArg (fun f => (f.val.app U).hom (v j)) hdiag
        · intro k _ hkj
          have hoff := biproduct.ι_π_ne (fun _ : Fin n => SheafOfModules.unit R) hkj
          exact congrArg (fun f => (f.val.app U).hom (v k)) hoff
        · intro h; exact absurd (Finset.mem_univ j) h }

private theorem isFiniteLocallyFreeOnSite_of_localGeneratorsData
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J RingCat.{w}} {M : SheafOfModules.{w} R}
    (q : SheafOfModules.LocalGeneratorsData.{w} M)
    (hq : q.IsLocallyFreeData)
    (hfin : ∀ i, Finite (q.generators i).I) :
    (Stacks.SheafOfModules.IsFiniteLocallyFreeOnSite M) := by
  intro U
  let Idx := Σ (W : C) (i : q.I), (W ⟶ U) × (W ⟶ q.X i)
  refine ⟨Idx, fun idx => idx.1, fun idx => idx.2.2.1, ?_, ?_⟩
  · refine J.superset_covering (fun W g hg => ?_) (q.coversTop U)
    rcases hg with ⟨i, ⟨h⟩⟩
    exact (Sieve.mem_ofArrows_iff _ _ _).2 ⟨⟨W, i, g, h⟩, 𝟙 W, (Category.id_comp g).symm⟩
  · rintro ⟨W, i, g, h⟩
    haveI : Finite (q.generators i).I := hfin i
    haveI : IsIso (q.generators i).π := hq.isIso i
    obtain ⟨n, ⟨eFin⟩⟩ := Finite.exists_equiv_fin (q.generators i).I
    let eFree : SheafOfModules.free (R := R.over (q.X i)) (q.generators i).I ≅
        M.over (q.X i) := asIso (q.generators i).π
    let cFree : IsColimit (Cofan.mk (M.over (q.X i))
        (fun k : Fin n => SheafOfModules.ιFree (eFin.symm k) ≫ eFree.hom)) := by
      refine Cofan.IsColimit.mk _ (fun s => eFree.inv ≫ Cofan.IsColimit.desc
        (SheafOfModules.isColimitFreeCofan (q.generators i).I)
        (fun a => s.inj (eFin a))) ?_ ?_
      · intro s k
        exact (Category.assoc _ _ _).trans
          ((congrArg (SheafOfModules.ιFree (eFin.symm k) ≫ ·) (Iso.hom_inv_id_assoc eFree _)).trans
            ((Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan (q.generators i).I)
              (fun a => s.inj (eFin a)) (eFin.symm k)).trans (congrArg s.inj (eFin.apply_symm_apply k))))
      · intro s m hm
        rw [Iso.eq_inv_comp]
        refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (q.generators i).I) _ _ fun a => ?_
        rw [Cofan.IsColimit.fac]
        have := hm (eFin a)
        simpa [Category.assoc, Equiv.symm_apply_apply] using this
    let cBipX : IsColimit (Cofan.mk (⨁ (fun _ : Fin n => SheafOfModules.unit (R.over (q.X i))))
        (biproduct.ι (fun _ : Fin n => SheafOfModules.unit (R.over (q.X i))))) :=
      Cofan.IsColimit.mk _ (fun s => biproduct.desc s.inj)
        (fun s k => biproduct.ι_desc _ k)
        (fun s m hm => biproduct.hom_ext' _ _ fun j => (hm j).trans (biproduct.ι_desc _ j).symm)
    let eBipX : ⨁ (fun _ : Fin n => SheafOfModules.unit (R.over (q.X i))) ≅ M.over (q.X i) :=
      cBipX.coconePointUniqueUpToIso cFree
    let BW : SheafOfModules.{w} (R.over W) := ⨁ (fun _ : Fin n => SheafOfModules.unit (R.over W))
    let cBipW : IsColimit (Cofan.mk BW (biproduct.ι (fun _ : Fin n => SheafOfModules.unit (R.over W)))) :=
      Cofan.IsColimit.mk _ (fun s => biproduct.desc s.inj)
        (fun s k => biproduct.ι_desc _ k)
        (fun s m hm => biproduct.hom_ext' _ _ fun j => (hm j).trans (biproduct.ι_desc _ j).symm)
    let eqObj (Z : (Over W)ᵒᵖ) :
        BW.val.obj Z ≃ₗ[(R.over W).obj.obj Z] (M.over W).val.obj Z :=
      let eW := biproductUnitEvalEquiv (R := R.over W) n Z
      let eX := biproductUnitEvalEquiv (R := R.over (q.X i)) n (op ((Over.map h).obj Z.unop))
      let eM := Stacks.SheafOfModules.Intrinsic.isoSectionsLinearEquiv eBipX (op ((Over.map h).obj Z.unop))
      { toFun := fun x => eM (eX.symm (eW x))
        invFun := fun y => eW.symm (eX (eM.symm y))
        left_inv := fun x => by
          change eW.symm (eX (eM.symm (eM (eX.symm (eW x))))) = x
          rw [eM.symm_apply_apply, eX.apply_symm_apply, eW.symm_apply_apply]
        right_inv := fun y => by
          change eM (eX.symm (eW (eW.symm (eX (eM.symm y))))) = y
          rw [eW.apply_symm_apply, eX.symm_apply_apply, eM.apply_symm_apply]
        map_add' := fun x y => by
          change eM (eX.symm (eW (x + y))) = eM (eX.symm (eW x)) + eM (eX.symm (eW y))
          rw [eW.map_add, eX.symm.map_add, eM.map_add]
        map_smul' := fun r x => by
          change eM (eX.symm (eW (r • x))) = r • eM (eX.symm (eW x))
          rw [eW.map_smul]
          exact (congrArg eM (eX.symm.map_smul r (eW x))).trans (eM.map_smul r _) }
    refine ⟨n, BW, biproduct.ι _, ⟨cBipW⟩, eqObj, ?_⟩
    intro Z₁ Z₂ f x
    let fX : op ((Over.map h).obj Z₁.unop) ⟶ op ((Over.map h).obj Z₂.unop) :=
      ((Over.map h).map f.unop).op
    have hnat1 : ∀ k : Fin n,
        ((biproduct.π (fun _ : Fin n => SheafOfModules.unit (R.over W)) k).val.app Z₂).hom (BW.val.map f x) =
          (R.obj.map f.unop.left.op).hom
            (((biproduct.π (fun _ : Fin n => SheafOfModules.unit (R.over W)) k).val.app Z₁).hom x) := fun k =>
      PresheafOfModules.naturality_apply
        (biproduct.π (fun _ : Fin n => SheafOfModules.unit (R.over W)) k).val f x
    have hnat2 : ∀ (k : Fin n) (r : R.obj.obj (op Z₁.unop.left)),
        ((biproduct.ι (fun _ : Fin n => SheafOfModules.unit (R.over (q.X i))) k).val.app
            (op ((Over.map h).obj Z₂.unop))).hom ((R.obj.map f.unop.left.op).hom r) =
          (⨁ (fun _ : Fin n => SheafOfModules.unit (R.over (q.X i)))).val.map fX
            (((biproduct.ι (fun _ : Fin n => SheafOfModules.unit (R.over (q.X i))) k).val.app
              (op ((Over.map h).obj Z₁.unop))).hom r) := fun k r =>
      (PresheafOfModules.naturality_apply
        (biproduct.ι (fun _ : Fin n => SheafOfModules.unit (R.over (q.X i))) k).val fX r)
    have hsum_eq :
        (biproductUnitEvalEquiv (R := R.over (q.X i)) n (op ((Over.map h).obj Z₂.unop))).symm
          (biproductUnitEvalEquiv (R := R.over W) n Z₂ (BW.val.map f x)) =
        (⨁ (fun _ : Fin n => SheafOfModules.unit (R.over (q.X i)))).val.map fX
          ((biproductUnitEvalEquiv (R := R.over (q.X i)) n (op ((Over.map h).obj Z₁.unop))).symm
            (biproductUnitEvalEquiv (R := R.over W) n Z₁ x)) := by
      change ∑ k : Fin n,
          ((biproduct.ι (fun _ : Fin n => SheafOfModules.unit (R.over (q.X i))) k).val.app
            (op ((Over.map h).obj Z₂.unop))).hom
            (((biproduct.π (fun _ : Fin n => SheafOfModules.unit (R.over W)) k).val.app Z₂).hom (BW.val.map f x)) =
        (⨁ (fun _ : Fin n => SheafOfModules.unit (R.over (q.X i)))).val.map fX
          (∑ k : Fin n, ((biproduct.ι (fun _ : Fin n => SheafOfModules.unit (R.over (q.X i))) k).val.app
            (op ((Over.map h).obj Z₁.unop))).hom
            (((biproduct.π (fun _ : Fin n => SheafOfModules.unit (R.over W)) k).val.app Z₁).hom x))
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hnat1 k, hnat2 k]
    have hnat3 := PresheafOfModules.naturality_apply eBipX.hom.val fX
      ((biproductUnitEvalEquiv (R := R.over (q.X i)) n (op ((Over.map h).obj Z₁.unop))).symm
        (biproductUnitEvalEquiv (R := R.over W) n Z₁ x))
    exact (congrArg (eBipX.hom.val.app (op ((Over.map h).obj Z₂.unop))).hom hsum_eq).trans hnat3

private theorem exists_localGeneratorsData_of_isFiniteLocallyFreeOnSite
    {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    [∀ Y : D, HasWeakSheafify (K.over Y) AddCommGrpCat.{w}]
    [∀ Y : D, (K.over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]
    {S : Sheaf K RingCat.{w}} {N : SheafOfModules.{w} S}
    (hN : (Stacks.SheafOfModules.IsFiniteLocallyFreeOnSite N)) :
    ∃ q' : SheafOfModules.LocalGeneratorsData.{w} N,
      q'.IsLocallyFreeData ∧ ∀ i, Finite (q'.generators i).I := by
  choose I V f hCov hFree using (Stacks.SheafOfModules.isFiniteLocallyFreeOnSite_iff_exists_cover_isColimit N).1 hN
  let Idx := Σ U : D, I U
  let X : Idx → D := fun idx => V idx.1 idx.2
  have hTop : K.CoversTop X := by
    intro U
    refine K.superset_covering (fun Z g hg => ?_) (hCov U)
    rcases (Sieve.mem_ofArrows_iff _ _ _).1 hg with ⟨i, a, rfl⟩
    exact ⟨⟨U, i⟩, ⟨a⟩⟩
  have hGen : ∀ idx : Idx,
      ∃ G : (N.over (X idx)).GeneratingSections, IsIso G.π ∧ Finite G.I := by
    rintro ⟨U, i⟩
    obtain ⟨n, ι, ⟨hc⟩⟩ := hFree U i
    let cUlift : IsColimit (Cofan.mk (N.over (V U i)) (fun k : ULift.{w} (Fin n) => ι k.down)) := by
      refine Cofan.IsColimit.mk _ (fun s => Cofan.IsColimit.desc hc (fun k => s.inj (ULift.up k))) ?_ ?_
      · intro s k
        exact Cofan.IsColimit.fac hc (fun k => s.inj (ULift.up k)) k.down
      · intro s m hm
        refine Cofan.IsColimit.hom_ext hc _ _ fun k => ?_
        rw [Cofan.IsColimit.fac]
        exact hm (ULift.up k)
    let s : ULift.{w} (Fin n) → (N.over (V U i)).sections :=
      fun k => (N.over (V U i)).unitHomEquiv (ι k.down)
    let eIso : SheafOfModules.free (R := S.over (V U i)) (ULift.{w} (Fin n)) ≅ N.over (V U i) :=
      (SheafOfModules.isColimitFreeCofan (ULift.{w} (Fin n))).coconePointUniqueUpToIso cUlift
    have hπ : (N.over (V U i)).freeHomEquiv.symm s = eIso.hom := by
      refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (ULift.{w} (Fin n))) _ _ fun k => ?_
      have h1 : SheafOfModules.ιFree k ≫ (N.over (V U i)).freeHomEquiv.symm s = ι k.down := by
        change (SheafOfModules.freeCofan (ULift.{w} (Fin n))).inj k ≫
          Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan (ULift.{w} (Fin n)))
            (fun j => (N.over (V U i)).unitHomEquiv.symm (s j)) = ι k.down
        rw [Cofan.IsColimit.fac]
        exact (N.over (V U i)).unitHomEquiv.symm_apply_apply (ι k.down)
      have h2 : SheafOfModules.ιFree k ≫ eIso.hom = ι k.down :=
        (SheafOfModules.isColimitFreeCofan (ULift.{w} (Fin n))).comp_coconePointUniqueUpToIso_hom cUlift ⟨k⟩
      exact h1.trans h2.symm
    have hIso : IsIso ((N.over (V U i)).freeHomEquiv.symm s) := by
      rw [hπ]; infer_instance
    haveI : Epi ((N.over (V U i)).freeHomEquiv.symm s) := inferInstance
    exact ⟨⟨ULift.{w} (Fin n), s, inferInstance⟩, hIso, inferInstance⟩
  choose G hGiso hGfin using hGen
  refine ⟨⟨Idx, X, hTop, G⟩, ⟨hGiso⟩, hGfin⟩

/-- Abstract step: module pullback along a ringed-topos morphism carries finite locally free
local generator data to finite locally free local generator data. -/
@[blueprint "module_pullback_preserves_finite_local_generators"]
theorem modulePullbackPreservesFiniteLocalGenerators
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify J (Type w)] [HasSheafify K (Type w)]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify K AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ Y : D, HasWeakSheafify (K.over Y) AddCommGrpCat.{w}]
    [∀ Y : D, (K.over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ Y : D, HasSheafify (K.over Y) AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    {M : SheafOfModules.{w} (ringCatSheaf R)}
    (q : SheafOfModules.LocalGeneratorsData.{w} M)
    (hq : q.IsLocallyFreeData)
    (hfin : ∀ i, Finite (q.generators i).I) :
    ∃ q' : SheafOfModules.LocalGeneratorsData.{w}
        ((Sheaf.modulePullback R S φ).obj M),
      q'.IsLocallyFreeData ∧ ∀ i, Finite (q'.generators i).I := by
  have hM : (Stacks.SheafOfModules.IsFiniteLocallyFreeOnSite M) :=
    isFiniteLocallyFreeOnSite_of_localGeneratorsData q hq hfin
  obtain ⟨f, _, _, _, ⟨ePull⟩⟩ := modulePullback_iso_stacksPullback R S φ
  have hPB : (Stacks.SheafOfModules.IsFiniteLocallyFreeOnSite (f.pullbackModules.obj M)) :=
    Stacks.Sheaves.FinitePresentation.isFiniteLocallyFreeOnSite_pullbackModules f M hM
  have hN : (Stacks.SheafOfModules.IsFiniteLocallyFreeOnSite ((Sheaf.modulePullback R S φ).obj M)) :=
    Stacks.SheafOfModules.Intrinsic.isFiniteLocallyFreeOnSite_of_iso (ePull.app M).symm hPB
  exact exists_localGeneratorsData_of_isFiniteLocallyFreeOnSite hN

end HodgeAtoms.Stack
