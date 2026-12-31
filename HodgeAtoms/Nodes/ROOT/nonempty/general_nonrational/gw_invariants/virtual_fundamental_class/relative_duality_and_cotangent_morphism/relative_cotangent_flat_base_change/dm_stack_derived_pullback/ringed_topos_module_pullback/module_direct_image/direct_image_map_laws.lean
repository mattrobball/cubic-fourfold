module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.direct_image_module_over_direct_image_ring
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

set_option linter.style.haveILetI false in
/-- Direct image of a module morphism preserves addition and the action of R
obtained by restricting scalars along the adjoint structure map. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.direct_image_map_laws"]
theorem moduleDirectImageMapLaws
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S) :
    let a := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
      (((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv R S)
        φ.structureMap)
    let O := fun M => (SheafOfModules.restrictScalars a).obj
      (moduleDirectImageOverDirectImageRing φ M)
    let F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})) ⋙ φ.geometric.R
    ∀ {M N : SheafOfModules.{w} (ringCatSheaf S)} (h : M ⟶ N) (V : Cᵒᵖ),
      (∀ x y : (O M).val.obj V,
        (F.map h).hom.app V (x + y) =
          @Add.add ((O N).val.obj V) inferInstance
          ((F.map h).hom.app V x) ((F.map h).hom.app V y)) ∧
      (∀ (r : (ringCatSheaf R).obj.obj V) (x : (O M).val.obj V),
        (F.map h).hom.app V (r • x) = @SMul.smul ((ringCatSheaf R).obj.obj V) ((O N).val.obj V)
          inferInstance r ((F.map h).hom.app V x)) := by
  intro a O F M N h V
  let f := φ.geometric
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.R := inferInstance
  letI : f.R.Braided := Functor.Braided.ofChosenFiniteProducts f.R
  let under := SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})
  let XM := under.obj M
  let XN := under.obj N
  let φu : XM ⟶ XN := under.map h
  letI : AddGrpObj XM := moduleSheafAdditiveObject S M
  letI : AddGrpObj XN := moduleSheafAdditiveObject S N
  letI : AddGrpObj (f.R.obj XM) := f.R.addGrpObjObj
  letI : AddGrpObj (f.R.obj XN) := f.R.addGrpObjObj
  let SR := (sheafCompose K (forget CommRingCat.{w})).obj S
  let actM : f.R.obj SR ⊗ f.R.obj XM ⟶ f.R.obj XM :=
    μ f.R SR XM ≫ f.R.map (moduleSheafScalarAction S M)
  let actN : f.R.obj SR ⊗ f.R.obj XN ⟶ f.R.obj XN :=
    μ f.R SR XN ≫ f.R.map (moduleSheafScalarAction S N)
  have hAddUnder : AddMonObj.add (X := XM) ≫ φu =
      (φu ⊗ₘ φu) ≫ AddMonObj.add (X := XN) := by
    apply InducedCategory.hom_ext
    ext W z
    exact (h.val.app W).hom.map_add z.1 z.2
  have hAddPush : AddMonObj.add (X := f.R.obj XM) ≫ f.R.map φu =
      (f.R.map φu ⊗ₘ f.R.map φu) ≫ AddMonObj.add (X := f.R.obj XN) := by
    dsimp [Functor.addMonObjObj]
    rw [Category.assoc, ← f.R.map_comp, hAddUnder, f.R.map_comp]
    erw [← μ_natural_assoc]
    congr 1
  have hSmulUnder : moduleSheafScalarAction S M ≫ φu =
      (SR ◁ φu) ≫ moduleSheafScalarAction S N := by
    apply InducedCategory.hom_ext
    ext W z
    exact (h.val.app W).hom.map_smul z.1 z.2
  have hSmulPush : actM ≫ f.R.map φu =
      (f.R.obj SR ◁ f.R.map φu) ≫ actN := by
    dsimp [actM, actN]
    rw [Category.assoc, ← f.R.map_comp, hSmulUnder, f.R.map_comp]
    erw [← μ_natural_right_assoc]
    congr 1
  constructor
  · intro x y
    have hx : x + y = (AddMonObj.add (X := f.R.obj XM)).hom.app V (x, y) := by
      rfl
    have happ := ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hAddPush) V) (x, y)
    rw [hx]
    change (ConcreteCategory.hom ((F.map h).hom.app V))
        ((AddMonObj.add (X := f.R.obj XM)).hom.app V (x, y)) =
      (AddMonObj.add (X := f.R.obj XN)).hom.app V
        ((F.map h).hom.app V x, (F.map h).hom.app V y)
    exact happ
  · intro r x
    dsimp only [O, SheafOfModules.restrictScalars_obj_val,
      PresheafOfModules.restrictScalars_obj, PresheafOfModules.restrictScalarsObj_obj] at r x ⊢
    let fR := RingCat.Hom.hom (a.hom.app V)
    let x0 : (ModuleCat.restrictScalars fR).obj
        ((moduleDirectImageOverDirectImageRing φ M).val.obj V) := x
    let y0 : (ModuleCat.restrictScalars fR).obj
        ((moduleDirectImageOverDirectImageRing φ N).val.obj V) := (F.map h).hom.app V x
    have hR := ModuleCat.restrictScalars.smul_def fR r y0
    erw [ModuleCat.restrictScalars.smul_def]
    change (ConcreteCategory.hom ((F.map h).hom.app V)) _ = r • y0
    rw [hR]
    let s := fR r
    let xS : (moduleDirectImageOverDirectImageRing φ M).val.obj V := x0
    let yS : (moduleDirectImageOverDirectImageRing φ N).val.obj V := y0
    have hx : s • xS = actM.hom.app V (s, xS) := by
      rfl
    have hy : s • yS = actN.hom.app V (s, yS) := by
      rfl
    have happ := ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hSmulPush) V) (s, xS)
    erw [hx, hy]
    exact happ

end CategoryTheory.Sheaf
