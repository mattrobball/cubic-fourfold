module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import Mathlib.Algebra.Group.MinimalAxioms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImageObject

/-!
# Inverse image of sheaves of modules

The data are the transported sectionwise operations. The coefficient ring is
exactly `ringedInverseImage`, with its existing underlying-set comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal Functor.Monoidal
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}










/-- The module morphism has the prescribed inverse-image underlying map. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image.map"]
noncomputable def moduleInverseImageMap (f : GeometricMorphism J K)
    (A : Sheaf J CommRingCat.{w})
    {M N : SheafOfModules.{w} (ringCatSheaf A)} (h : M ⟶ N) :
    moduleInverseImageObject f A M ⟶ moduleInverseImageObject f A N where
  val := PresheafOfModules.homMk (moduleInverseImageAbelianMap f A h)
    (fun V r m => by
      have hs :
        (moduleInverseImageOperations f A M).2.2.2 ≫ f.L.map ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map h) =
          (((sheafCompose K (forget CommRingCat.{w})).obj ((ringedInverseImage f).obj A)) ◁ f.L.map ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map h)) ≫ (moduleInverseImageOperations f A N).2.2.2
        := by
        let : @BraidedCategory (Sheaf J (Type w)) _
            CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
          BraidedCategory.ofCartesianMonoidalCategory
        let : @BraidedCategory (Sheaf K (Type w)) _
            CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
          BraidedCategory.ofCartesianMonoidalCategory
        let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
        let : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
        let X := (SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M
        let Y := (SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj N
        let T := ((sheafCompose J (forget CommRingCat.{w})).obj A)
        let S := ((sheafCompose K (forget CommRingCat.{w})).obj ((ringedInverseImage f).obj A))
        let φ : X ⟶ Y := (SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map h
        let e : f.L.obj T ≅ S := (RingedToposMorphism.underlyingInverseImageIdentification f).app A
        have hs : moduleSheafScalarAction A M ≫ φ = T ◁ φ ≫ moduleSheafScalarAction A N := by
          apply InducedCategory.hom_ext
          ext V x
          exact (h.val.app V).hom.map_smul x.1 x.2
        change (e.inv ▷ f.L.obj X ≫ Functor.LaxMonoidal.μ f.L T X ≫
            f.L.map (moduleSheafScalarAction A M)) ≫ f.L.map φ =
          S ◁ f.L.map φ ≫ e.inv ▷ f.L.obj Y ≫ Functor.LaxMonoidal.μ f.L T Y ≫
            f.L.map (moduleSheafScalarAction A N)
        erw [Category.assoc, Category.assoc, ← f.L.map_comp,
          MonoidalCategory.whisker_exchange_assoc e.inv (f.L.map φ),
          Functor.LaxMonoidal.μ_natural_right_assoc f.L T φ,
          ← f.L.map_comp, hs]
        rfl
      exact ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hs) V) (r, m))


end CategoryTheory.Sheaf
