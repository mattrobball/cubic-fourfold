module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.boundary.section
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.functor_class
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.cycle_class.locally_boundary.realized

/-!
# Classes given by sections of the pullback of a dual complex
-/

public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Let `P` be a complex of modules, and let `φ : Z ⟶ Z'` and `ρ`, from the pullback of the signed dual of `P` to `Z'`, be
isomorphisms in the derived category. Two sections `c`, `c'` of the homology of `Z` in degree one, which `φ` sends to the images
under `ρ` of the classes of sections `z`, `z'` of the pullback of the dual of the term of `P` in degree minus one, are equal
exactly when `z - z'` is locally the image of a section of the pullback of the dual of the term in degree zero. -/
theorem homologyClass_eq_iff_locally_pulledDual
    {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (R : Sheaf J CommRingCat.{u + 1}) (T : Sheaf K CommRingCat.{u + 1}) (v : RingedToposMorphism R T)
    [(modulePullback R T v).Additive]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf T))]
    [HasDerivedCategory.{u + 1} (Sheaf K AddCommGrpCat.{u + 1})]
    (P : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf R)) ℤ) :
    let forgetGlobal : SheafOfModules.{u + 1} (ringCatSheaf T) ⥤ Sheaf K AddCommGrpCat.{u + 1} :=
      SheafOfModules.toSheaf (ringCatSheaf T)
    let dualR := MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)))
    let PD := ((modulePullback R T v).mapHomologicalComplex (ComplexShape.up ℤ)).obj ((sheafCochainDual R).obj (op P))
    let x : (modulePullback R T v).obj (dualR.obj (op (P.X (-1)))) ⟶ PD.X 1 :=
      (modulePullback R T v).map (CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1 :
        ((sheafCochainDual R).obj (op P)).X 1 ≅ dualR.obj (op (P.X (-1)))).inv
    ∀ (hx : x ≫ PD.d 1 2 = 0) {Z Z' : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf T))} (φ : Z ⟶ Z')
      (_ : IsIso φ) (ρ : DerivedCategory.Q.obj PD ⟶ Z') (_ : IsIso ρ) (W : D)
      {c c' : ((DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{u + 1}) 1).obj
        (forgetGlobal.mapDerivedCategory.obj Z)).obj.obj (op W)}
      {z z' : ((modulePullback R T v).obj (dualR.obj (op (P.X (-1))))).val.obj (op W)}
      (_ : ((DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{u + 1}) 1).map
          (forgetGlobal.mapDerivedCategory.map φ)).hom.app (op W) c =
        (derivedCycleClass ((forgetGlobal.mapHomologicalComplex (ComplexShape.up ℤ)).obj PD) (forgetGlobal.map x)
            (map_cycle_d forgetGlobal PD x hx) ≫
          (DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{u + 1}) 1).map
            (forgetGlobal.mapDerivedCategoryFactors.inv.app PD ≫
              forgetGlobal.mapDerivedCategory.map ρ)).hom.app (op W) z)
      (_ : ((DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{u + 1}) 1).map
          (forgetGlobal.mapDerivedCategory.map φ)).hom.app (op W) c' =
        (derivedCycleClass ((forgetGlobal.mapHomologicalComplex (ComplexShape.up ℤ)).obj PD) (forgetGlobal.map x)
            (map_cycle_d forgetGlobal PD x hx) ≫
          (DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{u + 1}) 1).map
            (forgetGlobal.mapDerivedCategoryFactors.inv.app PD ≫
              forgetGlobal.mapDerivedCategory.map ρ)).hom.app (op W) z'),
      c = c' ↔ ∃ S ∈ K W, ∀ ⦃W' : D⦄ (f : W' ⟶ W), S f →
        ∃ a : ((modulePullback R T v).obj (dualR.obj (op (P.X 0)))).val.obj (op W'),
          ((modulePullback R T v).map ((pre (P.d (-1) 0)).app
            (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R))))).val.app (op W') a =
          ((modulePullback R T v).obj (dualR.obj (op (P.X (-1))))).val.map f.op (z - z') := by
  refine fun hx Z Z' φ hφ ρ hρ W c c' z z' hc hc' => ?_
  refine (homologyClass_eq_iff_locally_boundary (SheafOfModules.toSheaf (ringCatSheaf T)) _ hx φ hφ ρ hρ W hc
    hc').trans ?_
  refine exists_congr fun S => and_congr_right fun _ => forall_congr' fun W' => forall_congr' fun f =>
    forall_congr' fun _ => ?_
  exact exists_boundary_iff_section R T v P W' _

end HodgeAtoms.Stack
