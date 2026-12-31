module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pasting_pullback_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf Bicategory TauCeti.AlgebraicGeometry

open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

open HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

/-- Pasting coherence for the nodal cartesian derived comparison: the derived base-change
comparison of the horizontal paste of two composable 2-cartesian squares of Deligne–Mumford
stacks agrees, at one object, with the two inner comparisons glued by the composite pullback
comparisons. The hypothesis is the defining equation of the outer square's 2-cell as the pasted
horizontal composite. This is part (3) of the conclusion of `relativeDualityVectorBundle`,
stated over the data it uses, and it is proved from `HodgeAtoms.Stack.dmEtaleDerivedPasting`
and `HodgeAtoms.Stack.dmEtaleDerivedPastingMate`. -/
theorem nodalCartesianDerivedComparison_pasting
    {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    {Y T Z W : StackInGroupoids.{u}}
    {g : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {q : StackInGroupoids.Hom Y T} {j : StackInGroupoids.Hom W T}
    {i : StackInGroupoids.Hom Z Y} {r : StackInGroupoids.Hom Z W}
    (sq₁ : Square[Y.toSchPseudofunctor; k, q; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; i, r; q, j])
    (outer : Square[Z.toSchPseudofunctor; i.vcomp k, r; f, j.vcomp g])
    [IsIso (Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
      (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom)]
    (hpast : cartesianSquareCell outer =
      asIso (Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
        (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom))
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (C : DerivedCategory.{u + 1} (Mod[X])) :
    nodalCartesianDerivedComparison outer hX hS hZ hW C ≫
        (R(E[r,hW,hZ])).map ((dmDerivedPullbackCompIso k i hX hY hZ).hom.app C) =
      (dmDerivedPullbackCompIso g j hS hT hW).hom.app ((R(E[f,hS,hX])).obj C) ≫
        (dmStackDerivedPullback j hT hW).map
          (nodalCartesianDerivedComparison sq₁ hX hS hY hT C) ≫
        nodalCartesianDerivedComparison sq₂ hY hT hZ hW
          ((dmStackDerivedPullback k hX hY).obj C) := by
  rw [nodalCartesianDerivedComparison_def sq₁ hX hS hY hT C,
    nodalCartesianDerivedComparison_def sq₂ hY hT hZ hW
      ((dmStackDerivedPullback k hX hY).obj C),
    nodalCartesianDerivedComparison_def outer hX hS hZ hW C,
    HodgeAtoms.Stack.dmDerivedBaseChangeComparisonOfCell_eq f g k q
      (cartesianSquareCell sq₁) hX hS hY hT (dmDerivedPullbackCompIso g q hS hT hY)
      (dmDerivedPullbackCompIso f k hS hX hY),
    HodgeAtoms.Stack.dmDerivedBaseChangeComparisonOfCell_eq q j i r
      (cartesianSquareCell sq₂) hY hT hZ hW (dmDerivedPullbackCompIso j r hT hW hZ)
      (dmDerivedPullbackCompIso q i hT hY hZ),
    HodgeAtoms.Stack.dmDerivedBaseChangeComparisonOfCell_eq f (j.vcomp g) (i.vcomp k) r
      (cartesianSquareCell outer) hX hS hZ hW (dmDerivedPullbackCompIso (j.vcomp g) r hS hW hZ)
      (dmDerivedPullbackCompIso f (i.vcomp k) hS hX hZ)]
  have hpasted : (dmDerivedPullbackCompIso (j.vcomp g) r hS hW hZ).symm ≪≫
        (dmEtaleDerivedTwoMorphism hS hZ (cartesianSquareCell outer)).symm ≪≫
        dmDerivedPullbackCompIso f (i.vcomp k) hS hX hZ =
      Functor.isoWhiskerRight (dmDerivedPullbackCompIso g j hS hT hW)
          (dmStackDerivedPullback r hW hZ) ≪≫
        Functor.isoWhiskerLeft (dmStackDerivedPullback g hS hT)
          ((dmDerivedPullbackCompIso j r hT hW hZ).symm ≪≫
            (dmEtaleDerivedTwoMorphism hT hZ (cartesianSquareCell sq₂)).symm ≪≫
            dmDerivedPullbackCompIso q i hT hY hZ) ≪≫
        Functor.isoWhiskerRight
          ((dmDerivedPullbackCompIso g q hS hT hY).symm ≪≫
            (dmEtaleDerivedTwoMorphism hS hY (cartesianSquareCell sq₁)).symm ≪≫
            dmDerivedPullbackCompIso f k hS hX hY)
          (dmStackDerivedPullback i hY hZ) ≪≫
        Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
          (dmDerivedPullbackCompIso k i hX hY hZ).symm :=
    HodgeAtoms.Stack.dmEtaleDerivedPasting hS hX hY hT hW hZ f sq₁ sq₂ outer hpast
  rw [hpasted]
  rw [show (Functor.isoWhiskerRight (dmDerivedPullbackCompIso g j hS hT hW)
            (dmStackDerivedPullback r hW hZ) ≪≫
          Functor.isoWhiskerLeft (dmStackDerivedPullback g hS hT)
            ((dmDerivedPullbackCompIso j r hT hW hZ).symm ≪≫
              (dmEtaleDerivedTwoMorphism hT hZ (cartesianSquareCell sq₂)).symm ≪≫
              dmDerivedPullbackCompIso q i hT hY hZ) ≪≫
          Functor.isoWhiskerRight
            ((dmDerivedPullbackCompIso g q hS hT hY).symm ≪≫
              (dmEtaleDerivedTwoMorphism hS hY (cartesianSquareCell sq₁)).symm ≪≫
              dmDerivedPullbackCompIso f k hS hX hY)
            (dmStackDerivedPullback i hY hZ) ≪≫
          Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
            (dmDerivedPullbackCompIso k i hX hY hZ).symm).hom =
        (Functor.whiskerRight (dmDerivedPullbackCompIso g j hS hT hW).hom
            (dmStackDerivedPullback r hW hZ) ≫
          ((Functor.whiskerLeft (dmStackDerivedPullback g hS hT)
                ((dmDerivedPullbackCompIso j r hT hW hZ).symm ≪≫
                  (dmEtaleDerivedTwoMorphism hT hZ (cartesianSquareCell sq₂)).symm ≪≫
                  dmDerivedPullbackCompIso q i hT hY hZ).hom ≫
              Functor.whiskerRight
                ((dmDerivedPullbackCompIso g q hS hT hY).symm ≪≫
                  (dmEtaleDerivedTwoMorphism hS hY (cartesianSquareCell sq₁)).symm ≪≫
                  dmDerivedPullbackCompIso f k hS hX hY).hom
                (dmStackDerivedPullback i hY hZ) :
              (dmStackDerivedPullback g hS hT ⋙ dmStackDerivedPullback j hT hW) ⋙
                  dmStackDerivedPullback r hW hZ ⟶
                dmStackDerivedPullback f hS hX ⋙ dmStackDerivedPullback k hX hY ⋙
                  dmStackDerivedPullback i hY hZ)) ≫
          Functor.whiskerLeft (dmStackDerivedPullback f hS hX)
            (dmDerivedPullbackCompIso k i hX hY hZ).inv) from by
      simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
        Iso.symm_hom, Category.assoc]]
  rw [HodgeAtoms.Stack.dmEtaleDerivedPastingMate hS hX hY hT hW hZ f sq₁ sq₂ C]
  have hc : (dmDerivedPullbackCompIso k i hX hY hZ).inv.app C ≫
      (dmDerivedPullbackCompIso k i hX hY hZ).hom.app C = 𝟙 _ := by
    rw [← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app]
  simp only [Category.assoc]
  rw [← Functor.map_comp, hc]
  simp

end HodgeAtoms
