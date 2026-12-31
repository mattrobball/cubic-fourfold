module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.dm_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.smooth_single
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.atlas_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.section_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.descent_zero_of_section

import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory.Pretriangulated
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped CategoryTheory.Triangulated Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))
local notation "D(" X ")" => schemeStack_isDeligneMumford X

set_option backward.isDefEq.respectTransparency false in
/-- The cotangent comparison along a section of a smooth projection has
a vector bundle as its fibre, also after a change of source by an isomorphism. -/
theorem affineObstruction_smooth_section
    {W : StackInGroupoids.{u}} {U V : Scheme.{u}} (hW : IsDeligneMumford W)
    (p : StackInGroupoids.Hom W (schemeStack U))
    (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (σ : StackInGroupoids.Hom (schemeStack U) W)
    (hs : σ ≫ p ≅ 𝟙 (schemeStack U).toSchPseudofunctor)
    {f : StackInGroupoids.Hom W (schemeStack V)}
    {b : StackInGroupoids.Hom (schemeStack U) (schemeStack V)}
    (e : σ ≫ f ≅ b ≫ 𝟙 (schemeStack V).toSchPseudofunctor)
    (C : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation b)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (O(W)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (O(schemeStack U)))]
    {L : DerivedCategory (SheafOfModules.{u+1} (O(schemeStack U)))}
    (i : L ≅ (dmStackDerivedPullback σ hW (D(U))).obj
      (C.cotangentObject hW (D(V)).isAlgebraicStack)) :
    let d := i.hom ≫ (RelativeDmCotangentDescent hW (D(U)) (D(V)).isAlgebraicStack
      (D(V)).isAlgebraicStack f b σ (𝟙 (schemeStack V).toSchPseudofunctor) e C B).val
    ∃ F : SheafOfModules.{u+1} (O(schemeStack U)),
      SheafOfModules.isFiniteLocallyFree (O(schemeStack U)) F ∧
      ∃ (m : (DerivedCategory.singleFunctor _ 0).obj F ⟶ L)
        (c : B.cotangentObject (D(U)) (D(V)).isAlgebraicStack ⟶
          ((DerivedCategory.singleFunctor _ 0).obj F)⟦(1 : ℤ)⟧),
        Triangle.mk m d c ∈ distTriang _ := by
  intro d
  let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hW
    (D(U)).isAlgebraicStack (schemeStackSmoothAtlas U)
  let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap (𝟙 U))
    (D(U)) (D(U)).isAlgebraicStack (schemeStackSmoothAtlas U)
  let hi : 𝟙 (schemeStack U).toSchPseudofunctor ≅ schemeStackMap (𝟙 U) :=
    (eqToIso (C := (schemeStack U).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor) (HodgeAtoms.Stack.schemeStackMap_id_eq (X := U))).symm
  let t := hs ≪≫ hi ≪≫
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (schemeStackMap (𝟙 U))).symm
  obtain ⟨_, _, hT⟩ := affineObstruction_dm_triangle hW (D(U)) (D(V)) σ e C B
  obtain ⟨_, _, hS⟩ := affineObstruction_dm_triangle hW (D(U)) (D(U)) σ t A I
  obtain ⟨F, hF, ⟨j⟩⟩ := affineObstruction_smooth_single A hW hp σ (D(U))
  obtain ⟨m, c, ht⟩ := affineObstruction_section_triangle hT hS (isZero_identityPresentation U I)
    (Iso.refl _) j.symm i (Iso.refl _)
  refine ⟨F, hF, m, c, ?_⟩
  simp only [Iso.refl_inv, Category.comp_id] at ht
  exact ht

end HodgeAtoms.Stack
