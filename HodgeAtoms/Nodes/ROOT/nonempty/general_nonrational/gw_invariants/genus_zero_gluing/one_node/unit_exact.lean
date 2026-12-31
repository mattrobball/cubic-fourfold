module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.structure_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.single_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.unit_key
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.closed_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.tensor_unit_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_square

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
local notation "Pull(" f "," hS "," hX ")" =>
  Sheaf.modulePullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism f hS hX)
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

/-- The unit of module pullback along `l` at a finite locally free module is the tensor product
of the restriction of the structure sheaf with the module, transported along the projection
formula isomorphism. -/
theorem pull_unit_eq_inn {U P : StackInGroupoids.{0}} (hU : IsDeligneMumford U)
    (hP : IsDeligneMumford P) (l : StackInGroupoids.Hom P U)
    (N : DifferentialStackModules U)
    (hN : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf Ret[U]) N) :
    ∃ e : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism l hU hP)).obj
          (𝟙_ (DifferentialStackModules P)) ⊗ N ≅
        (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism l hU hP)).obj
          ((Sheaf.modulePullback Ret[U] Ret[P]
            (inducedEtaleRingedToposMorphism l hU hP)).obj N),
      (Pull(l,hU,hP)).unit.app N =
        (λ_ N).inv ≫ (tensorRight N).map
          (CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon
            (inducedEtaleRingedToposMorphism l hU hP)) ≫ e.hom := by
  obtain ⟨N', ⟨p1⟩, -⟩ := exists_exactPairings N hN
  letI : ExactPairing N' N := p1
  letI : (Sheaf.modulePullback Ret[U] Ret[P]
      (inducedEtaleRingedToposMorphism l hU hP)).Monoidal :=
    Sheaf.modulePullbackMonoidal Ret[U] Ret[P] (inducedEtaleRingedToposMorphism l hU hP)
  letI : (Sheaf.modulePullback Ret[U] Ret[P]
      (inducedEtaleRingedToposMorphism l hU hP)).Additive :=
    (HodgeAtoms.Stack.modulePullback_moduleDirectImage_additive l hU hP).1
  refine ⟨{
    hom := (Stacks.CategoryTheory.Adjunction.tensorRightProjectionIso
        (Pull(l,hU,hP)) N N').inv.app
        (𝟙_ (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf Ret[P]))) ≫
        (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism l hU hP)).map
          (λ_ ((Sheaf.modulePullback Ret[U] Ret[P]
            (inducedEtaleRingedToposMorphism l hU hP)).obj N)).hom,
    inv := (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism l hU hP)).map
          (λ_ ((Sheaf.modulePullback Ret[U] Ret[P]
            (inducedEtaleRingedToposMorphism l hU hP)).obj N)).inv ≫
        (Stacks.CategoryTheory.Adjunction.tensorRightProjectionIso
          (Pull(l,hU,hP)) N N').hom.app _,
    hom_inv_id := by
      have hmap : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism l hU hP)).map
            (λ_ ((Sheaf.modulePullback Ret[U] Ret[P]
              (inducedEtaleRingedToposMorphism l hU hP)).obj N)).hom ≫
          (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism l hU hP)).map
            (λ_ ((Sheaf.modulePullback Ret[U] Ret[P]
              (inducedEtaleRingedToposMorphism l hU hP)).obj N)).inv = 𝟙 _ := by
        rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
      simp only [Category.assoc, reassoc_of% hmap, Category.id_comp]
      exact Iso.inv_hom_id_app _ _,
    inv_hom_id := by
      simp only [Category.assoc,
        reassoc_of% (Iso.hom_inv_id_app
          (Stacks.CategoryTheory.Adjunction.tensorRightProjectionIso (Pull(l,hU,hP)) N N')
          (𝟙_ (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf Ret[P])))),
        Category.id_comp, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id] }, ?_⟩
  have hη : Functor.OplaxMonoidal.η (Sheaf.modulePullback Ret[U] Ret[P]
      (inducedEtaleRingedToposMorphism l hU hP)) =
      HodgeAtoms.modulePullbackUnitMap Ret[U] Ret[P]
        (inducedEtaleRingedToposMorphism l hU hP) :=
    (HodgeAtoms.modulePullbackUnitMap_eq Ret[U] Ret[P]
      (inducedEtaleRingedToposMorphism l hU hP)).symm
  have hkey := HodgeAtoms.modulePullback_map_inn_counit l hU hP N N' hη
  apply ((Pull(l,hU,hP)).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_symm_apply]
  rw [hkey]
  exact (Pull(l,hU,hP)).left_triangle_components N

/-- Let `U` consist of two closed pieces meeting in `Z`. A vector bundle on `U` is the kernel of the
difference of the two values on `Z` of its restrictions to the pieces, and restriction to each piece is
an epimorphism. -/
theorem exists_unit_shortExact {U L R Z : StackInGroupoids.{0}} (hU : IsDeligneMumford U)
    (hL : IsDeligneMumford L) (hR : IsDeligneMumford R) (hZ : IsDeligneMumford Z)
    (l : StackInGroupoids.Hom L U) (r : StackInGroupoids.Hom R U) (z : StackInGroupoids.Hom Z U)
    (hl : HodgeAtoms.Stack.IsClosedImmersion l) (hr : HodgeAtoms.Stack.IsClosedImmersion r)
    (hz : HodgeAtoms.Stack.IsClosedImmersion z)
    (_ : FunctionsGlue hU hL hR hZ l r z) (N : DifferentialStackModules U)
    (hN : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf Ret[U]) N) :
    Epi (Pull(l,hU,hL).unit.app N) ∧ Epi (Pull(r,hU,hR).unit.app N) ∧
    ∃ (f : _ ⟶ _) (g : _ ⟶ _) (_ : Pull(l,hU,hL).unit.app N ≫ f = Pull(z,hU,hZ).unit.app N)
      (_ : Pull(r,hU,hR).unit.app N ≫ g = Pull(z,hU,hZ).unit.app N)
      (w : biprod.lift (Pull(l,hU,hL).unit.app N) (Pull(r,hU,hR).unit.app N) ≫
        biprod.desc f (-g) = 0), (ShortComplex.mk _ _ w).ShortExact := by
  obtain ⟨f₀, g₀, hf₀, hg₀, hpull, hf₀epi⟩ := ‹FunctionsGlue hU hL hR hZ l r z›
  obtain ⟨eL, heL⟩ := pull_unit_eq_inn hU hL l N hN
  obtain ⟨eR, heR⟩ := pull_unit_eq_inn hU hR r N hN
  obtain ⟨eZ, heZ⟩ := pull_unit_eq_inn hU hZ z N hN
  obtain ⟨N', ⟨p1⟩, ⟨p2⟩⟩ := exists_exactPairings N hN
  letI : ExactPairing N' N := p1
  letI : ExactPairing N N' := p2
  haveI : (tensorRight N).IsLeftAdjoint := ⟨tensorRight N', ⟨tensorRightAdjunction N N'⟩⟩
  haveI : PreservesLimitsOfSize.{0, 0} (tensorRight N) :=
    (tensorRightAdjunction N' N).rightAdjoint_preservesLimits
  exact tensorPullbackUnitExact hpull hf₀ hg₀ (closedImmersionRestrictionEpi hU hL l hl)
    (closedImmersionRestrictionEpi hU hR r hr) hf₀epi (tensorRight N) (λ_ N) eL eR eZ heL heR heZ

end HodgeAtoms.Stack
