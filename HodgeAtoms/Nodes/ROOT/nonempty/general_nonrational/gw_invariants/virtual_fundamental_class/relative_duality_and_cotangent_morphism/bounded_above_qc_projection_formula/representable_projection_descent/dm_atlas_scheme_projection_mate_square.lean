module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_atlas_scheme_projection_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.projection_morphism_monoidal_mate_square

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

namespace HodgeAtoms.Stack

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] _root_.Child1
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet" X => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- The mate of the derived triangle comparison makes the two atlas projection
morphism composites agree. -/
@[blueprint "dm_atlas_scheme_projection_mate_square"]
theorem dmAtlasSchemeProjectionMateSquare
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (T : SmoothAtlas S.toSchPseudofunctor)
    (U : Scheme.{u})
    (e : Bicategory.Equivalence (schemeStack U).toSchPseudofunctor
      (twoFibreProductStack f T.map).toSchPseudofunctor)
    (k : U ⟶ T.U)
    (a : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack U).toSchPseudofunctor)
      (G := (schemeStack T.U).toSchPseudofunctor))
      (e.hom.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f T.map)) (schemeStackMap k))
    (hP : IsDeligneMumford (twoFibreProductStack f T.map)) :
    let hT : IsDeligneMumford (schemeStack T.U) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T.U)
    let hU : IsDeligneMumford (schemeStack U) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let P := twoFibreProductStack f T.map
    let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f T.map
    let q : StackInGroupoids.Hom P (schemeStack T.U) := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f T.map
    let ρ := inducedEtaleRingedToposMorphism q hT hP
    let i := inducedEtaleRingedToposMorphism e.hom hP hU
    let ν := inducedEtaleRingedToposMorphism (schemeStackMap k) hT hU
    let Lπ := ringedToposTotalLeftPullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism p hX hP)
    let Lρ := ringedToposTotalLeftPullback.{u + 1} _ _ ρ
    let Li := ringedToposTotalLeftPullback.{u + 1} _ _ i
    let Lν := ringedToposTotalLeftPullback.{u + 1} _ _ ν
    letI : Li.Braided := pullback_symmetric_monoidal _ _ i
    let γρ := (canonicalProjectionMorphism.{u + 1} _ _ ρ).1
    let γν := (canonicalProjectionMorphism.{u + 1} _ _ ν).1
    let α := dmEtaleDerivedTriangleComparison q e.hom (schemeStackMap k) a hP hT hU
    let β := mateEquiv (derivedPullbackDirectImageAdjunction _ _ ρ).derivedAdj
      (derivedPullbackDirectImageAdjunction _ _ ν).derivedAdj
      ((Functor.leftUnitor Lν).hom ≫ α.inv)
    ∀ (B : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Oet P)))
      (J : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Oet (schemeStack T.U)))),
      γρ B J ≫ β.app (B ⊗ Lρ.obj J) ≫
        (unboundedTotalDirectImage ν).map ((Functor.Monoidal.μIso Li B (Lρ.obj J)).inv ≫
          tensorHom (𝟙 (Li.obj B)) (α.hom.app J)) =
        tensorHom (β.app B) (𝟙 J) ≫ γν (Li.obj B) J := by
  intro hT hU P p q ρ i ν Lπ Lρ Li Lν γρ γν α β B J
  letI : Li.Braided := pullback_symmetric_monoidal _ _ i
  letI : Lρ.Braided := pullback_symmetric_monoidal _ _ ρ
  letI : Lν.Braided := pullback_symmetric_monoidal _ _ ν
  letI : (dmStackDerivedPullback q hT hP).Braided :=
    Sheaf.pullback_symmetric_monoidal _ _
      (inducedEtaleRingedToposMorphism q hT hP)
  letI : (dmStackDerivedPullback e.hom hP hU).Braided :=
    Sheaf.pullback_symmetric_monoidal _ _
      (inducedEtaleRingedToposMorphism e.hom hP hU)
  letI : (dmStackDerivedPullback (schemeStackMap k) hT hU).Braided :=
    Sheaf.pullback_symmetric_monoidal _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap k) hT hU)
  haveI : NatTrans.IsMonoidal
      (((Functor.leftUnitor Lν) ≪≫ α.symm).hom) :=
    dmEtaleDerivedTriangleComparison_unit_inv_isMonoidal q e.hom k a hP hT hU
  have hmate := projectionMorphismMonoidalMateSquare Lρ
    (unboundedTotalDirectImage ρ) (𝟭 _) Li Lν (unboundedTotalDirectImage ν)
    (derivedPullbackDirectImageAdjunction _ _ ρ).derivedAdj
    (derivedPullbackDirectImageAdjunction _ _ ν).derivedAdj
    ((Functor.leftUnitor Lν) ≪≫ α.symm) B J
  simp only [Functor.id_obj, Functor.id_map, Functor.Monoidal.μIso_inv,
    CategoryTheory.Functor.OplaxMonoidal.id_δ, Category.id_comp, Category.comp_id,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    NatTrans.comp_app, Functor.leftUnitor_inv_app, Functor.comp_obj] at hmate
  have hγρ : γρ B J =
      (derivedPullbackDirectImageAdjunction _ _ ρ).derivedAdj.homEquiv
        ((unboundedTotalDirectImage ρ).obj B ⊗ J) (B ⊗ Lρ.obj J)
        ((Functor.Monoidal.μIso Lρ ((unboundedTotalDirectImage ρ).obj B) J).inv ≫
          tensorHom
            ((derivedPullbackDirectImageAdjunction _ _ ρ).derivedAdj.counit.app B)
            (𝟙 (Lρ.obj J))) := by
    show (canonicalProjectionMorphism.{u + 1} _ _ ρ).1 B J = _
    rw [(canonicalProjectionMorphism.{u + 1} _ _ ρ).2.1]
  have hγν : γν (Li.obj B) J =
      (derivedPullbackDirectImageAdjunction _ _ ν).derivedAdj.homEquiv
        ((unboundedTotalDirectImage ν).obj (Li.obj B) ⊗ J)
        (Li.obj B ⊗ Lν.obj J)
        ((Functor.Monoidal.μIso Lν ((unboundedTotalDirectImage ν).obj (Li.obj B)) J).inv ≫
          tensorHom
            ((derivedPullbackDirectImageAdjunction _ _ ν).derivedAdj.counit.app
              (Li.obj B))
            (𝟙 (Lν.obj J))) := by
    show (canonicalProjectionMorphism.{u + 1} _ _ ν).1 (Li.obj B) J = _
    rw [(canonicalProjectionMorphism.{u + 1} _ _ ν).2.1]
  rw [hγρ, hγν]
  simp only [Functor.Monoidal.μIso_inv]
  exact hmate

end HodgeAtoms.Stack
