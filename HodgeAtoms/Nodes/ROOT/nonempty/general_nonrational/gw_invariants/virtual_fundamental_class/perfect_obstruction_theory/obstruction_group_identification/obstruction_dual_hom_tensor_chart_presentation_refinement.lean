module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_affine_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_chart_cover
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

/-- On a finite affine étale refinement of any affine test chart the direct image
admits bounded finite locally free representatives. -/
theorem nodalChart_finite_refinement_presentations
    {X S : StackInGroupoids.{0}} (f : StackInGroupoids.Hom X S)
    (hc : hasAffineNodalSchemeCharts f)
    {T : Scheme.{0}} (g : StackInGroupoids.Hom (schemeStack T) S)
    (hT : IsDeligneMumford (schemeStack T))
    (hP : IsDeligneMumford (twoFibreProductStack f g))
    (M : DifferentialStackModules (twoFibreProductStack f g))
    (hM : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (twoFibreProductStack f g).toSchPseudofunctor)) M)
    {B : Scheme.{0}} [IsAffine B] (e : B ⟶ T) [Etale e] :
    let p : StackInGroupoids.Hom (twoFibreProductStack f g) (schemeStack T) :=
      TauCeti.Stack.twoFiberProduct.snd f g
    let Y := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism p hT hP)).obj
      ((DerivedCategory.singleFunctor (DifferentialStackModules (twoFibreProductStack f g)) 0).obj M)
    ∃ (F : Finset B) (W : F → Scheme.{0}) (r : ∀ j, W j ⟶ B),
      (∀ j, IsAffine (W j)) ∧ (∀ j, Etale (r j)) ∧
      (∀ x : B, ∃ j, ∃ y : W j, r j y = x) ∧
      ∀ j, ∃ h : Etale (r j ≫ e),
        letI := h
        let V : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor :=
          ⟨AlgSpace.ofScheme.obj (W j), schemeStackMap (r j ≫ e),
            schemeStackMap_representableEtale (r j ≫ e)⟩
        ∃ (a b : ℤ) (E : CochainComplex (DifferentialStackModules (schemeStack (W j))) ℤ),
          (∀ n : ℤ, (n < a ∨ b < n) → IsZero (E.X n)) ∧
          (∀ n : ℤ, a ≤ n → n ≤ b → SheafOfModules.isFiniteLocallyFree
            (ringCatSheaf (structureSheafCommRing (schemeStack (W j)).toSchPseudofunctor)) (E.X n)) ∧
          Nonempty ((sliceChartDerivedFunctor hT V).obj Y ≅
            (@DerivedCategory.Q (DifferentialStackModules (schemeStack (W j))) _ _
              (HasDerivedCategory.standard _)).obj E) := by
  classical
  intro p Y
  obtain ⟨F, U, r, ha, ht, -, hcell, hcover⟩ :=
    exists_finite_affine_nodal_chart_cover hc ((schemeStackMap e).vcomp g)
  refine ⟨F, fun j => (U j.val).base, fun j => r j.val, fun j => ha j.val,
    fun j => ht j.val, ?_, ?_⟩
  · intro x
    obtain ⟨j, hj, y, hy⟩ := hcover x
    exact ⟨⟨j, hj⟩, y, hy⟩
  intro j
  let i := j.val
  let := ht i
  let := ha i
  have het : Etale (r i ≫ e) := inferInstance
  refine ⟨het, ?_⟩
  obtain ⟨c⟩ := hcell i
  have d : @Iso _ Pseudofunctor.StrongTrans.homCategory (U i).toBase
      ((schemeStackMap (r i ≫ e)).vcomp g) := by
    rw [schemeStackMap_comp_eq]
    refine c.symm ≪≫ ?_
    exact (Pseudofunctor.StrongTrans.associator
      (F := (schemeStack (U i).base).toSchPseudofunctor)
      (G := (schemeStack B).toSchPseudofunctor)
      (H := (schemeStack T).toSchPseudofunctor) (I := S.toSchPseudofunctor)
      (schemeStackMap (r i)) (schemeStackMap e) g).symm
  obtain ⟨R, eC, heC⟩ := nodalChart_spaceRep_overBase f (U i) g (r i ≫ e) d
  have hproj : yoneda.preimage (eC.inv ≫ R.toBase) = (U i).family := by
    rw [heC, Iso.inv_hom_id_assoc, Functor.preimage_map]
  have := (U i).prestable
  apply affineChartSlicePresentation hP hT p M hM (schemeStackMap (r i ≫ e))
    (schemeStackMap_representableEtale _) R eC
  dsimp only
  rw [hproj]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end HodgeAtoms.Stack
