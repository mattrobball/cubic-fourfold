module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Data.Fintype.Order
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Order.Atoms.Finite
public import Mathlib.Topology.Algebra.Group.ZPow
public import Mathlib.Topology.UniformSpace.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_restriction_derived_monoidal_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_restriction_ihom_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_isIso_of_slices_isIso
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_cochain_dual_exact_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_q_exact_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.bounded_above_flat
import TauCeti.CategoryTheory.Monoidal.Rigid.Braided
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.Algebra.Homology.Monoidal
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u w v

attribute [local instance] HasDerivedCategory.standard
set_option synthInstance.maxSize 512

/-- If the derived restrictions of an object `Y` of the derived category of modules over a
sheaf of commutative rings on a site, taken along a covering family of objects of the site,
are each represented by a bounded complex of finite locally free modules on the slice, then
`Y` admits a left dual for the derived tensor product. -/
@[blueprint "etale_perfect_dual_tensor_left_dual_of_charts"]
theorem etalePerfectDualTensor_leftDual_of_chart_presentations
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    {I : Type v} (U : I → C) (hcover : J.CoversTop U)
    (Y : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))
    (hInv : ∀ i, (HomologicalComplex.quasiIso (SheafOfModules.{u} (ringCatSheaf R))
          (ComplexShape.up ℤ)).IsInvertedBy
        (((SheafOfModules.overFunctor.{u} (ringCatSheaf R) (U i)).mapHomologicalComplex
          (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q))
    (hY : ∀ i, ∃ (a b : ℤ)
        (E : CochainComplex (SheafOfModules.{u} ((ringCatSheaf R).over (U i))) ℤ),
        (∀ n : ℤ, (n < a ∨ b < n) → IsZero (E.X n)) ∧
        (∀ n : ℤ, a ≤ n → n ≤ b →
          SheafOfModules.isFiniteLocallyFree ((ringCatSheaf R).over (U i)) (E.X n)) ∧
        Nonempty ((Localization.lift
            (((SheafOfModules.overFunctor.{u} (ringCatSheaf R) (U i)).mapHomologicalComplex
              (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q)
            (hInv i) DerivedCategory.Q).obj Y ≅
          (DerivedCategory.Q (C := SheafOfModules.{u} ((ringCatSheaf R).over (U i)))).obj E)) :
    letI := derived_monoidal_structure R
    letI : MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
      derivedSheafMonoidalClosedData R
    Nonempty (HasLeftDual Y) := by
  let A := SheafOfModules.{u} (ringCatSheaf R)
  letI : HasDerivedCategory.{w} A := inferInstance
  letI := derived_monoidal_structure R
  letI : MonoidalClosed (DerivedCategory A) := derivedSheafMonoidalClosedData R
  letI : ∀ i, MonoidalCategory
      (DerivedCategory (SheafOfModules.{u} (ringCatSheaf (R.over (U i))))) :=
    fun i => derived_monoidal_structure (R.over (U i))
  letI : ∀ i, MonoidalCategory
      (DerivedCategory (SheafOfModules.{u} ((ringCatSheaf R).over (U i)))) :=
    fun i => derived_monoidal_structure (R.over (U i))
  letI : ∀ i, MonoidalClosed
      (DerivedCategory (SheafOfModules.{u} (ringCatSheaf (R.over (U i))))) :=
    fun i => derivedSheafMonoidalClosedData (R.over (U i))
  letI : ∀ i, MonoidalClosed
      (DerivedCategory (SheafOfModules.{u} ((ringCatSheaf R).over (U i)))) :=
    fun i => derivedSheafMonoidalClosedData (R.over (U i))
  letI : ∀ i, PreservesFiniteLimits (SheafOfModules.overFunctor (ringCatSheaf R) (U i)) :=
    fun i => (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf R) (U i)).1.1
  letI : ∀ i, PreservesFiniteColimits (SheafOfModules.overFunctor (ringCatSheaf R) (U i)) :=
    fun i => (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf R) (U i)).1.2
  letI : ∀ i, (SheafOfModules.overFunctor (ringCatSheaf R) (U i)).Additive :=
    fun i => preservesFiniteColimits_le_additiveFunctor _ _ _
      (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf R) (U i)).1.2
  -- On each chart the image of the dual-tensor comparison is invertible.
  have hIso : ∀ i, IsIso
      (((SheafOfModules.overFunctor (ringCatSheaf R) (U i)).mapDerivedCategory).map
        ((TauCeti.dualTensorIhom Y).app Y)) := by
    intro i
    obtain ⟨a, b, E, hbdd, hfree, ⟨eiso⟩⟩ := hY i
    let R' : Sheaf (J.over (U i)) CommRingCat.{u} := R.over (U i)
    letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u} (ringCatSheaf R')) := inferInstance
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R'))) :=
      derived_monoidal_structure R'
    letI : PreservesFiniteLimits (SheafOfModules.overFunctor (ringCatSheaf R) (U i)) :=
      (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf R) (U i)).1.1
    letI : PreservesFiniteColimits (SheafOfModules.overFunctor (ringCatSheaf R) (U i)) :=
      (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf R) (U i)).1.2
    letI : (SheafOfModules.overFunctor (ringCatSheaf R) (U i)).Additive :=
      preservesFiniteColimits_le_additiveFunctor _ _ _
        (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf R) (U i)).1.2
    let F_i : DerivedCategory A ⥤
        DerivedCategory (SheafOfModules.{u} (ringCatSheaf R')) :=
      (SheafOfModules.overFunctor (ringCatSheaf R) (U i)).mapDerivedCategory
    let m_i : F_i.Monoidal := HodgeAtoms.sliceRestrictionDerivedMonoidalCanonical (U i) R
    letI : F_i.Monoidal := m_i
    letI : MonoidalClosed
        (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R'))) :=
      derivedSheafMonoidalClosedData R'
    letI : MonoidalClosed
        (DerivedCategory (SheafOfModules.{u} ((ringCatSheaf R).over (U i)))) :=
      derivedSheafMonoidalClosedData R'
    have hihom : ∀ (P Q : DerivedCategory A),
        IsIso ((F_i.ihomComparison P).app Q) := by
      intro P Q
      exact sliceRestrictionIhomComparison_isIso (R := R) (U := U i) P Q
    let E' : CochainComplex (SheafOfModules.{u} (ringCatSheaf R')) ℤ := E
    have hbdd' : ∀ n, (n < a ∨ b < n) → IsZero (E'.X n) := hbdd
    have hfree' : ∀ n, a ≤ n → n ≤ b →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf R') (E'.X n) := hfree
    have hihomZero : ∀ M : SheafOfModules.{u} (ringCatSheaf R'), IsZero M →
        ∀ N : SheafOfModules.{u} (ringCatSheaf R'), IsZero ((ihom M).obj N) := by
      intro M hM N
      rw [IsZero.iff_id_eq_zero]
      apply MonoidalClosed.uncurry_injective
      exact ((tensorRight _).map_isZero hM).eq_of_src _ _
    have hzero : ∀ M : SheafOfModules.{u} (ringCatSheaf R'), IsZero M →
        IsIso (TauCeti.dualTensorIhom M) := by
      intro M hM
      rw [NatTrans.isIso_iff_isIso_app]
      intro Z
      have hs : IsZero (((ihom M).obj (𝟙_ (SheafOfModules.{u} (ringCatSheaf R')))) ⊗ Z) :=
        (tensorRight Z).map_isZero (hihomZero M hM _)
      have ht : IsZero ((ihom M).obj Z) := hihomZero M hM Z
      have e : (TauCeti.dualTensorIhom M).app Z = (hs.iso ht).hom := hs.eq_of_src _ _
      rw [e]
      infer_instance
    have hdual : ∀ n, IsIso (TauCeti.dualTensorIhom (E'.X n)) := by
      intro n
      by_cases h : n < a ∨ b < n
      · exact hzero _ (hbdd' n h)
      · push Not at h
        exact isIso_dualTensorIhom_of_isFiniteLocallyFree R' _ (hfree' n h.1 h.2)
    have hflat : ∀ {X Y : SheafOfModules.{u} (ringCatSheaf R')},
        ExactPairing X Y → Flat R' X := by
      intro X Y p
      have adj₁ := tensorLeftAdjunction X Y
      have adj₂ := @tensorLeftAdjunction _ _ _ Y X
        (CategoryTheory.BraidedCategory.exactPairing_swap X Y)
      have := adj₁.isRightAdjoint
      have := adj₂.isLeftAdjoint
      exact ⟨inferInstance, inferInstance⟩
    have hpair : ∀ n, ExactPairing
        ((ihom (E'.X n)).obj (𝟙_ (SheafOfModules.{u} (ringCatSheaf R')))) (E'.X n) := by
      intro n
      have := hdual n
      exact TauCeti.exactPairingOfIsIsoDualTensorIhom
    have hKf : ∀ n, Flat R' (E'.X n) := fun n =>
      @hflat _ _ (@CategoryTheory.BraidedCategory.exactPairing_swap _ _ _ _ _ _ (hpair n))
    have hFlatIso : ∀ {X Y : SheafOfModules.{u} (ringCatSheaf R')},
        (X ≅ Y) → Flat R' X → Flat R' Y := by
      intro X Y e hX
      let η : tensorLeft X ≅ tensorLeft Y :=
        NatIso.ofComponents (fun Z => whiskerRightIso e Z)
          (fun f => by simp [whisker_exchange])
      have h₁ : PreservesFiniteLimits (tensorLeft X) := hX.1
      have h₂ : PreservesFiniteColimits (tensorLeft X) := hX.2
      exact ⟨preservesFiniteLimits_of_natIso η, preservesFiniteColimits_of_natIso η⟩
    have eD : ∀ n, ((sheafCochainDual R').obj (op E')).X n ≅
        (ihom (E'.X (-n))).obj (𝟙_ (SheafOfModules.{u} (ringCatSheaf R'))) :=
      fun n => CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) n
    have hDf : ∀ n, Flat R' (((sheafCochainDual R').obj (op E')).X n) := fun n =>
      hFlatIso (eD n).symm (hflat (hpair (-n)))
    have hKk : CochainComplex.IsKFlat E' :=
      FlatKResolution.bounded_above_flat R' E' b (fun n hn => hbdd' n (Or.inr hn)) hKf
    have hDk : CochainComplex.IsKFlat ((sheafCochainDual R').obj (op E')) :=
      FlatKResolution.bounded_above_flat R' _ (-a)
        (fun n hn => (hihomZero _ (hbdd' (-n) (Or.inl (by omega))) _).of_iso (eD n)) hDf
    let p : ExactPairing ((sheafCochainDual R').obj (op E')) E' :=
      Classical.choice (boundedCochainDual_exactPairing R' E' a b hbdd' (fun n _ _ => hdual n))
    let hp : ExactPairing (DerivedCategory.Q.obj ((sheafCochainDual R').obj (op E')))
        (DerivedCategory.Q.obj E') :=
      Classical.choice (derivedQ_exactPairing R' _ E' hDk hDf hKk hKf p)
    -- The lift used in `hY` agrees with the exact derived restriction functor.
    let Fhom := (SheafOfModules.overFunctor (ringCatSheaf R) (U i)).mapHomologicalComplex
      (ComplexShape.up ℤ)
    let G_i : DerivedCategory A ⥤
        DerivedCategory (SheafOfModules.{u} ((ringCatSheaf R).over (U i))) :=
      Localization.lift (Fhom ⋙ DerivedCategory.Q) (hInv i) DerivedCategory.Q
    letI : Localization.Lifting (DerivedCategory.Q (C := A))
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
        (Fhom ⋙ DerivedCategory.Q) G_i :=
      Localization.liftingLift (Fhom ⋙ DerivedCategory.Q) (hInv i)
        (DerivedCategory.Q (C := A))
    letI : Localization.Lifting (DerivedCategory.Q (C := A))
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
        (Fhom ⋙ DerivedCategory.Q) F_i :=
      inferInstance
    have eGF : G_i ≅ F_i :=
      Localization.liftNatIso (DerivedCategory.Q (C := A))
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
        (Fhom ⋙ DerivedCategory.Q) (Fhom ⋙ DerivedCategory.Q)
        G_i F_i (Iso.refl _)
    have eFY : F_i.obj Y ≅ DerivedCategory.Q.obj E' :=
      (eGF.app Y).symm ≪≫ eiso
    have hpairFY : ExactPairing
        (DerivedCategory.Q.obj ((sheafCochainDual R').obj (op E'))) (F_i.obj Y) :=
      exactPairingCongr (Iso.refl _) eFY
    letI : ExactPairing
        (DerivedCategory.Q.obj ((sheafCochainDual R').obj (op E'))) (F_i.obj Y) := hpairFY
    letI : HasLeftDual (F_i.obj Y) :=
      { leftDual := DerivedCategory.Q.obj ((sheafCochainDual R').obj (op E'))
        exact := hpairFY }
    haveI : IsIso (TauCeti.dualTensorIhom (F_i.obj Y)) := TauCeti.isIso_dualTensorIhom
    have hdualIso : IsIso ((TauCeti.dualTensorIhom (F_i.obj Y)).app (F_i.obj Y)) :=
      inferInstance
    haveI hcompIso : IsIso (F_i.map ((TauCeti.dualTensorIhom Y).app Y) ≫
        (F_i.ihomComparison Y).app Y) := by
      rw [CategoryTheory.Functor.map_dualTensorIhom_app_comp_ihomComparison]
      infer_instance
    haveI : IsIso ((F_i.ihomComparison Y).app Y) := hihom Y Y
    exact IsIso.of_isIso_comp_right (F_i.map ((TauCeti.dualTensorIhom Y).app Y))
      ((F_i.ihomComparison Y).app Y)
  have hglobal : IsIso ((TauCeti.dualTensorIhom Y).app Y) := by
    refine derived_isIso_of_slices_isIso (R := R) (U := U) hcover
      (f := (TauCeti.dualTensorIhom Y).app Y) ?_
    intro i
    exact hIso i
  exact (TauCeti.nonempty_hasLeftDual_iff_isIso_dualTensorIhom_app).mpr hglobal

end HodgeAtoms.Stack
