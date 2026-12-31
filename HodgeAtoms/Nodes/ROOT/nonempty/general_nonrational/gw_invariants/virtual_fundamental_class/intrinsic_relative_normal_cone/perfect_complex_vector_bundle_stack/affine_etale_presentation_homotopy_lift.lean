module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Homology.Homotopy
import StacksFrontier.Homology.DerivedCategory.HomFromSingleNonzero
import StacksFrontier.Algebra.Homology.DerivedCategory.ProjectiveCorepresents
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.TopSingleProjection
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.Basic.ExtOneAndVanishing
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.MapBijectiveOne
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_global_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposPullbackLowerShriek
import StacksFrontier.CategoryTheory.Sites.Modules.OverFunctorExact
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u v w

set_option quotPrecheck false in
local notation "EtaleRing(" W ")" => ringCatSheaf
  (structureSheafCommRing (schemeStack W).toSchPseudofunctor)

/-- A derived morphism out of an object placed in degree `-1` into a complex concentrated in
degrees `-1` and `0` is the image of a cochain map, in any abelian category with a derived
category. -/
private theorem twoTerm_derived_from_minus_one
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (A : C) (P' : CochainComplex C ℤ)
    (hP' : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P'.X i))
    (a : DerivedCategory.Q.obj ((CochainComplex.singleFunctor C (-1)).obj A) ⟶
      DerivedCategory.Q.obj P') :
    ∃ f : (CochainComplex.singleFunctor C (-1)).obj A ⟶ P',
      DerivedCategory.Q.map f = a := by
  haveI : P'.IsStrictlyGE (-1) := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact hP' i (by omega) (by omega)
  haveI : (DerivedCategory.Q.obj P').IsGE (-1) := inferInstance
  have hdneg : P'.d (-2) (-1) = 0 :=
    (hP' (-2) (by norm_num) (by norm_num)).eq_of_src _ _
  haveI : IsIso (P'.homologyπ (-1)) :=
    P'.isIso_homologyπ (-2) (-1) (by simp) hdneg
  set v : A ⟶ P'.cycles (-1) :=
    (Stacks.DerivedCategory.homologyFromSingle A (DerivedCategory.Q.obj P') (-1) a ≫
      (DerivedCategory.homologyFunctorFactors C (-1)).hom.app P') ≫
      inv (P'.homologyπ (-1)) with hv
  have hvπ : v ≫ P'.homologyπ (-1) =
      Stacks.DerivedCategory.homologyFromSingle A (DerivedCategory.Q.obj P') (-1) a ≫
        (DerivedCategory.homologyFunctorFactors C (-1)).hom.app P' := by
    rw [hv, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hIhom := Stacks.TopSingleProjection.singleFunctorCompHomologyFunctorIso_hom_app A (-1)
  have hInv : (DerivedCategory.singleFunctorCompHomologyFunctorIso C (-1)).inv.app A ≫
        (DerivedCategory.homologyFunctorFactors C (-1)).hom.app
          ((CochainComplex.singleFunctor C (-1)).obj A) =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) (-1) A).inv := by
    apply (cancel_mono
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) (-1) A).hom).1
    rw [Category.assoc, ← hIhom]
    simp
  have hnat : (DerivedCategory.homologyFunctor C (-1)).map
        (Stacks.DerivedCategory.homFromSingleOfCycles v) ≫
        (DerivedCategory.homologyFunctorFactors C (-1)).hom.app P' =
      (DerivedCategory.homologyFunctorFactors C (-1)).hom.app
          ((CochainComplex.singleFunctor C (-1)).obj A) ≫
        HomologicalComplex.homologyMap
          (Stacks.DerivedCategory.cochainHomFromSingleOfCycles v) (-1) :=
    DerivedCategory.homologyFunctorFactors_hom_naturality
      (Stacks.DerivedCategory.cochainHomFromSingleOfCycles v) (-1)
  have hSiso := Stacks.DerivedCategory.singleObjHomologySelfIso_inv_comp_homologyMap v
  have hb : Stacks.DerivedCategory.homFromSingleOfCycles v = a := by
    have hinj := (Stacks.DerivedCategory.bijective_homologyFromSingle_of_isGE A
      (DerivedCategory.Q.obj P') (-1)).injective
    apply hinj
    apply (cancel_mono ((DerivedCategory.homologyFunctorFactors C (-1)).hom.app P')).1
    calc (Stacks.DerivedCategory.homologyFromSingle A (DerivedCategory.Q.obj P') (-1)
            (Stacks.DerivedCategory.homFromSingleOfCycles v)) ≫
          (DerivedCategory.homologyFunctorFactors C (-1)).hom.app P'
        = (DerivedCategory.singleFunctorCompHomologyFunctorIso C (-1)).inv.app A ≫
            ((DerivedCategory.homologyFunctor C (-1)).map
              (Stacks.DerivedCategory.homFromSingleOfCycles v) ≫
              (DerivedCategory.homologyFunctorFactors C (-1)).hom.app P') := by
          rw [Stacks.DerivedCategory.homologyFromSingle_apply, Category.assoc]
      _ = (DerivedCategory.singleFunctorCompHomologyFunctorIso C (-1)).inv.app A ≫
            ((DerivedCategory.homologyFunctorFactors C (-1)).hom.app
              ((CochainComplex.singleFunctor C (-1)).obj A) ≫
              HomologicalComplex.homologyMap
                (Stacks.DerivedCategory.cochainHomFromSingleOfCycles v) (-1)) := by
          rw [hnat]
      _ = (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) (-1) A).inv ≫
            HomologicalComplex.homologyMap
              (Stacks.DerivedCategory.cochainHomFromSingleOfCycles v) (-1) := by
          rw [← Category.assoc, hInv]
      _ = v ≫ P'.homologyπ (-1) := hSiso
      _ = Stacks.DerivedCategory.homologyFromSingle A (DerivedCategory.Q.obj P') (-1) a ≫
            (DerivedCategory.homologyFunctorFactors C (-1)).hom.app P' := hvπ
  refine ⟨Stacks.DerivedCategory.cochainHomFromSingleOfCycles v, ?_⟩
  show Stacks.DerivedCategory.homFromSingleOfCycles v = a
  exact hb

/-- A derived morphism out of an object placed in degree `0`, whose composite with the
projection to the term in degree `-1` vanishes, into a complex concentrated in degrees
`-1` and `0` is the image of a cochain map, in any abelian category with a derived
category. -/
private theorem twoTerm_derived_from_zero
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (B : C) (P' : CochainComplex C ℤ)
    (hP' : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P'.X i))
    (hExt : ∀ f : DerivedCategory.Q.obj ((CochainComplex.singleFunctor C 0).obj B) ⟶
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor C (-1)).obj (P'.X (-1))), f = 0)
    (a : DerivedCategory.Q.obj ((CochainComplex.singleFunctor C 0).obj B) ⟶
      DerivedCategory.Q.obj P') :
    ∃ f : (CochainComplex.singleFunctor C 0).obj B ⟶ P',
      DerivedCategory.Q.map f = a := by
  have hd0 : P'.d 0 1 = 0 := (hP' 1 (by norm_num) (by norm_num)).eq_of_tgt _ _
  have hdneg : P'.d (-2) (-1) = 0 := (hP' (-2) (by norm_num) (by norm_num)).eq_of_src _ _
  set ι : (CochainComplex.singleFunctor C 0).obj (P'.X 0) ⟶ P' :=
    HomologicalComplex.mkHomFromSingle (𝟙 (P'.X 0)) (fun k hk => by
      simp only [ComplexShape.up_Rel] at hk
      obtain rfl : k = 1 := by omega
      simp [hd0]) with hιdef
  set π : P' ⟶ (CochainComplex.singleFunctor C (-1)).obj (P'.X (-1)) :=
    HomologicalComplex.mkHomToSingle (𝟙 (P'.X (-1))) (fun i hi => by
      simp only [ComplexShape.up_Rel] at hi
      obtain rfl : i = -2 := by omega
      simp [hdneg]) with hπdef
  have hιπ : ι ≫ π = 0 := by
    apply HomologicalComplex.to_single_hom_ext
    rw [HomologicalComplex.comp_f]
    have hιneg : ι.f (-1) = 0 :=
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (P'.X 0) (-1)
        (by norm_num)).eq_of_src _ _
    rw [hιneg]
    simp
  set S : ShortComplex (CochainComplex C ℤ) := ShortComplex.mk ι π hιπ with hSdef
  have hS : S.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      have hfiso : IsIso ((S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) 0)).f) := by
        have h1 : ι.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X 0)).hom := by
          simp [hιdef]
        have h2 : (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) 0)).f = ι.f 0 := rfl
        rw [h2, h1]
        infer_instance
      have h3z : IsZero ((S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) 0)).X₃) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-1) (P'.X (-1)) 0 (by norm_num)
      haveI := hfiso
      exact {
        exact := by
          rw [(S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) 0)).exact_iff_epi
            (h3z.eq_of_tgt _ _)]
          infer_instance
        epi_g := ⟨fun _ _ _ => h3z.eq_of_src _ _⟩ }
    · by_cases hineg : i = -1
      · subst hineg
        have hgiso : IsIso ((S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) (-1))).g) := by
          have h1 : π.f (-1) =
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) (P'.X (-1))).inv := by
            simp [hπdef]
          have h2 : (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) (-1))).g = π.f (-1) := rfl
          rw [h2, h1]
          infer_instance
        have h1z : IsZero ((S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) (-1))).X₁) := by
          simpa using HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (P'.X 0) (-1)
            (by norm_num)
        haveI := hgiso
        exact {
          exact := by
            rw [(S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) (-1))).exact_iff_mono
              (h1z.eq_of_src _ _)]
            infer_instance
          mono_f := ⟨fun _ _ _ => h1z.eq_of_tgt _ _⟩ }
      · have h1z : IsZero ((S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) i)).X₁) :=
          HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (P'.X 0) i hi0
        have h2z : IsZero ((S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) i)).X₂) :=
          hP' i hineg hi0
        have h3z : IsZero ((S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) i)).X₃) :=
          HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-1) (P'.X (-1)) i hineg
        exact {
          exact := (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) i)).exact_of_isZero_X₂ h2z
          mono_f := ⟨fun _ _ _ => h1z.eq_of_tgt _ _⟩
          epi_g := ⟨fun _ _ _ => h3z.eq_of_src _ _⟩ }
  have hT := DerivedCategory.triangleOfSES_distinguished hS
  have haπ : a ≫ DerivedCategory.Q.map π = 0 := hExt _
  obtain ⟨b, hb⟩ := CategoryTheory.Pretriangulated.Triangle.coyoneda_exact₂
    (DerivedCategory.triangleOfSES hS) hT a (by
      simpa [DerivedCategory.triangleOfSES_mor₂, hSdef] using haπ)
  obtain ⟨φ, hφ⟩ := (DerivedCategory.singleFunctor C 0).map_surjective
    (show (DerivedCategory.singleFunctor C 0).obj B ⟶
      (DerivedCategory.singleFunctor C 0).obj (P'.X 0) from b)
  refine ⟨(CochainComplex.singleFunctor C 0).map φ ≫ ι, ?_⟩
  calc DerivedCategory.Q.map ((CochainComplex.singleFunctor C 0).map φ ≫ ι)
      = b ≫ DerivedCategory.Q.map ι := by
        rw [Functor.map_comp, DerivedCategory.Q_map_single_map, hφ]
    _ = a := by
        simpa [DerivedCategory.triangleOfSES_mor₁, hSdef] using hb.symm

/-- A morphism out of an object placed in degree `0` into a complex concentrated in
degrees `-1` and `0` that vanishes in the derived category factors through the
differential from degree `-1` to degree `0`, in any abelian category with a derived
category. -/
private theorem twoTerm_null_from_zero
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (A : C) (P' : CochainComplex C ℤ)
    (hP' : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P'.X i))
    (g : (CochainComplex.singleFunctor C 0).obj A ⟶ P')
    (hg : DerivedCategory.Q.map g = 0) :
    ∃ h : A ⟶ P'.X (-1), h ≫ P'.d (-1) 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv ≫ g.f 0 := by
  set U : CochainComplex C ℤ := (CochainComplex.singleFunctor C 0).obj (P'.X (-1)) with hU
  set V : CochainComplex C ℤ := (CochainComplex.singleFunctor C 0).obj (P'.X 0) with hV
  set u : U ⟶ V := (CochainComplex.singleFunctor C 0).map (P'.d (-1) 0) with hu
  have hd0 : P'.d 0 1 = 0 := (hP' 1 (by norm_num) (by norm_num)).eq_of_tgt _ _
  have hUzero : ∀ i : ℤ, i ≠ 0 → IsZero (U.X i) := fun i hi =>
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (P'.X (-1)) i hi
  have hVzero : ∀ i : ℤ, i ≠ 0 → IsZero (V.X i) := fun i hi =>
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (P'.X 0) i hi
  have hconeZero : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero ((CochainComplex.mappingCone u).X i) := by
    intro i hi hi0
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨hUzero (i + 1) (by omega), hVzero i hi0⟩
  -- Components of the identification of the mapping cone of `u` with `P'`.
  let αcomp : ∀ i : ℤ, U.X (i + 1) ⟶ P'.X i := fun i => by
    by_cases h : i = -1
    · subst h
      exact (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X (-1))).hom
    · exact 0
  let βcomp : ∀ i : ℤ, V.X i ⟶ P'.X i := fun i => by
    by_cases h : i = 0
    · subst h
      exact (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X 0)).hom
    · exact 0
  let γcomp : ∀ i : ℤ, P'.X i ⟶ U.X (i + 1) := fun i => by
    by_cases h : i = -1
    · subst h
      exact (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X (-1))).inv
    · exact 0
  let δcomp : ∀ i : ℤ, P'.X i ⟶ V.X i := fun i => by
    by_cases h : i = 0
    · subst h
      exact (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X 0)).inv
    · exact 0
  have hαneg : αcomp (-1) =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X (-1))).hom := by
    simp [αcomp]
  have hαother : ∀ i : ℤ, i ≠ -1 → αcomp i = 0 := fun i hi => by simp [αcomp, hi]
  have hβzero : βcomp 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X 0)).hom := by
    simp [βcomp]
  have hβother : ∀ i : ℤ, i ≠ 0 → βcomp i = 0 := fun i hi => by simp [βcomp, hi]
  have hγneg : γcomp (-1) =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X (-1))).inv := by
    simp [γcomp]
  have hγother : ∀ i : ℤ, i ≠ -1 → γcomp i = 0 := fun i hi => by simp [γcomp, hi]
  have hδzero : δcomp 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X 0)).inv := by
    simp [δcomp]
  have hδother : ∀ i : ℤ, i ≠ 0 → δcomp i = 0 := fun i hi => by simp [δcomp, hi]
  let efun : ∀ i : ℤ, (CochainComplex.mappingCone u).X i ⟶ P'.X i := fun i =>
    (CochainComplex.mappingCone.fst u).val.v i (i + 1) (by omega) ≫ αcomp i +
      (CochainComplex.mappingCone.snd u).v i i (add_zero i) ≫ βcomp i
  let invfun : ∀ i : ℤ, P'.X i ⟶ (CochainComplex.mappingCone u).X i := fun i =>
    γcomp i ≫ (CochainComplex.mappingCone.inl u).v (i + 1) i (by omega) +
      δcomp i ≫ (CochainComplex.mappingCone.inr u).f i
  have hefneg : efun (-1) =
      (CochainComplex.mappingCone.fst u).val.v (-1) 0 (by norm_num) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X (-1))).hom := by
    simp [efun, hαneg, hβother (-1) (by norm_num)]
  have hefzero : efun 0 =
      (CochainComplex.mappingCone.snd u).v 0 0 (add_zero 0) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X 0)).hom := by
    simp [efun, hαother 0 (by norm_num), hβzero]
  have hefo : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → efun i = 0 := by
    intro i hi hi0
    simp [efun, hαother i hi, hβother i hi0]
  have hinvfneg : invfun (-1) =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X (-1))).inv ≫
        (CochainComplex.mappingCone.inl u).v 0 (-1) (by norm_num) := by
    simp [invfun, hγneg, hδother (-1) (by norm_num)]
  have hinvfzero : invfun 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X 0)).inv ≫
        (CochainComplex.mappingCone.inr u).f 0 := by
    simp [invfun, hγother 0 (by norm_num), hδzero]
  have hinvfo : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → invfun i = 0 := by
    intro i hi hi0
    simp [invfun, hγother i hi, hδother i hi0]
  have huf0 : u.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X (-1))).hom ≫
      P'.d (-1) 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X 0)).inv := by
    simpa [hu] using
      (HomologicalComplex.single_map_f_self (c := ComplexShape.up ℤ) 0 (P'.d (-1) 0))
  have hconed01 : (CochainComplex.mappingCone u).d 0 1 = 0 :=
    (hconeZero 1 (by norm_num) (by norm_num)).eq_of_tgt _ _
  have hVdneg : V.d (-1) 0 = 0 := (hVzero (-1) (by norm_num)).eq_of_src _ _
  have hUd01 : U.d 0 1 = 0 := (hUzero 1 (by norm_num)).eq_of_tgt _ _
  have hecomm : ∀ i j : ℤ, (ComplexShape.up ℤ).Rel i j →
      efun i ≫ P'.d i j = (CochainComplex.mappingCone u).d i j ≫ efun j := by
    intro i j hij
    simp only [ComplexShape.up_Rel] at hij
    obtain rfl : j = i + 1 := by omega
    by_cases hi : i = -1
    · subst hi
      change efun (-1) ≫ P'.d (-1) 0 =
        (CochainComplex.mappingCone u).d (-1) 0 ≫ efun 0
      rw [hefneg, hefzero, Category.assoc,
        CochainComplex.mappingCone.d_snd_v_assoc u (-1) 0 (by norm_num)
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X 0)).hom]
      simp [huf0, hVdneg]
    · by_cases hi0 : i = 0
      · subst hi0
        change efun 0 ≫ P'.d 0 1 = (CochainComplex.mappingCone u).d 0 1 ≫ efun 1
        rw [hefzero, hefo 1 (by norm_num) (by norm_num), hd0]
        simp
      · by_cases him2 : i = -2
        · subst him2
          change efun (-2) ≫ P'.d (-2) (-1) =
            (CochainComplex.mappingCone u).d (-2) (-1) ≫ efun (-1)
          have hd0' : (CochainComplex.mappingCone u).d (-2) (-1) = 0 :=
            (hconeZero (-2) (by norm_num) (by norm_num)).eq_of_src _ _
          rw [hefo (-2) (by norm_num) (by norm_num), hefneg, hd0']
          simp
        · rw [hefo i hi hi0, hefo (i + 1) (by omega) (by omega)]
          simp
  let eHom : CochainComplex.mappingCone u ⟶ P' := ⟨efun, hecomm⟩
  have hicomm : ∀ i j : ℤ, (ComplexShape.up ℤ).Rel i j →
      invfun i ≫ (CochainComplex.mappingCone u).d i j = P'.d i j ≫ invfun j := by
    intro i j hij
    simp only [ComplexShape.up_Rel] at hij
    obtain rfl : j = i + 1 := by omega
    by_cases hi : i = -1
    · subst hi
      change invfun (-1) ≫ (CochainComplex.mappingCone u).d (-1) 0 =
        P'.d (-1) 0 ≫ invfun 0
      have hinld : (CochainComplex.mappingCone.inl u).v 0 (-1) (by norm_num) ≫
          (CochainComplex.mappingCone u).d (-1) 0 =
          u.f 0 ≫ (CochainComplex.mappingCone.inr u).f 0 := by
        rw [CochainComplex.mappingCone.inl_v_d u 0 (-1) 1 (by norm_num) (by norm_num)]
        simp [hUd01]
      rw [hinvfneg, hinvfzero]
      simp only [Category.assoc]
      rw [hinld]
      simp [huf0, Category.assoc]
    · by_cases hi0 : i = 0
      · subst hi0
        change invfun 0 ≫ (CochainComplex.mappingCone u).d 0 1 =
          P'.d 0 1 ≫ invfun 1
        rw [hinvfzero, hinvfo 1 (by norm_num) (by norm_num), hd0, hconed01]
        simp
      · by_cases him2 : i = -2
        · subst him2
          change invfun (-2) ≫ (CochainComplex.mappingCone u).d (-2) (-1) =
            P'.d (-2) (-1) ≫ invfun (-1)
          have hdP : P'.d (-2) (-1) = 0 :=
            (hP' (-2) (by norm_num) (by norm_num)).eq_of_src _ _
          rw [hinvfo (-2) (by norm_num) (by norm_num), hinvfneg, hdP]
          simp
        · have hi1 : i + 1 ≠ -1 := by
            intro h
            exact him2 (by linarith)
          have hi2 : i + 1 ≠ 0 := by
            intro h
            exact hi (by linarith)
          rw [hinvfo i hi hi0, hinvfo (i + 1) hi1 hi2]
          simp
  let invHom : P' ⟶ CochainComplex.mappingCone u := ⟨invfun, hicomm⟩
  have hinrneg : (CochainComplex.mappingCone.inr u).f (-1) = 0 :=
    (hVzero (-1) (by norm_num)).eq_of_src _ _
  have hfst01 : (CochainComplex.mappingCone.fst u).val.v 0 1 (by norm_num) = 0 :=
    (hUzero 1 (by norm_num)).eq_of_tgt _ _
  have he1 : eHom.f (-1) =
      (CochainComplex.mappingCone.fst u).val.v (-1) 0 (by norm_num) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X (-1))).hom := hefneg
  have he0 : eHom.f 0 =
      (CochainComplex.mappingCone.snd u).v 0 0 (add_zero 0) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X 0)).hom := hefzero
  have hv1 : invHom.f (-1) =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X (-1))).inv ≫
        (CochainComplex.mappingCone.inl u).v 0 (-1) (by norm_num) := hinvfneg
  have hv0 : invHom.f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X 0)).inv ≫
        (CochainComplex.mappingCone.inr u).f 0 := hinvfzero
  have hhom_inv : eHom ≫ invHom = 𝟙 (CochainComplex.mappingCone u) := by
    ext i
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f]
    by_cases hi : i = -1
    · subst hi
      rw [he1, hv1]
      apply CochainComplex.mappingCone.ext_from u 0 (-1) (by norm_num)
      · simp [Category.assoc]
      · simp [hinrneg]
    · by_cases hi0 : i = 0
      · subst hi0
        rw [he0, hv0]
        apply CochainComplex.mappingCone.ext_to u 0 1 (by norm_num)
        · simp [hfst01]
        · simp
      · exact (hconeZero i hi hi0).eq_of_src _ _
  have hinv_hom : invHom ≫ eHom = 𝟙 P' := by
    ext i
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f]
    by_cases hi : i = -1
    · subst hi
      rw [hv1, he1]
      simp
    · by_cases hi0 : i = 0
      · subst hi0
        rw [hv0, he0]
        simp
      · exact (hP' i hi hi0).eq_of_src _ _
  let eIso : CochainComplex.mappingCone u ≅ P' := ⟨eHom, invHom, hhom_inv, hinv_hom⟩
  set ι : V ⟶ P' := HomologicalComplex.mkHomFromSingle (𝟙 (P'.X 0)) (fun k hk => by
    simp only [ComplexShape.up_Rel] at hk
    obtain rfl : k = 1 := by omega
    simp [hd0]) with hιdef
  have hιf0 : ι.f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X 0)).hom := by
    simp [hιdef]
  have he0' : eIso.hom.f 0 =
      (CochainComplex.mappingCone.snd u).v 0 0 (add_zero 0) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X 0)).hom := he0
  have hinr_e : CochainComplex.mappingCone.inr u ≫ eIso.hom = ι := by
    apply HomologicalComplex.from_single_hom_ext
    simp only [HomologicalComplex.comp_f]
    rw [he0', hιf0]
    simp
  set φ0 : A ⟶ P'.X 0 :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv ≫ g.f 0 with hφ0
  have hcochain : (CochainComplex.singleFunctor C 0).map φ0 ≫ ι = g := by
    apply HomologicalComplex.from_single_hom_ext
    simp only [HomologicalComplex.comp_f]
    rw [hιf0]
    have hmap0 : ((CochainComplex.singleFunctor C 0).map φ0).f 0 =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom ≫ φ0 ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.X 0)).inv := by
      simpa using
        (HomologicalComplex.single_map_f_self (c := ComplexShape.up ℤ) 0 φ0)
    rw [hmap0]
    simp [hφ0, Category.assoc]
  set b0 : (DerivedCategory.singleFunctor C 0).obj A ⟶
      (DerivedCategory.singleFunctor C 0).obj (P'.X 0) :=
    (DerivedCategory.singleFunctor C 0).map φ0 with hb0def
  have hb0ι : b0 ≫ DerivedCategory.Q.map ι = 0 := by
    have hh : b0 ≫ DerivedCategory.Q.map ι = DerivedCategory.Q.map g := by
      rw [← hcochain, Functor.map_comp, DerivedCategory.Q_map_single_map, hb0def]
    rw [hh, hg]
  have hb0zero : b0 ≫ DerivedCategory.Q.map (CochainComplex.mappingCone.inr u) = 0 := by
    have hzero : (b0 ≫ DerivedCategory.Q.map (CochainComplex.mappingCone.inr u)) ≫
        DerivedCategory.Q.map eIso.hom = 0 := by
      rw [Category.assoc, ← Functor.map_comp, hinr_e]
      exact hb0ι
    haveI : IsIso (DerivedCategory.Q.map eIso.hom) :=
      (DerivedCategory.Q.mapIso eIso).isIso_hom
    exact (cancel_mono (DerivedCategory.Q.map eIso.hom)).1 (by simpa using hzero)
  set T := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle u) with hTdef
  have hT : T ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
    DerivedCategory.mappingCone_triangle_distinguished u
  have hm2 : T.mor₂ = DerivedCategory.Q.map (CochainComplex.mappingCone.inr u) := by
    show (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle u)).mor₂ = _
    simp
  have hm1 : T.mor₁ = DerivedCategory.Q.map u := by
    show (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle u)).mor₁ = _
    simp
  obtain ⟨cD, hcD⟩ := CategoryTheory.Pretriangulated.Triangle.coyoneda_exact₂ T hT b0
    (by rw [hm2]; exact hb0zero)
  rw [hm1] at hcD
  obtain ⟨h, hh⟩ := (DerivedCategory.singleFunctor C 0).map_surjective
    (show (DerivedCategory.singleFunctor C 0).obj A ⟶
      (DerivedCategory.singleFunctor C 0).obj (P'.X (-1)) from cD)
  refine ⟨h, ?_⟩
  apply (DerivedCategory.singleFunctor C 0).map_injective
  rw [Functor.map_comp, hh]
  have hqd : DerivedCategory.Q.map u =
      (DerivedCategory.singleFunctor C 0).map (P'.d (-1) 0) := by
    rw [hu]
    exact DerivedCategory.Q_map_single_map C 0 _
  rw [← hqd]
  exact hcD.symm

/-- A derived morphism between complexes concentrated in degrees `-1` and `0` is the image of
a cochain map, in any abelian category with a derived category, assuming the degree-zero to
degree-minus-one Ext vanishing used in `twoTerm_derived_from_zero`. -/
private theorem twoTerm_derived_lift
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (P P' : CochainComplex C ℤ)
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P.X i))
    (hP' : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P'.X i))
    (hExt : ∀ f : DerivedCategory.Q.obj ((CochainComplex.singleFunctor C 0).obj (P.X 0)) ⟶
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor C (-1)).obj (P'.X (-1))), f = 0)
    (a : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj P') :
    ∃ f : P ⟶ P', DerivedCategory.Q.map f = a := by
  have hdP0 : P.d 0 1 = 0 := (hP 1 (by norm_num) (by norm_num)).eq_of_tgt _ _
  have hdPneg : P.d (-2) (-1) = 0 := (hP (-2) (by norm_num) (by norm_num)).eq_of_src _ _
  have hdP'0 : P'.d 0 1 = 0 := (hP' 1 (by norm_num) (by norm_num)).eq_of_tgt _ _
  set ι : (CochainComplex.singleFunctor C 0).obj (P.X 0) ⟶ P :=
    HomologicalComplex.mkHomFromSingle (𝟙 (P.X 0)) (fun k hk => by
      simp only [ComplexShape.up_Rel] at hk
      obtain rfl : k = 1 := by omega
      simp [hdP0]) with hιdef
  set π : P ⟶ (CochainComplex.singleFunctor C (-1)).obj (P.X (-1)) :=
    HomologicalComplex.mkHomToSingle (𝟙 (P.X (-1))) (fun i hi => by
      simp only [ComplexShape.up_Rel] at hi
      obtain rfl : i = -2 := by omega
      simp [hdPneg]) with hπdef
  have hιf0 : ι.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P.X 0)).hom := by
    simp [hιdef]
  have hιπ : ι ≫ π = 0 := by
    apply HomologicalComplex.to_single_hom_ext
    rw [HomologicalComplex.comp_f]
    have hιneg : ι.f (-1) = 0 :=
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (P.X 0) (-1)
        (by norm_num)).eq_of_src _ _
    rw [hιneg]
    simp
  set S : ShortComplex (CochainComplex C ℤ) := ShortComplex.mk ι π hιπ with hSdef
  have hS : S.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      have hfiso : IsIso ((S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) 0)).f) := by
        have h1 : ι.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P.X 0)).hom := by
          simp [hιdef]
        have h2 : (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) 0)).f = ι.f 0 := rfl
        rw [h2, h1]
        infer_instance
      have h3z : IsZero ((S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) 0)).X₃) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-1) (P.X (-1)) 0 (by norm_num)
      haveI := hfiso
      exact {
        exact := by
          rw [(S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) 0)).exact_iff_epi
            (h3z.eq_of_tgt _ _)]
          infer_instance
        epi_g := ⟨fun _ _ _ => h3z.eq_of_src _ _⟩ }
    · by_cases hineg : i = -1
      · subst hineg
        have hgiso : IsIso ((S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) (-1))).g) := by
          have h1 : π.f (-1) =
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) (P.X (-1))).inv := by
            simp [hπdef]
          have h2 : (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) (-1))).g = π.f (-1) := rfl
          rw [h2, h1]
          infer_instance
        have h1z : IsZero ((S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) (-1))).X₁) := by
          simpa using HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (P.X 0) (-1)
            (by norm_num)
        haveI := hgiso
        exact {
          exact := by
            rw [(S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) (-1))).exact_iff_mono
              (h1z.eq_of_src _ _)]
            infer_instance
          mono_f := ⟨fun _ _ _ => h1z.eq_of_tgt _ _⟩ }
      · have h1z : IsZero ((S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) i)).X₁) :=
          HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (P.X 0) i hi0
        have h2z : IsZero ((S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) i)).X₂) :=
          hP i hineg hi0
        have h3z : IsZero ((S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) i)).X₃) :=
          HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-1) (P.X (-1)) i hineg
        exact {
          exact := (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) i)).exact_of_isZero_X₂ h2z
          mono_f := ⟨fun _ _ _ => h1z.eq_of_tgt _ _⟩
          epi_g := ⟨fun _ _ _ => h3z.eq_of_src _ _⟩ }
  obtain ⟨g, hg⟩ := twoTerm_derived_from_zero (P.X 0) P' hP' hExt
    (DerivedCategory.Q.map ι ≫ a)
  set dmap : (CochainComplex.singleFunctor C 0).obj (P.X (-1)) ⟶
      (CochainComplex.singleFunctor C 0).obj (P.X 0) :=
    (CochainComplex.singleFunctor C 0).map (P.d (-1) 0) with hdmapdef
  have hdf0 : dmap.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P.X (-1))).hom ≫
      P.d (-1) 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P.X 0)).inv := by
    simpa [hdmapdef] using
      (HomologicalComplex.single_map_f_self (c := ComplexShape.up ℤ) 0 (P.d (-1) 0))
  have hφ0 : (dmap ≫ ι).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P.X (-1))).hom ≫ P.d (-1) 0 := by
    simp only [HomologicalComplex.comp_f, hdf0, hιf0, Category.assoc]
    rw [Iso.inv_hom_id]
    simp
  have hnull : Homotopy (dmap ≫ ι) 0 :=
    Classical.choice ((CochainComplex.nonempty_homotopy_zero_iff_of_single P (p := 0) (q := -1)
      (by norm_num) (dmap ≫ ι)).mpr ⟨𝟙 (P.X (-1)), by
        rw [hφ0, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]⟩)
  have hdgzero : DerivedCategory.Q.map (dmap ≫ g) = 0 := by
    have h1 : DerivedCategory.Q.map (dmap ≫ ι) = 0 := by
      rw [DerivedCategory.Q_map_eq_of_homotopy C hnull]
      simp
    rw [Functor.map_comp, hg, ← Category.assoc, ← Functor.map_comp, h1, zero_comp]
  obtain ⟨h1, hh1⟩ := twoTerm_null_from_zero (P.X (-1)) P' hP' (dmap ≫ g) hdgzero
  set f0comp : P.X 0 ⟶ P'.X 0 :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P.X 0)).inv ≫ g.f 0 with hf0def
  have hkey : h1 ≫ P'.d (-1) 0 = P.d (-1) 0 ≫ f0comp := by
    rw [hh1]
    simp only [HomologicalComplex.comp_f, hdf0, hf0def, Category.assoc]
    rw [← Category.assoc, Iso.inv_hom_id]
    simp
  let fcomp : ∀ i : ℤ, P.X i ⟶ P'.X i := fun i => by
    by_cases hi : i = -1
    · subst hi
      exact h1
    · by_cases hi0 : i = 0
      · subst hi0
        exact f0comp
      · exact 0
  have hfneg : fcomp (-1) = h1 := by simp [fcomp]
  have hf0 : fcomp 0 = f0comp := by simp [fcomp]
  have hfother : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → fcomp i = 0 := fun i hi hi0 => by simp [fcomp, hi, hi0]
  have hfcomm : ∀ i j : ℤ, (ComplexShape.up ℤ).Rel i j →
      fcomp i ≫ P'.d i j = P.d i j ≫ fcomp j := by
    intro i j hij
    simp only [ComplexShape.up_Rel] at hij
    obtain rfl : j = i + 1 := by omega
    by_cases hi : i = -1
    · subst hi
      change fcomp (-1) ≫ P'.d (-1) 0 = P.d (-1) 0 ≫ fcomp 0
      rw [hfneg, hf0]
      exact hkey
    · by_cases hi0 : i = 0
      · subst hi0
        change fcomp 0 ≫ P'.d 0 1 = P.d 0 1 ≫ fcomp 1
        rw [hf0, hfother 1 (by norm_num) (by norm_num), hdP'0, hdP0]
        simp
      · by_cases him2 : i = -2
        · subst him2
          change fcomp (-2) ≫ P'.d (-2) (-1) = P.d (-2) (-1) ≫ fcomp (-1)
          rw [hfother (-2) (by norm_num) (by norm_num), hfneg, hdPneg]
          simp
        · rw [hfother i hi hi0, hfother (i + 1) (by omega) (by omega)]
          simp
  let fmap : P ⟶ P' := ⟨fcomp, hfcomm⟩
  have hιf : ι ≫ fmap = g := by
    apply HomologicalComplex.from_single_hom_ext
    simp only [HomologicalComplex.comp_f]
    rw [hιf0]
    change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P.X 0)).hom ≫ f0comp = g.f 0
    simp [hf0def]
  set r : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj P' :=
    a - DerivedCategory.Q.map fmap with hrdef
  have hrι : DerivedCategory.Q.map ι ≫ r = 0 := by
    rw [hrdef, Preadditive.comp_sub]
    have hfg : DerivedCategory.Q.map ι ≫ DerivedCategory.Q.map fmap =
        DerivedCategory.Q.map ι ≫ a := by
      rw [← Functor.map_comp, hιf, hg]
    rw [hfg, sub_self]
  have hT := DerivedCategory.triangleOfSES_distinguished hS
  obtain ⟨s, hs⟩ := CategoryTheory.Pretriangulated.Triangle.yoneda_exact₂
    (DerivedCategory.triangleOfSES hS) hT r (by
      simpa [DerivedCategory.triangleOfSES_mor₁, hSdef] using hrι)
  have hrπ : r = DerivedCategory.Q.map π ≫ s := by
    simpa [DerivedCategory.triangleOfSES_mor₂, hSdef] using hs
  obtain ⟨fneg, hfnegmap⟩ := twoTerm_derived_from_minus_one (P.X (-1)) P' hP'
    (show DerivedCategory.Q.obj ((CochainComplex.singleFunctor C (-1)).obj (P.X (-1))) ⟶
      DerivedCategory.Q.obj P' from s)
  refine ⟨fmap + π ≫ fneg, ?_⟩
  calc DerivedCategory.Q.map (fmap + π ≫ fneg)
      = DerivedCategory.Q.map fmap + DerivedCategory.Q.map π ≫ DerivedCategory.Q.map fneg := by
        rw [Functor.map_add, Functor.map_comp]
    _ = DerivedCategory.Q.map fmap + r := by rw [hfnegmap, ← hrπ]
    _ = a := by simp [hrdef]

/-- If every short exact sequence `0 → M → E → B → 0` in an abelian category `C` with a
derived category splits, then every derived morphism from `B` in degree `0` to `M` in
degree `-1` is zero. -/
private theorem single_to_minus_one_zero_of_split
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (B M : C)
    (hsplit : ∀ (E : C) (i : M ⟶ E) (p : E ⟶ B) (h : i ≫ p = 0),
      (ShortComplex.mk i p h).ShortExact → ∃ s : B ⟶ E, s ≫ p = 𝟙 B) :
    ∀ f : DerivedCategory.Q.obj ((CochainComplex.singleFunctor C 0).obj B) ⟶
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor C (-1)).obj M), f = 0 := by
  intro f
  haveI : HasExt.{w} C := hasExt_of_hasDerivedCategory C
  set isoM := ((DerivedCategory.singleFunctors C).shiftIso 1 (-1) 0 (by norm_num)).app M with hisoM
  set f' : CategoryTheory.ShiftedHom ((DerivedCategory.singleFunctor C 0).obj B)
      ((DerivedCategory.singleFunctor C 0).obj M) ((1 : ℕ) : ℤ) := f ≫ isoM.inv with hf'def
  set x : CategoryTheory.Abelian.Ext B M 1 :=
    CategoryTheory.Abelian.Ext.homEquiv.symm f' with hxdef
  obtain ⟨E, i, p, h0, hSE, hext⟩ :=
    (Stacks.CategoryTheory.Abelian.Ext.extClass_surjective_and_eq_iff_iso_and_baerSum C B M).1 x
  obtain ⟨s, hs⟩ := hsplit E i p h0 hSE
  have hx0 : x = 0 := by
    rw [← hext]
    exact (Stacks.CategoryTheory.ShortComplex.ShortExact.extClass_eq_zero_of_comp_eq_id hSE) s hs
  have hf'0 : f' = 0 := by
    have h0eq : CategoryTheory.Abelian.Ext.homEquiv (0 : CategoryTheory.Abelian.Ext B M 1) = 0 :=
      map_zero CategoryTheory.Abelian.Ext.homAddEquiv
    calc f' = CategoryTheory.Abelian.Ext.homEquiv x := by simp [hxdef]
      _ = CategoryTheory.Abelian.Ext.homEquiv 0 := by rw [hx0]
      _ = 0 := h0eq
  have hcomp : f ≫ isoM.inv = 0 := by
    rw [← hf'def]
    exact hf'0
  calc f = f ≫ isoM.inv ≫ isoM.hom := by simp
    _ = 0 := by rw [← Category.assoc, hcomp]; simp

/-- Every global section lifts along a surjection of étale modules over an affine scheme
whose kernel is finite locally free. -/
private theorem affineEtaleRing_sections_lift
    (W : Scheme.{u}) [IsAffine W]
    {K F G : SheafOfModules.{u + 1} (EtaleRing(W))}
    (i : K ⟶ F) (p : F ⟶ G) (h : i ≫ p = 0)
    (hSE : (ShortComplex.mk i p h).ShortExact)
    (hK : SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) K)
    (s : G.sections) :
    ∃ t : F.sections, SheafOfModules.sectionsMap p t = s := by
  have hX : IsDeligneMumford (schemeStack W) := schemeStack_isDeligneMumford W
  have hsub : ∀ (C : Scheme.{u}ᵒᵖ) (M N : (schemeStack W).toSchPseudofunctor.obj ⟨C⟩),
      Subsingleton (M ⟶ N) := fun C M N => inferInstanceAs
    (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  have hUpt : ∀ (C : Scheme.{u}ᵒᵖ) (z : C.unop ⟶ W),
      pt (yoneda.obj W) (((schemeEtaleObj W (𝟙 W)).v.app ⟨C⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (C.unop ⟶ W)) from ⟨⟨z⟩⟩)) = z := by
    intro C z
    change z ≫ 𝟙 W = z
    exact Category.comp_id z
  have hterm : IsTerminal (schemeEtaleObj W (𝟙 W)) := by
    have isoOf : ∀ {C : Scheme.{u}ᵒᵖ} {M N : (schemeStack W).toSchPseudofunctor.obj ⟨C⟩},
        pt (yoneda.obj W) M = pt (yoneda.obj W) N → (M ≅ N) :=
      fun h => ⟨homOfEq _ h, homOfEq _ h.symm, (hsub _ _ _).elim _ _, (hsub _ _ _).elim _ _⟩
    apply IsTerminal.ofUniqueHom (fun A => EtaleSiteHom.ofComponents
      (U := A) (V := schemeEtaleObj W (𝟙 W))
      ⟨homOfStrongTrans A.v⟩ (fun C x => isoOf (by
        have h1 : pt (yoneda.obj W) ((A.v.app ⟨C⟩).toFunctor.obj (ULift.up (Discrete.mk x))) =
            (homOfStrongTrans A.v).app C x := homOfStrongTrans_app A.v C x
        rw [h1]
        exact (hUpt C ((⟨homOfStrongTrans A.v⟩ :
          A.V ⟶ (schemeEtaleObj W (𝟙 W)).V).hom.app C x)).symm))
        (fun _ _ => (hsub _ _ _).elim _ _))
    intro A f
    have hφ : f.φ = ⟨homOfStrongTrans A.v⟩ := by
      apply ObjectProperty.hom_ext
      ext C x
      exact ((hom_eq (yoneda.obj W) (f.α C x).hom).trans
        (hUpt C (f.φ.hom.app C x))).symm
    exact EtaleSiteHom.ext_α hφ (fun C x => by
      rcases f with ⟨φ, iso⟩
      dsimp at hφ
      subst hφ
      exact heq_of_eq ((hsub _ _ _).elim _ _))
  have haff : IsAffineEtaleObject (schemeEtaleObj W (𝟙 W)) := by
    rw [isAffineEtaleObject_iff]
    exact ⟨W, inferInstance,
      ⟨eqToIso (schemeEtaleComparisonFunctor_obj_V W (Scheme.Etale.mk (𝟙 W)))⟩⟩
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  haveI : HasBinaryProducts (AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts _ hX
  haveI : HasSheafify (etaleTopology (schemeStack W).toSchPseudofunctor)
      AddCommGrpCat.{u + 1} :=
    Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : ∀ X : AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor,
      HasSheafify ((etaleTopology (schemeStack W).toSchPseudofunctor).over X)
        AddCommGrpCat.{u + 1} :=
    fun X => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : ∀ (X : AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor)
      (Y : Over X), HasSheafify
        (((etaleTopology (schemeStack W).toSchPseudofunctor).over X).over Y)
        AddCommGrpCat.{u + 1} :=
    fun X Y => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have hK' : SheafOfModules.isFiniteLocallyFree
      (structureSheaf (schemeStack W).toSchPseudofunctor)
      ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack W)).inv).obj K) :=
    HodgeAtoms.Stack.restrictScalarsIso_isFiniteLocallyFree
      (structureSheafComparison (schemeStack W)).symm K hK
  obtain ⟨hKloc, -⟩ := hK'
  haveI : ((SheafOfModules.restrictScalars
      (structureSheafComparison (schemeStack W)).inv).obj K).IsLocallyFree := hKloc
  have hKover : (((SheafOfModules.restrictScalars
      (structureSheafComparison (schemeStack W)).inv).obj K).over
        (schemeEtaleObj W (𝟙 W))).IsQuasicoherent :=
    SheafOfModules.isQuasicoherent_over _ _
  set E := SheafOfModules.restrictScalars (structureSheafComparison (schemeStack W)).inv
    with hEdef
  haveI : E.IsEquivalence := Stacks.SheafOfModules.isEquivalence_restrictScalars _
  set S : ShortComplex (SheafOfModules.{u + 1} (EtaleRing(W))) :=
    ShortComplex.mk i p h with hSdef
  have hS2 : (S.map E).ShortExact := hSE.map_of_exact E
  set Ov := SheafOfModules.overFunctor (structureSheaf (schemeStack W).toSchPseudofunctor)
    (schemeEtaleObj W (𝟙 W)) with hOvdef
  set S3 := (S.map E).map Ov with hS3def
  have hS3 : S3.ShortExact :=
    Stacks.SheafOfModules.shortExact_map_overFunctor _ _ _ hS2
  haveI : Epi S3.g := hS3.epi_g
  haveI : Mono S3.f := hS3.mono_f
  have hkerIso : kernel S3.g ≅ S3.X₁ :=
    ((hS3.exact.fIsKernel).conePointUniqueUpToIso (Limits.limit.isLimit _)).symm
  have hKker : (kernel S3.g).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent _).prop_of_iso hkerIso.symm hKover
  set ss : (Ov.obj (E.obj G)).sections :=
    (Ov.obj (E.obj G)).val.sectionsMk (fun Y => s.val (op Y.unop.left)) (by
      intro Y₁ Y₂ f
      exact s.property _) with hssdef
  obtain ⟨ts, hts⟩ := affineSlice_sections_lift (schemeStack W) hX
    (schemeEtaleObj W (𝟙 W)) haff S3.g hKker ss
  have htU : S3.g.val.app (op (Over.mk (𝟙 (schemeEtaleObj W (𝟙 W)))))
      (ts.val (op (Over.mk (𝟙 (schemeEtaleObj W (𝟙 W)))))) =
      s.val (op (schemeEtaleObj W (𝟙 W))) := by
    have h := congrArg (fun q => q.val (op (Over.mk (𝟙 (schemeEtaleObj W (𝟙 W)))))) hts
    rw [PresheafOfModules.sectionsMap_coe] at h
    exact h
  have htU' : p.val.app (op (schemeEtaleObj W (𝟙 W)))
      (ts.val (op (Over.mk (𝟙 (schemeEtaleObj W (𝟙 W)))))) =
      s.val (op (schemeEtaleObj W (𝟙 W))) := by
    have h := htU
    simp only [hS3def, hOvdef, ShortComplex.map_g, SheafOfModules.overFunctor,
      SheafOfModules.pushforward_map_val, PresheafOfModules.pushforward_map_app_apply] at h
    exact h
  refine ⟨F.val.sectionsMk (fun V => F.val.map ((hterm.from V.unop).op)
    (ts.val (op (Over.mk (𝟙 (schemeEtaleObj W (𝟙 W))))))) ?_, ?_⟩
  · intro V₁ V₂ f
    have hcomp : (hterm.from V₁.unop).op ≫ f = (hterm.from V₂.unop).op := by
      have h2 : f.unop ≫ hterm.from V₁.unop = hterm.from V₂.unop :=
        hterm.hom_ext _ _
      have h3 := congrArg Quiver.Hom.op h2
      rw [op_comp, Quiver.Hom.op_unop] at h3
      exact h3
    have hmap := ConcreteCategory.congr_hom
      (F.val.presheaf.map_comp (hterm.from V₁.unop).op f)
      (ts.val (op (Over.mk (𝟙 (schemeEtaleObj W (𝟙 W))))))
    rw [hcomp] at hmap
    exact hmap.symm
  · apply Subtype.ext
    funext V
    show p.val.app V (F.val.map ((hterm.from V.unop).op)
      (ts.val (op (Over.mk (𝟙 (schemeEtaleObj W (𝟙 W))))))) = s.val V
    have step1 : p.val.app V (F.val.map ((hterm.from V.unop).op)
          (ts.val (op (Over.mk (𝟙 (schemeEtaleObj W (𝟙 W)))))))
        = G.val.map ((hterm.from V.unop).op)
            (p.val.app (op (schemeEtaleObj W (𝟙 W)))
              (ts.val (op (Over.mk (𝟙 (schemeEtaleObj W (𝟙 W))))))) :=
      ConcreteCategory.congr_hom (p.val.naturality ((hterm.from V.unop).op))
        (ts.val (op (Over.mk (𝟙 (schemeEtaleObj W (𝟙 W))))))
    rw [step1, htU']
    exact s.property ((hterm.from V.unop).op)

/-- Every derived morphism between the two-term finite locally free étale complexes
is realized by a cochain map of étale module complexes. -/
@[blueprint "affine_etale_presentation_homotopy_lift"]
theorem affine_etale_presentation_homotopy_lift
    (W : Scheme.{u}) [IsAffine W] [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing(W)))]
    (P P' : CochainComplex (SheafOfModules.{u + 1} (EtaleRing(W))) ℤ)
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P.X i))
    (hP' : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P'.X i))
    (hFreeP : ∀ i : ℤ, i = -1 ∨ i = 0 → SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) (P.X i))
    (hFreeP' : ∀ i : ℤ, i = -1 ∨ i = 0 → SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) (P'.X i)) :
    let Q := DerivedCategory.Q (C := (SheafOfModules.{u + 1} (EtaleRing(W))))
    ∀ a : Q.obj P ⟶ Q.obj P', ∃ f : P ⟶ P', Q.map f = a := by
  intro Q a
  refine twoTerm_derived_lift P P' hP hP'
    (single_to_minus_one_zero_of_split (P.X 0) (P'.X (-1)) ?_) a
  intro E i p h hSE
  have hX : IsDeligneMumford (schemeStack W) := schemeStack_isDeligneMumford W
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  haveI : HasBinaryProducts (AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts _ hX
  haveI : HasSheafify (etaleTopology (schemeStack W).toSchPseudofunctor)
      AddCommGrpCat.{u + 1} :=
    Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : ∀ X : AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor,
      HasSheafify ((etaleTopology (schemeStack W).toSchPseudofunctor).over X)
        AddCommGrpCat.{u + 1} :=
    fun X => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : ∀ (X : AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor)
      (Y : Over X), HasSheafify
        (((etaleTopology (schemeStack W).toSchPseudofunctor).over X).over Y)
        AddCommGrpCat.{u + 1} :=
    fun X Y => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  letI : MonoidalCategory (SheafOfModules.{u + 1} (EtaleRing(W))) :=
    TauCeti.SheafOfModules.monoidalCategory
      (structureSheafCommRing (schemeStack W).toSchPseudofunctor)
  have hB : SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) (P.X 0) :=
    hFreeP 0 (Or.inr rfl)
  have hM : SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) (P'.X (-1)) :=
    hFreeP' (-1) (Or.inl rfl)
  haveI := hB.1
  haveI := hB.2
  haveI : PreservesFiniteColimits (ihom (P.X 0)) :=
    preservesFiniteColimits_of_natIso (asIso (TauCeti.dualTensorIhom (P.X 0)))
  set T := (ShortComplex.mk i p h).map (ihom (P.X 0)) with hTdef
  have hT : T.ShortExact := hSE.map_of_exact _
  have hker : SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) T.X₁ :=
    SheafOfModules.isFiniteLocallyFree_ihom (P.X 0) hB hM
  set u : SheafOfModules.unit (EtaleRing(W)) ⟶ T.X₃ :=
    MonoidalClosed.curry (MonoidalCategory.rightUnitor (P.X 0)).hom with hudef
  obtain ⟨t, ht⟩ := affineEtaleRing_sections_lift W T.f T.g T.zero hT hker
    (T.X₃.unitHomEquiv u)
  set v : SheafOfModules.unit (EtaleRing(W)) ⟶ T.X₂ :=
    T.X₂.unitHomEquiv.symm t with hvdef
  have hv : v ≫ (ihom (P.X 0)).map p = u := by
    have h1 : v ≫ T.g = T.X₃.unitHomEquiv.symm (SheafOfModules.sectionsMap T.g t) :=
      SheafOfModules.unitHomEquiv_symm_comp t T.g
    rw [ht, Equiv.symm_apply_apply] at h1
    exact h1
  refine ⟨(MonoidalCategory.rightUnitor (P.X 0)).inv ≫ MonoidalClosed.uncurry v, ?_⟩
  calc ((MonoidalCategory.rightUnitor (P.X 0)).inv ≫ MonoidalClosed.uncurry v) ≫ p
      = (MonoidalCategory.rightUnitor (P.X 0)).inv ≫
          MonoidalClosed.uncurry (v ≫ (ihom (P.X 0)).map p) := by
        rw [Category.assoc, MonoidalClosed.uncurry_natural_right]
    _ = (MonoidalCategory.rightUnitor (P.X 0)).inv ≫ MonoidalClosed.uncurry u := by
        rw [hv]
    _ = (MonoidalCategory.rightUnitor (P.X 0)).inv ≫
          (MonoidalCategory.rightUnitor (P.X 0)).hom := by
        rw [hudef, MonoidalClosed.uncurry_curry]
    _ = 𝟙 (P.X 0) := (MonoidalCategory.rightUnitor (P.X 0)).inv_hom_id

end HodgeAtoms
