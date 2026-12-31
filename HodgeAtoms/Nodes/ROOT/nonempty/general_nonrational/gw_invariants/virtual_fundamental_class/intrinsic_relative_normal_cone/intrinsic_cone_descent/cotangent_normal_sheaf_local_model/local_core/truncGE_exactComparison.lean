module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.functor_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.good_truncation_nat_iso_comp

import StacksFrontier.AlgebraicGeometry.Quot.DerivedSectionsFunctor
import StacksFrontier.Algebra.Homology.Embedding.TruncLEDegreewise

public noncomputable section
open CategoryTheory Limits HomologicalComplex
namespace HodgeAtoms.Stack

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex A ℤ)

/-- Lower truncation commutes with an exact functor, compatibly with the projection. -/
theorem truncGE_exactComparison :
    let W := F.mapHomologicalComplex (ComplexShape.up ℤ)
    ∃ e : CochainComplex.truncGE (W.obj K) 0 ≅ W.obj (K.truncGE 0),
      CochainComplex.πTruncGE (W.obj K) 0 ≫ e.hom = W.map (K.πTruncGE 0) := by
  show ∃ e : CochainComplex.truncGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) 0 ≅
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.truncGE 0),
    CochainComplex.πTruncGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) 0 ≫ e.hom =
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (K.πTruncGE 0)
  have hT : CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.truncGE 0)) 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact F.map_isZero ((K.truncGE 0).isZero_of_isStrictlyGE 0 i hi)
  haveI : CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.truncGE 0)) 0 := hT
  haveI : IsIso (CochainComplex.πTruncGE
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.truncGE 0)) 0) := inferInstance
  have hnat : ∀ i : ℤ,
      (CochainComplex.πTruncGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) 0).f i ≫
        (CochainComplex.truncGEMap
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (K.πTruncGE 0)) 0).f i =
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (K.πTruncGE 0)).f i ≫
        (CochainComplex.πTruncGE
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.truncGE 0)) 0).f i :=
    fun i => congrArg (fun φ => φ.f i)
      (CochainComplex.πTruncGE_naturality
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (K.πTruncGE 0)) 0)
  have hm : IsIso (CochainComplex.truncGEMap
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (K.πTruncGE 0)) 0) := by
    suffices ∀ i : ℤ, IsIso ((CochainComplex.truncGEMap
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (K.πTruncGE 0)) 0).f i) by
      apply HomologicalComplex.Hom.isIso_of_components
    intro i
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · have hz1 : IsZero
          ((CochainComplex.truncGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) 0).X i) :=
        CochainComplex.isZero_of_isStrictlyGE _ 0 i hi
      have hz2 : IsZero
          ((CochainComplex.truncGE
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.truncGE 0)) 0).X i) :=
        CochainComplex.isZero_of_isStrictlyGE _ 0 i hi
      exact ⟨0, hz1.eq_of_src _ _, hz2.eq_of_src _ _⟩
    · have hpT : IsIso
          (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.truncGE 0)).pOpcycles 0) := by
        apply ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.truncGE 0)).isIso_pOpcycles
          (-1) 0 (by simp)
        have hz : IsZero
            (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.truncGE 0)).X (-1)) :=
          F.map_isZero ((K.truncGE 0).isZero_of_isStrictlyGE 0 (-1) (by norm_num))
        exact hz.eq_of_src _ _
      haveI := hpT
      have hpk : ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).pOpcycles 0 ≫
            (Stacks.HomologicalComplex.mapOpcyclesIsoOfPreservesCokernel F K (-1) 0
              (by norm_num)).inv =
          F.map (K.pOpcycles 0) := by
        rw [← Stacks.HomologicalComplex.map_pOpcycles_mapOpcyclesIso_hom F K (-1) 0 (by norm_num),
          Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have hcan : (CochainComplex.truncGEXIsoOpcycles ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
              K) 0).inv ≫
            (CochainComplex.truncGEMap
              ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (K.πTruncGE 0)) 0).f 0 =
          (Stacks.HomologicalComplex.mapOpcyclesIsoOfPreservesCokernel F K (-1) 0
              (by norm_num)).inv ≫
            F.map (CochainComplex.truncGEXIsoOpcycles K 0).inv ≫
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.truncGE 0)).pOpcycles 0 ≫
            (CochainComplex.truncGEXIsoOpcycles ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
              (K.truncGE 0)) 0).inv := by
        apply (cancel_epi (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).pOpcycles 0)).1
        calc ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).pOpcycles 0 ≫
              ((CochainComplex.truncGEXIsoOpcycles ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
                K) 0).inv ≫
              (CochainComplex.truncGEMap
                ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (K.πTruncGE 0)) 0).f 0)
            = (CochainComplex.πTruncGE
                ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) 0).f 0 ≫
              (CochainComplex.truncGEMap
                ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (K.πTruncGE 0)) 0).f 0 := by
              rw [
                Stacks.CochainComplex.πTruncGE_f_zero
                  ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)]
              simp only [Category.assoc]
          _ = ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (K.πTruncGE 0)).f 0 ≫
              (CochainComplex.πTruncGE
                ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.truncGE 0)) 0).f 0 :=
              hnat 0
          _ = F.map (K.pOpcycles 0) ≫ F.map (CochainComplex.truncGEXIsoOpcycles K 0).inv ≫
              (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.truncGE 0)).pOpcycles 0 ≫
                (CochainComplex.truncGEXIsoOpcycles ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
                  (K.truncGE 0)) 0).inv) := by
              change F.map ((K.πTruncGE 0).f 0) ≫ _ = _
              rw [Stacks.CochainComplex.πTruncGE_f_zero
                  ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.truncGE 0)),
                Stacks.CochainComplex.πTruncGE_f_zero K]
              change F.map (K.pOpcycles 0 ≫ (CochainComplex.truncGEXIsoOpcycles K 0).inv) ≫ _ = _
              rw [F.map_comp]
              simp only [Category.assoc]
          _ = ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).pOpcycles 0 ≫
              ((Stacks.HomologicalComplex.mapOpcyclesIsoOfPreservesCokernel F K (-1) 0
                  (by norm_num)).inv ≫
                F.map (CochainComplex.truncGEXIsoOpcycles K 0).inv ≫
                ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.truncGE 0)).pOpcycles 0 ≫
                (CochainComplex.truncGEXIsoOpcycles ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
                  (K.truncGE 0)) 0).inv) := by
              rw [← hpk]
              simp only [Category.assoc]
      have hmf : (CochainComplex.truncGEMap
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (K.πTruncGE 0)) 0).f 0 =
          (CochainComplex.truncGEXIsoOpcycles ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            K) 0).hom ≫
            ((Stacks.HomologicalComplex.mapOpcyclesIsoOfPreservesCokernel F K (-1) 0
                (by norm_num)).inv ≫
              F.map (CochainComplex.truncGEXIsoOpcycles K 0).inv ≫
              ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.truncGE 0)).pOpcycles 0 ≫
              (CochainComplex.truncGEXIsoOpcycles ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
                (K.truncGE 0)) 0).inv) := by
        rw [← hcan]
        simp
      rw [hmf]
      infer_instance
    · haveI hπL : IsIso
          ((CochainComplex.πTruncGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) 0).f i) :=
        Stacks.CochainComplex.isIso_πTruncGE_f_of_lt _ 0 i hi
      haveI hπT : IsIso
          ((CochainComplex.πTruncGE
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.truncGE 0)) 0).f i) :=
        Stacks.CochainComplex.isIso_πTruncGE_f_of_lt _ 0 i hi
      haveI hG : IsIso
          (((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (K.πTruncGE 0)).f i) := by
        haveI : IsIso ((K.πTruncGE 0).f i) :=
          Stacks.CochainComplex.isIso_πTruncGE_f_of_lt _ 0 i hi
        change IsIso (F.map ((K.πTruncGE 0).f i))
        infer_instance
      have hmf : (CochainComplex.truncGEMap
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (K.πTruncGE 0)) 0).f i =
          inv ((CochainComplex.πTruncGE
              ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) 0).f i) ≫
            (((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (K.πTruncGE 0)).f i ≫
              (CochainComplex.πTruncGE
                ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.truncGE 0)) 0).f i) := by
        rw [← hnat i]
        simp
      rw [hmf]
      infer_instance
  haveI := hm
  refine ⟨asIso (CochainComplex.truncGEMap
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (K.πTruncGE 0)) 0) ≪≫
    (asIso (CochainComplex.πTruncGE
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.truncGE 0)) 0)).symm, ?_⟩
  simp


end HodgeAtoms.Stack
