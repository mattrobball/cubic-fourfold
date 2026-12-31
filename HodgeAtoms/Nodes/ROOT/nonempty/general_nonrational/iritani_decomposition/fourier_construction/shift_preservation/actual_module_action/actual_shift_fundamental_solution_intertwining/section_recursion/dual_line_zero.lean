module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.DualNumber
public import Mathlib.Data.Complex.Basic
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.MapDifferenceLiftUniqueness
public import StacksFrontier.AlgebraicGeometry.Conormal.SquareFlatIso
public import StacksFrontier.AlgebraicGeometry.Conormal.SequenceExact
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.spine_zero_bound_degree
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Evaluation
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.KrullDimension
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.SplitQuotientComplementNonvanishing
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.VanishingSectionNakayama
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.euler_degree
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry MonoidalCategory
open Stacks.Thickenings Stacks.RingedSpaceModuleAdjunction
open Stacks.AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "D" => Spec (CommRingCat.of (DualNumber ℂ))
local notation "red" => Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)

theorem seidelDualLineZero {P : Scheme.{0}} (e : projectiveLine ℂ ≅ P)
    (L : InvertibleSheaf P) (hd : -1 ≤ ((InvertibleSheaf.pullback e.hom).obj L).eulerDegree ℂ)
    (x y : S ⟶ P) (hne : Disjoint (Set.range x) (Set.range y))
    (δ : L.obj ⟶ 𝟙_ P.Modules)
    (hx : (Scheme.Modules.pullback x).map δ = 0)
    (hy : (Scheme.Modules.pullback y).map δ = 0) : δ = 0 := by
  classical
  set Lp : InvertibleSheaf (projectiveLine ℂ) :=
    (InvertibleSheaf.pullback e.hom).obj L with hLpdef
  set Md : InvertibleSheaf (projectiveLine ℂ) := InvertibleSheaf.dual Lp with hMddef
  set δ'' : (Scheme.Modules.pullback e.hom).obj L.obj ⟶ 𝟙_ (projectiveLine ℂ).Modules :=
    (Scheme.Modules.pullback e.hom).map δ ≫ (Scheme.Modules.pullbackObjUnitIso e.hom).hom with hδ''def
  set δ' : Lp.obj ⟶ 𝟙_ (projectiveLine ℂ).Modules :=
    eqToHom (InvertibleSheaf.pullback_obj_obj e.hom L) ≫ δ'' with hδ'def
  set x' : S ⟶ projectiveLine ℂ := x ≫ e.inv with hx'def
  set y' : S ⟶ projectiveLine ℂ := y ≫ e.inv with hy'def
  -- General transport identity for pullback along a composite, tested against the unit.
  have htransport : ∀ {U V W : Scheme.{0}} (f : U ⟶ V) (g : V ⟶ W) (M : W.Modules)
      (φ : M ⟶ 𝟙_ W.Modules),
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map φ) ≫
          (Scheme.Modules.pullback f).map (Scheme.Modules.pullbackObjUnitIso g).hom ≫
          (Scheme.Modules.pullbackObjUnitIso f).hom =
        (Scheme.Modules.pullbackComp f g).hom.app M ≫
          (Scheme.Modules.pullback (f ≫ g)).map φ ≫
          (Scheme.Modules.pullbackObjUnitIso (f ≫ g)).hom := by
    intro U V W f g M φ
    rw [← Scheme.Modules.pullbackObjUnitIso_comp]
    rw [← (Scheme.Modules.pullbackComp f g).hom.naturality_assoc φ
      ((Scheme.Modules.pullbackComp f g).inv.app (𝟙_ W.Modules) ≫
        (Scheme.Modules.pullback f).map (Scheme.Modules.pullbackObjUnitIso g).hom ≫
        (Scheme.Modules.pullbackObjUnitIso f).hom)]
    rw [← Category.assoc ((Scheme.Modules.pullbackComp f g).hom.app (𝟙_ W.Modules))
      ((Scheme.Modules.pullbackComp f g).inv.app (𝟙_ W.Modules))
      ((Scheme.Modules.pullback f).map (Scheme.Modules.pullbackObjUnitIso g).hom ≫
        (Scheme.Modules.pullbackObjUnitIso f).hom),
      Iso.hom_inv_id_app, Category.id_comp]
    rfl
  -- Transport along a congruence of scheme morphisms, tested against the unit.
  have hcongrUnit : ∀ {U V : Scheme.{0}} {f g : U ⟶ V} (hfg : f = g) (M : V.Modules)
      (φ : M ⟶ 𝟙_ V.Modules),
      (Scheme.Modules.pullback f).map φ ≫ (Scheme.Modules.pullbackObjUnitIso f).hom =
        (Scheme.Modules.pullbackCongr hfg).hom.app M ≫ (Scheme.Modules.pullback g).map φ ≫
          (Scheme.Modules.pullbackObjUnitIso g).hom := by
    intro U V f g hfg M φ
    rw [← Scheme.Modules.pullbackObjUnitIso_congr hfg]
    exact (Scheme.Modules.pullbackCongr hfg).hom.naturality_assoc φ _
  have hxcomp : x' ≫ e.hom = x := by
    rw [hx'def, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hycomp : y' ≫ e.hom = y := by
    rw [hy'def, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hx''0 : (Scheme.Modules.pullback x').map δ'' = 0 := by
    refine (Limits.comp_eq_zero_iff_of_mono (Scheme.Modules.pullbackObjUnitIso x').hom).mp ?_
    rw [hδ''def, Functor.map_comp, Category.assoc]
    rw [show (Scheme.Modules.pullback x').map ((Scheme.Modules.pullback e.hom).map δ) ≫
        (Scheme.Modules.pullback x').map (Scheme.Modules.pullbackObjUnitIso e.hom).hom ≫
        (Scheme.Modules.pullbackObjUnitIso x').hom =
      (Scheme.Modules.pullbackComp x' e.hom).hom.app L.obj ≫
        (Scheme.Modules.pullback (x' ≫ e.hom)).map δ ≫
        (Scheme.Modules.pullbackObjUnitIso (x' ≫ e.hom)).hom from htransport x' e.hom L.obj δ]
    rw [hcongrUnit hxcomp L.obj δ, hx]
    simp
  have hy''0 : (Scheme.Modules.pullback y').map δ'' = 0 := by
    refine (Limits.comp_eq_zero_iff_of_mono (Scheme.Modules.pullbackObjUnitIso y').hom).mp ?_
    rw [hδ''def, Functor.map_comp, Category.assoc]
    rw [show (Scheme.Modules.pullback y').map ((Scheme.Modules.pullback e.hom).map δ) ≫
        (Scheme.Modules.pullback y').map (Scheme.Modules.pullbackObjUnitIso e.hom).hom ≫
        (Scheme.Modules.pullbackObjUnitIso y').hom =
      (Scheme.Modules.pullbackComp y' e.hom).hom.app L.obj ≫
        (Scheme.Modules.pullback (y' ≫ e.hom)).map δ ≫
        (Scheme.Modules.pullbackObjUnitIso (y' ≫ e.hom)).hom from htransport y' e.hom L.obj δ]
    rw [hcongrUnit hycomp L.obj δ, hy]
    simp
  have hx'0 : (Scheme.Modules.pullback x').map δ' = 0 := by
    rw [hδ'def, Functor.map_comp, hx''0, Limits.comp_zero]
  have hy'0 : (Scheme.Modules.pullback y').map δ' = 0 := by
    rw [hδ'def, Functor.map_comp, hy''0, Limits.comp_zero]
  -- The curried section of the dual line.
  set s : 𝟙_ (projectiveLine ℂ).Modules ⟶ (ihom Lp.obj).obj (𝟙_ (projectiveLine ℂ).Modules) :=
    MonoidalClosed.curry' δ' with hsdef
  have huncurry : MonoidalClosed.uncurry' s = δ' := MonoidalClosed.uncurry'_curry' δ'
  have hunitEq : Stacks.AlgebraicGeometry.Scheme.unitModule (projectiveLine ℂ) =
      𝟙_ (projectiveLine ℂ).Modules := rfl
  set ε : Md.obj ≅ (ihom Lp.obj).obj (𝟙_ (projectiveLine ℂ).Modules) :=
    (ρ_ Md.obj).symm ≪≫ β_ Md.obj (𝟙_ (projectiveLine ℂ).Modules) ≪≫
      InvertibleSheaf.tensorDualIhomIso Lp (𝟙_ (projectiveLine ℂ).Modules) with hεdef
  set m : Stacks.AlgebraicGeometry.Scheme.unitModule (projectiveLine ℂ) ⟶ Md.obj :=
    (eqToIso hunitEq).hom ≫ s ≫ ε.inv with hmdef
  set sd : Γ(Md.obj, ⊤) :=
    (Stacks.AlgebraicGeometry.Scheme.Modules.unitHomEquivTop Md.obj).symm m with hsddef
  have hunit_sd : Stacks.AlgebraicGeometry.Scheme.Modules.unitHomEquivTop Md.obj sd = m := by
    rw [hsddef]
    exact Equiv.apply_symm_apply _ _
  haveI : Lp.obj.IsFinitePresentation := by
    haveI := Lp.property
    infer_instance
  set E : FiniteLocallyFreeSheaf (projectiveLine ℂ) := ⟨Lp.obj, by
    haveI := Lp.property
    exact ⟨Scheme.Modules.isLocallyFree_of_isInvertible Lp.obj, inferInstance⟩⟩ with hEdef
  haveI : IsIso ((Scheme.Modules.pullback x').ihomComparison Lp.obj) :=
    FiniteLocallyFreeSheaf.isIso_pullback_ihomComparison E x'
  haveI : IsIso (((Scheme.Modules.pullback x').ihomComparison Lp.obj).app
      (𝟙_ (projectiveLine ℂ).Modules)) := inferInstance
  haveI : IsIso ((Scheme.Modules.pullback y').ihomComparison Lp.obj) :=
    FiniteLocallyFreeSheaf.isIso_pullback_ihomComparison E y'
  haveI : IsIso (((Scheme.Modules.pullback y').ihomComparison Lp.obj).app
      (𝟙_ (projectiveLine ℂ).Modules)) := inferInstance
  -- Pullback vanishing for the curried section at x'.
  have hx's : (Scheme.Modules.pullback x').map s = 0 := by
    have hpc := AlgebraicGeometry.Scheme.Hom.pullback_map_uncurry' x' s
    rw [huncurry, hx'0] at hpc
    have hzero : (Scheme.Modules.pullbackObjUnitIso x').inv ≫ (Scheme.Modules.pullback x').map s ≫
        ((Scheme.Modules.pullback x').ihomComparison Lp.obj).app
          (𝟙_ (projectiveLine ℂ).Modules) = 0 := by
      have hinj := MonoidalClosed.uncurry'_injective (f :=
        (Scheme.Modules.pullbackObjUnitIso x').inv ≫ (Scheme.Modules.pullback x').map s ≫
          ((Scheme.Modules.pullback x').ihomComparison Lp.obj).app
            (𝟙_ (projectiveLine ℂ).Modules)) (f' := 0)
      apply hinj
      rw [← hpc]
      simp [MonoidalClosed.uncurry', MonoidalClosed.uncurry_eq]
    have h1 : (Scheme.Modules.pullback x').map s ≫
        ((Scheme.Modules.pullback x').ihomComparison Lp.obj).app
          (𝟙_ (projectiveLine ℂ).Modules) = 0 := by
      refine (Limits.comp_eq_zero_iff_of_epi (Scheme.Modules.pullbackObjUnitIso x').inv).mp ?_
      simpa only [Category.assoc] using hzero
    exact (Limits.comp_eq_zero_iff_of_mono _).mp h1
  have hy's : (Scheme.Modules.pullback y').map s = 0 := by
    have hpc := AlgebraicGeometry.Scheme.Hom.pullback_map_uncurry' y' s
    rw [huncurry, hy'0] at hpc
    have hzero : (Scheme.Modules.pullbackObjUnitIso y').inv ≫ (Scheme.Modules.pullback y').map s ≫
        ((Scheme.Modules.pullback y').ihomComparison Lp.obj).app
          (𝟙_ (projectiveLine ℂ).Modules) = 0 := by
      have hinj := MonoidalClosed.uncurry'_injective (f :=
        (Scheme.Modules.pullbackObjUnitIso y').inv ≫ (Scheme.Modules.pullback y').map s ≫
          ((Scheme.Modules.pullback y').ihomComparison Lp.obj).app
            (𝟙_ (projectiveLine ℂ).Modules)) (f' := 0)
      apply hinj
      rw [← hpc]
      simp [MonoidalClosed.uncurry', MonoidalClosed.uncurry_eq]
    have h1 : (Scheme.Modules.pullback y').map s ≫
        ((Scheme.Modules.pullback y').ihomComparison Lp.obj).app
          (𝟙_ (projectiveLine ℂ).Modules) = 0 := by
      refine (Limits.comp_eq_zero_iff_of_epi (Scheme.Modules.pullbackObjUnitIso y').inv).mp ?_
      simpa only [Category.assoc] using hzero
    exact (Limits.comp_eq_zero_iff_of_mono _).mp h1
  -- The two marked points on the projective line.
  set ξx : projectiveLine ℂ := x'.base default with hξxdef
  set ξy : projectiveLine ℂ := y'.base default with hξydef
  have hinvInj : Function.Injective e.inv.base := by
    refine Function.LeftInverse.injective (g := e.hom.base) fun p => ?_
    have h : (e.inv ≫ e.hom).base p = p := by
      rw [e.inv_hom_id]
      rfl
    simpa [Scheme.Hom.comp_base] using h
  have hx'apply : ∀ p : S, x'.base p = e.inv.base (x.base p) := fun p => by
    rw [hx'def, Scheme.Hom.comp_base]
    rfl
  have hy'apply : ∀ p : S, y'.base p = e.inv.base (y.base p) := fun p => by
    rw [hy'def, Scheme.Hom.comp_base]
    rfl
  have hξne : ξx ≠ ξy := by
    intro hEq
    have hEqP : x.base default = y.base default := by
      apply hinvInj
      rw [← hx'apply default, ← hy'apply default]
      exact hEq
    exact (Set.disjoint_left.mp hne ⟨default, rfl⟩) ⟨default, hEqP.symm⟩
  -- Vanishing at the two points, in the Ample locus sense.
  have hdisjx : Disjoint (Set.range x'.base) (Stacks.Ample.nonvanishingLocus Md.obj sd) := by
    apply Stacks.AlgebraicGeometry.Scheme.Modules.disjoint_range_nonvanishingLocus_of_pullback_map_eq_zero
    rw [hunit_sd, hmdef, Functor.map_comp, Functor.map_comp, hx's]
    simp
  have hdisjy : Disjoint (Set.range y'.base) (Stacks.Ample.nonvanishingLocus Md.obj sd) := by
    apply Stacks.AlgebraicGeometry.Scheme.Modules.disjoint_range_nonvanishingLocus_of_pullback_map_eq_zero
    rw [hunit_sd, hmdef, Functor.map_comp, Functor.map_comp, hy's]
    simp
  have hξxAmple : ξx ∉ Stacks.Ample.nonvanishingLocus Md.obj sd :=
    Set.disjoint_left.mp hdisjx ⟨default, rfl⟩
  have hξyAmple : ξy ∉ Stacks.Ample.nonvanishingLocus Md.obj sd :=
    Set.disjoint_left.mp hdisjy ⟨default, rfl⟩
  -- Convert to the TauCeti locus: membership there implies germ outside the maximal submodule.
  have hTau_of_mem : ∀ ξ : projectiveLine ℂ, ξ ∈ Md.obj.nonvanishingLocus sd →
      ξ ∈ Stacks.Ample.nonvanishingLocus Md.obj sd := by
    intro ξ hξ
    rw [Stacks.Ample.mem_nonvanishingLocus_iff]
    have hspan : Submodule.span ((projectiveLine ℂ).presheaf.stalk ξ)
        {(Md.obj.presheaf.germ ⊤ ξ (TopologicalSpace.Opens.mem_top ξ)).hom sd} = ⊤ :=
      (Scheme.Modules.mem_nonvanishingLocus_iff_of_mem (M := Md.obj) (s := sd) (x := ξ)
        (TopologicalSpace.Opens.mem_top ξ)).mp hξ
    obtain ⟨V, t, hξV⟩ := Scheme.Modules.exists_mem_trivialization Md.obj ξ
    have hξW : ξ ∈ ⊤ ⊓ V := ⟨TopologicalSpace.Opens.mem_top ξ, hξV⟩
    have hcoordUnit : IsUnit ((projectiveLine ℂ).presheaf.germ (⊤ ⊓ V) ξ hξW
        (Scheme.Modules.trivializationCoordinate Md.obj t (homOfLE inf_le_right)
          (Md.obj.presheaf.map (homOfLE inf_le_left).op sd))) := by
      rw [← Scheme.Modules.span_germ_eq_top_iff_isUnit Md.obj t (homOfLE inf_le_right)
        (Md.obj.presheaf.map (homOfLE inf_le_left).op sd) hξW]
      rw [TopCat.Presheaf.germ_res_apply Md.obj.presheaf (homOfLE inf_le_left) ξ hξW sd]
      exact hspan
    have hgerm : (Md.obj.presheaf.germ ⊤ ξ (TopologicalSpace.Opens.mem_top ξ)).hom sd =
        ((projectiveLine ℂ).presheaf.germ (⊤ ⊓ V) ξ hξW
          (Scheme.Modules.trivializationCoordinate Md.obj t (homOfLE inf_le_right)
            (Md.obj.presheaf.map (homOfLE inf_le_left).op sd))) •
          (Md.obj.presheaf.germ V ξ hξV).hom
            (Scheme.Modules.trivializationGenerator Md.obj t) := by
      have h1 := (Md.obj.presheaf.germ_res_apply (homOfLE inf_le_left) ξ hξW sd).symm
      have hres := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
        Md.obj t (homOfLE (inf_le_right : ⊤ ⊓ V ≤ V))
        (Md.obj.presheaf.map (homOfLE inf_le_left).op sd)
      have hgermW : (Md.obj.presheaf.germ (⊤ ⊓ V) ξ hξW).hom
            (Md.obj.presheaf.map (homOfLE inf_le_left).op sd) =
          ((projectiveLine ℂ).presheaf.germ (⊤ ⊓ V) ξ hξW
            (Scheme.Modules.trivializationCoordinate Md.obj t (homOfLE inf_le_right)
              (Md.obj.presheaf.map (homOfLE inf_le_left).op sd))) •
            (Md.obj.presheaf.germ V ξ hξV).hom
              (Scheme.Modules.trivializationGenerator Md.obj t) := by
        rw [hres, Scheme.Modules.germ_smul, TopCat.Presheaf.germ_res_apply]
        simp [Scheme.Modules.trivializationCoordinate_map_trivializationGenerator]
      exact h1.trans hgermW
    have hgenNot : (Md.obj.presheaf.germ V ξ hξV).hom
        (Scheme.Modules.trivializationGenerator Md.obj t) ∉
        Stacks.ModuleStalk.maximalSmul Md.obj ξ := by
      intro hmem
      have hspanGen := Scheme.Modules.span_germ_trivializationGenerator Md.obj ξ t hξV
      have htop_le : (⊤ : Submodule ((projectiveLine ℂ).presheaf.stalk ξ)
          (Md.obj.presheaf.stalk ξ)) ≤ Stacks.ModuleStalk.maximalSmul Md.obj ξ := by
        rw [← hspanGen]
        exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
      haveI : Module.Finite ((projectiveLine ℂ).presheaf.stalk ξ)
          (Md.obj.presheaf.stalk ξ) :=
        ⟨⟨{((Md.obj.presheaf.germ V ξ hξV).hom
          (Scheme.Modules.trivializationGenerator Md.obj t))}, by simpa using hspanGen⟩⟩
      have hz : (Md.obj.presheaf.germ V ξ hξV).hom
          (Scheme.Modules.trivializationGenerator Md.obj t) = 0 :=
        Stacks.SheafOfModules.eq_zero_of_top_le_maximalSmul htop_le _
      have hinj := (Scheme.Modules.bijective_toSpanSingleton_of_span_eq_top
        Md.obj ξ hspanGen).1
      have h10 : LinearMap.toSpanSingleton ((projectiveLine ℂ).presheaf.stalk ξ) _
          ((Md.obj.presheaf.germ V ξ hξV).hom
            (Scheme.Modules.trivializationGenerator Md.obj t))
          (1 : (projectiveLine ℂ).presheaf.stalk ξ) =
          LinearMap.toSpanSingleton ((projectiveLine ℂ).presheaf.stalk ξ) _
          ((Md.obj.presheaf.germ V ξ hξV).hom
            (Scheme.Modules.trivializationGenerator Md.obj t))
          (0 : (projectiveLine ℂ).presheaf.stalk ξ) := by
        simp [hz]
      exact one_ne_zero (hinj h10)
    show (Md.obj.presheaf.germ ⊤ ξ (TopologicalSpace.Opens.mem_top ξ)).hom sd ∉
      Stacks.ModuleStalk.maximalSmul Md.obj ξ
    rw [hgerm, Stacks.ModuleStalk.smul_mem_maximalSmul_iff]
    exact not_or.mpr ⟨not_not_intro hcoordUnit, hgenNot⟩
  have hξxNot : ξx ∉ Md.obj.nonvanishingLocus sd :=
    fun h => hξxAmple (hTau_of_mem ξx h)
  have hξyNot : ξy ∉ Md.obj.nonvanishingLocus sd :=
    fun h => hξyAmple (hTau_of_mem ξy h)
  -- Degree of the dual line is at most one.
  have hdim : topologicalKrullDim (projectiveLine ℂ) ≤ 1 := by
    have h := TauCeti.SymmetricAlgebra.topologicalKrullDim_proj_le_of_finrank_eq_succ
      (k := ℂ) (M := Fin 2 → ℂ) (n := 1) (by simp)
    exact h
  have hdegDual : Md.eulerDegree ℂ ≤ 1 := by
    have hdual := HodgeAtoms.HilbertGraph.eulerDegree_dual_of_dim_le_one (K := ℂ)
      (X := projectiveLine ℂ) hdim Lp
    rw [← hMddef] at hdual
    omega
  -- Hence δ' is zero, and then δ is zero.
  have hδ'zero : δ' = 0 := by
    by_contra hne0
    have hsne : s ≠ 0 := by
      intro hs0
      apply hne0
      rw [← huncurry, hs0]
      simp [MonoidalClosed.uncurry', MonoidalClosed.uncurry_eq]
    have hmne : m ≠ 0 := by
      intro hm0
      apply hsne
      refine (Limits.comp_eq_zero_iff_of_mono ε.inv).mp ?_
      refine (Limits.comp_eq_zero_iff_of_epi (eqToIso hunitEq).hom).mp ?_
      simpa only [Category.assoc, ← hmdef] using hm0
    have hsdne : sd ≠ 0 := by
      intro h0
      apply hmne
      rw [← hunit_sd, h0]
      exact Stacks.AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_zero Md.obj
    haveI : FiniteDimensional ℂ
        (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (projectiveLine ℂ)).obj 0) :=
      finiteDimensional_cohomology_of_isProper ℂ (projectiveLine ℂ) _ 0
    haveI : FiniteDimensional ℂ
        (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (projectiveLine ℂ)).obj 1) :=
      finiteDimensional_cohomology_of_isProper ℂ (projectiveLine ℂ) _ 1
    have h2le := twoMarkedSpine_degree_two_of_vanishes (X := projectiveLine ℂ) Md sd hsdne
      hξne hξxNot hξyNot
    omega
  -- From δ' = 0 back to δ = 0 along the iso e.
  have hmapδ : (Scheme.Modules.pullback e.hom).map δ = 0 := by
    have h0 : eqToHom (InvertibleSheaf.pullback_obj_obj e.hom L) ≫ δ'' = 0 := hδ'zero
    rw [hδ''def] at h0
    refine (Limits.comp_eq_zero_iff_of_mono (Scheme.Modules.pullbackObjUnitIso e.hom).hom).mp ?_
    refine (Limits.comp_eq_zero_iff_of_epi
      (eqToHom (InvertibleSheaf.pullback_obj_obj e.hom L))).mp ?_
    simpa only [Category.assoc] using h0
  have htransport_id : ∀ (φ : L.obj ⟶ 𝟙_ P.Modules),
      (Scheme.Modules.pullback e.inv).map ((Scheme.Modules.pullback e.hom).map φ) ≫
          (Scheme.Modules.pullback e.inv).map (Scheme.Modules.pullbackObjUnitIso e.hom).hom ≫
          (Scheme.Modules.pullbackObjUnitIso e.inv).hom =
        (Scheme.Modules.pullbackComp e.inv e.hom).hom.app L.obj ≫
          (Scheme.Modules.pullback (e.inv ≫ e.hom)).map φ ≫
          (Scheme.Modules.pullbackObjUnitIso (e.inv ≫ e.hom)).hom :=
    fun φ => htransport e.inv e.hom L.obj φ
  have hδ0 : ((Scheme.Modules.pullbackComp e.inv e.hom).hom.app L.obj ≫
        (Scheme.Modules.pullbackCongr e.inv_hom_id).hom.app L.obj ≫
        (Scheme.Modules.pullbackId P).hom.app L.obj) ≫ δ = 0 := by
    have h1 := htransport_id δ
    rw [hmapδ] at h1
    simp only [Functor.map_zero, Limits.zero_comp] at h1
    rw [h1, hcongrUnit e.inv_hom_id L.obj δ, Scheme.Modules.pullbackObjUnitIso_id]
    simp only [Category.assoc]
    rw [(Scheme.Modules.pullbackId P).hom.naturality δ]
    rfl
  exact (Limits.comp_eq_zero_iff_of_epi _).mp hδ0

end HodgeAtoms
