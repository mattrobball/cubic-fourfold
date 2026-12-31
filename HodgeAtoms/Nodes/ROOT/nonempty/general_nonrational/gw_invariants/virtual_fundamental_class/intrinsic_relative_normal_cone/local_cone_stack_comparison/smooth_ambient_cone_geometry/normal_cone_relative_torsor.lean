module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.cone_scheme_map_id
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_laws.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.PullbackHom
import Mathlib.AlgebraicGeometry.Cover.Open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.hom_ext_of_pullback_eq_on_cover
import StacksFrontier.AlgebraicGeometry.RelativeCech.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_relative_torsor.eval_compat_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_relative_torsor.factor_theta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_relative_torsor.chart_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_relative_torsor.sections_cokernel
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

local notation "Total" F:arg =>
  Functor.obj (MorphismProperty.Over.forget _ _ _) (Functor.obj (totalSpaceScheme _) F)
local notation "DualTotal" W:arg => Total (FiniteLocallyFreeSheaf.dual W)
local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O
local notation "Act" m:arg v:arg c:arg => Limits.prod.lift v c ≫ m
local notation "GradedChart" j:arg =>
  Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered (Scheme.Hom.ker j))
local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)

/-- Generic assembly: equivariance of `α`, the fibre description of `κ`, the zero law
for the base-changed action, and the unique-difference property on points give the
torsor pullback. -/
private theorem torsorIsPullbackAux {𝒞 : Type*} [Category 𝒞] [HasFiniteProducts 𝒞]
    {K E E' C' D T0 : 𝒞} (hT : IsTerminal T0)
    {κ : K ⟶ E'} {u : E' ⟶ E} {zeroE : T0 ⟶ E}
    {act' : E' ⨯ C' ⟶ C'} {actD : E ⨯ D ⟶ D} {α : C' ⟶ D}
    (hAL7 : ∀ (T : 𝒞) (v : T ⟶ E') (c : T ⟶ C'),
      (Limits.prod.lift v c ≫ act') ≫ α = Limits.prod.lift (v ≫ u) (c ≫ α) ≫ actD)
    (hκu : κ ≫ u = hT.from K ≫ zeroE)
    (hzero : ∀ (T : 𝒞) (b : T ⟶ D), Limits.prod.lift (hT.from T ≫ zeroE) b ≫ actD = b)
    (key : ∀ (T : 𝒞) (c₁ c₂ : T ⟶ C'), c₁ ≫ α = c₂ ≫ α →
      ∃! k : T ⟶ K, Limits.prod.lift (k ≫ κ) c₂ ≫ act' = c₁) :
    IsPullback (Limits.prod.lift (Limits.prod.fst (X := K) (Y := C') ≫ κ) Limits.prod.snd ≫ act')
      Limits.prod.snd α α := by
  have key' : ∀ (T : 𝒞) (c₁ c₂ : T ⟶ C'), c₁ ≫ α = c₂ ≫ α →
      ∃ k : T ⟶ K, (Limits.prod.lift (k ≫ κ) c₂ ≫ act' = c₁) ∧
        ∀ k' : T ⟶ K, Limits.prod.lift (k' ≫ κ) c₂ ≫ act' = c₁ → k' = k :=
    fun T c₁ c₂ h => key T c₁ c₂ h
  have hw : (Limits.prod.lift (Limits.prod.fst (X := K) (Y := C') ≫ κ) Limits.prod.snd ≫ act') ≫ α =
      Limits.prod.snd ≫ α := by
    calc (Limits.prod.lift (Limits.prod.fst (X := K) (Y := C') ≫ κ) Limits.prod.snd ≫ act') ≫ α
        = Limits.prod.lift ((Limits.prod.fst (X := K) (Y := C') ≫ κ) ≫ u)
            (Limits.prod.snd ≫ α) ≫ actD := hAL7 _ _ _
      _ = Limits.prod.lift (hT.from (K ⨯ C') ≫ zeroE) (Limits.prod.snd ≫ α) ≫ actD := by
          congr 1
          congr 1
          rw [Category.assoc, hκu, ← Category.assoc]
          have hfrom : Limits.prod.fst ≫ hT.from K = hT.from (K ⨯ C') := hT.hom_ext _ _
          rw [hfrom]
      _ = Limits.prod.snd ≫ α := hzero _ _
  have hfac : ∀ s : PullbackCone α α,
      Limits.prod.lift (key' s.pt s.fst s.snd s.condition).choose s.snd ≫
        (Limits.prod.lift (Limits.prod.fst (X := K) (Y := C') ≫ κ) Limits.prod.snd ≫ act') =
        s.fst := by
    intro s
    rw [← Category.assoc, Limits.prod.comp_lift]
    simp only [← Category.assoc, Limits.prod.lift_fst, Limits.prod.lift_snd]
    exact (key' s.pt s.fst s.snd s.condition).choose_spec.1
  have huniq : ∀ (s : PullbackCone α α) (m : s.pt ⟶ K ⨯ C'),
      m ≫ (Limits.prod.lift (Limits.prod.fst (X := K) (Y := C') ≫ κ) Limits.prod.snd ≫ act') =
        s.fst →
      m ≫ Limits.prod.snd = s.snd →
      m = Limits.prod.lift (key' s.pt s.fst s.snd s.condition).choose s.snd := by
    intro s m hm1 hm2
    have hk : m ≫ Limits.prod.fst = (key' s.pt s.fst s.snd s.condition).choose := by
      apply (key' s.pt s.fst s.snd s.condition).choose_spec.2
      rw [← hm1, ← hm2, ← Category.assoc, Limits.prod.comp_lift, Category.assoc]
    apply Limits.prod.hom_ext
    · rw [Limits.prod.lift_fst]; exact hk
    · rw [Limits.prod.lift_snd]; exact hm2
  exact ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => Limits.prod.lift (key' s.pt s.fst s.snd s.condition).choose s.snd)
    hfac (fun s => Limits.prod.lift_snd _ _) huniq⟩⟩

/-- Translation by `k ≫ κ` on the primed cone is governed by `θ = d' ≫ rq`: two points
over one point of `D` differ by a unique `k`, given that the difference of their
evaluations vanishes along the conormal square map and factors uniquely through `θ`. -/
private theorem torsorKeyAux {U U' P : Scheme.{0}} {i : U ⟶ P} {i' : U' ⟶ P'}
    [IsClosedImmersion i] [IsClosedImmersion i'] {h : U' ⟶ U}
    {W' Wq : FiniteLocallyFreeSheaf U'}
    {j' : yoneda.obj (Over.mk i'.normalConeToBase) ⟶
      LinearForms i'.conormal.obj (UnitModule U')}
    {d' : i'.conormal.obj ⟶ W'.obj}
    {act' : DualTotal W' ⨯ Over.mk i'.normalConeToBase ⟶ Over.mk i'.normalConeToBase}
    {κ : DualTotal Wq ⟶ DualTotal W'}
    {α : Over.mk i'.normalConeToBase ⟶ (Over.pullback h).obj (Over.mk i.normalConeToBase)}
    {f : (Scheme.Modules.pullback h).obj i.conormal.obj ⟶ i'.conormal.obj}
    {rq : W'.obj ⟶ Wq.obj}
    (hAct' : IsNormalConeTangentAction i'
      (HodgeAtoms.normalConeAmbientGluingIso i') j' W' d' act')
    (h6 : ∀ (T : Over U') (k : T ⟶ DualTotal Wq),
      totalSpaceDualHomEquiv W' T (k ≫ κ) ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv =
        (PB T).map rq ≫ totalSpaceDualHomEquiv Wq T k ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv)
    (hfψ : ∀ (T : Over U') (c₁ c₂ : T ⟶ Over.mk i'.normalConeToBase), c₁ ≫ α = c₂ ≫ α →
      (PB T).map f ≫
        ((show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
            j'.app (op T) c₁) -
          (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
            j'.app (op T) c₂)) = 0)
    (thetaFact : ∀ (T : Over U')
      (ψ : (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U')),
      (PB T).map f ≫ ψ = 0 →
      ∃! φ : (PB T).obj Wq.obj ⟶ (PB T).obj (UnitModule U'), (PB T).map (d' ≫ rq) ≫ φ = ψ)
    (T : Over U') (c₁ c₂ : T ⟶ Over.mk i'.normalConeToBase) (hαeq : c₁ ≫ α = c₂ ≫ α) :
    ∃! k : T ⟶ DualTotal Wq, Act act' (k ≫ κ) c₂ = c₁ := by
  have htrans' : ∀ (v : T ⟶ DualTotal W') (c : T ⟶ Over.mk i'.normalConeToBase),
      (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
        j'.app (op T) (Act act' v c)) =
      (PB T).map d' ≫ totalSpaceDualHomEquiv W' T v ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv +
        (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
          j'.app (op T) c) :=
    fun v c => isNormalConeTangentAction_translation i' _ j' _ d' act' hAct' T v c
  have hActMk : ∀ (k : T ⟶ DualTotal Wq) (c : T ⟶ Over.mk i'.normalConeToBase),
      (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
        j'.app (op T) (Act act' (k ≫ κ) c)) =
      (PB T).map (d' ≫ rq) ≫
          (totalSpaceDualHomEquiv Wq T k ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv) +
        (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
          j'.app (op T) c) := by
    intro k c
    rw [htrans' (k ≫ κ) c, h6 T k]
    congr 1
    rw [← Category.assoc]
    exact congrArg (· ≫ (totalSpaceDualHomEquiv Wq T k ≫
      (Scheme.Modules.pullbackObjUnitIso T.hom).inv)) ((PB T).map_comp d' rq).symm
  obtain ⟨φq, hφq, hφquniq⟩ := thetaFact T _ (hfψ T c₁ c₂ hαeq)
  have hφof : ∀ k : T ⟶ DualTotal Wq,
      totalSpaceDualHomEquiv Wq T k ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv = φq →
      k = (totalSpaceDualHomEquiv Wq T).symm (φq ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom) := by
    intro k hk
    apply (totalSpaceDualHomEquiv Wq T).injective
    apply (cancel_mono (Scheme.Modules.pullbackObjUnitIso T.hom).inv).mp
    rw [hk, Equiv.apply_symm_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨(totalSpaceDualHomEquiv Wq T).symm
    (φq ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom), ?_, ?_⟩
  · apply hAct'.degreeOneEmbedding.injective T
    have h1 : (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
          j'.app (op T) (Act act'
            ((totalSpaceDualHomEquiv Wq T).symm
              (φq ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom) ≫ κ) c₂)) =
        (PB T).map (d' ≫ rq) ≫ φq +
          (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
            j'.app (op T) c₂) := by
      rw [hActMk]
      congr 1
      congr 1
      rw [Equiv.apply_symm_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have h2 : (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
          j'.app (op T) (Act act'
            ((totalSpaceDualHomEquiv Wq T).symm
              (φq ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom) ≫ κ) c₂)) =
        (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
          j'.app (op T) c₁) :=
      h1.trans (by rw [hφq]; exact sub_add_cancel _ _)
    exact h2
  · intro k hk
    apply hφof
    apply hφquniq
    have hjk : (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
          j'.app (op T) (Act act' (k ≫ κ) c₂)) =
        (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
          j'.app (op T) c₁) :=
      congrArg (fun x => j'.app (op T) x) hk
    rw [hActMk k c₂] at hjk
    exact (add_sub_cancel_right _ _).symm.trans
      (congrArg (· - (show (PB T).obj i'.conormal.obj ⟶
        (PB T).obj (UnitModule U') from j'.app (op T) c₂)) hjk)

/-- The base-changed action (AL5) by the zero point of `E` (vanishing by AL9) is the
identity on the base-changed cone: both points have the same degree-one evaluation. -/
private theorem torsorZeroActAux {U U' P : Scheme.{0}} {i : U ⟶ P} [IsClosedImmersion i]
    {h : U' ⟶ U}
    {j : yoneda.obj (Over.mk i.normalConeToBase) ⟶
      LinearForms i.conormal.obj (UnitModule U)}
    {W : FiniteLocallyFreeSheaf U} {d : i.conormal.obj ⟶ W.obj}
    {act : DualTotal W ⨯ Over.mk i.normalConeToBase ⟶ Over.mk i.normalConeToBase}
    {actD : (Over.pullback h).obj (DualTotal W) ⨯
        (Over.pullback h).obj (Over.mk i.normalConeToBase) ⟶
      (Over.pullback h).obj (Over.mk i.normalConeToBase)}
    {zeroE : Over.mk (𝟙 U') ⟶ (Over.pullback h).obj (DualTotal W)}
    (hAct : IsNormalConeTangentAction i
      (HodgeAtoms.normalConeAmbientGluingIso i) j W d act)
    (hAL5 : ∀ (T : Over U') (v : T ⟶ (Over.pullback h).obj (DualTotal W))
        (c : T ⟶ (Over.pullback h).obj (Over.mk i.normalConeToBase)),
        ((Over.mapPullbackAdj h).homEquiv T _).symm (Act actD v c) =
        Act act (((Over.mapPullbackAdj h).homEquiv T _).symm v)
          (((Over.mapPullbackAdj h).homEquiv T _).symm c))
    (hAL9 : totalSpaceDualHomEquiv W ((Over.map h).obj (Over.mk (𝟙 U')))
        (((Over.mapPullbackAdj h).homEquiv (Over.mk (𝟙 U')) (DualTotal W)).symm zeroE) = 0) :
    ∀ (T : Over U') (b : T ⟶ (Over.pullback h).obj (Over.mk i.normalConeToBase)),
      Act actD ((Over.mkIdTerminal (X := U')).from T ≫ zeroE) b = b := by
  intro T b
  have hpt : ((Over.mapPullbackAdj h).homEquiv T (Over.mk i.normalConeToBase)).symm
        (Act actD ((Over.mkIdTerminal (X := U')).from T ≫ zeroE) b) =
      Act act (((Over.mapPullbackAdj h).homEquiv T (DualTotal W)).symm
          ((Over.mkIdTerminal (X := U')).from T ≫ zeroE))
        (((Over.mapPullbackAdj h).homEquiv T (Over.mk i.normalConeToBase)).symm b) :=
    hAL5 T _ b
  have hv'eq : ((Over.mapPullbackAdj h).homEquiv T (DualTotal W)).symm
        ((Over.mkIdTerminal (X := U')).from T ≫ zeroE) =
      (Over.map h).map ((Over.mkIdTerminal (X := U')).from T) ≫
        ((Over.mapPullbackAdj h).homEquiv (Over.mk (𝟙 U')) (DualTotal W)).symm zeroE :=
    (Over.mapPullbackAdj h).homEquiv_naturality_left_symm _ _
  have hihom0 : totalSpaceIhomHomEquiv W (𝟙_ (FiniteLocallyFreeSheaf U))
        (Over.mk (𝟙 U' ≫ h))
        (((Over.mapPullbackAdj h).homEquiv (Over.mk (𝟙 U')) (DualTotal W)).symm zeroE) = 0 := by
    have h9 : totalSpaceIhomHomEquiv W (𝟙_ (FiniteLocallyFreeSheaf U))
          (Over.mk (𝟙 U' ≫ h))
          (((Over.mapPullbackAdj h).homEquiv (Over.mk (𝟙 U')) (DualTotal W)).symm zeroE) ≫
          (Scheme.Modules.pullbackObjUnitIso ((Over.mk (𝟙 U' ≫ h)).hom)).hom = 0 := by
      have h9' := hAL9
      rw [totalSpaceDualHomEquiv_apply] at h9'
      exact h9'
    calc totalSpaceIhomHomEquiv W (𝟙_ (FiniteLocallyFreeSheaf U))
          (Over.mk (𝟙 U' ≫ h))
          (((Over.mapPullbackAdj h).homEquiv (Over.mk (𝟙 U')) (DualTotal W)).symm zeroE)
        = (totalSpaceIhomHomEquiv W (𝟙_ (FiniteLocallyFreeSheaf U))
            (Over.mk (𝟙 U' ≫ h))
            (((Over.mapPullbackAdj h).homEquiv (Over.mk (𝟙 U')) (DualTotal W)).symm zeroE) ≫
            (Scheme.Modules.pullbackObjUnitIso ((Over.mk (𝟙 U' ≫ h)).hom)).hom) ≫
          (Scheme.Modules.pullbackObjUnitIso ((Over.mk (𝟙 U' ≫ h)).hom)).inv := by
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = 0 := by rw [h9, Limits.zero_comp]
  have hv0 : totalSpaceDualHomEquiv W ((Over.map h).obj T)
        (((Over.mapPullbackAdj h).homEquiv T (DualTotal W)).symm
          ((Over.mkIdTerminal (X := U')).from T ≫ zeroE)) ≫
        (Scheme.Modules.pullbackObjUnitIso ((Over.map h).obj T).hom).inv = 0 := by
    rw [totalSpaceDualHomEquiv_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id, hv'eq]
    exact (totalSpaceIhomHomEquiv_comp W (𝟙_ (FiniteLocallyFreeSheaf U))
      ((Over.map h).obj (Over.mk (𝟙 U'))).hom
      (((Over.map h).map ((Over.mkIdTerminal (X := U')).from T)).left)
      (Over.w ((Over.map h).map ((Over.mkIdTerminal (X := U')).from T)))
      (((Over.mapPullbackAdj h).homEquiv (Over.mk (𝟙 U')) (DualTotal W)).symm zeroE)).trans
      (by simp [hihom0])
  have hactid : Act act (((Over.mapPullbackAdj h).homEquiv T (DualTotal W)).symm
        ((Over.mkIdTerminal (X := U')).from T ≫ zeroE))
      (((Over.mapPullbackAdj h).homEquiv T (Over.mk i.normalConeToBase)).symm b) =
      ((Over.mapPullbackAdj h).homEquiv T (Over.mk i.normalConeToBase)).symm b := by
    have htrans : (show (PB ((Over.map h).obj T)).obj i.conormal.obj ⟶
          (PB ((Over.map h).obj T)).obj (UnitModule U) from
        j.app (op ((Over.map h).obj T)) (Act act
          (((Over.mapPullbackAdj h).homEquiv T (DualTotal W)).symm
            ((Over.mkIdTerminal (X := U')).from T ≫ zeroE))
          (((Over.mapPullbackAdj h).homEquiv T (Over.mk i.normalConeToBase)).symm b))) =
        (PB ((Over.map h).obj T)).map d ≫
          totalSpaceDualHomEquiv W ((Over.map h).obj T)
            (((Over.mapPullbackAdj h).homEquiv T (DualTotal W)).symm
              ((Over.mkIdTerminal (X := U')).from T ≫ zeroE)) ≫
            (Scheme.Modules.pullbackObjUnitIso ((Over.map h).obj T).hom).inv +
          (show (PB ((Over.map h).obj T)).obj i.conormal.obj ⟶
            (PB ((Over.map h).obj T)).obj (UnitModule U) from
            j.app (op ((Over.map h).obj T))
              (((Over.mapPullbackAdj h).homEquiv T (Over.mk i.normalConeToBase)).symm b)) :=
      isNormalConeTangentAction_translation i _ j _ _ act hAct _ _ _
    apply hAct.degreeOneEmbedding.injective ((Over.map h).obj T)
    exact htrans.trans (by rw [hv0, Limits.comp_zero, zero_add])
  apply ((Over.mapPullbackAdj h).homEquiv T (Over.mk i.normalConeToBase)).symm.injective
  exact hpt.trans hactid

/-- Adapted chart factorisation: an affine cover of the test scheme on whose pieces the
point `c` factors through an associated-graded chart `O'` of `P'` lying over an affine
chart `O` of `P`. -/
private theorem torsorChartCoverAux {U' P' P : Scheme.{0}} (i' : U' ⟶ P') [IsClosedImmersion i']
    {q : P' ⟶ P} {T : Over U'} (c : T ⟶ Over.mk i'.normalConeToBase) :
    ∃ (𝒰 : T.left.OpenCover.{0, 0}), (∀ j, IsAffine (𝒰.X j)) ∧ ∀ j,
      ∃ (O : P.affineOpens) (O' : P'.affineOpens) (le : O'.1 ≤ q ⁻¹ᵁ O.1)
        (χ : 𝒰.X j ⟶ Spec (CommRingCat.of (i'.ker.ideal O').AssociatedGraded))
        (qmap' : 𝒰.X j ⟶ O'.1.toScheme) (qO : 𝒰.X j ⟶ O.1.toScheme),
        (𝒰.f j ≫ c.left ≫
            (HodgeAtoms.normalConeAmbientGluingIso i').hom.left ≫
            pullback.fst (GradedChart i').toBase i' =
          χ ≫ (GradedChart i').cover.f O') ∧
        (qmap' ≫ O'.1.ι = 𝒰.f j ≫ T.hom ≫ i') ∧
        (qO ≫ O.1.ι = 𝒰.f j ≫ T.hom ≫ i' ≫ q) := by
  let D := Scheme.AffineZariskiSite.relativeGluingData
    (gradedStructureMap_coequifibered i'.ker)
  let f0 : T.left ⟶ P' := T.hom ≫ i'
  let ambientCover : P'.OpenCover.{0} := Scheme.Cover.mkOfCovers
    (Σ (O : P.affineOpens), {W : P'.affineOpens // W.1 ≤ q ⁻¹ᵁ O.1})
    (fun a => a.2.1.1.toScheme) (fun a => a.2.1.1.ι)
    (by
      intro x
      obtain ⟨O, hOmem⟩ : ∃ O : P.affineOpens, q x ∈ O.1 := by
        have h := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp
          (Scheme.isBasis_affineOpens P)) (show q x ∈ (⊤ : P.Opens) from trivial)
        obtain ⟨V, hV, hxV, -⟩ := h
        exact ⟨⟨V, hV⟩, hxV⟩
      obtain ⟨W, hxW, hWle⟩ : ∃ W : P'.affineOpens, x ∈ W.1 ∧ W.1 ≤ q ⁻¹ᵁ O.1 := by
        have h := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp
          (Scheme.isBasis_affineOpens P')) (show x ∈ q ⁻¹ᵁ O.1 from hOmem)
        obtain ⟨V, hV, hxV, hVle⟩ := h
        exact ⟨⟨V, hV⟩, hxV, hVle⟩
      exact ⟨⟨O, ⟨W, hWle⟩⟩, ⟨x, hxW⟩, rfl⟩)
  let sourceCover := ambientCover.pullback₁ f0
  let sourceRefinement := Scheme.OpenCover.affineRefinement sourceCover
  let refinementMap := Scheme.OpenCover.fromAffineRefinement sourceCover
  let 𝒰 := sourceRefinement.openCover
  let e : (Over.mk i'.normalConeToBase : Over U') ≅ Over.mk (pullback.snd D.toBase i') :=
    HodgeAtoms.normalConeAmbientGluingIso i'
  have he : e.hom.left ≫ pullback.snd D.toBase i' = i'.normalConeToBase := Over.w e.hom
  have hc : c.left ≫ i'.normalConeToBase = T.hom := Over.w c
  refine ⟨𝒰, ?_, ?_⟩
  · intro j
    change IsAffine ((sourceCover.X j.1).affineCover.X j.2)
    infer_instance
  · intro j
    let a0 := refinementMap.s₀ j
    let O : P.affineOpens := a0.1
    let O' : P'.affineOpens := a0.2.1
    let le : O'.1 ≤ q ⁻¹ᵁ O.1 := a0.2.2
    let qmap' : 𝒰.X j ⟶ O'.1.toScheme :=
      refinementMap.h₀ j ≫ ambientCover.pullbackHom f0 a0
    have hpb : ambientCover.pullbackHom f0 a0 ≫ ambientCover.f a0 = sourceCover.f a0 ≫ f0 :=
      Scheme.Cover.pullbackHom_map (𝒰 := ambientCover) (f := f0) a0
    have href : refinementMap.h₀ j ≫ sourceCover.f a0 = 𝒰.f j := refinementMap.w₀ j
    have haf : ambientCover.f a0 = O'.1.ι := rfl
    have hq' : qmap' ≫ O'.1.ι = 𝒰.f j ≫ f0 := by
      calc qmap' ≫ O'.1.ι =
            refinementMap.h₀ j ≫
              (ambientCover.pullbackHom f0 a0 ≫ ambientCover.f a0) :=
            (Category.assoc _ _ _).trans (congrArg _ (congrArg _ haf.symm))
        _ = refinementMap.h₀ j ≫ (sourceCover.f a0 ≫ f0) := by rw [hpb]
        _ = 𝒰.f j ≫ f0 := by
              calc refinementMap.h₀ j ≫ sourceCover.f a0 ≫ f0 =
                    (refinementMap.h₀ j ≫ sourceCover.f a0) ≫ f0 := by
                      rw [Category.assoc]
                _ = 𝒰.f j ≫ f0 := by rw [href]
    let sval : T.left ⟶ D.glued :=
      c.left ≫ e.hom.left ≫ pullback.fst D.toBase i'
    have hs : sval ≫ D.toBase = f0 := by
      calc sval ≫ D.toBase =
            (c.left ≫ e.hom.left ≫ pullback.snd D.toBase i') ≫ i' := by
              simp [sval, Category.assoc, pullback.condition]
        _ = T.hom ≫ i' := by simp only [he, hc]
        _ = f0 := rfl
    have hcomm : qmap' ≫ O'.1.ι = (𝒰.f j ≫ sval) ≫ D.toBase := by
      calc qmap' ≫ O'.1.ι = 𝒰.f j ≫ f0 := hq'
        _ = 𝒰.f j ≫ (sval ≫ D.toBase) := by rw [hs]
        _ = (𝒰.f j ≫ sval) ≫ D.toBase := by cat_disch
    let hW := Scheme.AffineZariskiSite.isPullback_relativeGluingData_cover
      (gradedStructureMap_coequifibered i'.ker) O'
    let χ : 𝒰.X j ⟶ Spec (CommRingCat.of (i'.ker.ideal O').AssociatedGraded) :=
      hW.lift qmap' (𝒰.f j ≫ sval) hcomm
    let rO : O'.1.toScheme ⟶ O.1.toScheme :=
      IsOpenImmersion.lift O.1.ι (O'.1.ι ≫ q) (by
        rintro y ⟨⟨z0, hz0⟩, hz⟩
        have hmem : q z0 ∈ O.1 := le hz0
        exact ⟨⟨q z0, hmem⟩, by rw [← hz]; rfl⟩)
    have hrO : rO ≫ O.1.ι = O'.1.ι ≫ q := IsOpenImmersion.lift_fac _ _ _
    let qO : 𝒰.X j ⟶ O.1.toScheme := qmap' ≫ rO
    refine ⟨O, O', le, χ, qmap', qO, ?_, ?_, ?_⟩
    · exact (hW.lift_snd qmap' (𝒰.f j ≫ sval) hcomm).symm
    · exact hq'
    · calc qO ≫ O.1.ι = qmap' ≫ (rO ≫ O.1.ι) := Category.assoc _ _ _
        _ = qmap' ≫ (O'.1.ι ≫ q) := by rw [hrO]
        _ = (𝒰.f j ≫ T.hom ≫ i') ≫ q := by rw [← Category.assoc, hq']
        _ = 𝒰.f j ≫ T.hom ≫ i' ≫ q := by rw [Category.assoc, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the base-changed degree-one evaluation along a morphism of test
schemes over `U'`. -/
private theorem torsorTransportΦAux {U U' P P' : Scheme.{0}} {i : U ⟶ P} {i' : U' ⟶ P'}
    [IsClosedImmersion i] [IsClosedImmersion i'] {h : U' ⟶ U}
    {j : yoneda.obj (Over.mk i.normalConeToBase) ⟶
      LinearForms i.conormal.obj (UnitModule U)}
    {α : Over.mk i'.normalConeToBase ⟶ (Over.pullback h).obj (Over.mk i.normalConeToBase)}
    (T : Over U') {X : Scheme.{0}} (v : X ⟶ T.left) (c : T ⟶ Over.mk i'.normalConeToBase) :
    (Scheme.Modules.pullback v).map
      ((Scheme.Modules.pullbackComp T.hom h).hom.app i.conormal.obj ≫
        j.app (op ((Over.map h).obj T))
          (((Over.mapPullbackAdj h).homEquiv T (Over.mk i.normalConeToBase)).symm (c ≫ α)) ≫
        (Scheme.Modules.pullbackComp T.hom h).inv.app (UnitModule U) ≫
        (PB T).map (Scheme.Modules.pullbackObjUnitIso h).hom) =
    (Scheme.Modules.pullbackComp (v) T.hom).hom.app
        ((Scheme.Modules.pullback h).obj i.conormal.obj) ≫
      ((Scheme.Modules.pullbackComp (v ≫ T.hom) h).hom.app i.conormal.obj ≫
        j.app (op ((Over.map h).obj (Over.mk (v ≫ T.hom))))
          (((Over.mapPullbackAdj h).homEquiv (Over.mk (v ≫ T.hom))
            (Over.mk i.normalConeToBase)).symm
            (((Over.homMk (v) rfl) ≫ c) ≫ α)) ≫
        (Scheme.Modules.pullbackComp (v ≫ T.hom) h).inv.app (UnitModule U) ≫
        (PB (Over.mk (v ≫ T.hom))).map (Scheme.Modules.pullbackObjUnitIso h).hom) ≫
      (Scheme.Modules.pullbackComp (v) T.hom).inv.app (UnitModule U') := by
  have hptP : ((Over.mapPullbackAdj h).homEquiv (Over.mk (v ≫ T.hom))
        (Over.mk i.normalConeToBase)).symm (((Over.homMk (v) rfl) ≫ c) ≫ α) =
      (Over.map h).map (Over.homMk (v) rfl) ≫
        ((Over.mapPullbackAdj h).homEquiv T (Over.mk i.normalConeToBase)).symm (c ≫ α) := by
    convert (Over.mapPullbackAdj h).homEquiv_naturality_left_symm (show (Over.mk (v ≫ T.hom)) ⟶ T from Over.homMk v rfl) (c ≫ α) using 2
    exact Category.assoc _ _ _
  have hjP : j.app (op ((Over.map h).obj (Over.mk (v ≫ T.hom))))
        (((Over.mapPullbackAdj h).homEquiv (Over.mk (v ≫ T.hom))
          (Over.mk i.normalConeToBase)).symm (((Over.homMk (v) rfl) ≫ c) ≫ α)) =
      (Scheme.Modules.pullbackComp (v) (T.hom ≫ h)).inv.app i.conormal.obj ≫
        (Scheme.Modules.pullback (v)).map
          (j.app (op ((Over.map h).obj T))
            (((Over.mapPullbackAdj h).homEquiv T (Over.mk i.normalConeToBase)).symm (c ≫ α))) ≫
        (Scheme.Modules.pullbackComp (v) (T.hom ≫ h)).hom.app (UnitModule U) := by
    rw [hptP]
    exact ConcreteCategory.congr_hom (j.naturality ((Over.map h).map (show (Over.mk (v ≫ T.hom)) ⟶ T from Over.homMk v rfl)).op) _
  have hnatU : (Scheme.Modules.pullback (v)).map
        ((PB T).map (Scheme.Modules.pullbackObjUnitIso h).hom) =
      (Scheme.Modules.pullbackComp (v) T.hom).hom.app ((Scheme.Modules.pullback h).obj (UnitModule U)) ≫
        (Scheme.Modules.pullback (v ≫ T.hom)).map
          (Scheme.Modules.pullbackObjUnitIso h).hom ≫
        (Scheme.Modules.pullbackComp (v) T.hom).inv.app (UnitModule U') := by
    rw [← cancel_mono ((Scheme.Modules.pullbackComp v T.hom).hom.app (UnitModule U'))]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact (Scheme.Modules.pullbackComp v T.hom).hom.naturality _
  have hRC_I : (Scheme.Modules.pullback v).map
        ((Scheme.Modules.pullbackComp T.hom h).hom.app i.conormal.obj) ≫
        (Scheme.Modules.pullbackComp v (T.hom ≫ h)).hom.app i.conormal.obj =
      (Scheme.Modules.pullbackComp v T.hom).hom.app
          ((Scheme.Modules.pullback h).obj i.conormal.obj) ≫
        (Scheme.Modules.pullbackComp (v ≫ T.hom) h).hom.app i.conormal.obj := by
    have hRC := Stacks.AlgebraicGeometry.RelativeCech.pullbackComp_assoc_app v T.hom h
      i.conormal.obj rfl
    have heq : eqToHom (rfl : (Scheme.Modules.pullback ((v ≫ T.hom) ≫ h)).obj
        i.conormal.obj =
        (Scheme.Modules.pullback (v ≫ T.hom ≫ h)).obj i.conormal.obj) = 𝟙 _ := rfl
    simp only [heq, Category.comp_id] at hRC
    exact hRC
  have hRC_U : (Scheme.Modules.pullback v).map
        ((Scheme.Modules.pullbackComp T.hom h).hom.app (UnitModule U)) ≫
        (Scheme.Modules.pullbackComp v (T.hom ≫ h)).hom.app (UnitModule U) =
      (Scheme.Modules.pullbackComp v T.hom).hom.app
          ((Scheme.Modules.pullback h).obj (UnitModule U)) ≫
        (Scheme.Modules.pullbackComp (v ≫ T.hom) h).hom.app (UnitModule U) := by
    have hRC := Stacks.AlgebraicGeometry.RelativeCech.pullbackComp_assoc_app v T.hom h
      (UnitModule U) rfl
    have heq : eqToHom (rfl : (Scheme.Modules.pullback ((v ≫ T.hom) ≫ h)).obj
        (UnitModule U) =
        (Scheme.Modules.pullback (v ≫ T.hom ≫ h)).obj (UnitModule U)) = 𝟙 _ := rfl
    simp only [heq, Category.comp_id] at hRC
    exact hRC
  have hP : (Scheme.Modules.pullbackComp v T.hom).hom.app
          ((Scheme.Modules.pullback h).obj i.conormal.obj) ≫
        (Scheme.Modules.pullbackComp (v ≫ T.hom) h).hom.app i.conormal.obj ≫
        (Scheme.Modules.pullbackComp v (T.hom ≫ h)).inv.app i.conormal.obj =
      (Scheme.Modules.pullback v).map
        ((Scheme.Modules.pullbackComp T.hom h).hom.app i.conormal.obj) := by
    have hcong := congrArg (· ≫ (Scheme.Modules.pullbackComp v (T.hom ≫ h)).inv.app
      i.conormal.obj) hRC_I
    simp only [Category.assoc, Iso.hom_inv_id_app] at hcong
    exact hcong.symm
  have hS : (Scheme.Modules.pullback v).map
        ((Scheme.Modules.pullbackComp T.hom h).inv.app (UnitModule U)) ≫
        (Scheme.Modules.pullbackComp v T.hom).hom.app
          ((Scheme.Modules.pullback h).obj (UnitModule U)) =
      (Scheme.Modules.pullbackComp v (T.hom ≫ h)).hom.app (UnitModule U) ≫
        (Scheme.Modules.pullbackComp (v ≫ T.hom) h).inv.app (UnitModule U) := by
    have hmapInvHom : ∀ {Z : X.Modules}
        (g : (Scheme.Modules.pullback v).obj
          ((Scheme.Modules.pullback (T.hom ≫ h)).obj (UnitModule U)) ⟶ Z),
        (Scheme.Modules.pullback v).map
            ((Scheme.Modules.pullbackComp T.hom h).inv.app (UnitModule U)) ≫
          (Scheme.Modules.pullback v).map
            ((Scheme.Modules.pullbackComp T.hom h).hom.app (UnitModule U)) ≫ g = g := by
      intro Z g
      rw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
        CategoryTheory.Functor.map_id, Category.id_comp]
    have hcong := congrArg (fun x => (Scheme.Modules.pullback v).map
        ((Scheme.Modules.pullbackComp T.hom h).inv.app (UnitModule U)) ≫ x ≫
      (Scheme.Modules.pullbackComp (v ≫ T.hom) h).inv.app (UnitModule U)) hRC_U
    simp only [Category.assoc, hmapInvHom, Iso.hom_inv_id_app] at hcong
    exact hcong.symm
  have hP_assoc : ∀ {Z : X.Modules}
      (g : (Scheme.Modules.pullback v).obj
        ((Scheme.Modules.pullback (T.hom ≫ h)).obj i.conormal.obj) ⟶ Z),
      (Scheme.Modules.pullbackComp v T.hom).hom.app
          ((Scheme.Modules.pullback h).obj i.conormal.obj) ≫
        (Scheme.Modules.pullbackComp (v ≫ T.hom) h).hom.app i.conormal.obj ≫
        (Scheme.Modules.pullbackComp v (T.hom ≫ h)).inv.app i.conormal.obj ≫ g =
      (Scheme.Modules.pullback v).map
          ((Scheme.Modules.pullbackComp T.hom h).hom.app i.conormal.obj) ≫ g := by
    intro Z g
    simp only [Category.assoc, ← hP]
  have hS_assoc : ∀ {Z : X.Modules}
      (g : (Scheme.Modules.pullback (v ≫ T.hom)).obj
          ((Scheme.Modules.pullback h).obj (UnitModule U)) ⟶ Z),
      (Scheme.Modules.pullback v).map
          ((Scheme.Modules.pullbackComp T.hom h).inv.app (UnitModule U)) ≫
        (Scheme.Modules.pullbackComp v T.hom).hom.app
          ((Scheme.Modules.pullback h).obj (UnitModule U)) ≫ g =
      (Scheme.Modules.pullbackComp v (T.hom ≫ h)).hom.app (UnitModule U) ≫
        (Scheme.Modules.pullbackComp (v ≫ T.hom) h).inv.app (UnitModule U) ≫ g := by
    intro Z g
    rw [← Category.assoc, hS, Category.assoc]
  rw [hjP]
  simp only [Functor.map_comp]
  rw [hnatU]
  simp only [Category.assoc]
  rw [hP_assoc, hS_assoc]
  rfl


set_option backward.isDefEq.respectTransparency false in
/-- Transport of the pulled-back degree-one evaluation along a morphism of test
schemes over `U'`. -/
private theorem torsorTransportΨAux {U U' P P' : Scheme.{0}} {i : U ⟶ P} {i' : U' ⟶ P'}
    [IsClosedImmersion i] [IsClosedImmersion i'] {h : U' ⟶ U}
    {j' : yoneda.obj (Over.mk i'.normalConeToBase) ⟶
      LinearForms i'.conormal.obj (UnitModule U')}
    {f : (Scheme.Modules.pullback h).obj i.conormal.obj ⟶ i'.conormal.obj}
    (T : Over U') {X : Scheme.{0}} (v : X ⟶ T.left) (c : T ⟶ Over.mk i'.normalConeToBase) :
    (Scheme.Modules.pullback v).map
      ((PB T).map f ≫
        (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
          j'.app (op T) c)) =
    (Scheme.Modules.pullbackComp (v) T.hom).hom.app
        ((Scheme.Modules.pullback h).obj i.conormal.obj) ≫
      ((PB (Over.mk (v ≫ T.hom))).map f ≫
        (show (PB (Over.mk (v ≫ T.hom))).obj i'.conormal.obj ⟶
          (PB (Over.mk (v ≫ T.hom))).obj (UnitModule U') from
          j'.app (op (Over.mk (v ≫ T.hom))) ((Over.homMk (v) rfl) ≫ c))) ≫
      (Scheme.Modules.pullbackComp (v) T.hom).inv.app (UnitModule U') := by
  have hj'P : j'.app (op (Over.mk (v ≫ T.hom))) ((Over.homMk (v) rfl) ≫ c) =
      (Scheme.Modules.pullbackComp (v) T.hom).inv.app i'.conormal.obj ≫
        (Scheme.Modules.pullback (v)).map (j'.app (op T) c) ≫
        (Scheme.Modules.pullbackComp (v) T.hom).hom.app (UnitModule U') :=
    ConcreteCategory.congr_hom (j'.naturality (show (Over.mk (v ≫ T.hom)) ⟶ T from Over.homMk v rfl).op) _
  have hnatf : (Scheme.Modules.pullbackComp (v) T.hom).hom.app
        ((Scheme.Modules.pullback h).obj i.conormal.obj) ≫
      (PB (Over.mk (v ≫ T.hom))).map f =
    (Scheme.Modules.pullback (v)).map ((PB T).map f) ≫
      (Scheme.Modules.pullbackComp (v) T.hom).hom.app i'.conormal.obj :=
    ((Scheme.Modules.pullbackComp (v) T.hom).hom.naturality _).symm
  have hnatf_assoc : ∀ {Z : X.Modules}
      (g : (PB (Over.mk (v ≫ T.hom))).obj i'.conormal.obj ⟶ Z),
      (Scheme.Modules.pullbackComp v T.hom).hom.app
          ((Scheme.Modules.pullback h).obj i.conormal.obj) ≫
        (PB (Over.mk (v ≫ T.hom))).map f ≫ g =
      (Scheme.Modules.pullback v).map ((PB T).map f) ≫
        (Scheme.Modules.pullbackComp v T.hom).hom.app i'.conormal.obj ≫ g := by
    intro Z g
    rw [← Category.assoc, hnatf, Category.assoc]
  rw [hj'P]
  simp only [Functor.map_comp, Category.assoc]
  rw [hnatf_assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
  exact congrArg ((Scheme.Modules.pullback v).map ((PB T).map f) ≫ ·)
    (Category.comp_id _).symm


/-- On a chart piece, the two degree-one evaluations of `α c` agree: both are computed
by the associated-graded chart formula. -/
private theorem torsorEvalCompatPieceAux {U U' P P' : Scheme.{0}} {i : U ⟶ P} {i' : U' ⟶ P'}
    [IsClosedImmersion i] [IsClosedImmersion i'] {h : U' ⟶ U} {q : P' ⟶ P}
    {j : yoneda.obj (Over.mk i.normalConeToBase) ⟶
      LinearForms i.conormal.obj (UnitModule U)}
    {j' : yoneda.obj (Over.mk i'.normalConeToBase) ⟶
      LinearForms i'.conormal.obj (UnitModule U')}
    {α : Over.mk i'.normalConeToBase ⟶ (Over.pullback h).obj (Over.mk i.normalConeToBase)}
    (hemb : IsNormalConeDegreeOneEmbedding i
      (HodgeAtoms.normalConeAmbientGluingIso i) j)
    (hemb' : IsNormalConeDegreeOneEmbedding i'
      (HodgeAtoms.normalConeAmbientGluingIso i') j')
    (hAL4 : ∀ (O : P.affineOpens) (O' : P'.affineOpens) (le : O'.1 ≤ q ⁻¹ᵁ O.1),
      let φ := (q.app O.1 ≫ P'.presheaf.map (homOfLE le).op).hom
      ∃ hφ : i.ker.ideal O ≤ (i'.ker.ideal O').comap φ,
        ∀ (T : Scheme.{0}) (c : T ⟶ (Over.mk i'.normalConeToBase).left)
          (χ : T ⟶ Spec (CommRingCat.of (i'.ker.ideal O').AssociatedGraded)),
          c ≫ (HodgeAtoms.normalConeAmbientGluingIso i').hom.left ≫
            pullback.fst (GradedChart i').toBase i' = χ ≫ (GradedChart i').cover.f O' →
          c ≫ α.left ≫ pullback.fst (Over.mk i.normalConeToBase).hom h ≫
            (HodgeAtoms.normalConeAmbientGluingIso i).hom.left ≫
            pullback.fst (GradedChart i).toBase i =
            χ ≫ Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map φ hφ)) ≫
              (GradedChart i).cover.f O)
    (eq : i' ≫ q = h ≫ i)
    {T : Over U'} {c : T ⟶ Over.mk i'.normalConeToBase} {X : Scheme.{0}} {v : X ⟶ T.left}
    {O : P.affineOpens} {O' : P'.affineOpens} (le : O'.1 ≤ q ⁻¹ᵁ O.1)
    {χ : X ⟶ Spec (CommRingCat.of (i'.ker.ideal O').AssociatedGraded)}
    {qmap' : X ⟶ O'.1.toScheme} {qO : X ⟶ O.1.toScheme}
    (hχ : v ≫ c.left ≫
        (HodgeAtoms.normalConeAmbientGluingIso i').hom.left ≫
        pullback.fst (GradedChart i').toBase i' = χ ≫ (GradedChart i').cover.f O')
    (hq' : qmap' ≫ O'.1.ι = v ≫ T.hom ≫ i')
    (hqO : qO ≫ O.1.ι = v ≫ T.hom ≫ i' ≫ q) :
    (Scheme.Modules.pullbackComp (v ≫ T.hom) h).hom.app i.conormal.obj ≫
        j.app (op ((Over.map h).obj (Over.mk (v ≫ T.hom))))
          (((Over.mapPullbackAdj h).homEquiv (Over.mk (v ≫ T.hom))
            (Over.mk i.normalConeToBase)).symm (((Over.homMk v rfl) ≫ c) ≫ α)) ≫
        (Scheme.Modules.pullbackComp (v ≫ T.hom) h).inv.app (UnitModule U) ≫
        (PB (Over.mk (v ≫ T.hom))).map (Scheme.Modules.pullbackObjUnitIso h).hom =
      (PB (Over.mk (v ≫ T.hom))).map (conormalSquareMap eq) ≫
        (show (PB (Over.mk (v ≫ T.hom))).obj i'.conormal.obj ⟶
          (PB (Over.mk (v ≫ T.hom))).obj (UnitModule U') from
          j'.app (op (Over.mk (v ≫ T.hom))) ((Over.homMk v rfl) ≫ c)) := by
  let c' : Over.mk (v ≫ T.hom) ⟶ Over.mk i'.normalConeToBase :=
    (Over.homMk v rfl) ≫ c
  have h := eval_compat_of_chart_general eq α hAL4 hemb hemb'
    (Over.mk (v ≫ T.hom)) c'
  dsimp only at h
  exact h

/-- Compatibility of degree-one evaluations along `α` (AL6.3), from the associated-graded
chart formula (AL4) and the chart characterisations of `j` and `j'`. -/
private theorem torsorEvalCompatAux {U U' P P' : Scheme.{0}} {i : U ⟶ P} {i' : U' ⟶ P'}
    [IsClosedImmersion i] [IsClosedImmersion i'] {h : U' ⟶ U} {q : P' ⟶ P}
    {j : yoneda.obj (Over.mk i.normalConeToBase) ⟶
      LinearForms i.conormal.obj (UnitModule U)}
    {j' : yoneda.obj (Over.mk i'.normalConeToBase) ⟶
      LinearForms i'.conormal.obj (UnitModule U')}
    {α : Over.mk i'.normalConeToBase ⟶ (Over.pullback h).obj (Over.mk i.normalConeToBase)}
    (hemb : IsNormalConeDegreeOneEmbedding i
      (HodgeAtoms.normalConeAmbientGluingIso i) j)
    (hemb' : IsNormalConeDegreeOneEmbedding i'
      (HodgeAtoms.normalConeAmbientGluingIso i') j')
    (hAL4 : ∀ (O : P.affineOpens) (O' : P'.affineOpens) (le : O'.1 ≤ q ⁻¹ᵁ O.1),
      let φ := (q.app O.1 ≫ P'.presheaf.map (homOfLE le).op).hom
      ∃ hφ : i.ker.ideal O ≤ (i'.ker.ideal O').comap φ,
        ∀ (T : Scheme.{0}) (c : T ⟶ (Over.mk i'.normalConeToBase).left)
          (χ : T ⟶ Spec (CommRingCat.of (i'.ker.ideal O').AssociatedGraded)),
          c ≫ (HodgeAtoms.normalConeAmbientGluingIso i').hom.left ≫
            pullback.fst (GradedChart i').toBase i' = χ ≫ (GradedChart i').cover.f O' →
          c ≫ α.left ≫ pullback.fst (Over.mk i.normalConeToBase).hom h ≫
            (HodgeAtoms.normalConeAmbientGluingIso i).hom.left ≫
            pullback.fst (GradedChart i).toBase i =
            χ ≫ Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map φ hφ)) ≫
              (GradedChart i).cover.f O)
    (eq : i' ≫ q = h ≫ i) :
    ∀ (T : Over U') (c : T ⟶ Over.mk i'.normalConeToBase),
      (Scheme.Modules.pullbackComp T.hom h).hom.app i.conormal.obj ≫
          j.app (op ((Over.map h).obj T))
            (((Over.mapPullbackAdj h).homEquiv T (Over.mk i.normalConeToBase)).symm (c ≫ α)) ≫
          (Scheme.Modules.pullbackComp T.hom h).inv.app (UnitModule U) ≫
          (PB T).map (Scheme.Modules.pullbackObjUnitIso h).hom =
        (PB T).map (conormalSquareMap eq) ≫
          (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
            j'.app (op T) c) := by
  intro T c
  obtain ⟨𝒰, -, hdata⟩ := torsorChartCoverAux (q := q) i' c
  apply HodgeAtoms.hom_ext_of_pullback_eq_on_cover
  intro x
  obtain ⟨jj, hxj⟩ : ∃ jj, x ∈ (𝒰.f jj).opensRange := by
    have hx : x ∈ ⨆ i, (𝒰.f i).opensRange := by
      rw [Scheme.OpenCover.iSup_opensRange]
      exact trivial
    simpa [TopologicalSpace.Opens.mem_iSup] using hx
  obtain ⟨O, O', le, χ, qmap', qO, hχ, hq', hqO⟩ := hdata jj
  refine ⟨𝒰.X jj, 𝒰.f jj, inferInstance, hxj, ?_⟩
  exact (torsorTransportΦAux T (𝒰.f jj) c).trans
    ((congrArg (fun x => (Scheme.Modules.pullbackComp (𝒰.f jj) T.hom).hom.app
          ((Scheme.Modules.pullback h).obj i.conormal.obj) ≫ x ≫
        (Scheme.Modules.pullbackComp (𝒰.f jj) T.hom).inv.app (UnitModule U'))
      (torsorEvalCompatPieceAux hemb hemb' hAL4 eq le hχ hq' hqO)).trans
      (torsorTransportΨAux T (𝒰.f jj) c).symm)

/-- Pullback of a cokernel description of `θ`: a form on `I'` vanishing along `f`
factors uniquely through `θ`, after every pullback. -/
private theorem torsorThetaFactAux {U' : Scheme.{0}} {Ih I' Vq : U'.Modules}
    {f : Ih ⟶ I'} {θ : I' ⟶ Vq} {hfθ : f ≫ θ = 0}
    (hcoker : Nonempty (IsColimit (CokernelCofork.ofπ θ hfθ)))
    (T : Over U') (ψ : (Scheme.Modules.pullback T.hom).obj I' ⟶ (PB T).obj (UnitModule U'))
    (hψ : (Scheme.Modules.pullback T.hom).map f ≫ ψ = 0) :
    ∃! φ : (Scheme.Modules.pullback T.hom).obj Vq ⟶ (PB T).obj (UnitModule U'),
      (Scheme.Modules.pullback T.hom).map θ ≫ φ = ψ := by
  obtain ⟨hc⟩ := hcoker
  let hcT := CokernelCofork.isColimitMapCoconeEquiv _ (Scheme.Modules.pullback T.hom)
    (isColimitOfPreserves (Scheme.Modules.pullback T.hom) hc)
  refine ⟨(CokernelCofork.IsColimit.desc' hcT ψ hψ).1,
    (CokernelCofork.IsColimit.desc' hcT ψ hψ).2, fun φ hφ => ?_⟩
  exact Cofork.IsColimit.hom_ext hcT
    (hφ.trans (CokernelCofork.IsColimit.desc' hcT ψ hψ).2.symm)

/-- Let `μq` be the descended relative cotangent morphism `L_{P'/S} ⟶ L_{P'/P}` and `Ωmapq` its
degree-zero map on the models. The composite `θ = d' ≫ rq : I' ⟶ Vq` is the cokernel of the conormal square map
`f : h^* I ⟶ I'`: locally on smooth charts `I'` is generated by the pullback ideal and
relative coordinates, `θ` kills the pullback ideal and sends the coordinates to a basis
of the relative differentials. -/
private theorem torsorThetaCokerAux
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {P P' U U' : Scheme.{0}}
    (p : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (p' : (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (_hp' : IsRepresentableWith (HoldsViaSome @Smooth) p')
    (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U) (q : P' ⟶ P)
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale h] [Smooth q]
    (overS :
      (show (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor from
        (schemeStackMap q).vcomp p) ≅ p')
    (eq : i' ≫ q = h ≫ i) (a : SmoothAtlas S.toSchPseudofunctor)
    (atlasP : SmoothAtlas (schemeStack P).toSchPseudofunctor)
    [locP' : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P')))]
    (Ω' : P'.Modules) (Ωq : P'.Modules)
    (_hΩ' : Scheme.Modules.isFiniteLocallyFree P' Ω')
    (_hΩq : Scheme.Modules.isFiniteLocallyFree P' Ωq)
    (model' :
      let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
      let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') hP' hS a
      let L' := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' hP' hS A' locP'
      uliftModulePresheaf.{1} P'.ringCatSheaf.obj Ω'.val ≅
        schemeEtaleZariskiModulePresheaf P' ((H₀).obj L'))
    (modelq :
      let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
      let hArtinP := algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)
      let AQ := RelativeDmCotangentPresentation.ofSmoothAtlas
        (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) hP' hArtinP atlasP
      let Lq := @RelativeDmCotangentPresentation.cotangentObject
        (schemeStack P') (schemeStack P) (schemeStackMap q) hP' hArtinP AQ locP'
      uliftModulePresheaf.{1} P'.ringCatSheaf.obj Ωq.val ≅
        schemeEtaleZariskiModulePresheaf P' ((H₀).obj Lq))
    (μq : (dmStackDerivedPullback (schemeStackMap (𝟙 P')) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'))).obj (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP') ⟶ @RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack P) (schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) atlasP) locP')
    (_hμq : μq = (@RelativeDmCotangentDescent (schemeStack P') S (schemeStack P') (schemeStack P) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) p' (schemeStackMap q) (schemeStackMap (𝟙 P')) p (whiskerRightIso (coneSchemeMapId P') p' ≪≫ (Bicategory.leftUnitor p') ≪≫ overS.symm) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) atlasP) locP' locP').val)
    (Ωmapq : (Scheme.Modules.pullback (𝟙 P')).obj Ω' ⟶ Ωq)
    (_hΩmapq :
      Ωmapq = ((@flatSchemeDegreeZeroComparison P' P' (𝟙 P') inferInstance locP' locP'
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP') (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack P) (schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) atlasP) locP') Ω' Ωq model' modelq).choose_spec.choose_spec μq).exists.choose)
    (d' : i'.conormal.obj ⟶ (Scheme.Modules.pullback i').obj Ω')
    (_chartLaw' :
      @IsSmoothChartConormalDifferential S hS P' U' p'
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) a locP' i' _ Ω' model' d') :
    ∃ hfθ : conormalSquareMap eq ≫ (d' ≫ (Scheme.Modules.pullback i').map
        ((Scheme.Modules.pullbackId P').inv.app Ω' ≫ Ωmapq)) = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ
        (d' ≫ (Scheme.Modules.pullback i').map
          ((Scheme.Modules.pullbackId P').inv.app Ω' ≫ Ωmapq)) hfθ)) := by
  letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
  obtain ⟨tq, htq, hθ⟩ := torsor_factor_theta hS p p' _hp' i' q overS a atlasP Ω' Ωq _hΩ'
    model' modelq μq _hμq Ωmapq _hΩmapq d' _chartLaw'
  haveI : Ωq.IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree Ωq _hΩq
  exact cokernel_of_abs_factor_and_affine_equiv i i' h q eq Ωq tq _ hθ
    (fun V Q hVQ => smoothChart_tq_affineEquiv q atlasP Ωq modelq tq htq V Q hVQ)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- In a smooth ambient square `i' ≫ q = h ≫ i` over an algebraic stack `S`, the
relative tangent group `K = V((Vq)∨)` acting through `κ : K ⟶ E'` makes `α : C' ⟶ h^* C`
a `K`-torsor: the action-projection map `(k, c) ↦ (κ(k) · c, c)` identifies
`K ×_{U'} C'` with `C' ×_D C'`. -/
@[blueprint "normal_cone_relative_torsor"]
theorem normalConeRelativeTorsor
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {P P' U U' : Scheme.{0}}
    (p : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (p' : (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (_hp' : IsRepresentableWith (HoldsViaSome @Smooth) p')
    (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U) (q : P' ⟶ P)
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale h] [Smooth q]
    (overS :
      (show (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor from
        (schemeStackMap q).vcomp p) ≅ p')
    (eq : i' ≫ q = h ≫ i) (a : SmoothAtlas S.toSchPseudofunctor)
    (atlasP : SmoothAtlas (schemeStack P).toSchPseudofunctor)
    [locP' : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P')))]
    (Ω' : P'.Modules) (Ωq : P'.Modules)
    (_hΩ' : Scheme.Modules.isFiniteLocallyFree P' Ω')
    (_hΩq : Scheme.Modules.isFiniteLocallyFree P' Ωq)
    (model' :
      let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
      let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') hP' hS a
      let L' := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' hP' hS A' locP'
      uliftModulePresheaf.{1} P'.ringCatSheaf.obj Ω'.val ≅
        schemeEtaleZariskiModulePresheaf P' ((H₀).obj L'))
    (modelq :
      let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
      let hArtinP := algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)
      let AQ := RelativeDmCotangentPresentation.ofSmoothAtlas
        (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) hP' hArtinP atlasP
      let Lq := @RelativeDmCotangentPresentation.cotangentObject
        (schemeStack P') (schemeStack P) (schemeStackMap q) hP' hArtinP AQ locP'
      uliftModulePresheaf.{1} P'.ringCatSheaf.obj Ωq.val ≅
        schemeEtaleZariskiModulePresheaf P' ((H₀).obj Lq))
    (μq : (dmStackDerivedPullback (schemeStackMap (𝟙 P')) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'))).obj (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP') ⟶ @RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack P) (schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) atlasP) locP')
    (hμq : μq = (@RelativeDmCotangentDescent (schemeStack P') S (schemeStack P') (schemeStack P) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) p' (schemeStackMap q) (schemeStackMap (𝟙 P')) p (whiskerRightIso (coneSchemeMapId P') p' ≪≫ (Bicategory.leftUnitor p') ≪≫ overS.symm) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) atlasP) locP' locP').val)
    (Ωmapq : (Scheme.Modules.pullback (𝟙 P')).obj Ω' ⟶ Ωq)
    (_hΩmapq :
      Ωmapq = ((@flatSchemeDegreeZeroComparison P' P' (𝟙 P') inferInstance locP' locP'
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP') (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack P) (schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) atlasP) locP') Ω' Ωq model' modelq).choose_spec.choose_spec μq).exists.choose)
    (W : FiniteLocallyFreeSheaf U)
    (hV' : Scheme.Modules.isFiniteLocallyFree U' ((Scheme.Modules.pullback i').obj Ω'))
    (hVq : Scheme.Modules.isFiniteLocallyFree U' ((Scheme.Modules.pullback i').obj Ωq))
    (d : i.conormal.obj ⟶ W.obj)
    (d' : i'.conormal.obj ⟶ (Scheme.Modules.pullback i').obj Ω')
    (_chartLaw' :
      @IsSmoothChartConormalDifferential S hS P' U' p'
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) a locP' i' _ Ω' model' d')
    (j : yoneda.obj (Over.mk i.normalConeToBase) ⟶ LinearForms i.conormal.obj (UnitModule U))
    (j' : yoneda.obj (Over.mk i'.normalConeToBase) ⟶ LinearForms i'.conormal.obj (UnitModule U'))
    (act : DualTotal W ⨯ Over.mk i.normalConeToBase ⟶ Over.mk i.normalConeToBase)
    (act' : DualTotal ⟨(Scheme.Modules.pullback i').obj Ω', hV'⟩ ⨯ Over.mk i'.normalConeToBase ⟶
      Over.mk i'.normalConeToBase)
    (actD : (Over.pullback h).obj (DualTotal W) ⨯ (Over.pullback h).obj (Over.mk i.normalConeToBase) ⟶
      (Over.pullback h).obj (Over.mk i.normalConeToBase))
    (α : Over.mk i'.normalConeToBase ⟶ (Over.pullback h).obj (Over.mk i.normalConeToBase))
    (κ : DualTotal ⟨(Scheme.Modules.pullback i').obj Ωq, hVq⟩ ⟶
      DualTotal ⟨(Scheme.Modules.pullback i').obj Ω', hV'⟩)
    (u : DualTotal ⟨(Scheme.Modules.pullback i').obj Ω', hV'⟩ ⟶
      (Over.pullback h).obj (DualTotal W))
    (zeroE : Over.mk (𝟙 U') ⟶ (Over.pullback h).obj (DualTotal W))
    (_hAct : IsNormalConeTangentAction i
      (HodgeAtoms.normalConeAmbientGluingIso i) j W d act)
    (_hAct' : IsNormalConeTangentAction i'
      (HodgeAtoms.normalConeAmbientGluingIso i') j'
      ⟨(Scheme.Modules.pullback i').obj Ω', hV'⟩ d' act')
    (_hAL4 : ∀ (O : P.affineOpens) (O' : P'.affineOpens) (le : O'.1 ≤ q ⁻¹ᵁ O.1),
      let φ := (q.app O.1 ≫ P'.presheaf.map (homOfLE le).op).hom
      ∃ hφ : i.ker.ideal O ≤ (i'.ker.ideal O').comap φ,
        ∀ (T : Scheme.{0}) (c : T ⟶ (Over.mk i'.normalConeToBase).left)
          (χ : T ⟶ Spec (CommRingCat.of (i'.ker.ideal O').AssociatedGraded)),
          c ≫ (HodgeAtoms.normalConeAmbientGluingIso i').hom.left ≫
            pullback.fst (GradedChart i').toBase i' = χ ≫ (GradedChart i').cover.f O' →
          c ≫ α.left ≫ pullback.fst (Over.mk i.normalConeToBase).hom h ≫
            (HodgeAtoms.normalConeAmbientGluingIso i).hom.left ≫
            pullback.fst (GradedChart i).toBase i =
            χ ≫ Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map φ hφ)) ≫
              (GradedChart i).cover.f O)
    (_hAL5 : ∀ (T : Over U') (v : T ⟶ (Over.pullback h).obj (DualTotal W))
        (c : T ⟶ (Over.pullback h).obj (Over.mk i.normalConeToBase)),
        ((Over.mapPullbackAdj h).homEquiv T _).symm (Act actD v c) =
        Act act (((Over.mapPullbackAdj h).homEquiv T _).symm v)
          (((Over.mapPullbackAdj h).homEquiv T _).symm c))
    (_hAL6_2 :
      let W' : FiniteLocallyFreeSheaf U' := ⟨(Scheme.Modules.pullback i').obj Ω', hV'⟩
      let Wq : FiniteLocallyFreeSheaf U' := ⟨(Scheme.Modules.pullback i').obj Ωq, hVq⟩
      let rq : W'.obj ⟶ Wq.obj :=
        (Scheme.Modules.pullback i').map ((Scheme.Modules.pullbackId P').inv.app Ω' ≫ Ωmapq)
      ∀ (T : Over U') (k : T ⟶ DualTotal Wq),
        totalSpaceDualHomEquiv W' T (k ≫ κ) ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv =
        (PB T).map rq ≫ totalSpaceDualHomEquiv Wq T k ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv)
    (_hAL7 : ∀ (T : Over U') (v : T ⟶ DualTotal ⟨(Scheme.Modules.pullback i').obj Ω', hV'⟩)
        (c : T ⟶ Over.mk i'.normalConeToBase),
        Act act' v c ≫ α = Act actD (v ≫ u) (c ≫ α))
    (_hAL9 : totalSpaceDualHomEquiv W ((Over.map h).obj (Over.mk (𝟙 U')))
        (((Over.mapPullbackAdj h).homEquiv (Over.mk (𝟙 U')) (DualTotal W)).symm zeroE) = 0)
    (_hAL10 : IsPullback κ
        ((Over.mkIdTerminal (X := U')).from (DualTotal ⟨(Scheme.Modules.pullback i').obj Ωq, hVq⟩))
        u zeroE) :
    let K := DualTotal ⟨(Scheme.Modules.pullback i').obj Ωq, hVq⟩
    let C' := Over.mk i'.normalConeToBase
    IsPullback
      (Act act' (Limits.prod.fst (X := K) (Y := C') ≫ κ) Limits.prod.snd)
      Limits.prod.snd α α := by
  obtain ⟨hfθ, hcoker⟩ := torsorThetaCokerAux hS p p' _hp' i i' h q overS eq a atlasP Ω' Ωq
    _hΩ' _hΩq model' modelq μq hμq Ωmapq _hΩmapq d' _chartLaw'
  exact torsorIsPullbackAux (Over.mkIdTerminal (X := U')) _hAL7 _hAL10.w
    (torsorZeroActAux _hAct _hAL5 _hAL9)
    (fun T c₁ c₂ hαeq => torsorKeyAux _hAct' (fun T k => _hAL6_2 T k)
      (fun T c₁ c₂ hαeq => by
        rw [Preadditive.comp_sub,
          ← torsorEvalCompatAux _hAct.degreeOneEmbedding _hAct'.degreeOneEmbedding _hAL4 eq T c₁,
          ← torsorEvalCompatAux _hAct.degreeOneEmbedding _hAct'.degreeOneEmbedding _hAL4 eq T c₂,
          hαeq, sub_self])
      (torsorThetaFactAux hcoker) T c₁ c₂ hαeq)

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
