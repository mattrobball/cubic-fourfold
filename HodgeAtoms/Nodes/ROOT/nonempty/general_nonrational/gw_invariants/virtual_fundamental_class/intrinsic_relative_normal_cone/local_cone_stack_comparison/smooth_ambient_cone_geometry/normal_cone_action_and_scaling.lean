module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_laws.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing
public import Mathlib.AlgebraicGeometry.AffineSpace
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.InternalHom

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

universe u

local notation "Total" F:arg =>
  Functor.obj (MorphismProperty.Over.forget _ _ _) (Functor.obj (totalSpaceScheme _) F)
local notation "DualTotal" W:arg => Total (FiniteLocallyFreeSheaf.dual W)
local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O
local notation "Act" m:arg v:arg c:arg => Limits.prod.lift v c ≫ m

/-- Helper: transporting a morphism `((Over.map h).obj T)^* M ⟶ ((Over.map h).obj T)^* 𝒪_U`
to `T^* (h^* M) ⟶ T^* 𝒪_{U'}`. -/
def transportMap {U U' : Scheme.{u}} (h : U' ⟶ U) (T : Over U') (M : U.Modules)
    (x : (PB ((Over.map h).obj T)).obj M ⟶
      (PB ((Over.map h).obj T)).obj (UnitModule U)) :
    (PB T).obj ((Scheme.Modules.pullback h).obj M) ⟶ (PB T).obj (UnitModule U') :=
  (Scheme.Modules.pullbackComp T.hom h).hom.app M ≫ x ≫
    (Scheme.Modules.pullbackComp T.hom h).inv.app (UnitModule U) ≫
    (PB T).map (Scheme.Modules.pullbackObjUnitIso h).hom

theorem transportMap_eq {U U' : Scheme.{u}} (h : U' ⟶ U) (T : Over U') (M : U.Modules)
    (x : (PB ((Over.map h).obj T)).obj M ⟶
      (PB ((Over.map h).obj T)).obj (UnitModule U)) :
    transportMap h T M x =
      (Scheme.Modules.pullbackComp T.hom h).hom.app M ≫ x ≫
        (Scheme.Modules.pullbackComp T.hom h).inv.app (UnitModule U) ≫
        (PB T).map (Scheme.Modules.pullbackObjUnitIso h).hom := by
  rfl

theorem transportMap_injective {U U' : Scheme.{u}} (h : U' ⟶ U) (T : Over U') (M : U.Modules) :
    Function.Injective (transportMap h T M) := by
  intro x y hxy
  dsimp only [transportMap] at hxy
  have h1 := (cancel_epi ((Scheme.Modules.pullbackComp T.hom h).hom.app M)).mp hxy
  have h2 := (cancel_mono ((Scheme.Modules.pullbackComp T.hom h).inv.app (UnitModule U) ≫
    (PB T).map (Scheme.Modules.pullbackObjUnitIso h).hom)).mp h1
  exact h2

theorem transportMap_zero {U U' : Scheme.{u}} (h : U' ⟶ U) (T : Over U') (M : U.Modules) :
    transportMap h T M 0 = 0 := by
  simp [transportMap]

private theorem transportMap_add {U U' : Scheme.{u}} (h : U' ⟶ U) (T : Over U') (M : U.Modules)
    (x y : (PB ((Over.map h).obj T)).obj M ⟶
      (PB ((Over.map h).obj T)).obj (UnitModule U)) :
    transportMap h T M (x + y) = transportMap h T M x + transportMap h T M y := by
  simp [transportMap, Preadditive.add_comp, Preadditive.comp_add]

private theorem transportMap_comp_smul {U U' : Scheme.{u}} (h : U' ⟶ U) (T : Over U') (M : U.Modules)
    (x : (PB ((Over.map h).obj T)).obj M ⟶
      (PB ((Over.map h).obj T)).obj (UnitModule U)) (r : Γ(T.left, ⊤)) :
    transportMap h T M
      (x ≫ Scheme.Modules.globalSectionsSmul ((PB ((Over.map h).obj T)).obj (UnitModule U)) r) =
    transportMap h T M x ≫
      Scheme.Modules.globalSectionsSmul ((PB T).obj (UnitModule U')) r := by
  dsimp only [transportMap]
  simp only [Category.assoc]
  rw [Scheme.Modules.globalSectionsSmul_naturality_assoc,
    Scheme.Modules.globalSectionsSmul_naturality]

private theorem transportMap_precomp {U U' : Scheme.{u}} (h : U' ⟶ U) (T : Over U')
    {M N : U.Modules} (φ : M ⟶ N)
    (x : (PB ((Over.map h).obj T)).obj N ⟶
      (PB ((Over.map h).obj T)).obj (UnitModule U)) :
    transportMap h T M ((PB ((Over.map h).obj T)).map φ ≫ x) =
      (PB T).map ((Scheme.Modules.pullback h).map φ) ≫ transportMap h T N x := by
  dsimp only [transportMap]
  have hnat : (Scheme.Modules.pullbackComp T.hom h).hom.app M ≫
      (PB ((Over.map h).obj T)).map φ =
      (PB T).map ((Scheme.Modules.pullback h).map φ) ≫
        (Scheme.Modules.pullbackComp T.hom h).hom.app N :=
    ((Scheme.Modules.pullbackComp T.hom h).hom.naturality φ).symm
  simp only [Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.pullbackComp T.hom h).hom.app M), hnat, Category.assoc]

/-- Injectivity of the base-changed degree-one evaluation `eval T : (T ⟶ D) → ...`. -/
private theorem evalD_injective {U U' P : Scheme.{u}} {i : U ⟶ P} [IsClosedImmersion i] (h : U' ⟶ U)
    {j : yoneda.obj (Over.mk i.normalConeToBase) ⟶
      LinearForms i.conormal.obj (UnitModule U)}
    (hj : ∀ T : Over U, Function.Injective (j.app (op T)))
    (T : Over U') :
    Function.Injective (fun b : T ⟶ (Over.pullback h).obj (Over.mk i.normalConeToBase) =>
      transportMap h T i.conormal.obj
        (j.app (op ((Over.map h).obj T))
          (((Over.mapPullbackAdj h).homEquiv T (Over.mk i.normalConeToBase)).symm b))) := by
  intro b₁ b₂ hb
  have h1 := transportMap_injective h T i.conormal.obj hb
  have h2 := hj ((Over.map h).obj T) h1
  exact ((Over.mapPullbackAdj h).homEquiv T (Over.mk i.normalConeToBase)).symm.injective h2

/-- Base-change of a tangent action `act : DualTotal W ⨯ C ⟶ C` along `h : U' ⟶ U`,
satisfying AL5. -/
private theorem exists_actD {U U' : Scheme.{u}} (h : U' ⟶ U)
    (C : Over U) (W : FiniteLocallyFreeSheaf U)
    (act : DualTotal W ⨯ C ⟶ C) :
    let D := (Over.pullback h).obj C
    let E := (Over.pullback h).obj (DualTotal W)
    let pointD := fun (T : Over U') => ((Over.mapPullbackAdj h).homEquiv T C).symm
    let pointE := fun (T : Over U') => ((Over.mapPullbackAdj h).homEquiv T (DualTotal W)).symm
    ∃ actD : E ⨯ D ⟶ D,
      ∀ (T : Over U') (v : T ⟶ E) (c : T ⟶ D),
        pointD T (Act actD v c) = Act act (pointE T v) (pointD T c) := by
  intro D E pointD pointE
  let adj := Over.mapPullbackAdj h
  let actD : E ⨯ D ⟶ D :=
    adj.homEquiv (E ⨯ D) C
      (Limits.prod.lift (pointE (E ⨯ D) Limits.prod.fst) (pointD (E ⨯ D) Limits.prod.snd) ≫ act)
  refine ⟨actD, fun T v c => ?_⟩
  dsimp only [pointD, pointE, actD]
  rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
  rw [← Category.assoc, Limits.prod.comp_lift]
  congr 1
  congr 1
  · rw [← adj.homEquiv_naturality_left_symm, Limits.prod.lift_fst]
  · rw [← adj.homEquiv_naturality_left_symm, Limits.prod.lift_snd]

/-- AL7: equivariance `Act act' v c ≫ α = Act actD (v ≫ u) (c ≫ α)`, deduced from
AL1, AL2, AL3, AL5, AL6.1, and AL6.3 via injectivity of `eval`. -/
private theorem act_alpha_compat {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} [IsClosedImmersion i] [IsClosedImmersion i']
    (h : U' ⟶ U)
    {W : FiniteLocallyFreeSheaf U} {W' : FiniteLocallyFreeSheaf U'}
    {d : i.conormal.obj ⟶ W.obj} {d' : i'.conormal.obj ⟶ W'.obj}
    {f : (Scheme.Modules.pullback h).obj i.conormal.obj ⟶ i'.conormal.obj}
    {dq : (Scheme.Modules.pullback h).obj W.obj ⟶ W'.obj}
    {j : yoneda.obj (Over.mk i.normalConeToBase) ⟶ LinearForms i.conormal.obj (UnitModule U)}
    {j' : yoneda.obj (Over.mk i'.normalConeToBase) ⟶ LinearForms i'.conormal.obj (UnitModule U')}
    {act : DualTotal W ⨯ Over.mk i.normalConeToBase ⟶ Over.mk i.normalConeToBase}
    {act' : DualTotal W' ⨯ Over.mk i'.normalConeToBase ⟶ Over.mk i'.normalConeToBase}
    {actD : (Over.pullback h).obj (DualTotal W) ⨯ (Over.pullback h).obj (Over.mk i.normalConeToBase) ⟶
      (Over.pullback h).obj (Over.mk i.normalConeToBase)}
    {α : Over.mk i'.normalConeToBase ⟶ (Over.pullback h).obj (Over.mk i.normalConeToBase)}
    {u : DualTotal W' ⟶ (Over.pullback h).obj (DualTotal W)}
    (hAL1 : f ≫ d' = (Scheme.Modules.pullback h).map d ≫ dq)
    (hAL2 : IsNormalConeTangentAction i (HodgeAtoms.normalConeAmbientGluingIso i) j W d act)
    (hAL3 : IsNormalConeTangentAction i' (HodgeAtoms.normalConeAmbientGluingIso i') j' W' d' act')
    (hAL5 : ∀ (T : Over U') (v : T ⟶ (Over.pullback h).obj (DualTotal W))
        (c : T ⟶ (Over.pullback h).obj (Over.mk i.normalConeToBase)),
        ((Over.mapPullbackAdj h).homEquiv T _).symm (Act actD v c) =
          Act act (((Over.mapPullbackAdj h).homEquiv T _).symm v)
            (((Over.mapPullbackAdj h).homEquiv T _).symm c))
    (hAL6_1 : ∀ (T : Over U') (v : T ⟶ DualTotal W'),
        transportMap h T W.obj
          (totalSpaceDualHomEquiv W ((Over.map h).obj T)
              (((Over.mapPullbackAdj h).homEquiv T _).symm (v ≫ u)) ≫
            (Scheme.Modules.pullbackObjUnitIso ((Over.map h).obj T).hom).inv) =
        (PB T).map dq ≫ totalSpaceDualHomEquiv W' T v ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv)
    (hAL6_3 : ∀ (T : Over U') (c : T ⟶ Over.mk i'.normalConeToBase),
        transportMap h T i.conormal.obj
          (j.app (op ((Over.map h).obj T))
            (((Over.mapPullbackAdj h).homEquiv T _).symm (c ≫ α))) =
        (PB T).map f ≫ j'.app (op T) c)
    (T : Over U') (v : T ⟶ DualTotal W') (c : T ⟶ Over.mk i'.normalConeToBase) :
    Act act' v c ≫ α = Act actD (v ≫ u) (c ≫ α) := by
  apply evalD_injective h hAL2.degreeOneEmbedding.injective T
  dsimp only
  obtain ⟨_, _, _, _, hActLaw⟩ := hAL2.exists_vertex_scaling_and_action_law
  obtain ⟨_, _, _, _, hActLaw'⟩ := hAL3.exists_vertex_scaling_and_action_law
  have hL' : (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
        j'.app (op T) (Act act' v c)) =
      (PB T).map d' ≫ totalSpaceDualHomEquiv W' T v ≫
        (Scheme.Modules.pullbackObjUnitIso T.hom).inv +
      (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from j'.app (op T) c) :=
    hActLaw' T v c
  have hL : (show (PB ((Over.map h).obj T)).obj i.conormal.obj ⟶
        (PB ((Over.map h).obj T)).obj (UnitModule U) from
        j.app (op ((Over.map h).obj T))
          (Act act (((Over.mapPullbackAdj h).homEquiv T _).symm (v ≫ u))
            (((Over.mapPullbackAdj h).homEquiv T _).symm (c ≫ α)))) =
      (PB ((Over.map h).obj T)).map d ≫
        totalSpaceDualHomEquiv W ((Over.map h).obj T)
          (((Over.mapPullbackAdj h).homEquiv T _).symm (v ≫ u)) ≫
        (Scheme.Modules.pullbackObjUnitIso ((Over.map h).obj T).hom).inv +
      (show (PB ((Over.map h).obj T)).obj i.conormal.obj ⟶
        (PB ((Over.map h).obj T)).obj (UnitModule U) from
        j.app (op ((Over.map h).obj T))
          (((Over.mapPullbackAdj h).homEquiv T _).symm (c ≫ α))) :=
    hActLaw ((Over.map h).obj T) _ _
  calc
    transportMap h T i.conormal.obj
        (j.app (op ((Over.map h).obj T))
          (((Over.mapPullbackAdj h).homEquiv T _).symm (Act act' v c ≫ α)))
        = (PB T).map f ≫
            (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
              j'.app (op T) (Act act' v c)) := hAL6_3 T (Act act' v c)
    _ = (PB T).map f ≫
          ((PB T).map d' ≫ totalSpaceDualHomEquiv W' T v ≫
            (Scheme.Modules.pullbackObjUnitIso T.hom).inv +
          (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
            j'.app (op T) c)) := congrArg ((PB T).map f ≫ ·) hL'
    _ = ((PB T).map (f ≫ d') ≫ totalSpaceDualHomEquiv W' T v ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv) +
        (PB T).map f ≫
          (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
            j'.app (op T) c) := by
          rw [Preadditive.comp_add, ← Category.assoc]
          exact congrArg (· + _) (congrArg (· ≫ _) ((PB T).map_comp f d').symm)
    _ = (PB T).map ((Scheme.Modules.pullback h).map d) ≫
          ((PB T).map dq ≫ totalSpaceDualHomEquiv W' T v ≫
            (Scheme.Modules.pullbackObjUnitIso T.hom).inv) +
        transportMap h T i.conormal.obj
          (j.app (op ((Over.map h).obj T))
            (((Over.mapPullbackAdj h).homEquiv T _).symm (c ≫ α))) := by
          refine congrArg₂ (· + ·) ?_ (hAL6_3 T c).symm
          rw [hAL1, Functor.map_comp, Category.assoc]
    _ = (PB T).map ((Scheme.Modules.pullback h).map d) ≫
          transportMap h T W.obj
            (totalSpaceDualHomEquiv W ((Over.map h).obj T)
                (((Over.mapPullbackAdj h).homEquiv T _).symm (v ≫ u)) ≫
              (Scheme.Modules.pullbackObjUnitIso ((Over.map h).obj T).hom).inv) +
        transportMap h T i.conormal.obj
          (j.app (op ((Over.map h).obj T))
            (((Over.mapPullbackAdj h).homEquiv T _).symm (c ≫ α))) :=
          congrArg (· + _) (congrArg ((PB T).map ((Scheme.Modules.pullback h).map d) ≫ ·) (hAL6_1 T v).symm)
    _ = transportMap h T i.conormal.obj
          ((PB ((Over.map h).obj T)).map d ≫
            totalSpaceDualHomEquiv W ((Over.map h).obj T)
              (((Over.mapPullbackAdj h).homEquiv T _).symm (v ≫ u)) ≫
            (Scheme.Modules.pullbackObjUnitIso ((Over.map h).obj T).hom).inv) +
        transportMap h T i.conormal.obj
          (j.app (op ((Over.map h).obj T))
            (((Over.mapPullbackAdj h).homEquiv T _).symm (c ≫ α))) :=
          congrArg (· + _) (transportMap_precomp h T (M := (i.conormal.obj : U.Modules)) (N := W.obj) d _).symm
    _ = transportMap h T i.conormal.obj
          (j.app (op ((Over.map h).obj T))
            (((Over.mapPullbackAdj h).homEquiv T _).symm (Act actD (v ≫ u) (c ≫ α)))) := by
          refine (transportMap_add h T (M := (i.conormal.obj : U.Modules)) _ _).symm.trans ?_
          exact congrArg (transportMap h T i.conormal.obj) (hL.symm.trans (by rw [hAL5 T (v ≫ u) (c ≫ α)]))

/-- Zero points and scalar multiplications on `C'` and `D`, satisfying AL13, AL14, and AL16. -/
private theorem exists_zero_and_scaling {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} [IsClosedImmersion i] [IsClosedImmersion i']
    (h : U' ⟶ U)
    {W : FiniteLocallyFreeSheaf U} {W' : FiniteLocallyFreeSheaf U'}
    {d : i.conormal.obj ⟶ W.obj} {d' : i'.conormal.obj ⟶ W'.obj}
    {f : (Scheme.Modules.pullback h).obj i.conormal.obj ⟶ i'.conormal.obj}
    {j : yoneda.obj (Over.mk i.normalConeToBase) ⟶ LinearForms i.conormal.obj (UnitModule U)}
    {j' : yoneda.obj (Over.mk i'.normalConeToBase) ⟶ LinearForms i'.conormal.obj (UnitModule U')}
    {act : DualTotal W ⨯ Over.mk i.normalConeToBase ⟶ Over.mk i.normalConeToBase}
    {act' : DualTotal W' ⨯ Over.mk i'.normalConeToBase ⟶ Over.mk i'.normalConeToBase}
    {α : Over.mk i'.normalConeToBase ⟶ (Over.pullback h).obj (Over.mk i.normalConeToBase)}
    (hAL2 : IsNormalConeTangentAction i (HodgeAtoms.normalConeAmbientGluingIso i) j W d act)
    (hAL3 : IsNormalConeTangentAction i' (HodgeAtoms.normalConeAmbientGluingIso i') j' W' d' act')
    (hAL6_3 : ∀ (T : Over U') (c : T ⟶ Over.mk i'.normalConeToBase),
        transportMap h T i.conormal.obj
          (j.app (op ((Over.map h).obj T))
            (((Over.mapPullbackAdj h).homEquiv T _).symm (c ≫ α))) =
        (PB T).map f ≫ j'.app (op T) c) :
    let C := Over.mk i.normalConeToBase
    let C' := Over.mk i'.normalConeToBase
    let D := (Over.pullback h).obj C
    let one : Over U' := Over.mk (𝟙 U')
    let eval := fun (T : Over U') (b : T ⟶ D) =>
      transportMap h T i.conormal.obj
        (j.app (op ((Over.map h).obj T)) (((Over.mapPullbackAdj h).homEquiv T C).symm b))
    let eval' := fun (T : Over U') (c : T ⟶ C') =>
      show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from j'.app (op T) c
    let linear := fun (T : Over U') (r : Γ(T.left, ⊤)) =>
      Scheme.Modules.globalSectionsSmul ((PB T).obj (UnitModule U')) r
    let line := Over.mk (𝔸(PUnit.{u + 1}; U') ↘ U')
    let linePt := fun (T : Over U') (r : Γ(T.left, ⊤)) =>
      (show T ⟶ line from
        Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{u + 1} => r))
          (AffineSpace.homOfVector_over _ _))
    ∃ (zeroD : one ⟶ D) (zeroC' : one ⟶ C')
      (scaleC' : line ⨯ C' ⟶ C')
      (scaleD : line ⨯ D ⟶ D),
      eval one zeroD = 0 ∧
      eval' one zeroC' = 0 ∧
      ∀ (T : Over U') (r : Γ(T.left, ⊤)) (c : T ⟶ C') (b : T ⟶ D),
        eval' T (Act scaleC' (linePt T r) c) = eval' T c ≫ linear T r ∧
        eval T (Act scaleD (linePt T r) b) = eval T b ≫ linear T r ∧
        Act scaleC' (linePt T r) c ≫ α = Act scaleD (linePt T r) (c ≫ α) := by
  intro C C' D one eval eval' linear line linePt
  obtain ⟨vertex, γ, hγ, hvertex, _⟩ := hAL2.exists_vertex_scaling_and_action_law
  obtain ⟨vertex', γ', hγ', hvertex', _⟩ := hAL3.exists_vertex_scaling_and_action_law
  let adj := Over.mapPullbackAdj h
  let hMap : (Over.map h).obj one ⟶ Over.mk (𝟙 U) := Over.homMk h (by simp [one])
  let zeroD : one ⟶ D := adj.homEquiv one C (hMap ≫ vertex)
  let lineU := Over.mk (𝔸(PUnit.{u + 1}; U) ↘ U)
  let lineMap : (Over.map h).obj line ⟶ lineU :=
    Over.homMk
      (AffineSpace.homOfVector ((𝔸(PUnit.{u + 1}; U') ↘ U') ≫ h) (AffineSpace.coord U'))
      (AffineSpace.homOfVector_over _ _)
  let scaleD : line ⨯ D ⟶ D :=
    adj.homEquiv (line ⨯ D) C
      (Limits.prod.lift ((Over.map h).map Limits.prod.fst ≫ lineMap)
        ((adj.homEquiv _ C).symm Limits.prod.snd) ≫ γ)
  have hzeroD : eval one zeroD = 0 := by
    dsimp only [eval, zeroD]
    rw [Equiv.symm_apply_apply]
    let f_nat : (PB ((Over.map h).obj one)).obj i.conormal.obj ⟶
        (PB ((Over.map h).obj one)).obj (UnitModule U) :=
      j.app (op ((Over.map h).obj one)) (hMap ≫ vertex)
    let v_val : (PB (Over.mk (𝟙 U))).obj i.conormal.obj ⟶
        (PB (Over.mk (𝟙 U))).obj (UnitModule U) :=
      j.app (op (Over.mk (𝟙 U))) vertex
    have hnat : f_nat =
        (LinearForms i.conormal.obj (UnitModule U)).map hMap.op v_val :=
      ConcreteCategory.congr_hom (j.naturality hMap.op) vertex
    have hv0 : v_val = 0 := hvertex
    have hmapZero : (show (PB ((Over.map h).obj one)).obj i.conormal.obj ⟶
          (PB ((Over.map h).obj one)).obj (UnitModule U) from
        (LinearForms i.conormal.obj (UnitModule U)).map hMap.op
          (0 : (PB (Over.mk (𝟙 U))).obj i.conormal.obj ⟶
            (PB (Over.mk (𝟙 U))).obj (UnitModule U))) = 0 := by
      let z : (PB ((Over.map h).obj one)).obj (i.conormal.obj : U.Modules) ⟶
          (PB ((Over.map h).obj one)).obj (UnitModule U) :=
        (LinearForms i.conormal.obj (UnitModule U)).map hMap.op
          (0 : (PB (Over.mk (𝟙 U))).obj i.conormal.obj ⟶
            (PB (Over.mk (𝟙 U))).obj (UnitModule U))
      have hadd : z = z + z := by
        simpa only [zero_add] using hAL2.linearForms_map_add hMap (0 : _ ⟶ _) (0 : _ ⟶ _)
      change z = 0
      calc
        z = (z + z) - z := (add_sub_cancel_right z z).symm
        _ = z - z := congrArg (· - z) hadd.symm
        _ = 0 := sub_self z
    have hv1 : f_nat = 0 := by
      rw [hnat, hv0]
      exact hmapZero
    change transportMap h one i.conormal.obj f_nat = 0
    rw [hv1]
    exact transportMap_zero h one (M := (i.conormal.obj : U.Modules))
  have hscaleD : ∀ (T : Over U') (r : Γ(T.left, ⊤)) (b : T ⟶ D),
      eval T (Act scaleD (linePt T r) b) = eval T b ≫ linear T r := by
    intro T r b
    have hpt : (adj.homEquiv T C).symm (Act scaleD (linePt T r) b) =
        Act γ (Over.homMk (AffineSpace.homOfVector ((Over.map h).obj T).hom (fun _ => r))
          (AffineSpace.homOfVector_over _ _)) ((adj.homEquiv T C).symm b) := by
      dsimp only [scaleD]
      rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, ← Category.assoc,
        Limits.prod.comp_lift]
      congr 1
      congr 1
      · rw [← Category.assoc, ← Functor.map_comp, Limits.prod.lift_fst]
        apply Over.OverMorphism.ext
        change AffineSpace.homOfVector T.hom (fun _ : PUnit.{u + 1} => r) ≫
            AffineSpace.homOfVector (𝔸(PUnit.{u + 1}; U') ↘ U' ≫ h) (AffineSpace.coord U') =
          AffineSpace.homOfVector (T.hom ≫ h) (fun _ : PUnit.{u + 1} => r)
        rw [AffineSpace.comp_homOfVector]
        apply AffineSpace.hom_ext
        · simp [AffineSpace.homOfVector_over]
        · intro k
          simp [AffineSpace.homOfVector_appTop_coord]
      · rw [← adj.homEquiv_naturality_left_symm, Limits.prod.lift_snd]
    dsimp only [eval]
    have hγT := hγ ((Over.map h).obj T) ((adj.homEquiv T C).symm b) r
    dsimp only at hγT
    rw [hpt, hγT]
    exact transportMap_comp_smul h T (M := (i.conormal.obj : U.Modules)) _ r
  refine ⟨zeroD, vertex', γ', scaleD, hzeroD, hvertex', fun T r c b => ?_⟩
  refine ⟨hγ' T c r, hscaleD T r b, ?_⟩
  apply evalD_injective h hAL2.degreeOneEmbedding.injective T
  dsimp only
  change eval T (Act γ' (linePt T r) c ≫ α) = eval T (Act scaleD (linePt T r) (c ≫ α))
  rw [hscaleD T r (c ≫ α)]
  dsimp only [eval]
  have hsc' : (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
        j'.app (op T) (Act γ' (linePt T r) c)) =
      (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
        j'.app (op T) c) ≫ linear T r := hγ' T c r
  calc
    transportMap h T i.conormal.obj
        (j.app (op ((Over.map h).obj T))
          (((Over.mapPullbackAdj h).homEquiv T C).symm (Act γ' (linePt T r) c ≫ α)))
        = (PB T).map f ≫
            (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
              j'.app (op T) (Act γ' (linePt T r) c)) := hAL6_3 T (Act γ' (linePt T r) c)
    _ = ((PB T).map f ≫
            (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
              j'.app (op T) c)) ≫ linear T r := by rw [hsc', Category.assoc]
    _ = transportMap h T i.conormal.obj
          (j.app (op ((Over.map h).obj T))
            (((Over.mapPullbackAdj h).homEquiv T C).symm (c ≫ α))) ≫ linear T r :=
          congrArg (· ≫ linear T r) (hAL6_3 T c).symm

private theorem zero_comm_of_eval {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} [IsClosedImmersion i] [IsClosedImmersion i']
    (h : U' ⟶ U)
    {f : (Scheme.Modules.pullback h).obj i.conormal.obj ⟶ i'.conormal.obj}
    {j : yoneda.obj (Over.mk i.normalConeToBase) ⟶ LinearForms i.conormal.obj (UnitModule U)}
    {j' : yoneda.obj (Over.mk i'.normalConeToBase) ⟶ LinearForms i'.conormal.obj (UnitModule U')}
    {α : Over.mk i'.normalConeToBase ⟶ (Over.pullback h).obj (Over.mk i.normalConeToBase)}
    {zeroD : Over.mk (𝟙 U') ⟶ (Over.pullback h).obj (Over.mk i.normalConeToBase)}
    {zeroC' : Over.mk (𝟙 U') ⟶ Over.mk i'.normalConeToBase}
    (hj : ∀ T : Over U, Function.Injective (j.app (op T)))
    (hAL6_3 : ∀ (T : Over U') (c : T ⟶ Over.mk i'.normalConeToBase),
        transportMap h T i.conormal.obj
          (j.app (op ((Over.map h).obj T))
            (((Over.mapPullbackAdj h).homEquiv T _).symm (c ≫ α))) =
        (PB T).map f ≫ j'.app (op T) c)
    (hAL13 : transportMap h (Over.mk (𝟙 U')) i.conormal.obj
        (j.app (op ((Over.map h).obj (Over.mk (𝟙 U'))))
          (((Over.mapPullbackAdj h).homEquiv (Over.mk (𝟙 U')) _).symm zeroD)) = 0)
    (hAL14 : (show (PB (Over.mk (𝟙 U'))).obj i'.conormal.obj ⟶
        (PB (Over.mk (𝟙 U'))).obj (UnitModule U') from
        j'.app (op (Over.mk (𝟙 U'))) zeroC') = 0) :
    zeroC' ≫ α = zeroD := by
  apply evalD_injective h hj (Over.mk (𝟙 U'))
  dsimp only
  have h14 : (show (PB (Over.mk (𝟙 U'))).obj i'.conormal.obj ⟶
      (PB (Over.mk (𝟙 U'))).obj (UnitModule U') from
      j'.app (op (Over.mk (𝟙 U'))) zeroC') = 0 := hAL14
  calc
    transportMap h (Over.mk (𝟙 U')) i.conormal.obj
        (j.app (op ((Over.map h).obj (Over.mk (𝟙 U'))))
          (((Over.mapPullbackAdj h).homEquiv (Over.mk (𝟙 U')) _).symm (zeroC' ≫ α)))
        = (PB (Over.mk (𝟙 U'))).map f ≫
            (show (PB (Over.mk (𝟙 U'))).obj i'.conormal.obj ⟶
              (PB (Over.mk (𝟙 U'))).obj (UnitModule U') from
              j'.app (op (Over.mk (𝟙 U'))) zeroC') := hAL6_3 (Over.mk (𝟙 U')) zeroC'
    _ = (PB (Over.mk (𝟙 U'))).map f ≫ (0 : (PB (Over.mk (𝟙 U'))).obj (i'.conormal.obj : U'.Modules) ⟶
          (PB (Over.mk (𝟙 U'))).obj (UnitModule U')) := by rw [h14]
    _ = 0 := Limits.comp_zero
    _ = transportMap h (Over.mk (𝟙 U')) i.conormal.obj
          (j.app (op ((Over.map h).obj (Over.mk (𝟙 U'))))
            (((Over.mapPullbackAdj h).homEquiv (Over.mk (𝟙 U')) _).symm zeroD)) := hAL13.symm

private theorem isPullback_zero_orbit_aux {𝒞 : Type*} [Category 𝒞] [HasFiniteProducts 𝒞]
    {K E C' D T : 𝒞} (hT : IsTerminal T)
    (κ : K ⟶ E) (zeroC' : T ⟶ C') (zeroD : T ⟶ D) (α : C' ⟶ D) (act' : E ⨯ C' ⟶ C')
    (hzero : zeroC' ≫ α = zeroD)
    (hAL12 : IsPullback
      (Limits.prod.lift (Limits.prod.fst (X := K) (Y := C') ≫ κ) Limits.prod.snd ≫ act')
      Limits.prod.snd α α) :
    IsPullback (Limits.prod.lift κ (hT.from K ≫ zeroC') ≫ act') (hT.from K) α zeroD := by
  let pointToBase := hT.from K
  let inc : K ⟶ K ⨯ C' := Limits.prod.lift (𝟙 K) (pointToBase ≫ zeroC')
  have hleft : IsPullback inc pointToBase Limits.prod.snd zeroC' := by
    refine ⟨⟨Limits.prod.lift_snd _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ Limits.prod.fst)
      (fun s => ?_) (fun s => ?_) (fun s m hm1 _ => ?_)⟩⟩
    · apply Limits.prod.hom_ext
      · rw [Category.assoc, Limits.prod.lift_fst, Category.comp_id]
      · rw [Category.assoc, Limits.prod.lift_snd]
        have hterm : (s.fst ≫ Limits.prod.fst) ≫ pointToBase = s.snd := hT.hom_ext _ _
        calc
          (s.fst ≫ Limits.prod.fst) ≫ pointToBase ≫ zeroC'
              = ((s.fst ≫ Limits.prod.fst) ≫ pointToBase) ≫ zeroC' := (Category.assoc _ _ _).symm
          _ = s.snd ≫ zeroC' := congrArg (· ≫ zeroC') hterm
          _ = s.fst ≫ Limits.prod.snd := s.condition.symm
    · exact hT.hom_ext _ _
    · calc
        m = m ≫ (inc ≫ Limits.prod.fst) := by rw [Limits.prod.lift_fst, Category.comp_id]
        _ = (m ≫ inc) ≫ Limits.prod.fst := (Category.assoc _ _ _).symm
        _ = s.fst ≫ Limits.prod.fst := congrArg (· ≫ Limits.prod.fst) hm1
  have hpasted := hleft.paste_horiz hAL12
  have htop : inc ≫ Limits.prod.lift (Limits.prod.fst (X := K) (Y := C') ≫ κ) Limits.prod.snd ≫ act' =
      Limits.prod.lift κ (pointToBase ≫ zeroC') ≫ act' := by
    dsimp only [inc]
    rw [← Category.assoc, Limits.prod.comp_lift]
    congr 1
    congr 1
    · rw [← Category.assoc, Limits.prod.lift_fst, Category.id_comp]
    · exact Limits.prod.lift_snd _ _
  rw [htop, hzero] at hpasted
  exact hpasted

/-- AL15: pullback of the zero-orbit `K ⟶ C'` along `α : C' ⟶ D` from the torsor
pullback AL12 and `zeroC' ≫ α = zeroD`. -/
private theorem isPullback_zero_orbit_of_torsor {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} [IsClosedImmersion i] [IsClosedImmersion i']
    (h : U' ⟶ U)
    {W' Wq : FiniteLocallyFreeSheaf U'}
    {f : (Scheme.Modules.pullback h).obj i.conormal.obj ⟶ i'.conormal.obj}
    {j : yoneda.obj (Over.mk i.normalConeToBase) ⟶ LinearForms i.conormal.obj (UnitModule U)}
    {j' : yoneda.obj (Over.mk i'.normalConeToBase) ⟶ LinearForms i'.conormal.obj (UnitModule U')}
    {act' : DualTotal W' ⨯ Over.mk i'.normalConeToBase ⟶ Over.mk i'.normalConeToBase}
    {α : Over.mk i'.normalConeToBase ⟶ (Over.pullback h).obj (Over.mk i.normalConeToBase)}
    {κ : DualTotal Wq ⟶ DualTotal W'}
    {zeroD : Over.mk (𝟙 U') ⟶ (Over.pullback h).obj (Over.mk i.normalConeToBase)}
    {zeroC' : Over.mk (𝟙 U') ⟶ Over.mk i'.normalConeToBase}
    (hj : ∀ T : Over U, Function.Injective (j.app (op T)))
    (hAL6_3 : ∀ (T : Over U') (c : T ⟶ Over.mk i'.normalConeToBase),
        transportMap h T i.conormal.obj
          (j.app (op ((Over.map h).obj T))
            (((Over.mapPullbackAdj h).homEquiv T _).symm (c ≫ α))) =
        (PB T).map f ≫ j'.app (op T) c)
    (hAL12 : IsPullback
        (Act act' (Limits.prod.fst (X := DualTotal Wq) (Y := Over.mk i'.normalConeToBase) ≫ κ)
          Limits.prod.snd)
        Limits.prod.snd α α)
    (hAL13 : transportMap h (Over.mk (𝟙 U')) i.conormal.obj
        (j.app (op ((Over.map h).obj (Over.mk (𝟙 U'))))
          (((Over.mapPullbackAdj h).homEquiv (Over.mk (𝟙 U')) _).symm zeroD)) = 0)
    (hAL14 : (show (PB (Over.mk (𝟙 U'))).obj i'.conormal.obj ⟶
        (PB (Over.mk (𝟙 U'))).obj (UnitModule U') from
        j'.app (op (Over.mk (𝟙 U'))) zeroC') = 0) :
    let K := DualTotal Wq
    let pointToBase := (Over.mkIdTerminal (X := U')).from K
    IsPullback (Act act' κ (pointToBase ≫ zeroC')) pointToBase α zeroD :=
  isPullback_zero_orbit_aux (Over.mkIdTerminal (X := U')) κ zeroC' zeroD α act'
    (zero_comm_of_eval h hj hAL6_3 hAL13 hAL14) hAL12

/-- AL17: scaling compatibility on the zero-orbit `K ⟶ C'`. -/
private theorem orbit_scaling_law {U' P' : Scheme.{u}}
    {i' : U' ⟶ P'} [IsClosedImmersion i']
    {W' Wq : FiniteLocallyFreeSheaf U'}
    {d' : i'.conormal.obj ⟶ W'.obj}
    {rq : W'.obj ⟶ Wq.obj}
    {j' : yoneda.obj (Over.mk i'.normalConeToBase) ⟶ LinearForms i'.conormal.obj (UnitModule U')}
    {act' : DualTotal W' ⨯ Over.mk i'.normalConeToBase ⟶ Over.mk i'.normalConeToBase}
    {κ : DualTotal Wq ⟶ DualTotal W'}
    {zeroC' : Over.mk (𝟙 U') ⟶ Over.mk i'.normalConeToBase}
    {scaleC' : Over.mk (𝔸(PUnit.{u + 1}; U') ↘ U') ⨯ Over.mk i'.normalConeToBase ⟶
      Over.mk i'.normalConeToBase}
    (hAL3 : IsNormalConeTangentAction i' (HodgeAtoms.normalConeAmbientGluingIso i') j' W' d' act')
    (hAL6_2 : ∀ (T : Over U') (k : T ⟶ DualTotal Wq),
        totalSpaceDualHomEquiv W' T (k ≫ κ) ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv =
        (PB T).map rq ≫ totalSpaceDualHomEquiv Wq T k ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv)
    (hAL14 : (show (PB (Over.mk (𝟙 U'))).obj i'.conormal.obj ⟶
        (PB (Over.mk (𝟙 U'))).obj (UnitModule U') from
        j'.app (op (Over.mk (𝟙 U'))) zeroC') = 0)
    (hAL16_1 : ∀ (T : Over U') (r : Γ(T.left, ⊤)) (c : T ⟶ Over.mk i'.normalConeToBase),
        (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
          j'.app (op T) (Act scaleC' (Over.homMk (AffineSpace.homOfVector T.hom (fun _ => r))
            (AffineSpace.homOfVector_over _ _)) c)) =
        (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from j'.app (op T) c) ≫
          Scheme.Modules.globalSectionsSmul ((PB T).obj (UnitModule U')) r)
    (T : Over U') (r : Γ(T.left, ⊤)) (k : T ⟶ DualTotal Wq) :
    let K := DualTotal Wq
    let pointToBase := (Over.mkIdTerminal (X := U')).from K
    let orbit := Act act' κ (pointToBase ≫ zeroC')
    let kScaled := (totalSpaceDualHomEquiv Wq T).symm
      (totalSpaceDualHomEquiv Wq T k ≫
        Scheme.Modules.globalSectionsSmul (UnitModule T.left) r)
    let linePt := Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{u + 1} => r))
      (AffineSpace.homOfVector_over _ _)
    kScaled ≫ orbit = Act scaleC' linePt (k ≫ orbit) := by
  intro K pointToBase orbit kScaled linePt
  apply hAL3.degreeOneEmbedding.injective T
  obtain ⟨_, _, _, _, hActLaw'⟩ := hAL3.exists_vertex_scaling_and_action_law
  have hzeroT : (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
      j'.app (op T) ((Over.mkIdTerminal (X := U')).from T ≫ zeroC')) = 0 := by
    let tMap := (Over.mkIdTerminal (X := U')).from T
    let f_nat : (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') :=
      j'.app (op T) (tMap ≫ zeroC')
    let z_val : (PB (Over.mk (𝟙 U'))).obj i'.conormal.obj ⟶
        (PB (Over.mk (𝟙 U'))).obj (UnitModule U') :=
      j'.app (op (Over.mk (𝟙 U'))) zeroC'
    have hnat : f_nat =
        (LinearForms i'.conormal.obj (UnitModule U')).map tMap.op z_val :=
      ConcreteCategory.congr_hom (j'.naturality tMap.op) zeroC'
    have hmapZero : (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
        (LinearForms i'.conormal.obj (UnitModule U')).map tMap.op
          (0 : (PB (Over.mk (𝟙 U'))).obj i'.conormal.obj ⟶
            (PB (Over.mk (𝟙 U'))).obj (UnitModule U'))) = 0 := by
      let z : (PB T).obj (i'.conormal.obj : U'.Modules) ⟶ (PB T).obj (UnitModule U') :=
        (LinearForms i'.conormal.obj (UnitModule U')).map tMap.op
          (0 : (PB (Over.mk (𝟙 U'))).obj i'.conormal.obj ⟶
            (PB (Over.mk (𝟙 U'))).obj (UnitModule U'))
      have hadd : z = z + z := by
        simpa only [zero_add] using hAL3.linearForms_map_add tMap (0 : _ ⟶ _) (0 : _ ⟶ _)
      change z = 0
      calc
        z = (z + z) - z := (add_sub_cancel_right z z).symm
        _ = z - z := congrArg (· - z) hadd.symm
        _ = 0 := sub_self z
    have h14 : z_val = 0 := hAL14
    change f_nat = 0
    rw [hnat, h14]
    exact hmapZero
  have horbit : ∀ m : T ⟶ K,
      (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
        j'.app (op T) (m ≫ orbit)) =
        (PB T).map d' ≫ (PB T).map rq ≫ totalSpaceDualHomEquiv Wq T m ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv := by
    intro m
    have hcomp : m ≫ orbit = Act act' (m ≫ κ) ((Over.mkIdTerminal (X := U')).from T ≫ zeroC') := by
      dsimp only [orbit]
      rw [← Category.assoc, Limits.prod.comp_lift]
      congr 2
      rw [← Category.assoc]
      congr 1
      exact (Over.mkIdTerminal (X := U')).hom_ext _ _
    have hstep : (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
        j'.app (op T) (m ≫ orbit)) =
        (PB T).map d' ≫ totalSpaceDualHomEquiv W' T (m ≫ κ) ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv +
        (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
          j'.app (op T) ((Over.mkIdTerminal (X := U')).from T ≫ zeroC')) := by
      rw [hcomp]
      exact hActLaw' T (m ≫ κ) _
    rw [hstep, hzeroT, add_zero, hAL6_2 T m]
  have hRHS : (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
        j'.app (op T) (Act scaleC' linePt (k ≫ orbit))) =
      ((PB T).map d' ≫ (PB T).map rq ≫ totalSpaceDualHomEquiv Wq T k ≫
        (Scheme.Modules.pullbackObjUnitIso T.hom).inv) ≫
        Scheme.Modules.globalSectionsSmul ((PB T).obj (UnitModule U')) r :=
    (hAL16_1 T r (k ≫ orbit)).trans (congrArg (· ≫ _) (horbit k))
  have hLHS : (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from
        j'.app (op T) (kScaled ≫ orbit)) =
      ((PB T).map d' ≫ (PB T).map rq ≫ totalSpaceDualHomEquiv Wq T k ≫
        (Scheme.Modules.pullbackObjUnitIso T.hom).inv) ≫
        Scheme.Modules.globalSectionsSmul ((PB T).obj (UnitModule U')) r := by
    rw [horbit kScaled]
    dsimp only [kScaled]
    rw [Equiv.apply_symm_apply]
    simp only [Category.assoc]
    rw [Scheme.Modules.globalSectionsSmul_naturality]
  exact hLHS.trans hRHS.symm

/-- Given tangent actions on two normal cones `C` and `C'` and a compatible cone morphism `α`
and dual vector-bundle maps `κ`, `u`, construct the base-changed tangent action `actD` on
`D = h^* C`, the zero sections `zeroD` and `zeroC'`, and the graded scaling maps `scaleC'`
and `scaleD`, and establish equivariance, zero evaluation, scaling linearity, orbit scaling,
and the deduction of the vertex-orbit pullback from the torsor pullback. -/
@[blueprint "normal_cone_action_and_scaling"]
theorem normalConeActionAndScaling {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} (h : U' ⟶ U)
    [IsClosedImmersion i] [IsClosedImmersion i']
    {W : FiniteLocallyFreeSheaf U} {W' Wq : FiniteLocallyFreeSheaf U'}
    {d : i.conormal.obj ⟶ W.obj} {d' : i'.conormal.obj ⟶ W'.obj}
    {f : (Scheme.Modules.pullback h).obj i.conormal.obj ⟶ i'.conormal.obj}
    {dq : (Scheme.Modules.pullback h).obj W.obj ⟶ W'.obj}
    {rq : W'.obj ⟶ Wq.obj}
    {j : yoneda.obj (Over.mk i.normalConeToBase) ⟶ LinearForms i.conormal.obj (UnitModule U)}
    {j' : yoneda.obj (Over.mk i'.normalConeToBase) ⟶ LinearForms i'.conormal.obj (UnitModule U')}
    {act : DualTotal W ⨯ Over.mk i.normalConeToBase ⟶ Over.mk i.normalConeToBase}
    {act' : DualTotal W' ⨯ Over.mk i'.normalConeToBase ⟶ Over.mk i'.normalConeToBase}
    {α : Over.mk i'.normalConeToBase ⟶ (Over.pullback h).obj (Over.mk i.normalConeToBase)}
    {κ : DualTotal Wq ⟶ DualTotal W'}
    {u : DualTotal W' ⟶ (Over.pullback h).obj (DualTotal W)}
    (hComm : f ≫ d' = (Scheme.Modules.pullback h).map d ≫ dq)
    (hAct : IsNormalConeTangentAction i
      (HodgeAtoms.normalConeAmbientGluingIso i) j W d act)
    (hAct' : IsNormalConeTangentAction i'
      (HodgeAtoms.normalConeAmbientGluingIso i') j' W' d' act')
    (hTanU : ∀ (T : Over U') (v : T ⟶ DualTotal W'),
      let T0 := (Over.map h).obj T
      (Scheme.Modules.pullbackComp T.hom h).hom.app W.obj ≫
        (totalSpaceDualHomEquiv W T0
          (((Over.mapPullbackAdj h).homEquiv T (DualTotal W)).symm (v ≫ u)) ≫
          (Scheme.Modules.pullbackObjUnitIso T0.hom).inv) ≫
        (Scheme.Modules.pullbackComp T.hom h).inv.app (UnitModule U) ≫
        (PB T).map (Scheme.Modules.pullbackObjUnitIso h).hom =
      (PB T).map dq ≫ totalSpaceDualHomEquiv W' T v ≫
        (Scheme.Modules.pullbackObjUnitIso T.hom).inv)
    (hTanK : ∀ (T : Over U') (k : T ⟶ DualTotal Wq),
      totalSpaceDualHomEquiv W' T (k ≫ κ) ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv =
      (PB T).map rq ≫ totalSpaceDualHomEquiv Wq T k ≫
        (Scheme.Modules.pullbackObjUnitIso T.hom).inv)
    (hEval : ∀ (T : Over U') (c : T ⟶ Over.mk i'.normalConeToBase),
      (Scheme.Modules.pullbackComp T.hom h).hom.app i.conormal.obj ≫
        (show (PB ((Over.map h).obj T)).obj i.conormal.obj ⟶
            (PB ((Over.map h).obj T)).obj (UnitModule U) from
          j.app (op ((Over.map h).obj T))
            (((Over.mapPullbackAdj h).homEquiv T (Over.mk i.normalConeToBase)).symm (c ≫ α))) ≫
        (Scheme.Modules.pullbackComp T.hom h).inv.app (UnitModule U) ≫
        (PB T).map (Scheme.Modules.pullbackObjUnitIso h).hom =
      (PB T).map f ≫
        (show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from j'.app (op T) c)) :
    let C := Over.mk i.normalConeToBase
    let C' := Over.mk i'.normalConeToBase
    let D := (Over.pullback h).obj C
    let K := DualTotal Wq
    let E' := DualTotal W'
    let E := (Over.pullback h).obj (DualTotal W)
    let one := Over.mk (𝟙 U')
    let pointToBase := fun (T : Over U') => (Over.mkIdTerminal (X := U')).from T
    let pointD := fun (T : Over U') => ((Over.mapPullbackAdj h).homEquiv T C).symm
    let pointE := fun (T : Over U') => ((Over.mapPullbackAdj h).homEquiv T (DualTotal W)).symm
    let transport := fun (T : Over U') (M : U.Modules)
        (x : (PB ((Over.map h).obj T)).obj M ⟶
          (PB ((Over.map h).obj T)).obj (UnitModule U)) =>
      (Scheme.Modules.pullbackComp T.hom h).hom.app M ≫ x ≫
        (Scheme.Modules.pullbackComp T.hom h).inv.app (UnitModule U) ≫
        (PB T).map (Scheme.Modules.pullbackObjUnitIso h).hom
    let eval := fun (T : Over U') (b : T ⟶ D) =>
      transport T i.conormal.obj (j.app (op ((Over.map h).obj T)) (pointD T b))
    let eval' := fun (T : Over U') (c : T ⟶ C') =>
      show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from j'.app (op T) c
    let linear := fun (T : Over U') (r : Γ(T.left, ⊤)) =>
      Scheme.Modules.globalSectionsSmul ((PB T).obj (UnitModule U')) r
    let linePt := fun (T : Over U') (r : Γ(T.left, ⊤)) =>
      (show T ⟶ Over.mk (𝔸(PUnit.{u + 1}; U') ↘ U') from
        Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{u + 1} => r))
          (AffineSpace.homOfVector_over _ _))
    ∃ (actD : E ⨯ D ⟶ D) (zeroD : one ⟶ D) (zeroC' : one ⟶ C')
      (scaleC' : Over.mk (𝔸(PUnit.{u + 1}; U') ↘ U') ⨯ C' ⟶ C')
      (scaleD : Over.mk (𝔸(PUnit.{u + 1}; U') ↘ U') ⨯ D ⟶ D),
      (∀ (T : Over U') (v : T ⟶ E) (c : T ⟶ D),
        pointD T (Act actD v c) = Act act (pointE T v) (pointD T c)) ∧
      (∀ (T : Over U') (v : T ⟶ E') (c : T ⟶ C'),
        Act act' v c ≫ α = Act actD (v ≫ u) (c ≫ α)) ∧
      eval one zeroD = 0 ∧
      eval' one zeroC' = 0 ∧
      (IsPullback (Act act' (Limits.prod.fst (X := K) (Y := C') ≫ κ) Limits.prod.snd)
          Limits.prod.snd α α →
        IsPullback (Act act' κ (pointToBase K ≫ zeroC')) (pointToBase K) α zeroD) ∧
      (∀ (T : Over U') (r : Γ(T.left, ⊤)) (c : T ⟶ C') (b : T ⟶ D),
        eval' T (Act scaleC' (linePt T r) c) = eval' T c ≫ linear T r ∧
        eval T (Act scaleD (linePt T r) b) = eval T b ≫ linear T r ∧
        Act scaleC' (linePt T r) c ≫ α = Act scaleD (linePt T r) (c ≫ α)) ∧
      (∀ (T : Over U') (r : Γ(T.left, ⊤)) (k : T ⟶ K),
        let orbit := Act act' κ (pointToBase K ≫ zeroC')
        let kScaled := (totalSpaceDualHomEquiv Wq T).symm
          (totalSpaceDualHomEquiv Wq T k ≫
            Scheme.Modules.globalSectionsSmul (UnitModule T.left) r)
        kScaled ≫ orbit = Act scaleC' (linePt T r) (k ≫ orbit)) := by
  intro C C' D K E' E one pointToBase pointD pointE transport eval eval' linear linePt
  obtain ⟨actD, hAL5⟩ := exists_actD h C W act
  have hAL7 := act_alpha_compat h hComm hAct hAct' hAL5 hTanU hEval
  obtain ⟨zeroD, zeroC', scaleC', scaleD, hAL13, hAL14, hAL16⟩ :=
    exists_zero_and_scaling h hAct hAct' hEval
  have hAL15 :
      IsPullback (Act act' (Limits.prod.fst (X := K) (Y := C') ≫ κ) Limits.prod.snd)
        Limits.prod.snd α α →
      IsPullback (Act act' κ (pointToBase K ≫ zeroC')) (pointToBase K) α zeroD :=
    fun hTorsor =>
      isPullback_zero_orbit_of_torsor h hAct.degreeOneEmbedding.injective hEval hTorsor hAL13 hAL14
  have hAL17 := orbit_scaling_law hAct' hTanK hAL14 (fun T r c => (hAL16 T r c (c ≫ α)).1)
  exact ⟨actD, zeroD, zeroC', scaleC', scaleD, hAL5, hAL7, hAL13, hAL14, hAL15, hAL16, hAL17⟩

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
