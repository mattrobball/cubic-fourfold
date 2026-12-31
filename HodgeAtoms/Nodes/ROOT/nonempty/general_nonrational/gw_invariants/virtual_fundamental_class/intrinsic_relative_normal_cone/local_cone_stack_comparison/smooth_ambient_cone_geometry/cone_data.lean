module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.tangent_action_on_normal_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing
public import Mathlib.AlgebraicGeometry.AffineSpace
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.InternalHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.vector_bundle_dual_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_functorial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_action_and_scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_laws.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

local notation "Total" F:arg =>
  Functor.obj (MorphismProperty.Over.forget _ _ _) (Functor.obj (totalSpaceScheme _) F)
local notation "DualTotal" W:arg => Total (FiniteLocallyFreeSheaf.dual W)
local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O
local notation "Act" m:arg v:arg c:arg => Limits.prod.lift v c ≫ m
set_option quotPrecheck false in
local notation "RelativeLine" X:arg => Over.mk (𝔸(PUnit.{1}; X) ↘ X)
local notation "GradedChart" j:arg =>
  Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered (Scheme.Hom.ker j))

/-- The cone part of the smooth ambient comparison, with no stack data: from the two
tangent actions, the conormal square and the short exact restricted cotangent sequence, the
base-changed action, the graded map, the dual maps, zero sections and scalings with their laws.
The torsor law is an input (`htor`) and the result is handed to `kont`. -/
theorem coneData {Z : Prop} {U U' P P' : Scheme.{0}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {q : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale h] [Smooth q]
    (eq : i' ≫ q = h ≫ i)
    (W : FiniteLocallyFreeSheaf U) (W' Wq : FiniteLocallyFreeSheaf U')
    (d : (Scheme.Hom.conormal i).obj ⟶ W.obj) (d' : (Scheme.Hom.conormal i').obj ⟶ W'.obj)
    (dq : (Scheme.Modules.pullback h).obj W.obj ⟶ W'.obj) (rq : W'.obj ⟶ Wq.obj)
    (j : yoneda.obj (Over.mk i.normalConeToBase) ⟶
      LinearForms (Scheme.Hom.conormal i).obj (UnitModule U))
    (j' : yoneda.obj (Over.mk i'.normalConeToBase) ⟶
      LinearForms (Scheme.Hom.conormal i').obj (UnitModule U'))
    (act : DualTotal W ⨯ Over.mk i.normalConeToBase ⟶ Over.mk i.normalConeToBase)
    (act' : DualTotal W' ⨯ Over.mk i'.normalConeToBase ⟶ Over.mk i'.normalConeToBase)
    (hAL1 : conormalSquareMap eq ≫ d' = (Scheme.Modules.pullback h).map d ≫ dq)
    (hw : dq ≫ rq = 0) (hSE : (ShortComplex.mk dq rq hw).ShortExact)
    (hAct : IsNormalConeTangentAction i
      (HodgeAtoms.normalConeAmbientGluingIso i) j W d act)
    (hAct' : IsNormalConeTangentAction i'
      (HodgeAtoms.normalConeAmbientGluingIso i') j' W' d' act') :
    let C := Over.mk i.normalConeToBase
    let C' := Over.mk i'.normalConeToBase
    let D := (Over.pullback h).obj C
    let K := DualTotal Wq
    let E' := DualTotal W'
    let E := (Over.pullback h).obj (DualTotal W)
    let baseChange := Over.mapPullbackAdj h
    let pointD := fun (T : Over U') => (baseChange.homEquiv T C).symm
    let pointE := fun (T : Over U') => (baseChange.homEquiv T (DualTotal W)).symm
    let one := Over.mk (𝟙 U')
    let pointToBase := fun (T : Over U') => (Over.mkIdTerminal (X := U')).from T
    let transport := fun (T : Over U') (M : U.Modules)
        (x : (PB ((Over.map h).obj T)).obj M ⟶
          (PB ((Over.map h).obj T)).obj (UnitModule U)) =>
      (Scheme.Modules.pullbackComp T.hom h).hom.app M ≫ x ≫
        (Scheme.Modules.pullbackComp T.hom h).inv.app (UnitModule U) ≫
        (PB T).map (Scheme.Modules.pullbackObjUnitIso h).hom
    let eval := fun (T : Over U') (b : T ⟶ D) =>
      transport T (Scheme.Hom.conormal i).obj (j.app (op ((Over.map h).obj T)) (pointD T b))
    let eval' := fun (T : Over U') (c : T ⟶ C') =>
      show (PB T).obj (Scheme.Hom.conormal i').obj ⟶ (PB T).obj (UnitModule U') from
        j'.app (op T) c
    let tangent := fun (T : Over U') (v : T ⟶ E) =>
      let T0 := (Over.map h).obj T
      transport T W.obj (totalSpaceDualHomEquiv W T0 (pointE T v) ≫
        (Scheme.Modules.pullbackObjUnitIso T0.hom).inv)
    let tangent' := fun (T : Over U') (v : T ⟶ E') =>
      totalSpaceDualHomEquiv W' T v ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv
    let relativeTangent := fun (T : Over U') (v : T ⟶ K) =>
      totalSpaceDualHomEquiv Wq T v ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv
    let linear := fun (T : Over U') (r : Γ(T.left, ⊤)) =>
      Scheme.Modules.globalSectionsSmul ((PB T).obj (UnitModule U')) r
    let linePt := fun (T : Over U') (r : Γ(T.left, ⊤)) =>
      (show T ⟶ RelativeLine U' from
        Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
          (AffineSpace.homOfVector_over _ _))
    ∀ (htor : ∀ (actD : E ⨯ D ⟶ D) (α : C' ⟶ D) (κ : K ⟶ E') (u : E' ⟶ E) (zeroE : one ⟶ E),
      (∀ (O : P.affineOpens) (O' : P'.affineOpens)
        (le : O'.1 ≤ q ⁻¹ᵁ O.1),
        let φ := (q.app O.1 ≫ P'.presheaf.map (homOfLE le).op).hom
        ∃ hφ : i.ker.ideal O ≤ (i'.ker.ideal O').comap φ,
        ∀ (T : Scheme.{0}) (c : T ⟶ C'.left)
          (χ : T ⟶ Spec (CommRingCat.of (i'.ker.ideal O').AssociatedGraded)),
          c ≫ (HodgeAtoms.normalConeAmbientGluingIso i').hom.left ≫
            pullback.fst (GradedChart i').toBase i' = χ ≫ (GradedChart i').cover.f O' →
          c ≫ α.left ≫ pullback.fst C.hom h ≫
            (HodgeAtoms.normalConeAmbientGluingIso i).hom.left ≫
            pullback.fst (GradedChart i).toBase i =
            χ ≫ Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map φ hφ)) ≫
              (GradedChart i).cover.f O) →
      (∀ (T : Over U') (v : T ⟶ E) (c : T ⟶ D),
        pointD T (Act actD v c) = Act act (pointE T v) (pointD T c)) →
      (∀ (T : Over U') (k : T ⟶ K),
        tangent' T (k ≫ κ) = (PB T).map rq ≫ relativeTangent T k) →
      (∀ (T : Over U') (v : T ⟶ E') (c : T ⟶ C'),
        Act act' v c ≫ α = Act actD (v ≫ u) (c ≫ α)) →
      totalSpaceDualHomEquiv W ((Over.map h).obj one) (pointE one zeroE) = 0 →
      IsPullback κ (pointToBase K) u zeroE →
      IsPullback
        (Act act' (Limits.prod.fst (X := K) (Y := C') ≫ κ) Limits.prod.snd)
        Limits.prod.snd α α)
      (kont :
    ∀
      (actD : E ⨯ D ⟶ D) (α : C' ⟶ D)
      (κ : K ⟶ E') (u : E' ⟶ E)
      (zeroE : one ⟶ E) (zeroD : one ⟶ D) (zeroC' : one ⟶ C')
      (scaleC' : RelativeLine U' ⨯ C' ⟶ C')
      (scaleD : RelativeLine U' ⨯ D ⟶ D),
    ∀ (actionLaws :
      conormalSquareMap eq ≫ d' = (Scheme.Modules.pullback h).map d ≫ dq ∧
      IsNormalConeTangentAction i (HodgeAtoms.normalConeAmbientGluingIso i) j W d act ∧
      IsNormalConeTangentAction i' (HodgeAtoms.normalConeAmbientGluingIso i') j' W' d' act' ∧
      (∀ (O : P.affineOpens) (O' : P'.affineOpens)
        (le : O'.1 ≤ q ⁻¹ᵁ O.1),
        let φ := (q.app O.1 ≫ P'.presheaf.map (homOfLE le).op).hom
        ∃ hφ : i.ker.ideal O ≤ (i'.ker.ideal O').comap φ,
        ∀ (T : Scheme.{0}) (c : T ⟶ C'.left)
          (χ : T ⟶ Spec (CommRingCat.of (i'.ker.ideal O').AssociatedGraded)),
          c ≫ (HodgeAtoms.normalConeAmbientGluingIso i').hom.left ≫
            pullback.fst (GradedChart i').toBase i' = χ ≫ (GradedChart i').cover.f O' →
          c ≫ α.left ≫ pullback.fst C.hom h ≫
            (HodgeAtoms.normalConeAmbientGluingIso i).hom.left ≫
            pullback.fst (GradedChart i).toBase i =
            χ ≫ Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map φ hφ)) ≫
              (GradedChart i).cover.f O) ∧
      (∀ (T : Over U') (v : T ⟶ E) (c : T ⟶ D),
        pointD T (Act actD v c) = Act act (pointE T v) (pointD T c)) ∧
      (∀ (T : Over U') (v : T ⟶ E') (k : T ⟶ K) (c : T ⟶ C'),
        tangent T (v ≫ u) = (PB T).map dq ≫ tangent' T v ∧
        tangent' T (k ≫ κ) = (PB T).map rq ≫ relativeTangent T k ∧
        eval T (c ≫ α) = (PB T).map (conormalSquareMap eq) ≫ eval' T c) ∧
      (∀ (T : Over U') (v : T ⟶ E') (c : T ⟶ C'),
        Act act' v c ≫ α = Act actD (v ≫ u) (c ≫ α)) ∧
      Smooth u.left ∧ Surjective u.left ∧
      totalSpaceDualHomEquiv W ((Over.map h).obj one) (pointE one zeroE) = 0 ∧
      IsPullback κ (pointToBase K) u zeroE ∧
      Smooth α.left ∧ Surjective α.left ∧
      IsPullback
        (Act act' (Limits.prod.fst (X := K) (Y := C') ≫ κ) Limits.prod.snd)
        Limits.prod.snd α α ∧
      eval one zeroD = 0 ∧
      eval' one zeroC' = 0 ∧
      IsPullback (Act act' κ (pointToBase K ≫ zeroC')) (pointToBase K) α zeroD ∧
      (∀ (T : Over U') (r : Γ(T.left, ⊤)) (c : T ⟶ C') (b : T ⟶ D),
        eval' T (Act scaleC' (linePt T r) c) =
          eval' T c ≫ linear T r ∧
        eval T (Act scaleD (linePt T r) b) =
          eval T b ≫ linear T r ∧
        Act scaleC' (linePt T r) c ≫ α = Act scaleD (linePt T r) (c ≫ α)) ∧
      (∀ (T : Over U') (r : Γ(T.left, ⊤)) (k : T ⟶ K),
        let orbit := Act act' κ (pointToBase K ≫ zeroC')
        let kScaled := (totalSpaceDualHomEquiv Wq T).symm
          (totalSpaceDualHomEquiv Wq T k ≫
            Scheme.Modules.globalSectionsSmul (UnitModule T.left) r)
        kScaled ≫ orbit = Act scaleC' (linePt T r) (k ≫ orbit))),
        Z
      ), Z := by
  intro C C' D K E' E baseChange pointD pointE one pointToBase transport eval eval' tangent tangent'
    relativeTangent linear linePt htor kont
  obtain ⟨κ, u, zeroE, hAL6_12, hSmoothU, hSurjU, hAL9, hAL10⟩ :=
    vectorBundleDualExact h W W' Wq dq rq hw hSE
  obtain ⟨α, hAL4, hAL6_3, hSmoothA, hSurjA⟩ :=
    normalConeFunctorialMap eq hAct.degreeOneEmbedding hAct'.degreeOneEmbedding
  obtain ⟨actD, zeroD, zeroC', scaleC', scaleD, hAL5, hAL7, hAL13, hAL14, hAL15, hAL16, hAL17⟩ :=
    normalConeActionAndScaling h hAL1 hAct hAct'
      (fun T v => (hAL6_12 T v ((totalSpaceDualHomEquiv Wq T).symm 0)).1)
      (fun T k => (hAL6_12 T (k ≫ κ) k).2)
      hAL6_3
  have htorsor := htor actD α κ u zeroE hAL4 hAL5 (fun T k => (hAL6_12 T (k ≫ κ) k).2) hAL7 hAL9 hAL10
  exact kont actD α κ u zeroE zeroD zeroC' scaleC' scaleD
    ⟨hAL1, hAct, hAct', hAL4, hAL5,
      fun T v k c => ⟨(hAL6_12 T v k).1, (hAL6_12 T v k).2, hAL6_3 T c⟩,
      hAL7, hSmoothU, hSurjU, hAL9, hAL10, hSmoothA, hSurjA, htorsor,
      hAL13, hAL14, hAL15 htorsor, hAL16, hAL17⟩

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
