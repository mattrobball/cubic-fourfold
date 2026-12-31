module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_flat_cartesian_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_scheme_cotangent_degree_zero

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open MonoidalCategory

namespace HodgeAtoms.Stack

local notation "Total" F:arg =>
  Functor.obj (MorphismProperty.Over.forget _ _ _) (Functor.obj (totalSpaceScheme _) F)

/-- Transport of the tangent translation action along a flat cartesian square: if both
cones carry actions satisfying the laws, the degree-one maps are the canonical ones, and
the differentials are compatible along the square, then pulling the second action back
along the flat comparison of cones is the first action at the transported point. Both
sides have the same degree-one value, by the flat cartesian degree-one specification and
the differential square, and the degree-one map is injective on points. -/
theorem normalConeTangentTransport
    {U P U' P' : Scheme.{0}} {i : U ⟶ P} {i' : U' ⟶ P'} {g : U' ⟶ U} {r : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Flat r] (sq : IsPullback i' g r i)
    {W : FiniteLocallyFreeSheaf U} {W' : FiniteLocallyFreeSheaf U'}
    {d : i.conormal.obj ⟶ W.obj} {d' : i'.conormal.obj ⟶ W'.obj}
    (β : (Scheme.Modules.pullback g).obj W.obj ≅ W'.obj)
    (hsquare : (Scheme.Modules.pullback g).map d ≫ β.hom = conormalCartesianMap sq ≫ d')
    (q : (Over.map g).obj (Over.mk i'.normalConeToBase) ⟶
      Over.mk i.normalConeToBase)
    (hq : ∀ (T : Over U') (c : T ⟶ Over.mk i'.normalConeToBase),
      let T₀ := (Over.map g).obj T
      let c₀ := (Over.map g).map c ≫ q
      let z : (Scheme.Modules.pullback T₀.hom).obj i.conormal.obj ⟶
          (Scheme.Modules.pullback T₀.hom).obj (𝟙_ (Scheme.Modules U)) :=
        relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T₀
            (c₀ ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) ≫
          (Scheme.Modules.pullbackObjUnitIso T₀.hom).inv
      let z' : (Scheme.Modules.pullback T.hom).obj i'.conormal.obj ⟶
          (Scheme.Modules.pullback T.hom).obj (𝟙_ (Scheme.Modules U')) :=
        relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal T
            (c ≫ (MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver) ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv
      z ≫ (Scheme.Modules.pullbackComp T.hom g).inv.app (𝟙_ (Scheme.Modules U)) ≫
          (Scheme.Modules.pullback T.hom).map (Scheme.Modules.pullbackObjUnitIso g).hom =
        (Scheme.Modules.pullbackComp T.hom g).inv.app i.conormal.obj ≫
          (Scheme.Modules.pullback T.hom).map (conormalCartesianMap sq) ≫ z')
    {degreeOne : yoneda.obj (Over.mk i.normalConeToBase) ⟶
      Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁)
        i.conormal.obj (𝟙_ (Scheme.Modules U))}
    {act : Total (FiniteLocallyFreeSheaf.dual W) ⨯ (Over.mk i.normalConeToBase) ⟶
      (Over.mk i.normalConeToBase)}
    {degreeOne' : yoneda.obj (Over.mk i'.normalConeToBase) ⟶
      Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁)
        i'.conormal.obj (𝟙_ (Scheme.Modules U'))}
    {act' : Total (FiniteLocallyFreeSheaf.dual W') ⨯ (Over.mk i'.normalConeToBase) ⟶
      (Over.mk i'.normalConeToBase)}
    (hinjective : ∀ (T : Over U), Function.Injective (degreeOne.app (op T)))
    (hinjective' : ∀ (T : Over U'), Function.Injective (degreeOne'.app (op T)))
    (htranslation : ∀ (T : Over U)
      (v : T ⟶ Total (FiniteLocallyFreeSheaf.dual W))
      (c : T ⟶ (Over.mk i.normalConeToBase)),
      (show (Scheme.Modules.pullback T.hom).obj i.conormal.obj ⟶
        (Scheme.Modules.pullback T.hom).obj (𝟙_ (Scheme.Modules U)) from
        degreeOne.app (op T) (prod.lift v c ≫ act)) =
        ((Scheme.Modules.pullback T.hom).map d ≫ totalSpaceDualHomEquiv W T v ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv) +
        (show (Scheme.Modules.pullback T.hom).obj i.conormal.obj ⟶
          (Scheme.Modules.pullback T.hom).obj (𝟙_ (Scheme.Modules U)) from
          degreeOne.app (op T) c))
    (htranslation' : ∀ (T : Over U')
      (v : T ⟶ Total (FiniteLocallyFreeSheaf.dual W'))
      (c : T ⟶ (Over.mk i'.normalConeToBase)),
      (show (Scheme.Modules.pullback T.hom).obj i'.conormal.obj ⟶
        (Scheme.Modules.pullback T.hom).obj (𝟙_ (Scheme.Modules U')) from
        degreeOne'.app (op T) (prod.lift v c ≫ act')) =
        ((Scheme.Modules.pullback T.hom).map d' ≫ totalSpaceDualHomEquiv W' T v ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv) +
        (show (Scheme.Modules.pullback T.hom).obj i'.conormal.obj ⟶
          (Scheme.Modules.pullback T.hom).obj (𝟙_ (Scheme.Modules U')) from
          degreeOne'.app (op T) c))
    (hj : ∀ (T : Over U) (c : T ⟶ (Over.mk i.normalConeToBase)),
      degreeOne.app (op T) c =
        relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T
          (c ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv)
    (hj' : ∀ (T : Over U') (c : T ⟶ (Over.mk i'.normalConeToBase)),
      degreeOne'.app (op T) c =
        relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal T
          (c ≫ (MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver) ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv) :
    ∀ (T : Over U') (v' : T ⟶ Total (FiniteLocallyFreeSheaf.dual W'))
      (c' : T ⟶ (Over.mk i'.normalConeToBase)),
      let T₀ := (Over.map g).obj T
      let v₀ := (totalSpaceDualHomEquiv W T₀).symm
        ((Scheme.Modules.pullbackComp T.hom g).inv.app W.obj ≫
          (Scheme.Modules.pullback T.hom).map β.hom ≫
          totalSpaceDualHomEquiv W' T v')
      let c₀ := (Over.map g).map c' ≫ q
      (Over.map g).map (prod.lift v' c' ≫ act') ≫ q =
        prod.lift v₀ c₀ ≫ act := by
  intro T v' c' T0 v0 c0
  have hδ0 : ∀ (v : T0 ⟶ Total (FiniteLocallyFreeSheaf.dual W))
      (c : T0 ⟶ (Over.mk i.normalConeToBase)),
      (show (Scheme.Modules.pullback T0.hom).obj i.conormal.obj ⟶
        (Scheme.Modules.pullback T0.hom).obj (𝟙_ (Scheme.Modules U)) from
        degreeOne.app (op T0) (prod.lift v c ≫ act)) =
        ((Scheme.Modules.pullback T0.hom).map d ≫
          totalSpaceDualHomEquiv W T0 v ≫
          (Scheme.Modules.pullbackObjUnitIso T0.hom).inv) +
        (show (Scheme.Modules.pullback T0.hom).obj i.conormal.obj ⟶
          (Scheme.Modules.pullback T0.hom).obj (𝟙_ (Scheme.Modules U)) from
          degreeOne.app (op T0) c) := by
    intro v c
    exact htranslation T0 v c
  have hδ' : (show (Scheme.Modules.pullback T.hom).obj i'.conormal.obj ⟶
        (Scheme.Modules.pullback T.hom).obj (𝟙_ (Scheme.Modules U')) from
        degreeOne'.app (op T) (prod.lift v' c' ≫ act')) =
      ((Scheme.Modules.pullback T.hom).map d' ≫
        totalSpaceDualHomEquiv W' T v' ≫
        (Scheme.Modules.pullbackObjUnitIso T.hom).inv) +
      (show (Scheme.Modules.pullback T.hom).obj i'.conormal.obj ⟶
        (Scheme.Modules.pullback T.hom).obj (𝟙_ (Scheme.Modules U')) from
        degreeOne'.app (op T) c') := by
    exact htranslation' T v' c'
  have hspecAct : (relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T0
        (((Over.map g).map (prod.lift v' c' ≫ act') ≫
          q) ≫
          (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) ≫
        (Scheme.Modules.pullbackObjUnitIso T0.hom).inv) ≫
        ((Scheme.Modules.pullbackComp T.hom g).inv.app (𝟙_ (Scheme.Modules U)) ≫
          (Scheme.Modules.pullback T.hom).map (Scheme.Modules.pullbackObjUnitIso g).hom) =
      (Scheme.Modules.pullbackComp T.hom g).inv.app i.conormal.obj ≫
        (Scheme.Modules.pullback T.hom).map (conormalCartesianMap sq) ≫
        relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal T
          ((prod.lift v' c' ≫ act') ≫
            (MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver) ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv :=
    hq T (prod.lift v' c' ≫ act')
  have hspecC : (relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T0
        (c0 ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) ≫
        (Scheme.Modules.pullbackObjUnitIso T0.hom).inv) ≫
        ((Scheme.Modules.pullbackComp T.hom g).inv.app (𝟙_ (Scheme.Modules U)) ≫
          (Scheme.Modules.pullback T.hom).map (Scheme.Modules.pullbackObjUnitIso g).hom) =
      (Scheme.Modules.pullbackComp T.hom g).inv.app i.conormal.obj ≫
        (Scheme.Modules.pullback T.hom).map (conormalCartesianMap sq) ≫
        relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal T
          (c' ≫ (MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver) ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv :=
    hq T c'
  rw [← hj' T (prod.lift v' c' ≫ act')] at hspecAct
  rw [← hj' T c'] at hspecC
  rw [← hj T0 ((Over.map g).map (prod.lift v' c' ≫ act') ≫
    q)] at hspecAct
  rw [← hj T0 c0] at hspecC
  have hu : (Scheme.Modules.pullbackObjUnitIso T0.hom).inv ≫
        (Scheme.Modules.pullbackComp T.hom g).inv.app (𝟙_ (Scheme.Modules U)) ≫
        (Scheme.Modules.pullback T.hom).map (Scheme.Modules.pullbackObjUnitIso g).hom =
      (Scheme.Modules.pullbackObjUnitIso T.hom).inv :=
    (Iso.inv_comp_eq _).2 ((Iso.eq_comp_inv _).2
      ((Category.assoc _ _ _).trans (Scheme.Modules.pullbackObjUnitIso_comp T.hom g)))
  have hv0 : totalSpaceDualHomEquiv W T0 v0 =
      (Scheme.Modules.pullbackComp T.hom g).inv.app W.obj ≫
        (Scheme.Modules.pullback T.hom).map β.hom ≫
        totalSpaceDualHomEquiv W' T v' :=
    Equiv.apply_symm_apply _ _
  have hδτ : ((Scheme.Modules.pullback T0.hom).map d ≫
        totalSpaceDualHomEquiv W T0 v0 ≫
        (Scheme.Modules.pullbackObjUnitIso T0.hom).inv) ≫
        ((Scheme.Modules.pullbackComp T.hom g).inv.app (𝟙_ (Scheme.Modules U)) ≫
          (Scheme.Modules.pullback T.hom).map (Scheme.Modules.pullbackObjUnitIso g).hom) =
      (Scheme.Modules.pullbackComp T.hom g).inv.app i.conormal.obj ≫
        (Scheme.Modules.pullback T.hom).map (conormalCartesianMap sq) ≫
        ((Scheme.Modules.pullback T.hom).map d' ≫
          totalSpaceDualHomEquiv W' T v' ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv) := by
    have hnat : (Scheme.Modules.pullback T0.hom).map d ≫
          (Scheme.Modules.pullbackComp T.hom g).inv.app W.obj =
        (Scheme.Modules.pullbackComp T.hom g).inv.app i.conormal.obj ≫
          (Scheme.Modules.pullback T.hom).map ((Scheme.Modules.pullback g).map d) :=
      (Scheme.Modules.pullbackComp T.hom g).inv.naturality d
    rw [hv0]
    simp only [← Category.assoc]
    rw [hnat]
    simp only [Category.assoc]
    rw [← Category.assoc ((Scheme.Modules.pullback T.hom).map ((Scheme.Modules.pullback g).map d))
        ((Scheme.Modules.pullback T.hom).map β.hom),
      ← (Scheme.Modules.pullback T.hom).map_comp, hsquare]
    rw [(Scheme.Modules.pullback T.hom).map_comp (conormalCartesianMap sq) d']
    simp only [Category.assoc]
    rw [hu]
  apply hinjective T0
  refine (cancel_mono ((Scheme.Modules.pullbackComp T.hom g).inv.app
    (𝟙_ (Scheme.Modules U)) ≫
    (Scheme.Modules.pullback T.hom).map
      (Scheme.Modules.pullbackObjUnitIso g).hom)).mp ?_
  refine hspecAct.trans ((congrArg (fun z =>
      (Scheme.Modules.pullbackComp T.hom g).inv.app i.conormal.obj ≫
        (Scheme.Modules.pullback T.hom).map (conormalCartesianMap sq) ≫ z) hδ').trans ?_)
  refine Eq.trans ?_ (congrArg (fun z => z ≫
      ((Scheme.Modules.pullbackComp T.hom g).inv.app (𝟙_ (Scheme.Modules U)) ≫
        (Scheme.Modules.pullback T.hom).map
          (Scheme.Modules.pullbackObjUnitIso g).hom)) (hδ0 v0 c0)).symm
  dsimp only
  erw [Preadditive.comp_add, Preadditive.comp_add, Preadditive.add_comp]
  congr 1
  · exact hδτ.symm
  · exact hspecC.symm

