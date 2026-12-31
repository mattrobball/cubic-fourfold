module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_flat_cartesian_comparison
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Basic
public import TauCeti.AlgebraicGeometry.NormalCone.Pullback

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- For an arbitrary pullback square of closed immersions of schemes (with no flatness
assumption on the base map), the canonical normal-cone comparison map
`normalConeToPullback` followed by the projection to the normal cone of the original immersion
has the required linear-form comparison with `conormalCartesianMap`: its linear form on the
conormal sheaf equals the pullback of the conormal comparison followed by the linear form on
the base-changed normal cone. -/
theorem exists_normalCone_pullback_linearForm
    {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {g : U' ⟶ U} {r : P' ⟶ P}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i']
    (sq : IsPullback i' g r i) :
    ∃ p : (Over.map g).obj (Over.mk i'.normalConeToBase) ⟶ Over.mk i.normalConeToBase,
      p.left = Scheme.Hom.normalConeToPullback sq ≫ pullback.fst _ _ ∧
      relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal
          ((Over.map g).obj (Over.mk i'.normalConeToBase))
          (p ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) =
        (Scheme.Modules.pullbackComp i'.normalConeToBase g).inv.app i.conormal.obj ≫
          (Scheme.Modules.pullback i'.normalConeToBase).map (conormalCartesianMap sq) ≫
            relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal
              (Over.mk i'.normalConeToBase)
              ((MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver) := by
  let C' : Over U' := Over.mk i'.normalConeToBase
  let C : Over U := Over.mk i.normalConeToBase
  let L : C'.left ⟶ C.left := Scheme.Hom.normalConeToPullback sq ≫ pullback.fst _ _
  have hw : L ≫ C.hom = ((Over.map g).obj C').hom := by
    change (Scheme.Hom.normalConeToPullback sq ≫ pullback.fst i.normalConeToBase g) ≫
      i.normalConeToBase = i'.normalConeToBase ≫ g
    calc (Scheme.Hom.normalConeToPullback sq ≫ pullback.fst i.normalConeToBase g) ≫
          i.normalConeToBase
        = Scheme.Hom.normalConeToPullback sq ≫
            (pullback.fst i.normalConeToBase g ≫ i.normalConeToBase) :=
          Category.assoc _ _ _
      _ = Scheme.Hom.normalConeToPullback sq ≫
            (pullback.snd i.normalConeToBase g ≫ g) := by rw [pullback.condition]
      _ = (Scheme.Hom.normalConeToPullback sq ≫
            pullback.snd i.normalConeToBase g) ≫ g := (Category.assoc _ _ _).symm
      _ = i'.normalConeToBase ≫ g := by rw [Scheme.Hom.normalConeToPullback_snd]
  let p : (Over.map g).obj C' ⟶ C := Over.homMk L hw
  refine ⟨p, rfl, ?_⟩
  have hmapid : (Over.map g).map (𝟙 C') = 𝟙 ((Over.map g).obj C') := by
    ext
    simp
  have hc := normalConeNativeCartesianCompatibility sq p rfl C' (𝟙 C')
  simp only [hmapid, Category.id_comp] at hc
  let T₀ : Over U := (Over.map g).obj C'
  let hp : relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T₀
      (p ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) =
      (Scheme.Modules.pullbackComp C'.hom g).inv.app i.conormal.obj ≫
        (Scheme.Modules.pullback C'.hom).map (conormalCartesianMap sq) ≫
          relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal C'
            ((MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver) := by
    have hc' : relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T₀
        (p ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) ≫
          (Scheme.Modules.pullbackObjUnitIso T₀.hom).inv ≫
          (Scheme.Modules.pullbackComp C'.hom g).inv.app (𝟙_ U.Modules) ≫
          (Scheme.Modules.pullback C'.hom).map
            (Scheme.Modules.pullbackObjUnitIso g).hom =
        (Scheme.Modules.pullbackComp C'.hom g).inv.app i.conormal.obj ≫
          (Scheme.Modules.pullback C'.hom).map (conormalCartesianMap sq) ≫
            relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal C'
              ((MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver) ≫
              (Scheme.Modules.pullbackObjUnitIso C'.hom).inv := by
      have hrel : relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal C'
          (𝟙 C' ≫ (MorphismProperty.Over.forget _ _ U').map
            i'.normalConeToNormalSheafOver) =
          relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal C'
            ((MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver) :=
        congrArg (relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal C')
          (Category.id_comp ((MorphismProperty.Over.forget _ _ U').map
            i'.normalConeToNormalSheafOver))
      simpa only [T₀, p, Category.assoc, hrel] using hc
    have hu : (Scheme.Modules.pullbackObjUnitIso T₀.hom).inv ≫
        (Scheme.Modules.pullbackComp C'.hom g).inv.app (𝟙_ U.Modules) ≫
          (Scheme.Modules.pullback C'.hom).map (Scheme.Modules.pullbackObjUnitIso g).hom =
        (Scheme.Modules.pullbackObjUnitIso C'.hom).inv :=
      (Iso.inv_comp_eq _).2 ((Iso.eq_comp_inv _).2
        ((Category.assoc _ _ _).trans (Scheme.Modules.pullbackObjUnitIso_comp C'.hom g)))
    refine (cancel_mono (Scheme.Modules.pullbackObjUnitIso C'.hom).inv).1 ?_
    refine (congrArg (_ ≫ ·) hu).symm.trans ((Category.assoc _ _ _).symm.trans
      ((hc'.trans ?_)))
    exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
  exact hp

end HodgeAtoms.Stack

