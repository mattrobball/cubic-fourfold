module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_flat_cartesian_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_flat_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_transport

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry
open scoped Bicategory AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open MonoidalCategory

namespace HodgeAtoms.Stack

local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "Total" F:arg =>
  Functor.obj (MorphismProperty.Over.forget _ _ _) (Functor.obj (totalSpaceScheme _) F)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

/-- Along a flat cartesian square with compatible differentials, a tangent action on the
normal cone of the target gives a tangent action on the normal cone of the source, and the
two actions agree under the comparison of cones. -/
theorem normalConeTangentActionCompare
    {U P Q Z : Scheme.{0}} {i : U ⟶ P} {r : Q ⟶ P} {g : Z ⟶ U} {j : Z ⟶ Q}
    [IsClosedImmersion i] [IsClosedImmersion j] [Flat r] (sq : IsPullback j g r i)
    {Ω : P.Modules} {D : Q.Modules} (e : (Scheme.Modules.pullback r).obj Ω ≅ D)
    {d : i.conormal.obj ⟶ (Scheme.Modules.pullback i).obj Ω}
    (d' : j.conormal.obj ⟶ (Scheme.Modules.pullback j).obj D)
    (hV : Scheme.Modules.isFiniteLocallyFree U ((Scheme.Modules.pullback i).obj Ω))
    (hD : Scheme.Modules.isFiniteLocallyFree Q D)
    (hsquare : (Scheme.Modules.pullback g).map d ≫
        (Scheme.Modules.pullbackComp g i).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr sq.w.symm).hom.app Ω ≫
        (Scheme.Modules.pullbackComp j r).inv.app Ω ≫
        (Scheme.Modules.pullback j).map e.hom =
      conormalCartesianMap sq ≫ d')
    {act : Total (FiniteLocallyFreeSheaf.dual
          ⟨(Scheme.Modules.pullback i).obj Ω, hV⟩) ⨯ (Over.mk i.normalConeToBase) ⟶
        (Over.mk i.normalConeToBase)}
    {degreeOne : yoneda.obj (Over.mk i.normalConeToBase) ⟶
      LinearForms i.conormal.obj (UnitModule U)}
    (hlaws : IsNormalConeTangentAction i (HodgeAtoms.normalConeAmbientGluingIso i) degreeOne
      ⟨(Scheme.Modules.pullback i).obj Ω, hV⟩ d act)
    (hcan : ∀ (T : Over U) (c : T ⟶ Over.mk i.normalConeToBase),
      degreeOne.app (op T) c =
        relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T
          (c ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv)
    (hinjective : ∀ (T : Over U), Function.Injective (degreeOne.app (op T)))
    (htranslation : ∀ (T : Over U)
      (v : T ⟶ Total (FiniteLocallyFreeSheaf.dual ⟨(Scheme.Modules.pullback i).obj Ω, hV⟩))
      (c : T ⟶ (Over.mk i.normalConeToBase)),
      (show (Scheme.Modules.pullback T.hom).obj i.conormal.obj ⟶
        (Scheme.Modules.pullback T.hom).obj (UnitModule U) from
        degreeOne.app (op T) (prod.lift v c ≫ act)) =
        ((Scheme.Modules.pullback T.hom).map d ≫
          totalSpaceDualHomEquiv ⟨(Scheme.Modules.pullback i).obj Ω, hV⟩ T v ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv) +
        (show (Scheme.Modules.pullback T.hom).obj i.conormal.obj ⟶
          (Scheme.Modules.pullback T.hom).obj (UnitModule U) from
          degreeOne.app (op T) c)) :
    let V' := (Scheme.Modules.pullback j).obj D
    let β : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback i).obj Ω) ≅ V' :=
      (Scheme.Modules.pullbackComp g i).app Ω ≪≫
        (Scheme.Modules.pullbackCongr sq.w.symm).app Ω ≪≫
        ((Scheme.Modules.pullbackComp j r).app Ω).symm ≪≫
        (Scheme.Modules.pullback j).mapIso e
    let qC := (normalConeFlatCartesianComparison sq).2.choose
    IsIso (conormalCartesianMap sq) ∧
    (Scheme.Modules.pullback g).map d ≫ β.hom = conormalCartesianMap sq ≫ d' ∧
    ∃ hV' : Scheme.Modules.isFiniteLocallyFree Z V',
      let W' : FiniteLocallyFreeSheaf Z := ⟨V', hV'⟩
      ∃ act' : Total (FiniteLocallyFreeSheaf.dual W') ⨯ (Over.mk j.normalConeToBase) ⟶
          (Over.mk j.normalConeToBase),
      ∃ degreeOne',
        IsNormalConeTangentAction j
          (HodgeAtoms.normalConeAmbientGluingIso j) degreeOne' W' d' act' ∧
        ∀ (T : Over Z) (v' : T ⟶ Total (FiniteLocallyFreeSheaf.dual W'))
          (c' : T ⟶ (Over.mk j.normalConeToBase)),
          let T₀ := (Over.map g).obj T
          let v₀ := (totalSpaceDualHomEquiv
              ⟨(Scheme.Modules.pullback i).obj Ω, hV⟩ T₀).symm
            ((Scheme.Modules.pullbackComp T.hom g).inv.app
                ((Scheme.Modules.pullback i).obj Ω) ≫
              (Scheme.Modules.pullback T.hom).map β.hom ≫
              totalSpaceDualHomEquiv W' T v')
          let c₀ := (Over.map g).map c' ≫ qC
          (Over.map g).map (prod.lift v' c' ≫ act') ≫ qC = prod.lift v₀ c₀ ≫ act := by
  intro V' β qC
  have hsq : (Scheme.Modules.pullback g).map d ≫ β.hom = conormalCartesianMap sq ≫ d' :=
    hsquare
  have hV' : Scheme.Modules.isFiniteLocallyFree Z V' := by
    have h := ((FiniteLocallyFreeSheaf.pullback j).obj ⟨D, hD⟩).2
    rwa [FiniteLocallyFreeSheaf.pullback_obj_obj] at h
  refine ⟨(normalConeFlatCartesianComparison sq).1, hsq, hV', ?_⟩
  intro W'
  obtain ⟨degreeOne', act', hcan', hinjective', htranslation', hlaws'⟩ :=
    normalConeTangentActionFlatBaseChange (sq := sq)
      (W := ⟨(Scheme.Modules.pullback i).obj Ω, hV⟩) (W' := W')
      (d := d) (d' := d') β hsq hlaws hcan
  refine ⟨act', degreeOne', hlaws', ?_⟩
  intro T v' c'
  exact normalConeTangentTransport (sq := sq)
    (W := ⟨(Scheme.Modules.pullback i).obj Ω, hV⟩) (W' := W') (d := d) (d' := d')
    (β := β) (hsquare := hsq) (q := (normalConeFlatCartesianComparison sq).2.choose)
    (hq := (normalConeFlatCartesianComparison sq).2.choose_spec.2)
    (degreeOne := degreeOne) (act := act)
    (degreeOne' := degreeOne') (act' := act')
    hinjective hinjective' htranslation htranslation' hcan hcan' T v' c'

end HodgeAtoms.Stack
