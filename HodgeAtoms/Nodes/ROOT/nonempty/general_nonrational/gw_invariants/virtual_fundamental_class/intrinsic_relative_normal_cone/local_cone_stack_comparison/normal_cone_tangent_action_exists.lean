module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_differential_on_smooth_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_conormal_differential
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_chart_law
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_of_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_points_exist

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "Total" F:arg =>
  Functor.obj (MorphismProperty.Over.forget _ _ _) (Functor.obj (totalSpaceScheme _) F)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

/-- Existence of the tangent translation action for a conormal differential obtained from
the relative cotangent complex of a smooth representable morphism. -/
theorem normalConeTangentActionExists
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {P U : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (smooth : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp : IsRepresentableWith (fun _ _ _ => True) p)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))]
    (i : U ⟶ P) [IsClosedImmersion i] (Ω : P.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree U ((Scheme.Modules.pullback i).obj Ω))
    (d : i.conormal.obj ⟶ (Scheme.Modules.pullback i).obj Ω)
    (hchart : ∀ (R : CommRingCat.{0}) (V : Scheme.{0}) (eV : V ≅ Spec R)
      (v : StackInGroupoids.Hom (schemeStack V) S)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) v)
      (Q : Scheme.{0}) [IsAffine Q]
      (chart : StackInGroupoids.Hom (schemeStack Q) (twoFibreProductStack p v))
      (_ : IsRepresentableWith (HoldsViaSome @Etale) chart)
      (r : Q ⟶ P) (s : Q ⟶ V)
      (er : chart ≫ (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p v) ≅ schemeStackMap r)
      (es : chart ≫ (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p v) ≅ schemeStackMap s),
      let j := pullback.fst r i
      let g := pullback.snd r i
      let sq := IsPullback.of_hasPullback r i
      letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
      let D := Q.relativeDifferentials R
      let d' := (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R) j)).choose
      ∃ (hr : Flat r) (e : (Scheme.Modules.pullback r).obj Ω ≅ D),
        (Scheme.Modules.pullback g).map d ≫
          (Scheme.Modules.pullbackComp g i).hom.app Ω ≫
          (Scheme.Modules.pullbackCongr sq.w.symm).hom.app Ω ≫
          (Scheme.Modules.pullbackComp j r).inv.app Ω ≫
          (Scheme.Modules.pullback j).map e.hom =
        conormalCartesianMap sq ≫ d') :
    ∃ degreeOne : yoneda.obj (Over.mk i.normalConeToBase) ⟶
        LinearForms i.conormal.obj (UnitModule U),
      ∃ act : Total (FiniteLocallyFreeSheaf.dual
          ⟨(Scheme.Modules.pullback i).obj Ω, hV⟩) ⨯ (Over.mk i.normalConeToBase) ⟶
          (Over.mk i.normalConeToBase),
        (∀ (T : Over U) (c : T ⟶ (Over.mk i.normalConeToBase)),
          degreeOne.app (op T) c =
            relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T
              (c ≫ (MorphismProperty.Over.forget _ _ U).map
                i.normalConeToNormalSheafOver) ≫
              (Scheme.Modules.pullbackObjUnitIso T.hom).inv) ∧
        (∀ (T : Over U), Function.Injective (degreeOne.app (op T))) ∧
        (∀ (T : Over U) (v : T ⟶ Total
              (FiniteLocallyFreeSheaf.dual
                ⟨(Scheme.Modules.pullback i).obj Ω, hV⟩))
            (c : T ⟶ (Over.mk i.normalConeToBase)),
          (show (Scheme.Modules.pullback T.hom).obj i.conormal.obj ⟶
            (Scheme.Modules.pullback T.hom).obj (UnitModule U) from
            degreeOne.app (op T) (prod.lift v c ≫ act)) =
            ((Scheme.Modules.pullback T.hom).map d ≫
              totalSpaceDualHomEquiv ⟨(Scheme.Modules.pullback i).obj Ω, hV⟩ T v ≫
              (Scheme.Modules.pullbackObjUnitIso T.hom).inv) +
            (show (Scheme.Modules.pullback T.hom).obj i.conormal.obj ⟶
              (Scheme.Modules.pullback T.hom).obj (UnitModule U) from
              degreeOne.app (op T) c)) ∧
        IsNormalConeTangentAction i (HodgeAtoms.normalConeAmbientGluingIso i) degreeOne
          ⟨(Scheme.Modules.pullback i).obj Ω, hV⟩ d act := by
  obtain ⟨act, htr, hlaws⟩ := normalConeTangentActionOfPoints i
    (HodgeAtoms.normalConeAmbientGluingIso i)
    ⟨(Scheme.Modules.pullback i).obj Ω, hV⟩ d (isNormalConeDegreeOneEmbedding_canonical i)
    (normalConeTangentPointsExist hS p smooth hp a i Ω hV d hchart)
  exact ⟨normalConeCanonicalDegreeOne i, act,
    fun T c => normalConeCanonicalDegreeOne_app i T c,
    fun T => normalConeCanonicalDegreeOne_injective i T, htr, hlaws⟩

end HodgeAtoms.Stack
