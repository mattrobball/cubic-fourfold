module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_conormal_law

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

/-- The chart-compatibility law characterizing a conormal differential into a Zariski
degree-zero relative cotangent model on smooth charts of an algebraic stack. -/
@[blueprint "is_smooth_chart_conormal_differential"]
structure IsSmoothChartConormalDifferential
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {P U : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    (i : U ⟶ P) [IsClosedImmersion i] (Ω : P.Modules)
    (model : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P ((DerivedCategory.homologyFunctor _ 0).obj
        ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).cotangentObject hP hS)))
    (d : i.conormal.obj ⟶ (Scheme.Modules.pullback i).obj Ω) : Prop where
  chart_compatible :
    ∀ (R : CommRingCat.{u}) (V : Scheme.{u}) (eV : V ≅ Spec R)
      (v : StackInGroupoids.Hom (schemeStack V) S)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) v)
      (Q : Scheme.{u}) [IsAffine Q]
      (chart : StackInGroupoids.Hom (schemeStack Q) (twoFibreProductStack p v))
      (_ : IsRepresentableWith (HoldsViaSome @Etale) chart)
      (r : Q ⟶ P) (s : Q ⟶ V)
      (er : chart ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v) ≅ schemeStackMap r)
      (es : chart ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v) ≅ schemeStackMap s),
      letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
      ∃ (e : (Scheme.Modules.pullback r).obj Ω ≅ Q.relativeDifferentials R)
        (aV : SmoothAtlas (schemeStack V).toSchPseudofunctor),
        IsSmoothChartConormalLaw hS p hP a i Ω model d R V eV v Q chart r s er es aV e

end HodgeAtoms.Stack
