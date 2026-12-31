module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_m_iso.cotangent_descent_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.flat_zero_iso

public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "SS" X:arg => StackInGroupoids.toSchPseudofunctor (schemeStack X)
local notation "SmallRing" X:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X))
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
local notation "DM" X:arg => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
local notation "PB" f:arg => Scheme.Modules.pullback f

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- On an étale chart `Q` of `P ×_S V`, for `V` affine and smooth over `S`, the pullback of a module
model of the degree-zero relative cotangent object of `P` over `S` is the sheaf of relative
differentials of `Q` over `V`, by the degree-zero map of the descended cotangent comparison. -/
@[blueprint "cotangent_smooth_exact_chart_module_iso"]
theorem exists_chartModuleIso
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S) {P V Q : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack P) S) (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    (Ω : P.Modules)
    (model : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P ((H₀).obj
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p (DM P) hS
          (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) (DM P) hS a) locP)))
    {R : CommRingCat.{u}} (eV : V ≅ Spec R) (v : StackInGroupoids.Hom (schemeStack V) S)
    (hv : IsRepresentableWith (HoldsViaSome @Smooth) v)
    (x : StackInGroupoids.Hom (schemeStack Q) (twoFibreProductStack p v))
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x) (r : Q ⟶ P) (s : Q ⟶ V) [hr : Flat r]
    (er : Iso (C := (SS Q ⟶ SS P)) (x ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v)
      (schemeStackMap r))
    (es : Iso (C := (SS Q ⟶ SS V)) (x ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v)
      (schemeStackMap s))
    (aV : SmoothAtlas (schemeStack V).toSchPseudofunctor)
    [locQ : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q)))]
    (c : Iso (C := (SS Q ⟶ S.toSchPseudofunctor)) (schemeStackMap r ≫ p) (schemeStackMap s ≫ v))
    (hc : @chartSquareCell (SS Q) (twoFibreProductStack p v).toSchPseudofunctor (SS P) (SS V)
      S.toSchPseudofunctor x (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v) p v (schemeStackMap r) (schemeStackMap s)
      (twoFibreProductComm.{u, u + 1} p v) er es = c) :
    letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) (DM P) hS a
    let AQ := RelativeDmCotangentPresentation.ofSmoothAtlas
      (f := schemeStackMap s) (DM Q) (DM V).isAlgebraicStack aV
    ∃ e : (PB r).obj Ω ≅ Q.relativeDifferentials R,
      @IsFlatDegreeZeroMap P Q r hr locP locQ (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p (DM P) hS A locP)
        (@dmEtaleCotangentComplex (schemeStack Q) (schemeStack V) (schemeStackMap s) (DM Q) (DM V) locQ) Ω (Q.relativeDifferentials R)
        model (@ordinarySchemeDegreeZeroModel R Q V eV s locQ).exists.choose
        ((@RelativeDmCotangentDescent (schemeStack P) S (schemeStack Q) (schemeStack V)
            (DM P) (DM Q) hS (DM V).isAlgebraicStack p (schemeStackMap s) (schemeStackMap r) v c
            A AQ locP locQ).val ≫
          (@dmCotangentPresentationIso (schemeStack Q) (schemeStack V) (DM Q) (DM V)
            (schemeStackMap s) AQ locQ).inv) e.hom := by
  subst hc
  let : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
  intro A AQ
  have hDesc := @smoothChartCotangentDescentIsIso S hS P p (DM P) A locP V v hv Q locQ x hx r s er es AQ
  exact exists_iso_isFlatDegreeZeroMap r hr
    (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p (DM P) hS A locP)
    (@dmEtaleCotangentComplex (schemeStack Q) (schemeStack V) (schemeStackMap s) (DM Q) (DM V) locQ)
    (@RelativeDmCotangentPresentation.cotangentObject (schemeStack Q) (schemeStack V)
      (schemeStackMap s) (DM Q) (DM V).isAlgebraicStack AQ locQ)
    Ω (Q.relativeDifferentials R) model
    (@ordinarySchemeDegreeZeroModel R Q V eV s locQ).exists.choose
    (@relativeDmCotangent_cohomology_isQuasicoherent (schemeStack P) S p A (DM P) hS locP 0)
    (@relativeDmCotangent_cohomology_isQuasicoherent (schemeStack Q) (schemeStack V)
      (schemeStackMap s) AQ (DM Q) (DM V).isAlgebraicStack locQ 0)
    _ hDesc
    (@dmCotangentPresentationIso (schemeStack Q) (schemeStack V) (DM Q) (DM V)
      (schemeStackMap s) AQ locQ)

end HodgeAtoms.Stack
