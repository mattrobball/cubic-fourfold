module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.chart_short_exact

public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TopologicalSpace TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "SS" X:arg => StackInGroupoids.toSchPseudofunctor (schemeStack X)
local notation "SmallRing" X:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X))
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
local notation "DM" X:arg => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
local notation "PB" f:arg => Scheme.Modules.pullback f


set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The same with the 2-cell of the second comparison and the proof that `P` is algebraic given
by variables, so that the caller may write them in its own form: every point of `P'` has a flat chart `r' : Q' ⟶ P'` through it on which the pullback of the
degree-zero relative cotangent sequence of `P' ⟶ P ⟶ S` is short exact. -/
@[blueprint "cotangent_smooth_exact_on_chart_of_cell"]
theorem exists_chart_shortExact_of_cell
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S) {P P' : Scheme.{0}}
    (p : SS P ⟶ S.toSchPseudofunctor) (p' : SS P' ⟶ S.toSchPseudofunctor) (q : P' ⟶ P) [Smooth q]
    (o : Iso (C := (SS P' ⟶ S.toSchPseudofunctor)) (schemeStackMap q ≫ p) p')
    (ι : Iso (C := (SS P' ⟶ SS P')) (schemeStackMap (𝟙 P')) (𝟙 (SS P')))
    (hA : IsAlgebraicStack (schemeStack P))
    {κ : Iso (C := (SS P' ⟶ S.toSchPseudofunctor)) (schemeStackMap (𝟙 P') ≫ p')
      (schemeStackMap q ≫ p)}
    (a : SmoothAtlas S.toSchPseudofunctor) (aP : SmoothAtlas (schemeStack P).toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))]
    [locP' : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P')))]
    (Ω : P.Modules) (Ω' : P'.Modules) (Ωq : P'.Modules)
    (model : uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P ((H₀).obj
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p (DM P) hS
          (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) (DM P) hS a) locP)))
    (model' : uliftModulePresheaf.{1} P'.ringCatSheaf.obj Ω'.val ≅
      schemeEtaleZariskiModulePresheaf P' ((H₀).obj
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (DM P') hS
          (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') (DM P') hS a) locP')))
    (modelq : uliftModulePresheaf.{1} P'.ringCatSheaf.obj Ωq.val ≅
      schemeEtaleZariskiModulePresheaf P' ((H₀).obj
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack P)
          (schemeStackMap q) (DM P') hA
          (RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap q) (DM P')
            hA aP) locP')))
    (φ : (PB q).obj Ω ⟶ Ω') (ψ : (PB (𝟙 P')).obj Ω' ⟶ Ωq)
    (hφ : @IsFlatDegreeZeroMap P P' q inferInstance locP locP'
      (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p (DM P) hS
        (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) (DM P) hS a) locP)
      (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (DM P') hS
        (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') (DM P') hS a) locP')
      Ω Ω' model model'
      (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack P') S
        (DM P) (DM P') hS hS p p' (schemeStackMap q) (𝟙 S.toSchPseudofunctor)
        (o ≪≫ (ρ_ p').symm)
        (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) (DM P) hS a)
        (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') (DM P') hS a) locP locP').val φ)
    (hψ : @IsFlatDegreeZeroMap P' P' (𝟙 P') inferInstance locP' locP'
      (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (DM P') hS
        (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') (DM P') hS a) locP')
      (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack P)
        (schemeStackMap q) (DM P') hA
        (RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap q) (DM P')
          hA aP) locP')
      Ω' Ωq model' modelq
      (@RelativeDmCotangentDescent (schemeStack P') S (schemeStack P') (schemeStack P)
        (DM P') (DM P') hS hA p' (schemeStackMap q)
        (schemeStackMap (𝟙 P')) p κ
        (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') (DM P') hS a)
        (RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap q) (DM P')
          hA aP) locP' locP').val ψ)
    (hκ : κ = whiskerRightIso ι p' ≪≫ λ_ p' ≪≫ o.symm) (y : P') :
    ∃ (Q' : Scheme.{0}) (r' : Q' ⟶ P') (_ : Flat r') (z : Q'), r' z = y ∧
      ∃ w : (PB r').map φ ≫ (PB r').map ((Scheme.Modules.pullbackId P').inv.app Ω' ≫ ψ) = 0,
        (ShortComplex.mk _ _ w).ShortExact := by
  subst hκ
  have e : hA = (DM P).isAlgebraicStack := rfl
  subst e
  exact exists_chart_shortExact hS p p' q o ι a aP Ω Ω' Ωq model model' modelq φ ψ hφ hψ y

end HodgeAtoms.Stack
