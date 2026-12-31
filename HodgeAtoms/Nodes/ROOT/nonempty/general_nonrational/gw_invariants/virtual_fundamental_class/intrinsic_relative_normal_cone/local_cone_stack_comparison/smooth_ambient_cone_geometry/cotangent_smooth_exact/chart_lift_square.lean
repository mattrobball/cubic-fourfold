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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.square_of_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.chosen_sections_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.pasted_chart_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.flat_zero_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.paste_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_difference_comparison_squares.lift_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_difference_comparison_squares.cotangent_lift_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell

public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TopologicalSpace TauCeti.AlgebraicGeometry.Spaces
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

attribute [local irreducible] HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism inducedEtaleRingedToposMorphism

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- For a square of flat charts of `P` and `P'` over an affine smooth chart `V` of `S`, the degree-zero
map along `q : P' ⟶ P` restricts to the cotangent map of the map of charts. -/
@[blueprint "cotangent_smooth_exact_chart_lift_square"]
theorem chartLift_square
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S) {P P' V Q Q' : Scheme.{u}}
    {R : CommRingCat.{u}} (eV : V ≅ Spec R)
    (p : SS P ⟶ S.toSchPseudofunctor) (p' : SS P' ⟶ S.toSchPseudofunctor)
    (v : SS V ⟶ S.toSchPseudofunctor)
    (q : P' ⟶ P) (r : Q ⟶ P) (r' : Q' ⟶ P') (w : Q' ⟶ Q) (s : Q ⟶ V)
    [hq : Flat q] [hr : Flat r] [hr' : Flat r'] [Flat w] (hsq : r' ≫ q = w ≫ r)
    (o : Iso (C := (SS P' ⟶ S.toSchPseudofunctor)) (schemeStackMap q ≫ p) p')
    (c : Iso (C := (SS Q ⟶ S.toSchPseudofunctor)) (schemeStackMap r ≫ p) (schemeStackMap s ≫ v))
    (ω : Iso (C := (SS Q' ⟶ SS P)) (schemeStackMap r' ≫ schemeStackMap q)
      (schemeStackMap w ≫ schemeStackMap r))
    (c' : Iso (C := (SS Q' ⟶ S.toSchPseudofunctor)) (schemeStackMap r' ≫ p')
      (schemeStackMap (w ≫ s) ≫ v))
    (hc' : c' = whiskerLeftIso _ o.symm ≪≫ (α_ _ _ p).symm ≪≫ whiskerRightIso ω p ≪≫ α_ _ _ p ≪≫
      whiskerLeftIso _ c ≪≫ (α_ _ _ v).symm ≪≫
        whiskerRightIso (eqToIso (C := (SS Q' ⟶ SS V)) (schemeStackMap_comp_eq w s)).symm v)
    (a : SmoothAtlas S.toSchPseudofunctor) (aV aV' : SmoothAtlas (schemeStack V).toSchPseudofunctor)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    [locP' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P')))]
    [locQ : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q)))]
    [locQ' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q')))]
    (Ω : P.Modules) (Ω' : P'.Modules)
    (model : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P ((H₀).obj
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p (DM P) hS
          (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) (DM P) hS a) locP)))
    (model' : uliftModulePresheaf.{u + 1} P'.ringCatSheaf.obj Ω'.val ≅
      schemeEtaleZariskiModulePresheaf P' ((H₀).obj
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (DM P') hS
          (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') (DM P') hS a) locP'))) :
    letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
    letI : Q'.Over (Spec R) := ⟨(w ≫ s) ≫ eV.hom⟩
    letI : w.IsOver (Spec R) := ⟨(Category.assoc w s eV.hom).symm⟩
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) (DM P) hS a
    let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') (DM P') hS a
    let AQ := RelativeDmCotangentPresentation.ofSmoothAtlas
      (f := schemeStackMap s) (DM Q) (DM V).isAlgebraicStack aV
    let AQ' := RelativeDmCotangentPresentation.ofSmoothAtlas
      (f := schemeStackMap (w ≫ s)) (DM Q') (DM V).isAlgebraicStack aV'
    ∀ (φ : (PB q).obj Ω ⟶ Ω') (e : (PB r).obj Ω ⟶ Q.relativeDifferentials R)
      (e' : (PB r').obj Ω' ⟶ Q'.relativeDifferentials R),
      @IsFlatDegreeZeroMap P P' q hq locP locP' (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p (DM P) hS A locP) (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (DM P') hS A' locP') Ω Ω'
        model model' (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack P') S
          (DM P) (DM P') hS hS p p' (schemeStackMap q) (𝟙 S.toSchPseudofunctor)
          (o ≪≫ (ρ_ p').symm) A A' locP locP').val φ →
      @IsFlatDegreeZeroMap P Q r hr locP locQ (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p (DM P) hS A locP)
        (@dmEtaleCotangentComplex (schemeStack Q) (schemeStack V) (schemeStackMap s) (DM Q) (DM V) locQ) Ω (Q.relativeDifferentials R)
        model (@ordinarySchemeDegreeZeroModel R Q V eV s locQ).exists.choose
        ((@RelativeDmCotangentDescent (schemeStack P) S (schemeStack Q) (schemeStack V)
            (DM P) (DM Q) hS (DM V).isAlgebraicStack p (schemeStackMap s) (schemeStackMap r) v c
            A AQ locP locQ).val ≫
          (@dmCotangentPresentationIso (schemeStack Q) (schemeStack V) (DM Q) (DM V)
            (schemeStackMap s) AQ locQ).inv) e →
      @IsFlatDegreeZeroMap P' Q' r' hr' locP' locQ' (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (DM P') hS A' locP')
        (@dmEtaleCotangentComplex (schemeStack Q') (schemeStack V) (schemeStackMap (w ≫ s)) (DM Q') (DM V) locQ') Ω'
        (Q'.relativeDifferentials R)
        model' (@ordinarySchemeDegreeZeroModel R Q' V eV (w ≫ s) locQ').exists.choose
        ((@RelativeDmCotangentDescent (schemeStack P') S (schemeStack Q') (schemeStack V)
            (DM P') (DM Q') hS (DM V).isAlgebraicStack p' (schemeStackMap (w ≫ s))
            (schemeStackMap r') v c' A' AQ' locP' locQ').val ≫
          (@dmCotangentPresentationIso (schemeStack Q') (schemeStack V) (DM Q') (DM V)
            (schemeStackMap (w ≫ s)) AQ' locQ').inv) e' →
      (Scheme.Modules.pullbackComp r' q).inv.app Ω ≫ (PB r').map φ ≫ e' =
        (Scheme.Modules.pullbackCongr hsq).hom.app Ω ≫
          (Scheme.Modules.pullbackComp w r).inv.app Ω ≫ (PB w).map e ≫ cotangentMap R w := by
  letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
  letI : Q'.Over (Spec R) := ⟨(w ≫ s) ≫ eV.hom⟩
  letI : w.IsOver (Spec R) := ⟨(Category.assoc w s eV.hom).symm⟩
  obtain ⟨ηZ, δ, hbase⟩ := @chartLiftDerivedMap_eq_baseChange V Q Q' s w aV aV' locQ locQ'
  intro A A' AQ AQ' φ e e' h₁ h₂ h₃
  have hpaste := chartLiftPaste_compat (𝓑 := SchPseudofunctor.{u}) o c ω (eqToIso (C := (SS Q' ⟶ SS V)) (schemeStackMap_comp_eq w s)) c' hc'
  have hsym : (eqToIso (C := (SS Q' ⟶ SS V)) (schemeStackMap_comp_eq w s)).symm =
      eqToIso (C := (SS Q' ⟶ SS V)) (schemeStackMap_comp_eq w s).symm :=
    Iso.ext ((Iso.symm_hom _).trans ((eqToIso.inv _).trans (eqToIso.hom _).symm))
  rw [hsym] at hpaste
  have hμ := pastedChartMap_eq (X := schemeStack P) (S := S) (X₁ := schemeStack P') (S₁ := S)
    (X₂ := schemeStack Q') (S₂ := schemeStack V) (Y := schemeStack Q) (T := schemeStack V)
    (locX := locP) (locX₁ := locP') (locX₂ := locQ') (locY := locQ)
    (f := p) (f₁ := p') (f₂ := schemeStackMap (w ≫ s)) (k := schemeStackMap s)
    (DM P) (DM P') (DM Q') (DM Q) hS hS (DM V) (DM V)
    (schemeStackMap q) (𝟙 S.toSchPseudofunctor) (schemeStackMap r') v (schemeStackMap r) v
    (schemeStackMap w) (𝟙 (SS V)) (o ≪≫ (ρ_ p').symm) c' c
    (eqToIso (C := (SS Q' ⟶ SS V)) (schemeStackMap_comp_eq w s).symm ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (schemeStackMap (w ≫ s))).symm)
    ω (ρ_ v ≪≫ (λ_ v).symm)
    hpaste
    (eqToIso (C := (SS Q' ⟶ SS P)) (schemeStackMap_comp_eq r' q))
    (eqToIso (C := (SS Q' ⟶ SS P))
      ((congrArg schemeStackMap hsq).trans (schemeStackMap_comp_eq w r)))
    (Iso.ext (schemeStack_twoCell_eq _ _ _ _ _)) A A' AQ AQ'
  exact square_of_flatDegreeZeroMaps q r' r w hsq _ Ω model _ Ω' model' _ _
    (@ordinarySchemeDegreeZeroModel R Q V eV s locQ).exists.choose _ _
    (@ordinarySchemeDegreeZeroModel R Q' V eV (w ≫ s) locQ').exists.choose _ _ _ _ φ e' e
    (cotangentMap R w) h₁ h₂ h₃
    (fun U x => cotangentMap_sections_of_baseChange eV s w _ hbase U x) hμ

end HodgeAtoms.Stack
