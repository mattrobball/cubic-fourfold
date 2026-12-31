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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.cone_scheme_map_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.change_base_derivation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map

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
/-- For a square of flat charts of `P` and `P'` over an affine smooth chart `V` of `S`, with `Q` affine,
the degree-zero map from `Ω_{P'/S}` to `Ω_{P'/P}` restricts to the map `Ω_{Q'/V} ⟶ Ω_{Q'/Q}` with
`d x ↦ d x`. -/
@[blueprint "cotangent_smooth_exact_chart_change_square"]
theorem chartChange_square
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S) {P P' V Q Q' : Scheme.{u}}
    {R B : CommRingCat.{u}} (eV : V ≅ Spec R) (eQ : Q ≅ Spec B)
    (p : SS P ⟶ S.toSchPseudofunctor) (p' : SS P' ⟶ S.toSchPseudofunctor)
    (v : SS V ⟶ S.toSchPseudofunctor)
    (q : P' ⟶ P) (r : Q ⟶ P) (r' : Q' ⟶ P') (w : Q' ⟶ Q) (s : Q ⟶ V)
    [hr' : Flat r'] (hid : r' ≫ 𝟙 P' = 𝟙 Q' ≫ r')
    (o : Iso (C := (SS P' ⟶ S.toSchPseudofunctor)) (schemeStackMap q ≫ p) p')
    (ι : Iso (C := (SS P' ⟶ SS P')) (schemeStackMap (𝟙 P')) (𝟙 (SS P')))
    (c : Iso (C := (SS Q ⟶ S.toSchPseudofunctor)) (schemeStackMap r ≫ p) (schemeStackMap s ≫ v))
    (ω : Iso (C := (SS Q' ⟶ SS P)) (schemeStackMap r' ≫ schemeStackMap q)
      (schemeStackMap w ≫ schemeStackMap r))
    (c' : Iso (C := (SS Q' ⟶ S.toSchPseudofunctor)) (schemeStackMap r' ≫ p')
      (schemeStackMap (w ≫ s) ≫ v))
    (hc' : c' = whiskerLeftIso _ o.symm ≪≫ (α_ _ _ p).symm ≪≫ whiskerRightIso ω p ≪≫ α_ _ _ p ≪≫
      whiskerLeftIso _ c ≪≫ (α_ _ _ v).symm ≪≫
        whiskerRightIso (eqToIso (C := (SS Q' ⟶ SS V)) (schemeStackMap_comp_eq w s)).symm v)
    (a : SmoothAtlas S.toSchPseudofunctor) (aP : SmoothAtlas (schemeStack P).toSchPseudofunctor)
    (aV : SmoothAtlas (schemeStack V).toSchPseudofunctor)
    (aQ : SmoothAtlas (schemeStack Q).toSchPseudofunctor)
    [locP' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P')))]
    [locQ' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q')))]
    (Ω' : P'.Modules) (Ωq : P'.Modules)
    (model' : uliftModulePresheaf.{u + 1} P'.ringCatSheaf.obj Ω'.val ≅
      schemeEtaleZariskiModulePresheaf P' ((H₀).obj
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (DM P') hS
          (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') (DM P') hS a) locP')))
    (modelq : uliftModulePresheaf.{u + 1} P'.ringCatSheaf.obj Ωq.val ≅
      schemeEtaleZariskiModulePresheaf P' ((H₀).obj
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack P)
          (schemeStackMap q) (DM P') (DM P).isAlgebraicStack
          (RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap q) (DM P')
            (DM P).isAlgebraicStack aP) locP'))) :
    letI : Q'.Over (Spec R) := ⟨(w ≫ s) ≫ eV.hom⟩
    letI : Q'.Over (Spec B) := ⟨w ≫ eQ.hom⟩
    let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') (DM P') hS a
    let Aq := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap q) (DM P')
      (DM P).isAlgebraicStack aP
    let AQ' := RelativeDmCotangentPresentation.ofSmoothAtlas
      (f := schemeStackMap (w ≫ s)) (DM Q') (DM V).isAlgebraicStack aV
    let Aw := RelativeDmCotangentPresentation.ofSmoothAtlas
      (f := schemeStackMap w) (DM Q') (DM Q).isAlgebraicStack aQ
    ∃ θ : (PB (𝟙 Q')).obj (Q'.relativeDifferentials R) ⟶ Q'.relativeDifferentials B,
      (∀ (U : Q'.Opens) (x : Γ(Q', U)),
        θ.app ((Opens.map (𝟙 Q' : Q' ⟶ Q').base).obj U)
            ((𝟙 Q' : Q' ⟶ Q').pullbackSections (Q'.relativeDifferentials R) U
              ((Q'.universalDerivation R).d x)) =
          (Q'.universalDerivation B).d ((𝟙 Q' : Q' ⟶ Q').app U x)) ∧
      ∀ (ψ : (PB (𝟙 P')).obj Ω' ⟶ Ωq) (e' : (PB r').obj Ω' ⟶ Q'.relativeDifferentials R)
        (e'' : (PB r').obj Ωq ⟶ Q'.relativeDifferentials B),
        @IsFlatDegreeZeroMap P' P' (𝟙 P') inferInstance locP' locP' (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (DM P') hS A' locP')
          (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack P) (schemeStackMap q) (DM P') (DM P).isAlgebraicStack Aq locP') Ω' Ωq model' modelq
          (@RelativeDmCotangentDescent (schemeStack P') S (schemeStack P') (schemeStack P)
            (DM P') (DM P') hS (DM P).isAlgebraicStack p' (schemeStackMap q)
            (schemeStackMap (𝟙 P')) p (whiskerRightIso ι p' ≪≫ λ_ p' ≪≫ o.symm)
            A' Aq locP' locP').val ψ →
        @IsFlatDegreeZeroMap P' Q' r' hr' locP' locQ' (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (DM P') hS A' locP')
          (@dmEtaleCotangentComplex (schemeStack Q') (schemeStack V) (schemeStackMap (w ≫ s)) (DM Q') (DM V) locQ') Ω'
          (Q'.relativeDifferentials R)
          model' (@ordinarySchemeDegreeZeroModel R Q' V eV (w ≫ s) locQ').exists.choose
          ((@RelativeDmCotangentDescent (schemeStack P') S (schemeStack Q') (schemeStack V)
              (DM P') (DM Q') hS (DM V).isAlgebraicStack p' (schemeStackMap (w ≫ s))
              (schemeStackMap r') v c' A' AQ' locP' locQ').val ≫
            (@dmCotangentPresentationIso (schemeStack Q') (schemeStack V) (DM Q') (DM V)
              (schemeStackMap (w ≫ s)) AQ' locQ').inv) e' →
        @IsFlatDegreeZeroMap P' Q' r' hr' locP' locQ' (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack P) (schemeStackMap q) (DM P') (DM P).isAlgebraicStack Aq locP')
          (@dmEtaleCotangentComplex (schemeStack Q') (schemeStack Q) (schemeStackMap w) (DM Q') (DM Q) locQ') Ωq
          (Q'.relativeDifferentials B)
          modelq (@ordinarySchemeDegreeZeroModel B Q' Q eQ w locQ').exists.choose
          ((@RelativeDmCotangentDescent (schemeStack P') (schemeStack P) (schemeStack Q')
              (schemeStack Q) (DM P') (DM Q') (DM P).isAlgebraicStack (DM Q).isAlgebraicStack
              (schemeStackMap q) (schemeStackMap w) (schemeStackMap r') (schemeStackMap r) ω
              Aq Aw locP' locQ').val ≫
            (@dmCotangentPresentationIso (schemeStack Q') (schemeStack Q) (DM Q') (DM Q)
              (schemeStackMap w) Aw locQ').inv) e'' →
        (Scheme.Modules.pullbackComp r' (𝟙 P')).inv.app Ω' ≫ (PB r').map ψ ≫ e'' =
          (Scheme.Modules.pullbackCongr hid).hom.app Ω' ≫
            (Scheme.Modules.pullbackComp (𝟙 Q') r').inv.app Ω' ≫ (PB (𝟙 Q')).map e' ≫ θ := by
  letI : Q'.Over (Spec R) := ⟨(w ≫ s) ≫ eV.hom⟩
  letI : Q'.Over (Spec B) := ⟨w ≫ eQ.hom⟩
  obtain ⟨_, _⟩ := flat_schemeModulePullback_exact (𝟙 Q')
  have hj : (show SS Q' ⟶ SS Q' from schemeStackMap (𝟙 Q')) = 𝟙 (SS Q') :=
    schemeStackMap_id_eq
  let cell : Iso (C := (SS Q' ⟶ SS V)) (schemeStackMap (𝟙 Q') ≫ schemeStackMap (w ≫ s))
      (schemeStackMap w ≫ schemeStackMap s) :=
    whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso hj) (schemeStackMap (w ≫ s)) ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (schemeStackMap (w ≫ s)) ≪≫
      eqToIso (C := (SS Q' ⟶ SS V)) (schemeStackMap_comp_eq w s)
  obtain ⟨ηZ, δ, hbase⟩ := @chartChangeDerivedMap_eq_baseChange Q' Q V w s (w ≫ s) aV aQ cell locQ'
  intro A' Aq AQ' Aw
  obtain ⟨θ, hθ, hd⟩ := @exists_differentialChange R B Q' V Q eV eQ (w ≫ s) w locQ' ηZ δ _ hbase _ _
  refine ⟨θ, hd, fun ψ e' e'' h₁ h₂ h₃ => ?_⟩
  have hpaste := chartChangePaste_compat (𝓑 := SchPseudofunctor.{u}) (p := p) (p' := p')
    (q := schemeStackMap q) (r := schemeStackMap r) (r' := schemeStackMap r') (w := schemeStackMap w)
    (s := schemeStackMap s) (v := v) (t := schemeStackMap (w ≫ s)) (i := schemeStackMap (𝟙 P'))
    (j := schemeStackMap (𝟙 Q')) o c ω (eqToIso (C := (SS Q' ⟶ SS V)) (schemeStackMap_comp_eq w s)) ι
    hj c' hc'
  have hμ := pastedChartMap_eq (X := schemeStack P') (S := S) (X₁ := schemeStack P')
    (S₁ := schemeStack P) (X₂ := schemeStack Q') (S₂ := schemeStack Q) (Y := schemeStack Q')
    (T := schemeStack V) (locX := locP') (locX₁ := locP') (locX₂ := locQ') (locY := locQ')
    (f := p') (f₁ := schemeStackMap q) (f₂ := schemeStackMap w) (k := schemeStackMap (w ≫ s))
    (DM P') (DM P') (DM Q') (DM Q') hS (DM P).isAlgebraicStack (DM Q)
    (DM V) (schemeStackMap (𝟙 P')) p (schemeStackMap r') (schemeStackMap r) (schemeStackMap r') v
    (schemeStackMap (𝟙 Q')) (schemeStackMap s)
    (whiskerRightIso (B := SchPseudofunctor.{u}) ι p' ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{u}) p' ≪≫ o.symm) ω c' cell
    (whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap r') ι ≪≫
      Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (schemeStackMap r') ≪≫
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (schemeStackMap r')).symm ≪≫
      whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso hj).symm (schemeStackMap r'))
    c
    hpaste
    (eqToIso (C := (SS Q' ⟶ SS P')) (schemeStackMap_comp_eq r' (𝟙 P')))
    (eqToIso (C := (SS Q' ⟶ SS P'))
      ((congrArg schemeStackMap hid).trans (schemeStackMap_comp_eq (𝟙 Q') r')))
    (Iso.ext (schemeStack_twoCell_eq _ _ _ _ _)) A' Aq AQ' Aw
  exact square_of_flatDegreeZeroMaps (𝟙 P') r' r' (𝟙 Q') hid _ Ω' model' _ Ωq modelq _ _
    (@ordinarySchemeDegreeZeroModel R Q' V eV (w ≫ s) locQ').exists.choose _ _
    (@ordinarySchemeDegreeZeroModel B Q' Q eQ w locQ').exists.choose _ _ _ _ ψ e'' e' θ
    h₁ h₂ h₃ (fun U x => hθ U x) hμ

end HodgeAtoms.Stack
