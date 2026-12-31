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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.chart_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.chart_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.chart_module_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.chart_lift_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.chart_change_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.chart_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.transport_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.extract_tangent_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell
import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.AlgebraicGeometry.PullbackCarrier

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


/-- The canonical isomorphism from a sheaf of modules to its pullback along the identity sends a
section to its pullback. -/
private theorem pullbackId_inv_app_section {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
    (m : Γ(M, U)) :
    ((Scheme.Modules.pullbackId X).inv.app M).app U m =
      (𝟙 X : X ⟶ X).pullbackSections M U m := by
  have h := congrArg (((Scheme.Modules.pullbackId X).inv.app M).app U)
    (Scheme.Hom.pullbackSections_id (M := M) (U := U) m)
  refine h.symm.trans ?_
  exact congrArg (fun k => k.app U ((𝟙 X : X ⟶ X).pullbackSections M U m))
    ((Scheme.Modules.pullbackId X).hom_inv_id_app M)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Every point of `P'` has a flat chart `r' : Q' ⟶ P'` through it on which the pullback of the
degree-zero relative cotangent sequence of `P' ⟶ P ⟶ S` is short exact. -/
@[blueprint "cotangent_smooth_exact_on_chart"]
theorem exists_chart_shortExact
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S) {P P' : Scheme.{0}}
    (p : SS P ⟶ S.toSchPseudofunctor) (p' : SS P' ⟶ S.toSchPseudofunctor) (q : P' ⟶ P) [Smooth q]
    (o : Iso (C := (SS P' ⟶ S.toSchPseudofunctor)) (schemeStackMap q ≫ p) p')
    (ι : Iso (C := (SS P' ⟶ SS P')) (schemeStackMap (𝟙 P')) (𝟙 (SS P')))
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
          (schemeStackMap q) (DM P') (DM P).isAlgebraicStack
          (RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap q) (DM P')
            (DM P).isAlgebraicStack aP) locP')))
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
        (schemeStackMap q) (DM P') (DM P).isAlgebraicStack
        (RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap q) (DM P')
          (DM P).isAlgebraicStack aP) locP')
      Ω' Ωq model' modelq
      (@RelativeDmCotangentDescent (schemeStack P') S (schemeStack P') (schemeStack P)
        (DM P') (DM P') hS (DM P).isAlgebraicStack p' (schemeStackMap q)
        (schemeStackMap (𝟙 P')) p (whiskerRightIso ι p' ≪≫ λ_ p' ≪≫ o.symm)
        (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') (DM P') hS a)
        (RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap q) (DM P')
          (DM P).isAlgebraicStack aP) locP' locP').val ψ)
    (y : P') :
    ∃ (Q' : Scheme.{0}) (r' : Q' ⟶ P') (_ : Flat r') (z : Q'), r' z = y ∧
      ∃ w : (PB r').map φ ≫ (PB r').map ((Scheme.Modules.pullbackId P').inv.app Ω' ≫ ψ) = 0,
        (ShortComplex.mk _ _ w).ShortExact := by
  obtain ⟨R, V, eV, v, hv, Q, hQ, x, hx, r, s, er, es, z, hr, hz⟩ :=
    exists_affineChart_through hS p a (q y)
  obtain ⟨t, ht₁, ht₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := r) y z hz.symm
  obtain ⟨U, hU, htU, -⟩ := exists_isAffineOpen_mem_and_subset (x := t) (U := ⊤) trivial
  let r' : U.toScheme ⟶ P' := U.ι ≫ pullback.fst q r
  let w : U.toScheme ⟶ Q := U.ι ≫ pullback.snd q r
  have hsq : r' ≫ q = w ≫ r := by
    simp only [r', w, Category.assoc, pullback.condition]
  have hid : r' ≫ 𝟙 P' = 𝟙 U.toScheme ≫ r' := (Category.comp_id r').trans (Category.id_comp r').symm
  let B : CommRingCat.{0} := Γ(Q, ⊤)
  let eQ : Q ≅ Spec B := Q.isoSpec
  let c : Iso (C := (SS Q ⟶ S.toSchPseudofunctor)) (schemeStackMap r ≫ p) (schemeStackMap s ≫ v) :=
    whiskerRightIso er.symm p ≪≫ α_ x _ p ≪≫
      whiskerLeftIso x (TauCeti.Stack.twoFiberProduct.iso.{1, 0} p v) ≪≫ (α_ x _ v).symm ≪≫
        whiskerRightIso es v
  let ω : Iso (C := (SS U.toScheme ⟶ SS P)) (schemeStackMap r' ≫ schemeStackMap q)
      (schemeStackMap w ≫ schemeStackMap r) :=
    eqToIso ((schemeStackMap_comp_eq r' q).symm.trans
      ((congrArg schemeStackMap hsq).trans (schemeStackMap_comp_eq w r)))
  obtain ⟨x', hx', er', es', hc'⟩ := exists_restrictedChart p p' q v o.symm x hx er es c rfl U.ι ω
    (eqToIso (C := (SS U.toScheme ⟶ SS V)) (schemeStackMap_comp_eq w s))
  obtain ⟨x'', hx'', ⟨er''⟩, ⟨es''⟩⟩ := exists_fibreProductChart q r U.ι
  let aV := (DM V).isAlgebraicStack.nonempty_smoothAtlas.some
  let aQ := (DM Q).isAlgebraicStack.nonempty_smoothAtlas.some
  let locQ := smallEtaleHasDerivedCategory (schemeStack Q)
  let locQ' := smallEtaleHasDerivedCategory (schemeStack U.toScheme)
  obtain ⟨e, he⟩ := @exists_chartModuleIso S hS P V Q p a locP Ω model R eV v hv x hx r s
    inferInstance er es aV locQ c rfl
  obtain ⟨e', he'⟩ := @exists_chartModuleIso S hS P' V U.toScheme p' a locP' Ω' model' R eV v hv x'
    hx' r' (w ≫ s) inferInstance er' es' aV locQ' _ hc'
  obtain ⟨e'', he''⟩ := @exists_chartModuleIso (schemeStack P) (DM P).isAlgebraicStack P' Q
    U.toScheme (schemeStackMap q) aP locP' Ωq modelq B eQ (schemeStackMap r)
    (schemeStackMap_isRepresentableWith_smooth r) x'' hx'' r' w inferInstance er'' es'' aQ locQ' ω
    (Iso.ext (schemeStack_twoCell_eq _ _ _ _ _))
  letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
  letI : U.toScheme.Over (Spec R) := ⟨(w ≫ s) ≫ eV.hom⟩
  letI : U.toScheme.Over (Spec B) := ⟨w ≫ eQ.hom⟩
  letI : w.IsOver (Spec R) := ⟨(Category.assoc w s eV.hom).symm⟩
  have h₁ := @chartLift_square S hS P P' V Q U.toScheme R eV p p' v q r r' w s inferInstance
    inferInstance inferInstance inferInstance hsq o c ω _ rfl a aV aV locP locP' locQ locQ' Ω Ω'
    model model' φ e.hom e'.hom hφ he he'
  obtain ⟨θ, hd, h₂⟩ := @chartChange_square S hS P P' V Q U.toScheme R B eV eQ p p' v q r r' w s
    inferInstance hid o ι c ω _ rfl a aP aV aQ locP' locQ' Ω' Ωq model' modelq
  have hK := shortExact_cotangentMap_of_smooth (R := R) (B := B) w eQ rfl
    ((Scheme.Modules.pullbackId U.toScheme).inv.app (U.toScheme.relativeDifferentials R) ≫ θ)
    (fun O f => (congrArg (fun m => θ.app O m) (pullbackId_inv_app_section _ O _)).trans (hd O f))
  refine ⟨U.toScheme, r', inferInstance, ⟨t, htU⟩, ht₁, ?_⟩
  exact shortExact_pullback_of_squares r' hid φ ψ (cotangentMap R w) θ hK
    ((Scheme.Modules.pullbackComp r' q).app Ω ≪≫ (Scheme.Modules.pullbackCongr hsq).app Ω ≪≫
      ((Scheme.Modules.pullbackComp w r).app Ω).symm ≪≫ (PB w).mapIso e) e' e''
    (((Iso.inv_comp_eq ((Scheme.Modules.pullbackComp r' q).app Ω)).mp h₁).trans
      (by simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
            Category.assoc]))
    (h₂ ψ e'.hom e''.hom hψ he' he'')

end HodgeAtoms.Stack
