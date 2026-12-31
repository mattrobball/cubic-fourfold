module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_differential_on_smooth_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.absolute_map
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_zero_atlas_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_add_compose_chartwise.hom_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_chart_fppf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_atlas_lift.square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_t
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_differential_of_compatible_derivations
import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.chart_glue

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TopologicalSpace
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option backward.isDefEq.respectTransparency false in
/-- One chart: the pulled-back maps agree once both satisfy the chart equation. -/
private theorem chart_map_eq {T R : Type u} [CommRing T] [CommRing R]
    {U P Q : Scheme.{u}} [P.Over (Spec (.of T))] [Q.Over (Spec (.of R))]
    (i : U ⟶ P) [IsClosedImmersion i] (r : Q ⟶ P) {Ω : P.Modules}
    (t : P.relativeDifferentials T ⟶ Ω)
    (d : i.conormal.obj ⟶ (Scheme.Modules.pullback i).obj Ω)
    (e : (Scheme.Modules.pullback r).obj Ω ≅ Q.relativeDifferentials R)
    (m : (Scheme.Modules.pullback r).obj Ω ⟶ Q.relativeDifferentials R) (he : e.hom = m)
    (compatible : ∀ (W : P.Opens) (x : Γ(P, W)),
      m.app ((Opens.map r.base).obj W)
          (r.pullbackSections Ω W (t.app W ((P.universalDerivation T).d x))) =
        (Q.universalDerivation R).d (r.app W x))
    (heq : (Scheme.Modules.pullback (pullback.snd r i)).map d ≫
        (Scheme.Modules.pullbackComp (pullback.snd r i) i).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr (IsPullback.of_hasPullback r i).w.symm).hom.app Ω ≫
        (Scheme.Modules.pullbackComp (pullback.fst r i) r).inv.app Ω ≫
        (Scheme.Modules.pullback (pullback.fst r i)).map e.hom =
      conormalCartesianMap (IsPullback.of_hasPullback r i) ≫
        (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R)
          (pullback.fst r i))).choose) :
    (Scheme.Modules.pullback (pullback.snd r i)).map d =
      (Scheme.Modules.pullback (pullback.snd r i)).map
        ((ExistsUnique.exists (existsOrdinaryConormalDifferential (R := T) i)).choose ≫
          (Scheme.Modules.pullback i).map t) := by
  subst he
  have hright := conormalDifferentialOfCompatibleDerivations (IsPullback.of_hasPullback r i)
    t e.hom compatible
  exact (cancel_mono ((Scheme.Modules.pullbackComp (pullback.snd r i) i).hom.app Ω ≫
    (Scheme.Modules.pullbackCongr (IsPullback.of_hasPullback r i).w.symm).hom.app Ω ≫
    (Scheme.Modules.pullbackComp (pullback.fst r i) r).inv.app Ω ≫
    (Scheme.Modules.pullback (pullback.fst r i)).map e.hom)).1 (heq.trans hright.symm)

set_option backward.isDefEq.respectTransparency false in
/-- Two equal small étale derived-category instances on an affine chart `Q` induce the same
degree-zero relative cotangent comparison morphism `r* Ω ⟶ Ω_{Q/R}`. -/
private theorem conormalChartLocQComparison_copy
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {P : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    (Ω : P.Modules)
    (model : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P
        ((DerivedCategory.homologyFunctor _ 0).obj
          ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).cotangentObject hP hS)))
    (R : CommRingCat.{u}) (V : Scheme.{u}) (eV : V ≅ Spec R)
    (v : StackInGroupoids.Hom (schemeStack V) S)
    (Q : Scheme.{u}) [IsAffine Q]
    (chart : StackInGroupoids.Hom (schemeStack Q) (twoFibreProductStack p v))
    (r : Q ⟶ P) (s : Q ⟶ V)
    (er : chart ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v) ≅ schemeStackMap r)
    (es : chart ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v) ≅ schemeStackMap s)
    (hr : Flat r)
    (loc₁ loc₂ : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q))))
    (hloc : loc₁ = loc₂) :
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a
    let L := A.cotangentObject hP hS
    letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
    let D := Q.relativeDifferentials R
    letI := hr
    let hQ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)
    let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
    let hA := hV.isAlgebraicStack
    let aV := hA.nonempty_smoothAtlas.some
    let pQ := schemeStackMap s
    let ρ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v
    let τ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v
    let comm := @chartSquareCell (schemeStack Q).toSchPseudofunctor
      (twoFibreProductStack p v).toSchPseudofunctor (schemeStack P).toSchPseudofunctor
      (schemeStack V).toSchPseudofunctor S.toSchPseudofunctor
      chart ρ τ p v (schemeStackMap r) pQ (twoFibreProductComm.{u, u + 1} p v) er es
    let AQ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pQ) hQ hA aV
    (letI := loc₁
     let μ :=
       (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack Q) (schemeStack V)
         hP hQ hS hA p pQ (schemeStackMap r) v comm A AQ locP loc₁).val ≫
       (@dmCotangentPresentationIso (schemeStack Q) (schemeStack V) hQ hV pQ AQ loc₁).inv
     let b := (@ordinarySchemeDegreeZeroModel R Q V eV s loc₁).exists.choose
     let L' := @dmEtaleCotangentComplex (schemeStack Q) (schemeStack V) pQ hQ hV loc₁
     ((@flatSchemeDegreeZeroComparison P Q r hr locP loc₁ L L' Ω D model b).choose_spec.choose_spec
       μ).exists.choose) =
    (letI := loc₂
     let μ :=
       (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack Q) (schemeStack V)
         hP hQ hS hA p pQ (schemeStackMap r) v comm A AQ locP loc₂).val ≫
       (@dmCotangentPresentationIso (schemeStack Q) (schemeStack V) hQ hV pQ AQ loc₂).inv
     let b := (@ordinarySchemeDegreeZeroModel R Q V eV s loc₂).exists.choose
     let L' := @dmEtaleCotangentComplex (schemeStack Q) (schemeStack V) pQ hQ hV loc₂
     ((@flatSchemeDegreeZeroComparison P Q r hr locP loc₂ L L' Ω D model b).choose_spec.choose_spec
       μ).exists.choose) := by
  subst hloc
  rfl

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The derivation property of the comparison map on a chart. -/
private theorem chart_compat_small
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {P : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (hp : IsRepresentableWith (fun _ _ _ => True) p)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))]
    (Ω : P.Modules)
    (model : uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P
        ((DerivedCategory.homologyFunctor _ 0).obj
          ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).cotangentObject hP hS)))
    (R : CommRingCat.{0}) (V : Scheme.{0}) (eV : V ≅ Spec R)
    (v : StackInGroupoids.Hom (schemeStack V) S)
    (hv : IsRepresentableWith (HoldsViaSome @Smooth) v)
    (Q : Scheme.{0}) [IsAffine Q]
    (chart : StackInGroupoids.Hom (schemeStack Q) (twoFibreProductStack p v))
    (hchart : IsRepresentableWith (HoldsViaSome @Etale) chart)
    (r : Q ⟶ P) (s : Q ⟶ V)
    (er : chart ≫ (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p v) ≅ schemeStackMap r)
    (es : chart ≫ (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p v) ≅ schemeStackMap s)
    (hr : Flat r)
    (m : (Scheme.Modules.pullback r).obj Ω ⟶ @Scheme.relativeDifferentials R _ Q ⟨s ≫ eV.hom⟩) :
    letI : P.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a
    let L := A.cotangentObject hP hS
    letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
    let D := Q.relativeDifferentials R
    letI := hr
    let hQ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)
    let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
    let hA := hV.isAlgebraicStack
    let aV := hA.nonempty_smoothAtlas.some
    let pQ := schemeStackMap s
    let ρ := TauCeti.Stack.twoFiberProduct.fst.{1, 0} p v
    let τ := TauCeti.Stack.twoFiberProduct.snd.{1, 0} p v
    let comm := @chartSquareCell (schemeStack Q).toSchPseudofunctor
      (twoFibreProductStack p v).toSchPseudofunctor (schemeStack P).toSchPseudofunctor
      (schemeStack V).toSchPseudofunctor S.toSchPseudofunctor
      chart ρ τ p v (schemeStackMap r) pQ (twoFibreProductComm.{0, 1} p v) er es
    let AQ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pQ) hQ hA aV
    letI loc := smallEtaleHasDerivedCategory (schemeStack Q)
    let μ :=
      (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack Q) (schemeStack V)
      hP hQ hS hA p pQ (schemeStackMap r) v comm A AQ locP loc).val ≫
      (@dmCotangentPresentationIso (schemeStack Q) (schemeStack V) hQ hV pQ AQ loc).inv
    let b := (@ordinarySchemeDegreeZeroModel R Q V eV s loc).exists.choose
    let L' := @dmEtaleCotangentComplex (schemeStack Q) (schemeStack V) pQ hQ hV loc
    m = ((@flatSchemeDegreeZeroComparison P Q r hr locP loc L L' Ω D model b).choose_spec.choose_spec
      μ).exists.choose →
    ∀ (W : P.Opens) (x : Γ(P, W)),
      m.app ((Opens.map r.base).obj W)
          (r.pullbackSections Ω W ((smoothChartAbsoluteMap hS p hP hp a Ω model).app W
            ((P.universalDerivation (ULift.{0} ℤ)).d x))) =
        (Q.universalDerivation R).d (r.app W x) := by
  have ht := smoothChartAbsoluteDerivationCompat hS p hP hp a Ω model
    (smoothChartAbsoluteDerivationExistsT hS p hP hp a Ω model).choose
    (smoothChartAbsoluteDerivationExistsT hS p hP hp a Ω model).choose_spec
    R V eV v hv Q chart hchart r s er es hr
  rw [smoothChartAbsoluteMap_def hS p hP hp a Ω model]
  generalize (smoothChartAbsoluteDerivationExistsT hS p hP hp a Ω model).choose = t at ht ⊢
  refine fun hm => ?_
  subst hm
  exact ht

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The same, for the derived category instance used by the conormal differential. -/
private theorem chart_compat_etale
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {P : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (hp : IsRepresentableWith (fun _ _ _ => True) p)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))]
    (Ω : P.Modules)
    (model : uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P
        ((DerivedCategory.homologyFunctor _ 0).obj
          ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).cotangentObject hP hS)))
    (R : CommRingCat.{0}) (V : Scheme.{0}) (eV : V ≅ Spec R)
    (v : StackInGroupoids.Hom (schemeStack V) S)
    (hv : IsRepresentableWith (HoldsViaSome @Smooth) v)
    (Q : Scheme.{0}) [IsAffine Q]
    (chart : StackInGroupoids.Hom (schemeStack Q) (twoFibreProductStack p v))
    (hchart : IsRepresentableWith (HoldsViaSome @Etale) chart)
    (r : Q ⟶ P) (s : Q ⟶ V)
    (er : chart ≫ (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p v) ≅ schemeStackMap r)
    (es : chart ≫ (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p v) ≅ schemeStackMap s)
    (hr : Flat r)
    (m : (Scheme.Modules.pullback r).obj Ω ⟶ @Scheme.relativeDifferentials R _ Q ⟨s ≫ eV.hom⟩) :
    letI : P.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a
    let L := A.cotangentObject hP hS
    letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
    let D := Q.relativeDifferentials R
    letI := hr
    let hQ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)
    let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
    let hA := hV.isAlgebraicStack
    let aV := hA.nonempty_smoothAtlas.some
    let pQ := schemeStackMap s
    let ρ := TauCeti.Stack.twoFiberProduct.fst.{1, 0} p v
    let τ := TauCeti.Stack.twoFiberProduct.snd.{1, 0} p v
    let comm := @chartSquareCell (schemeStack Q).toSchPseudofunctor
      (twoFibreProductStack p v).toSchPseudofunctor (schemeStack P).toSchPseudofunctor
      (schemeStack V).toSchPseudofunctor S.toSchPseudofunctor
      chart ρ τ p v (schemeStackMap r) pQ (twoFibreProductComm.{0, 1} p v) er es
    let AQ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pQ) hQ hA aV
    letI loc := HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory Q
    let μ :=
      (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack Q) (schemeStack V)
      hP hQ hS hA p pQ (schemeStackMap r) v comm A AQ locP loc).val ≫
      (@dmCotangentPresentationIso (schemeStack Q) (schemeStack V) hQ hV pQ AQ loc).inv
    let b := (@ordinarySchemeDegreeZeroModel R Q V eV s loc).exists.choose
    let L' := @dmEtaleCotangentComplex (schemeStack Q) (schemeStack V) pQ hQ hV loc
    m = ((@flatSchemeDegreeZeroComparison P Q r hr locP loc L L' Ω D model b).choose_spec.choose_spec
      μ).exists.choose →
    ∀ (W : P.Opens) (x : Γ(P, W)),
      m.app ((Opens.map r.base).obj W)
          (r.pullbackSections Ω W ((smoothChartAbsoluteMap hS p hP hp a Ω model).app W
            ((P.universalDerivation (ULift.{0} ℤ)).d x))) =
        (Q.universalDerivation R).d (r.app W x) := by
  exact fun hm => chart_compat_small hS p hP hp a Ω model R V eV v hv Q chart hchart r s er es hr m
    (hm.trans (conormalChartLocQComparison_copy hS p hP a Ω model R V eV v Q chart r s er es hr
      (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory Q)
      (smallEtaleHasDerivedCategory (schemeStack Q)) rfl))

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
private theorem chart_facts
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {P : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (smooth : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp : IsRepresentableWith (fun _ _ _ => True) p)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))]
    {U : Scheme.{0}} (i : U ⟶ P) [IsClosedImmersion i]
    (Ω : P.Modules)
    (model : uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P
        ((DerivedCategory.homologyFunctor _ 0).obj
          ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).cotangentObject hP hS)))
    (R : CommRingCat.{0}) (V : Scheme.{0}) (eV : V ≅ Spec R)
    (v : StackInGroupoids.Hom (schemeStack V) S)
    (hv : IsRepresentableWith (HoldsViaSome @Smooth) v)
    (Q : Scheme.{0}) [IsAffine Q]
    (chart : StackInGroupoids.Hom (schemeStack Q) (twoFibreProductStack p v))
    (hchart : IsRepresentableWith (HoldsViaSome @Etale) chart)
    (r : Q ⟶ P) (s : Q ⟶ V)
    (er : chart ≫ (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p v) ≅ schemeStackMap r)
    (es : chart ≫ (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p v) ≅ schemeStackMap s) :
    letI : P.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
    letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
    ∃ (e : (Scheme.Modules.pullback r).obj Ω ≅ Q.relativeDifferentials R),
      (∀ (W : P.Opens) (x : Γ(P, W)),
        e.hom.app ((Opens.map r.base).obj W)
          (r.pullbackSections Ω W ((smoothChartAbsoluteMap hS p hP hp a Ω model).app W
            ((P.universalDerivation (ULift.{0} ℤ)).d x))) =
        (Q.universalDerivation R).d (r.app W x)) ∧
      (Scheme.Modules.pullback (pullback.snd r i)).map
          (@conormalDifferentialOnSmoothCharts S hS P U p hP smooth hp a locP i _ Ω model).choose ≫
        (Scheme.Modules.pullbackComp (pullback.snd r i) i).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr (IsPullback.of_hasPullback r i).w.symm).hom.app Ω ≫
        (Scheme.Modules.pullbackComp (pullback.fst r i) r).inv.app Ω ≫
        (Scheme.Modules.pullback (pullback.fst r i)).map e.hom =
      conormalCartesianMap (IsPullback.of_hasPullback r i) ≫
        (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R)
          (pullback.fst r i))).choose := by
  exact ((@conormalDifferentialOnSmoothCharts S hS P U p hP smooth hp a locP
    i _ Ω model).choose_spec R V eV v hv Q chart hchart r s er es).elim fun e h => h.elim fun hr h => ⟨e,
      chart_compat_etale hS p hP hp a Ω model R V eV v hv Q chart hchart r s er es hr e.hom h.1,
      h.2.2⟩

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The chosen conormal differential over a stack is the ordinary conormal differential followed by
the pullback of the chosen absolute-to-relative map. -/
@[blueprint "conormalDifferentialOnSmoothCharts_factor"]
theorem conormalDifferentialOnSmoothCharts_factor
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S) {P U : Scheme.{0}}
    (p : StackInGroupoids.Hom (schemeStack P) S) (hP : IsDeligneMumford (schemeStack P))
    (smooth : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp : IsRepresentableWith (fun _ _ _ => True) p) (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))]
    (i : U ⟶ P) [IsClosedImmersion i] (Ω : P.Modules)
    (model : uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P ((DerivedCategory.homologyFunctor _ 0).obj
        ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).cotangentObject hP hS))) :
    letI : P.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
    (@conormalDifferentialOnSmoothCharts S hS P U p hP smooth hp a locP i _ Ω model).choose =
      (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := ULift.{0} ℤ) i)).choose ≫
        (Scheme.Modules.pullback i).map (smoothChartAbsoluteMap hS p hP hp a Ω model) := by
  refine modules_hom_ext_of_smooth_base_change_charts p a i _ _ ?_
  intro R V eV v hv W _ x hx r s er es
  obtain ⟨e, hcompat, heq⟩ :=
    chart_facts hS p hP smooth hp a i Ω model R V eV v hv W x hx r s er es
  exact @chart_map_eq (ULift.{0} ℤ) R _ _ U P W ⟨specULiftZIsTerminal.from P⟩ ⟨s ≫ eV.hom⟩
    i _ r Ω (smoothChartAbsoluteMap hS p hP hp a Ω model) _ e e.hom rfl hcompat heq

end HodgeAtoms.Stack
