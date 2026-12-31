module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_t
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TopologicalSpace
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

universe u

/-- Descend a map of lifted presheaves to a map of Zariski modules sectionwise. -/
private theorem descendModelMap {P : Scheme.{u}} (M N : P.Modules)
    (m : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj M.val ⟶
      uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj N.val) :
    ∃ t : M ⟶ N, ∀ (U : P.Opens) (x : Γ(M, U)),
      ULift.up (t.app U x) = m.app (op U) (ULift.up x) := by
  have hadd : ∀ (V : P.Opensᵒᵖ) (x y : ↑(M.val.obj V)),
      (m.app V (ULift.up (x + y))).down =
        (m.app V (ULift.up x)).down + (m.app V (ULift.up y)).down := by
    intro V x y
    exact congrArg ULift.down ((m.app V).hom.map_add (ULift.up x) (ULift.up y))
  have hsmul : ∀ (V : P.Opensᵒᵖ) (r : P.ringCatSheaf.obj.obj V) (x : ↑(M.val.obj V)),
      (m.app V (ULift.up (r • x))).down = r • (m.app V (ULift.up x)).down := by
    intro V r x
    exact congrArg ULift.down ((m.app V).hom.map_smul r (ULift.up x))
  have hnatadd : ∀ {V W : P.Opensᵒᵖ} (f : V ⟶ W) (x : ↑(M.val.obj V)),
      (m.app W (ULift.up (M.val.presheaf.map f x))).down =
        N.val.presheaf.map f (m.app V (ULift.up x)).down := by
    intro V W f x
    exact congrArg ULift.down (PresheafOfModules.naturality_apply m f (ULift.up x))
  refine ⟨⟨PresheafOfModules.homMk
    { app := fun V => AddCommGrpCat.ofHom
        { toFun := fun x => (m.app V (ULift.up x)).down
          map_add' := fun x y => hadd V x y
          map_zero' := congrArg ULift.down ((m.app V).hom.map_zero) }
      naturality := fun {V W} f => by
        ext x
        exact hnatadd f x } ?_⟩, ?_⟩
  · intro V r x
    exact hsmul V r x
  · intro U x
    exact ULift.up_down _

set_option backward.isDefEq.respectTransparency false in
/-- A formula through a map of presheaves that holds on differentials holds on all sections. -/
private theorem all_sections_of_d {P : Scheme.{0}} [P.Over (Spec (.of (ULift.{0} ℤ)))] (Ω : P.Modules)
    {M N : SheafOfModules.{1} (ringCatSheaf (SmallRing P))}
    (babs : uliftModulePresheaf.{1} P.ringCatSheaf.obj (P.relativeDifferentials (ULift.{0} ℤ)).val ≅
      schemeEtaleZariskiModulePresheaf P M)
    (model : uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅ schemeEtaleZariskiModulePresheaf P N)
    (gabs : schemeEtaleZariskiModulePresheaf P M ⟶ schemeEtaleZariskiModulePresheaf P N)
    (t : P.relativeDifferentials (ULift.{0} ℤ) ⟶ Ω)
    (ht_dx : ∀ (U : P.Opens) (x : Γ(P, U)),
      model.hom.app (op U) (ULift.up (t.app U ((P.universalDerivation (ULift.{0} ℤ)).d x))) =
        gabs.app (op U) (babs.hom.app (op U)
          (ULift.up ((P.universalDerivation (ULift.{0} ℤ)).d x)))) :
    ∀ (U : P.Opens) (ξ : Γ(P.relativeDifferentials (ULift.{0} ℤ), U)),
      model.hom.app (op U) (ULift.up (t.app U ξ)) =
        gabs.app (op U) (babs.hom.app (op U) (ULift.up ξ)) := by
  obtain ⟨t₀, ht₀⟩ := descendModelMap _ _ (babs.hom ≫ gabs ≫ model.inv)
  have ht_eq : t = t₀ := by
    apply AlgebraicGeometry.Scheme.relativeDifferentials_hom_ext
    rintro ⟨U⟩ x
    have hc : ∀ z, model.hom.app (op U) (model.inv.app (op U) z) = z := fun z => by
      rw [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app, model.inv_hom_id,
        PresheafOfModules.id_app, ConcreteCategory.id_apply]
    have hmodel : model.hom.app (op U) (ULift.up (t.app U ((P.universalDerivation (ULift.{0} ℤ)).d x))) =
        model.hom.app (op U) (ULift.up (t₀.app U ((P.universalDerivation (ULift.{0} ℤ)).d x))) := by
      rw [ht_dx U x]
      exact ((congrArg (fun y => model.hom.app (op U) y)
        (ht₀ U ((P.universalDerivation (ULift.{0} ℤ)).d x))).trans (hc _)).symm
    have hc' : ∀ z, model.inv.app (op U) (model.hom.app (op U) z) = z := fun z => by
      rw [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app, model.hom_inv_id,
        PresheafOfModules.id_app, ConcreteCategory.id_apply]
    have hup : ULift.up (t.app U ((P.universalDerivation (ULift.{0} ℤ)).d x)) =
        ULift.up (t₀.app U ((P.universalDerivation (ULift.{0} ℤ)).d x)) := by
      exact ((hc' _).symm.trans (congrArg (fun z => model.inv.app (op U) z) hmodel)).trans (hc' _)
    exact ULift.up_inj.mp hup
  intro U ξ
  have hc : ∀ z, model.hom.app (op U) (model.inv.app (op U) z) = z := fun z => by
    rw [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app, model.inv_hom_id,
      PresheafOfModules.id_app, ConcreteCategory.id_apply]
  rw [ht_eq]
  exact (congrArg (fun y => model.hom.app (op U) y) (ht₀ U ξ)).trans (hc _)



set_option backward.isDefEq.respectTransparency false in
/-- The absolute-to-relative differential map of a scheme over a stack, chosen once. -/
@[blueprint "smoothChartAbsoluteMap"]
def smoothChartAbsoluteMap
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {P : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (hp : IsRepresentableWith (fun _ _ _ => True) p)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    (Ω : P.Modules)
    (model : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P ((DerivedCategory.homologyFunctor _ 0).obj
        ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).cotangentObject hP hS))) :
    letI : P.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
    P.relativeDifferentials (ULift.{u} ℤ) ⟶ Ω :=
  (smoothChartAbsoluteDerivationExistsT hS p hP hp a Ω model).choose

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The sealed absolute map is the chosen witness of the existence theorem. -/
@[blueprint "smoothChartAbsoluteMap_def"]
theorem smoothChartAbsoluteMap_def
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {P : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (hp : IsRepresentableWith (fun _ _ _ => True) p)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    (Ω : P.Modules)
    (model : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P ((DerivedCategory.homologyFunctor _ 0).obj
        ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).cotangentObject hP hS))) :
    smoothChartAbsoluteMap hS p hP hp a Ω model =
      (smoothChartAbsoluteDerivationExistsT hS p hP hp a Ω model).choose := by
  delta smoothChartAbsoluteMap
  rfl

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison map from the absolute cotangent complex of a scheme to its cotangent complex over a stack, chosen once. -/
@[blueprint "smoothChartAbsoluteComparison"]
def smoothChartAbsoluteComparison
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {P : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))] :
    dmEtaleCotangentComplex (schemeStackMap (specULiftZIsTerminal.from P)) hP
        (schemeStack_isDeligneMumford (Spec (.of (ULift.{0} ℤ)))) ⟶
      (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).cotangentObject hP hS :=
  let hZ := schemeStack_isDeligneMumford (Spec (.of (ULift.{0} ℤ)))
  let hZalg := hZ.isAlgebraicStack
  let f_abs := schemeStackMap (specULiftZIsTerminal.from P)
  let Aabs := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f_abs) hP hZalg
    hZalg.nonempty_smoothAtlas.some
  (@dmCotangentPresentationIso (schemeStack P) (schemeStack (Spec (.of (ULift.{0} ℤ)))) hP hZ f_abs Aabs locP).hom ≫
    (dmDerivedPullbackIdentityIso (schemeStack P) hP).inv.app (Aabs.cotangentObject hP hZalg) ≫
      (@RelativeDmCotangentDescent (schemeStack P) (schemeStack (Spec (.of (ULift.{0} ℤ)))) (schemeStack P) S
        hP hP hZalg hS f_abs p (𝟙 _) (smoothChartAbsoluteDerivationTerminal p).choose
        (smoothChartAbsoluteDerivationTerminal p).choose_spec.some Aabs
        (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a) locP locP).val


set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The sealed map satisfies the defining formula on differentials `dx`, stated together with
the existence of a map equal to it. -/
private theorem smoothChartAbsoluteMap_exists_eq
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {P : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (hp : IsRepresentableWith (fun _ _ _ => True) p)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))]
    (Ω : P.Modules)
    (model : uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P ((DerivedCategory.homologyFunctor _ 0).obj
        ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).cotangentObject hP hS))) :
    letI : P.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
    ∃ t : P.relativeDifferentials (ULift.{0} ℤ) ⟶ Ω,
      t = smoothChartAbsoluteMap hS p hP hp a Ω model ∧
      ∀ (U : P.Opens) (x : Γ(P, U)),
        model.hom.app (op U) (ULift.up (t.app U ((P.universalDerivation (ULift.{0} ℤ)).d x))) =
          (schemeEtaleZariskiModulePresheafMap ((DerivedCategory.homologyFunctor _ 0).map
            (smoothChartAbsoluteComparison hS p hP a))).choose.app (op U)
            ((@ordinarySchemeDegreeZeroModel (.of (ULift.{0} ℤ)) P (Spec (.of (ULift.{0} ℤ))) (Iso.refl _)
              (specULiftZIsTerminal.from P) locP).exists.choose.hom.app (op U)
              (ULift.up ((P.universalDerivation (ULift.{0} ℤ)).d x))) :=
  ⟨(smoothChartAbsoluteDerivationExistsT hS p hP hp a Ω model).choose,
    (smoothChartAbsoluteMap_def hS p hP hp a Ω model).symm,
    (smoothChartAbsoluteDerivationExistsT hS p hP hp a Ω model).choose_spec⟩

attribute [local irreducible] smoothChartAbsoluteMap smoothChartAbsoluteComparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The chosen absolute map is given on every section by the chosen absolute comparison. -/
@[blueprint "smoothChartAbsoluteMap_app"]
theorem smoothChartAbsoluteMap_app
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {P : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (hp : IsRepresentableWith (fun _ _ _ => True) p)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))]
    (Ω : P.Modules)
    (model : uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P ((DerivedCategory.homologyFunctor _ 0).obj
        ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).cotangentObject hP hS))) :
    letI : P.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
    ∀ (U : P.Opens) (ξ : Γ(P.relativeDifferentials (ULift.{0} ℤ), U)),
      model.hom.app (op U) (ULift.up ((smoothChartAbsoluteMap hS p hP hp a Ω model).app U ξ)) =
        (schemeEtaleZariskiModulePresheafMap ((DerivedCategory.homologyFunctor _ 0).map
          (smoothChartAbsoluteComparison hS p hP a))).choose.app (op U)
          ((@ordinarySchemeDegreeZeroModel (.of (ULift.{0} ℤ)) P (Spec (.of (ULift.{0} ℤ))) (Iso.refl _)
            (specULiftZIsTerminal.from P) locP).exists.choose.hom.app (op U) (ULift.up ξ)) :=
  letI : P.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
  all_sections_of_d Ω (@ordinarySchemeDegreeZeroModel (.of (ULift.{0} ℤ)) P (Spec (.of (ULift.{0} ℤ))) (Iso.refl _)
      (specULiftZIsTerminal.from P) locP).exists.choose model
    (schemeEtaleZariskiModulePresheafMap ((DerivedCategory.homologyFunctor _ 0).map (smoothChartAbsoluteComparison hS p hP a))).choose
    (smoothChartAbsoluteMap hS p hP hp a Ω model)
    ((smoothChartAbsoluteMap_exists_eq hS p hP hp a Ω model).elim fun _ h => h.1 ▸ h.2)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The descended cotangent comparison of `r : P' ⟶ P` over the identity of `S`, chosen once. -/
@[blueprint "smoothChartRelativeComparison"]
def smoothChartRelativeComparison
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S) {P P' : Scheme.{0}}
    (p : StackInGroupoids.Hom (schemeStack P) S)
    (r : P' ⟶ P)
    (hP : IsDeligneMumford (schemeStack P)) (hP' : IsDeligneMumford (schemeStack P'))
    (p' : (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))]
    [locP' : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P')))]
    (comm : schemeStackMap r ≫ p ≅ p' ≫ 𝟙 S.toSchPseudofunctor) :
    (dmStackDerivedPullback (schemeStackMap r) hP hP').obj
        ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).cotangentObject hP hS) ⟶
      (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') hP' hS a).cotangentObject hP' hS :=
  (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack P') S
    hP hP' hS hS p p' (schemeStackMap r) (𝟙 S.toSchPseudofunctor) comm
    (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a)
    (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') hP' hS a) locP locP').val

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The sealed relative comparison is the descended cotangent comparison. -/
@[blueprint "smoothChartRelativeComparison_def"]
theorem smoothChartRelativeComparison_def
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S) {P P' : Scheme.{0}}
    (p : StackInGroupoids.Hom (schemeStack P) S)
    (r : P' ⟶ P)
    (hP : IsDeligneMumford (schemeStack P)) (hP' : IsDeligneMumford (schemeStack P'))
    (p' : (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))]
    [locP' : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P')))]
    (comm : schemeStackMap r ≫ p ≅ p' ≫ 𝟙 S.toSchPseudofunctor) :
    smoothChartRelativeComparison hS p r hP hP' p' a comm =
      (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack P') S
        hP hP' hS hS p p' (schemeStackMap r) (𝟙 S.toSchPseudofunctor) comm
        (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a)
        (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p') hP' hS a) locP locP').val := by
  delta smoothChartRelativeComparison
  rfl

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The chosen absolute comparisons commute with the relative comparison of `r`. -/
@[blueprint "smoothChartAbsoluteComparison_square"]
theorem smoothChartAbsoluteComparison_square
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S) {P P' : Scheme.{0}}
    (p : StackInGroupoids.Hom (schemeStack P) S)
    (r : P' ⟶ P)
    (hP : IsDeligneMumford (schemeStack P)) (hP' : IsDeligneMumford (schemeStack P'))
    (p' : (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))]
    [locP' : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P')))]
    (comm : schemeStackMap r ≫ p ≅ p' ≫ 𝟙 S.toSchPseudofunctor) :
    ∃ (ηZ : CategoryTheory.Sheaf.RingedToposMorphism (SmallRing (Spec (.of (ULift.{0} ℤ)))) (SmallRing (Spec (.of (ULift.{0} ℤ)))))
      (δ : CategoryTheory.Sheaf.RingedToposMorphism.Iso
        ((inducedEtaleRingedToposMorphism (schemeStackMap (specULiftZIsTerminal.from P)) (schemeStack_isDeligneMumford (Spec (.of (ULift.{0} ℤ)))) hP).comp (inducedEtaleRingedToposMorphism (schemeStackMap r) hP hP'))
        (ηZ.comp (inducedEtaleRingedToposMorphism (schemeStackMap (specULiftZIsTerminal.from P')) (schemeStack_isDeligneMumford (Spec (.of (ULift.{0} ℤ)))) hP'))),
      (dmStackDerivedPullback (schemeStackMap r) hP hP').map (smoothChartAbsoluteComparison hS p hP a) ≫
          smoothChartRelativeComparison hS p r hP hP' p' a comm =
        ringedToposCotangentBaseChange (inducedEtaleRingedToposMorphism (schemeStackMap (specULiftZIsTerminal.from P)) (schemeStack_isDeligneMumford (Spec (.of (ULift.{0} ℤ)))) hP)
          (inducedEtaleRingedToposMorphism (schemeStackMap (specULiftZIsTerminal.from P')) (schemeStack_isDeligneMumford (Spec (.of (ULift.{0} ℤ)))) hP') ηZ (inducedEtaleRingedToposMorphism (schemeStackMap r) hP hP') δ ≫ smoothChartAbsoluteComparison hS p' hP' a := by
  rw [smoothChartRelativeComparison_def]
  exact relativeDmCotangentDescent_baseChange_square hP hP' hS (schemeStack_isDeligneMumford (Spec (.of (ULift.{0} ℤ))))
    (smoothChartAbsoluteDerivationTerminal p).choose_spec.some
    (smoothChartAbsoluteDerivationTerminal p').choose_spec.some
    comm (nonempty_iso_to_schemeStack_terminal _ _).some
    (nonempty_iso_to_schemeStack_terminal _ _).some
    (fun x y => iso_to_schemeStack_eq x y) _ _ _ _

end HodgeAtoms.Stack
