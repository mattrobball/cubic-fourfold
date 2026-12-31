module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.chart_map_at

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)

set_option backward.isDefEq.respectTransparency false in
structure IsAtM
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
    (aV : SmoothAtlas (schemeStack V).toSchPseudofunctor)
    (φ : letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
      (Scheme.Modules.pullback r).obj Ω ⟶ Q.relativeDifferentials R) : Prop where
  /-- `φ` is the flat comparison of the descended relative cotangent map. -/
  eq :
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a
    let L := A.cotangentObject hP hS
    letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
    let D := Q.relativeDifferentials R
    letI := hr
    let hQ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)
    let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
    let hA := hV.isAlgebraicStack
    let pQ := schemeStackMap s
    letI locQ := smallEtaleHasDerivedCategory (schemeStack Q)
    let ρ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v
    let τ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v
    let comm := @chartSquareCell (schemeStack Q).toSchPseudofunctor
      (twoFibreProductStack p v).toSchPseudofunctor (schemeStack P).toSchPseudofunctor
      (schemeStack V).toSchPseudofunctor S.toSchPseudofunctor
      chart ρ τ p v (schemeStackMap r) pQ (twoFibreProductComm.{u, u + 1} p v) er es
    let AQ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pQ) hQ hA aV
    let μ :=
      (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack Q) (schemeStack V)
        hP hQ hS hA p pQ (schemeStackMap r) v comm A AQ locP locQ).val ≫
      (@dmCotangentPresentationIso (schemeStack Q) (schemeStack V) hQ hV pQ AQ locQ).inv
    let b := (@ordinarySchemeDegreeZeroModel R Q V eV s locQ).exists.choose
    let L' := @dmEtaleCotangentComplex (schemeStack Q) (schemeStack V) pQ hQ hV locQ
    @IsFlatDegreeZeroMap P Q r hr locP locQ L L' Ω D model b μ φ

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem isChartMap_of_isAtM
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
    (aV : SmoothAtlas (schemeStack V).toSchPseudofunctor)
    (φ : letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
      (Scheme.Modules.pullback r).obj Ω ⟶ Q.relativeDifferentials R)
    (h : IsAtM hS p hP a Ω model R V eV v Q chart r s er es hr aV φ) :
    IsChartMap hS p hP a Ω model R V eV v Q r s hr (smallEtaleHasDerivedCategory (schemeStack Q))
      (@chartSquareCell (schemeStack Q).toSchPseudofunctor
        (twoFibreProductStack p v).toSchPseudofunctor (schemeStack P).toSchPseudofunctor
        (schemeStack V).toSchPseudofunctor S.toSchPseudofunctor
        chart (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v) p v (schemeStackMap r)
        (schemeStackMap s) (twoFibreProductComm.{u, u + 1} p v) er es) aV φ :=
  ⟨h.eq⟩

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem isAtL_of_isChartMap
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
    (aV : SmoothAtlas (schemeStack V).toSchPseudofunctor)
    (φ : letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
      (Scheme.Modules.pullback r).obj Ω ⟶ Q.relativeDifferentials R)
    (h : let chartSquare := fun {T F B A₀ S₀ : SchPseudofunctor.{u}}
        (c : T ⟶ F) (ρ : F ⟶ B) (τ : F ⟶ A₀) (f : B ⟶ S₀) (v : A₀ ⟶ S₀)
        (r : T ⟶ B) (s : T ⟶ A₀)
        (cell : ρ ≫ f ≅ τ ≫ v) (er : c ≫ ρ ≅ r) (es : c ≫ τ ≅ s) =>
      show r ≫ f ≅ s ≫ v from
        whiskerRightIso er.symm f ≪≫ associator c ρ f ≪≫
          whiskerLeftIso c cell ≪≫ (associator c τ v).symm ≪≫ whiskerRightIso es v
    IsChartMap hS p hP a Ω model R V eV v Q r s hr (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory Q)
      (@chartSquare (schemeStack Q).toSchPseudofunctor
        (twoFibreProductStack p v).toSchPseudofunctor (schemeStack P).toSchPseudofunctor
        (schemeStack V).toSchPseudofunctor S.toSchPseudofunctor
        chart (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v) p v (schemeStackMap r)
        (schemeStackMap s) (twoFibreProductComm.{u, u + 1} p v) er es) aV φ) :
    IsAtL hS p hP a Ω model R V eV v Q chart r s er es hr aV φ :=
  ⟨h.eq⟩

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem isChartMap_smallEtale_to_etale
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
    (aV : SmoothAtlas (schemeStack V).toSchPseudofunctor)
    (φ : letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
      (Scheme.Modules.pullback r).obj Ω ⟶ Q.relativeDifferentials R)
    (h : IsChartMap hS p hP a Ω model R V eV v Q r s hr (smallEtaleHasDerivedCategory (schemeStack Q))
      (@chartSquareCell (schemeStack Q).toSchPseudofunctor
        (twoFibreProductStack p v).toSchPseudofunctor (schemeStack P).toSchPseudofunctor
        (schemeStack V).toSchPseudofunctor S.toSchPseudofunctor
        chart (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v) p v (schemeStackMap r)
        (schemeStackMap s) (twoFibreProductComm.{u, u + 1} p v) er es) aV φ) :
    let chartSquare := fun {T F B A₀ S₀ : SchPseudofunctor.{u}}
        (c : T ⟶ F) (ρ : F ⟶ B) (τ : F ⟶ A₀) (f : B ⟶ S₀) (v : A₀ ⟶ S₀)
        (r : T ⟶ B) (s : T ⟶ A₀)
        (cell : ρ ≫ f ≅ τ ≫ v) (er : c ≫ ρ ≅ r) (es : c ≫ τ ≅ s) =>
      show r ≫ f ≅ s ≫ v from
        whiskerRightIso er.symm f ≪≫ associator c ρ f ≪≫
          whiskerLeftIso c cell ≪≫ (associator c τ v).symm ≪≫ whiskerRightIso es v
    IsChartMap hS p hP a Ω model R V eV v Q r s hr (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory Q)
      (@chartSquare (schemeStack Q).toSchPseudofunctor
        (twoFibreProductStack p v).toSchPseudofunctor (schemeStack P).toSchPseudofunctor
        (schemeStack V).toSchPseudofunctor S.toSchPseudofunctor
        chart (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v) p v (schemeStackMap r)
        (schemeStackMap s) (twoFibreProductComm.{u, u + 1} p v) er es) aV φ :=
  IsChartMap.congr hS p hP a Ω model R V eV v Q r s hr _ _ _ _ aV φ h rfl rfl

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem law_of_isAtL
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {P U : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    (i : U ⟶ P) [IsClosedImmersion i]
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
    (d : i.conormal.obj ⟶ (Scheme.Modules.pullback i).obj Ω)
    (aV : SmoothAtlas (schemeStack V).toSchPseudofunctor)
    (e : letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
      (Scheme.Modules.pullback r).obj Ω ≅ Q.relativeDifferentials R)
    (hr : Flat r)
    (h : IsAtL hS p hP a Ω model R V eV v Q chart r s er es hr aV e.hom)
    (h₃ : IsIso (conormalCartesianMap (IsPullback.of_hasPullback r i)))
    (h₄ : letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
      let j := pullback.fst r i
      let g := pullback.snd r i
      let sq := IsPullback.of_hasPullback r i
      (Scheme.Modules.pullback g).map d ≫
        (Scheme.Modules.pullbackComp g i).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr sq.w.symm).hom.app Ω ≫
        (Scheme.Modules.pullbackComp j r).inv.app Ω ≫
        (Scheme.Modules.pullback j).map e.hom =
      conormalCartesianMap sq ≫
        (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R) j)).choose) :
    IsSmoothChartConormalLaw hS p hP a i Ω model d R V eV v Q chart r s er es aV e :=
  ⟨hr, h.eq.eq, h₃, h₄⟩

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem isAtL_of_isAtM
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
    (aV : SmoothAtlas (schemeStack V).toSchPseudofunctor)
    (φ : letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
      (Scheme.Modules.pullback r).obj Ω ⟶ Q.relativeDifferentials R)
    (h : IsAtM hS p hP a Ω model R V eV v Q chart r s er es hr aV φ) :
    IsAtL hS p hP a Ω model R V eV v Q chart r s er es hr aV φ := by
  exact isAtL_of_isChartMap hS p hP a Ω model R V eV v Q chart r s er es hr aV φ
    (isChartMap_smallEtale_to_etale hS p hP a Ω model R V eV v Q chart r s er es hr aV φ
      (isChartMap_of_isAtM hS p hP a Ω model R V eV v Q chart r s er es hr aV φ h))

end HodgeAtoms.Stack
