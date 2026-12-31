module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.presentation_independent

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
/-- `φ` is the degree-zero map of module models given by the flat comparison for `μ`. -/
structure IsFlatDegreeZeroMap {X Y : Scheme.{u}} (r : Y ⟶ X) (hr : Flat r)
    [locX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [locY : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))))
    (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (A : X.Modules) (B : Y.Modules)
    (a : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    (b : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L))
    (μ : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K ⟶ L)
    (φ : (Scheme.Modules.pullback r).obj A ⟶ B) : Prop where
  eq : φ = ((@flatSchemeDegreeZeroComparison X Y r hr locX locY K L A B a b).choose_spec.choose_spec
    μ).exists.choose

theorem IsFlatDegreeZeroMap.congr {X Y : Scheme.{u}} {r : Y ⟶ X} {hr : Flat r}
    [locX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [locY : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    {K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))}
    {L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))}
    {A : X.Modules} {B : Y.Modules}
    {a : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K)}
    {b : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L)}
    {μ₁ μ₂ : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K ⟶ L}
    {φ : (Scheme.Modules.pullback r).obj A ⟶ B}
    (h : IsFlatDegreeZeroMap r hr K L A B a b μ₁ φ) (hμ : μ₁ = μ₂) :
    IsFlatDegreeZeroMap r hr K L A B a b μ₂ φ := hμ ▸ h

theorem IsFlatDegreeZeroMap.unique {X Y : Scheme.{u}} {r : Y ⟶ X} {hr : Flat r}
    [locX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [locY : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    {K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))}
    {L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))}
    {A : X.Modules} {B : Y.Modules}
    {a : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K)}
    {b : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L)}
    {μ₁ μ₂ : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K ⟶ L}
    {φ ψ : (Scheme.Modules.pullback r).obj A ⟶ B}
    (h : IsFlatDegreeZeroMap r hr K L A B a b μ₁ φ) (hμ : μ₁ = μ₂)
    (h' : IsFlatDegreeZeroMap r hr K L A B a b μ₂ ψ) : φ = ψ := by
  subst hμ
  exact h.eq.trans h'.eq.symm

set_option backward.isDefEq.respectTransparency false in
/-- `φ` is the comparison map of the pasted square `comm`, computed with the atlas `aV`. -/
structure IsChartMap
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
    (r : Q ⟶ P) (s : Q ⟶ V) (hr : Flat r)
    (locQ : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q))))
    (comm : (show (schemeStack Q).toSchPseudofunctor ⟶ S.toSchPseudofunctor from
        (schemeStackMap r).vcomp p) ≅ (schemeStackMap s).vcomp v)
    (aV : SmoothAtlas (schemeStack V).toSchPseudofunctor)
    (φ : letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
      (Scheme.Modules.pullback r).obj Ω ⟶ Q.relativeDifferentials R) : Prop where
  eq :
    letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a
    let hQ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)
    let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
    let hA := hV.isAlgebraicStack
    let pQ := schemeStackMap s
    let AQ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pQ) hQ hA aV
    @IsFlatDegreeZeroMap P Q r hr locP locQ (A.cotangentObject hP hS)
      (@dmEtaleCotangentComplex (schemeStack Q) (schemeStack V) pQ hQ hV locQ)
      Ω (Q.relativeDifferentials R) model
      (@ordinarySchemeDegreeZeroModel R Q V eV s locQ).exists.choose
      ((@RelativeDmCotangentDescent (schemeStack P) S (schemeStack Q) (schemeStack V)
        hP hQ hS hA p pQ (schemeStackMap r) v comm A AQ locP locQ).val ≫
      (@dmCotangentPresentationIso (schemeStack Q) (schemeStack V) hQ hV pQ AQ locQ).inv) φ

set_option backward.isDefEq.respectTransparency false in
theorem IsChartMap.unique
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
    (r : Q ⟶ P) (s : Q ⟶ V) (hr : Flat r)
    (locQ : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q))))
    (comm : (show (schemeStack Q).toSchPseudofunctor ⟶ S.toSchPseudofunctor from
        (schemeStackMap r).vcomp p) ≅ (schemeStackMap s).vcomp v)
    (aV₁ aV₂ : SmoothAtlas (schemeStack V).toSchPseudofunctor)
    (φ ψ : letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
      (Scheme.Modules.pullback r).obj Ω ⟶ Q.relativeDifferentials R)
    (h₁ : IsChartMap hS p hP a Ω model R V eV v Q r s hr locQ comm aV₁ φ) (h₂ : IsChartMap hS p hP a Ω model R V eV v Q r s hr locQ comm aV₂ ψ) : φ = ψ := by
  have hQ : IsDeligneMumford (schemeStack Q) :=
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)
  have hV : IsDeligneMumford (schemeStack V) :=
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
  exact h₁.eq.unique (@cotangentDescentPresentationIndependent (schemeStack P) S (schemeStack Q)
    (schemeStack V) hP hQ hS hV p (schemeStackMap s) (schemeStackMap r) v comm
    (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a)
    (RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap s) hQ
      hV.isAlgebraicStack aV₁)
    (RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap s) hQ
      hV.isAlgebraicStack aV₂) locP locQ) h₂.eq

set_option backward.isDefEq.respectTransparency false in
theorem IsChartMap.congr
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
    (r : Q ⟶ P) (s : Q ⟶ V) (hr : Flat r)
    (locQ : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q))))
    (comm : (show (schemeStack Q).toSchPseudofunctor ⟶ S.toSchPseudofunctor from
        (schemeStackMap r).vcomp p) ≅ (schemeStackMap s).vcomp v)
    (locQ' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q))))
    (comm' : (show (schemeStack Q).toSchPseudofunctor ⟶ S.toSchPseudofunctor from
        (schemeStackMap r).vcomp p) ≅ (schemeStackMap s).vcomp v)
    (aV : SmoothAtlas (schemeStack V).toSchPseudofunctor)
    (φ : letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
      (Scheme.Modules.pullback r).obj Ω ⟶ Q.relativeDifferentials R)
    (h : IsChartMap hS p hP a Ω model R V eV v Q r s hr locQ comm aV φ) (hl : locQ = locQ') (hc : comm = comm') :
    IsChartMap hS p hP a Ω model R V eV v Q r s hr locQ' comm' aV φ := by
  subst hl hc
  exact h

end HodgeAtoms.Stack
