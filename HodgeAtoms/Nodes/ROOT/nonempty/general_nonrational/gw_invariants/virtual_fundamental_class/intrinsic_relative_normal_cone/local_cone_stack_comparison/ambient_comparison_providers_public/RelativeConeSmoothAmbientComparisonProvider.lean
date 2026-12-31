module

public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_map_difference_homotopy_public.GeometricAmbientDifference
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_map_difference_homotopy_public.chooseAmbientDifferenceModels
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_comparison_public.smoothAmbientConeComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_comparison_public.smoothAmbientConeComparisonForModels
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.chosen_conormal_differential_law
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O
set_option quotPrecheck false in
local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
set_option quotPrecheck false in
local notation "DerivedInstance" R:arg =>
  MorphismProperty.hasLocalizationOfLocallySmall
    (HomologicalComplex.quasiIso (SheafOfModules.{1} R) (ComplexShape.up ℤ))
    (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} R)))

/-- Inputs for the smooth-ambient quotient comparison on a common refinement. -/
structure RelativeConeSmoothAmbientComparisonProvider
    (B : Scheme.{0}) (S : StackOver B) (hS : IsAlgebraicStack S.X) (smoothS : IsSmoothOver S)
    (finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    {T : Scheme.{0}} where
  P : Over B
  P' : Over B
  U : Over B
  U' : Over B
  locallyFiniteP : LocallyOfFiniteType P.hom
  locallyFiniteP' : LocallyOfFiniteType P'.hom
  locallyFiniteU : LocallyOfFiniteType U.hom
  locallyFiniteU' : LocallyOfFiniteType U'.hom
  p : (schemeStack P.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor
  p' : (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor
  hp : IsRepresentableWith (HoldsViaSome @Smooth) p
  hp' : IsRepresentableWith (HoldsViaSome @Smooth) p'
  pBase : Pseudofunctor.StrongTrans.Modification (p.vcomp S.toBase) (schemeStackMap P.hom)
  p'Base : Pseudofunctor.StrongTrans.Modification (p'.vcomp S.toBase) (schemeStackMap P'.hom)
  i : U ⟶ P
  i' : U' ⟶ P'
  h : U' ⟶ U
  q : P' ⟶ P
  closedI : IsClosedImmersion i.left
  closedI' : IsClosedImmersion i'.left
  etaleH : Etale h.left
  smoothQ : Smooth q.left
  overS :
    (show (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
      (schemeStackMap q.left).vcomp p) ≅ p'
  commutingSquare : i' ≫ q = h ≫ i
  refinement : U'.left = T

end HodgeAtoms.Stack
end
public noncomputable section
namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O
set_option quotPrecheck false in
local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
set_option quotPrecheck false in
local notation "DerivedInstance" R:arg =>
  MorphismProperty.hasLocalizationOfLocallySmall
    (HomologicalComplex.quasiIso (SheafOfModules.{1} R) (ComplexShape.up ℤ))
    (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} R)))

/-- The chosen cotangent model on the first ambient chart of a provider. -/
noncomputable def providerChosenModel
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    (D : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T)) :
    D.P.left.Modules :=
  let R := ringCatSheaf (SmallRing D.P.left)
  have := derivedSheafLocallySmall.{1} R
  let locP : HasDerivedCategory.{1} (SheafOfModules.{1} R) := DerivedInstance R
  let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj D.P.left)
  (@smoothSchemeCotangentDegreeZero S.X hS D.P.left D.p
    hP D.hp (hS.diagonal D.P.left D.p) a locP).choose

/-- The chosen cotangent model on the second ambient chart of a provider. -/
noncomputable def providerChosenModel'
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    (D : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T)) :
    D.P'.left.Modules :=
  let R := ringCatSheaf (SmallRing D.P'.left)
  have := derivedSheafLocallySmall.{1} R
  let locP : HasDerivedCategory.{1} (SheafOfModules.{1} R) := DerivedInstance R
  let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj D.P'.left)
  (@smoothSchemeCotangentDegreeZero S.X hS D.P'.left D.p'
    hP D.hp' (hS.diagonal D.P'.left D.p') a locP).choose

/-- The comparison witness predicate of a provider, at a specified presentation. -/
noncomputable def ProviderWitness
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    (D : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T))
    {source target : LocallyDiscrete (Over D.U'.left)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (quotientMap : source ⟶ target)
    (presentation : SmoothAmbientConeQuotientPresentation D.U'.left source target) : Prop :=
  letI := D.locallyFiniteP
  letI := D.locallyFiniteP'
  letI := D.locallyFiniteU
  letI := D.locallyFiniteU'
  letI := D.closedI
  letI := D.closedI'
  letI := D.etaleH
  letI := D.smoothQ
  SmoothAmbientConeComparisonWitness S hS D.P D.P' D.U D.U' D.p D.p' D.hp D.hp'
    D.i D.i' D.h D.q D.overS D.commutingSquare a source target quotientMap presentation

/-- A smooth-ambient comparison output at specified cotangent models. -/
structure ProviderOutputAt
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    (D : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T))
    (Ω : D.P.left.Modules) (Ω' : D.P'.left.Modules) where
  source : LocallyDiscrete (Over D.U'.left)ᵒᵖ ⥤ᵖ Cat.{1, 1}
  target : LocallyDiscrete (Over D.U'.left)ᵒᵖ ⥤ᵖ Cat.{1, 1}
  quotientMap : source ⟶ target
  presentation : SmoothAmbientConeQuotientPresentation D.U'.left source target
  witness : ProviderWitness D quotientMap presentation
  fibrewise : ∀ X, (quotientMap.app X).toFunctor.IsEquivalence
  hV' : presentation.V' = (Scheme.Modules.pullback D.i'.left).obj Ω'
  hI' : presentation.I' =
    (@Scheme.Hom.conormal _ _ D.i'.left
      (@IsImmersion.instOfIsClosedImmersion _ _ _ D.closedI')).obj
  hV : presentation.V = (Scheme.Modules.pullback D.h.left).obj
    ((Scheme.Modules.pullback D.i.left).obj Ω)
  hI : presentation.I = (Scheme.Modules.pullback D.h.left).obj
    (@Scheme.Hom.conormal _ _ D.i.left
      (@IsImmersion.instOfIsClosedImmersion _ _ _ D.closedI)).obj

theorem nonempty_providerOutputAt
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    (D : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T)) :
    Nonempty (ProviderOutputAt D (providerChosenModel D) (providerChosenModel' D)) := by
  classical
  letI := D.locallyFiniteP
  letI := D.locallyFiniteP'
  letI := D.locallyFiniteU
  letI := D.locallyFiniteU'
  letI := D.closedI
  letI := D.closedI'
  letI := D.etaleH
  letI := D.smoothQ
  have hSmallR := derivedSheafLocallySmall.{1} (ringCatSheaf (SmallRing D.P.left))
  have hSmallR' := derivedSheafLocallySmall.{1} (ringCatSheaf (SmallRing D.P'.left))
  letI locP : HasDerivedCategory.{1}
      (SheafOfModules.{1} (ringCatSheaf (SmallRing D.P.left))) :=
    DerivedInstance (ringCatSheaf (SmallRing D.P.left))
  letI locP' : HasDerivedCategory.{1}
      (SheafOfModules.{1} (ringCatSheaf (SmallRing D.P'.left))) :=
    DerivedInstance (ringCatSheaf (SmallRing D.P'.left))
  let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj D.P.left)
  let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj D.P'.left)
  let hex := @smoothSchemeCotangentDegreeZero S.X hS D.P.left D.p
    hP D.hp (hS.diagonal D.P.left D.p) a locP
  let Ω := hex.choose
  let hΩ := hex.choose_spec.1
  let model := Classical.choice hex.choose_spec.2
  let hex' := @smoothSchemeCotangentDegreeZero S.X hS D.P'.left D.p'
    hP' D.hp' (hS.diagonal D.P'.left D.p') a locP'
  let Ω' := hex'.choose
  let hΩ' := hex'.choose_spec.1
  let model' := Classical.choice hex'.choose_spec.2
  let hdEx := conormalDifferentialOnSmoothCharts hS D.p hP D.hp
    (hS.diagonal D.P.left D.p) a D.i.left Ω model
  let d := hdEx.choose
  let hd := chosenConormalDifferential_law hS D.p hP D.hp
    (hS.diagonal D.P.left D.p) a D.i.left Ω model
  let hdEx' := conormalDifferentialOnSmoothCharts hS D.p' hP' D.hp'
    (hS.diagonal D.P'.left D.p') a D.i'.left Ω' model'
  let d' := hdEx'.choose
  let hd' := chosenConormalDifferential_law hS D.p' hP' D.hp'
    (hS.diagonal D.P'.left D.p') a D.i'.left Ω' model'
  let comparison := smoothAmbientConeComparisonForModels S hS smoothS finiteS.2
      D.P D.P' D.U D.U' D.p D.p' D.hp D.hp' D.pBase D.p'Base D.i D.i' D.h D.q
      D.overS D.commutingSquare a Ω Ω' hΩ hΩ' model model' d d' hd hd'
  let source := comparison.choose
  let c1 := comparison.choose_spec
  let target := c1.choose
  let c2 := c1.choose_spec
  let quotientMap := c2.choose
  let c3 := c2.choose_spec
  let presentation := c3.choose
  let c4 := c3.choose_spec
  let d1 := c4.choose_spec
  let d2 := d1.choose_spec
  let d3 := d2.choose_spec
  let d4 := d3.choose_spec
  let d5 := d4.choose_spec
  let d6 := d5.choose_spec
  let d7 := d6.choose_spec
  let d8 := d7.choose_spec
  let d9 := d8.choose_spec
  let d10 := d9.choose_spec
  let d11 := d10.choose_spec
  let d12 := d11.choose_spec
  let d13 := d12.choose_spec
  let d14 := d13.choose_spec
  let d15 := d14.choose_spec
  let d16 := d15.choose_spec
  exact ⟨{
    source := source
    target := target
    quotientMap := quotientMap
    presentation := presentation
    witness := d16.1
    fibrewise := fun X => d16.1.fibrewise X
    hV' := d16.2.1
    hI' := d16.2.2.1
    hV := d16.2.2.2.1
    hI := d16.2.2.2.2.1 }⟩

/-- The chosen smooth-ambient comparison output at the chosen cotangent models. -/
noncomputable def chosenProviderOutput
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    (D : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T)) :
    ProviderOutputAt D (providerChosenModel D) (providerChosenModel' D) :=
  Classical.choice (nonempty_providerOutputAt D)

end HodgeAtoms.Stack
end
@[expose] public noncomputable section
namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

/-- The quotient comparison and its fibrewise equivalence for a stored ambient input. -/
def RelativeConeSmoothAmbientComparisonProvider.output
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    (D : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T)) :
    Σ (source : LocallyDiscrete (Over D.U'.left)ᵒᵖ ⥤ᵖ Cat.{1, 1}),
      Σ (target : LocallyDiscrete (Over D.U'.left)ᵒᵖ ⥤ᵖ Cat.{1, 1}),
        { quotientMap : source ⟶ target //
          ∀ X, (quotientMap.app X).toFunctor.IsEquivalence } := by
    let out := chosenProviderOutput D
    exact ⟨out.source, out.target, ⟨out.quotientMap, out.fibrewise⟩⟩

/-- The source quotient in the provider output. -/
def RelativeConeSmoothAmbientComparisonProvider.source
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    (D : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T)) :
    LocallyDiscrete (Over D.U'.left)ᵒᵖ ⥤ᵖ Cat.{1, 1} :=
  D.output.1

/-- The target quotient in the provider output. -/
def RelativeConeSmoothAmbientComparisonProvider.target
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    (D : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T)) :
    LocallyDiscrete (Over D.U'.left)ᵒᵖ ⥤ᵖ Cat.{1, 1} :=
  D.output.2.1

/-- The provider-generated quotient pushforward. -/
@[no_expose] def RelativeConeSmoothAmbientComparisonProvider.quotientMap
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    (D : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T)) :
    D.source ⟶ D.target :=
  D.output.2.2.val

/-- The predicate that `P` is the geometric presentation supplied by the smooth square and
quotient map: the comparison witness records exactly the presentation data `P`. -/
@[no_expose] def RelativeConeSmoothAmbientComparisonProvider.isPresentation
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    (D : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T))
    (P : SmoothAmbientConeQuotientPresentation D.U'.left D.source D.target) : Prop :=
  letI := D.locallyFiniteP
  letI := D.locallyFiniteP'
  letI := D.locallyFiniteU
  letI := D.locallyFiniteU'
  letI := D.closedI
  letI := D.closedI'
  letI := D.etaleH
  letI := D.smoothQ
  SmoothAmbientConeComparisonWitness S hS D.P D.P' D.U D.U'
    D.p D.p' D.hp D.hp' D.i D.i' D.h D.q D.overS D.commutingSquare a
    D.source D.target D.quotientMap P

/-- The provider has a presentation at the chosen degree-zero cotangent models
of the two ambient charts. -/
theorem exists_providerPresentation
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    (D : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T)) :
    ∃ Q : SmoothAmbientConeQuotientPresentation D.U'.left D.source D.target,
      D.isPresentation Q ∧
      Q.V' = (Scheme.Modules.pullback D.i'.left).obj (providerChosenModel' D) ∧
      Q.I' =
        (@Scheme.Hom.conormal _ _ D.i'.left
          (@IsImmersion.instOfIsClosedImmersion _ _ _ D.closedI')).obj ∧
      Q.V = (Scheme.Modules.pullback D.h.left).obj
        ((Scheme.Modules.pullback D.i.left).obj (providerChosenModel D)) ∧
      Q.I = (Scheme.Modules.pullback D.h.left).obj
        (@Scheme.Hom.conormal _ _ D.i.left
          (@IsImmersion.instOfIsClosedImmersion _ _ _ D.closedI)).obj := by
  let out := chosenProviderOutput D
  refine ⟨out.presentation, ?_, out.hV', out.hI', out.hV, out.hI⟩
  exact out.witness

end HodgeAtoms.Stack
end
@[expose] public noncomputable section
namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

/-- The provider source transported to the common refinement scheme. -/
def RelativeConeSmoothAmbientComparisonProvider.sourceOn
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    (D : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T)) :
    LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1} :=
  D.refinement ▸ D.source

/-- The provider target transported to the common refinement scheme. -/
def RelativeConeSmoothAmbientComparisonProvider.targetOn
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    (D : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T)) :
    LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1} :=
  D.refinement ▸ D.target

/-- Inputs for the provider that identifies two smooth-ambient choices by their
relative differential homotopy. -/
structure RelativeConeAmbientDifferenceProvider
    (B : Scheme.{0}) (S : StackOver B) (hS : IsAlgebraicStack S.X) (smoothS : IsSmoothOver S)
    (finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    {T : Scheme.{0}} where
  firstLeg : RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T)
  q₁ : firstLeg.P' ⟶ firstLeg.P
  smoothQ₁ : Smooth q₁.left
  overS₁ :
    (show (schemeStack firstLeg.P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
      (schemeStackMap q₁.left).vcomp firstLeg.p) ≅ firstLeg.p'
  commutingSquare₁ : firstLeg.i' ≫ q₁ = firstLeg.h ≫ firstLeg.i
  agreeOverS :
    ∀ (V : Scheme.{0}) (t : V ⟶ firstLeg.U'.left),
      let b := LocallyDiscrete.mk (op V)
      let x := (show ULift.{1} (Discrete (V ⟶ firstLeg.P'.left)) from ⟨⟨t ≫ firstLeg.i'.left⟩⟩)
      let x₀ := ((schemeStackMap firstLeg.q.left).app b).toFunctor.obj x
      let x₁ := ((schemeStackMap q₁.left).app b).toFunctor.obj x
      ∃ e : x₀ = x₁,
        (firstLeg.overS.hom.as.app b).toNatTrans.app x =
          (firstLeg.p.app b).toFunctor.map (eqToHom e) ≫
            (overS₁.hom.as.app b).toNatTrans.app x


/-- Apply the smooth-ambient provider to either map in the difference square. -/
def RelativeConeAmbientDifferenceProvider.leg
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    (D : RelativeConeAmbientDifferenceProvider B S hS smoothS finiteS a (T := T))
    (second : Bool) :
    RelativeConeSmoothAmbientComparisonProvider B S hS smoothS finiteS a (T := T) :=
  match second with
  | false => D.firstLeg
  | true =>
    { D.firstLeg with
      q := D.q₁
      smoothQ := D.smoothQ₁
      overS := D.overS₁
      commutingSquare := D.commutingSquare₁ }

/-- The difference homotopy comes from the specified ambient maps, before choosing
a presentation of their quotient pushforwards. -/
@[no_expose] def RelativeConeAmbientDifferenceProvider.IsGeometricHomotopy
    {B : Scheme.{0}} {S : StackOver B} {hS : IsAlgebraicStack S.X} {smoothS : IsSmoothOver S}
    {finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S}
    {a : SmoothAtlas S.X.toSchPseudofunctor} {T : Scheme.{0}}
    (D : RelativeConeAmbientDifferenceProvider B S hS smoothS finiteS a (T := T))
    (homotopy : RelativeAmbientConeHomotopy D.firstLeg.U'.left) : Prop :=
  let L := D.firstLeg
  letI := L.closedI
  letI := L.closedI'
  letI := L.smoothQ
  letI := D.smoothQ₁
  let M := chooseAmbientDifferenceModels S hS L.P L.P' L.U L.U' L.p L.p' L.hp L.hp'
    L.i L.i' L.h L.q D.q₁ L.overS D.overS₁ L.commutingSquare D.commutingSquare₁ a
  (∃ Δ, GeometricAmbientDifference L.p L.p' L.i L.i' L.h L.q D.q₁ L.overS D.overS₁
    L.commutingSquare D.commutingSquare₁ M Δ homotopy)


end HodgeAtoms.Stack
