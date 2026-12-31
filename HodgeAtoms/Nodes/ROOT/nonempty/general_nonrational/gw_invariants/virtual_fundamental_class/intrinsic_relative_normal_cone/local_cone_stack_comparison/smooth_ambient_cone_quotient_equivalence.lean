module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_comparison_public.SmoothAmbientConeComparisonWitness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy_public.IsDualLinearFormsMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.tangent_action_on_normal_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.cone_scheme_map_id
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_normal_cone_degree_one_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasTriv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasComparisonMul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasComparisonPull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonAction.equivariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientPresentation.graded.api

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

namespace HodgeAtoms.Stack

local notation "Total" F:arg =>
  Functor.obj (MorphismProperty.Over.forget _ _ _) (Functor.obj (totalSpaceScheme _) F)
local notation "DualTotal" W:arg => Total (FiniteLocallyFreeSheaf.dual W)
local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O
local notation "Act" m:arg v:arg c:arg => Limits.prod.lift v c ≫ m
set_option quotPrecheck false in
local notation "RelativeLine" X:arg => Over.mk (𝔸(PUnit.{1}; X) ↘ X)
local notation "GradedChart" j:arg =>
  Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered (Scheme.Hom.ker j))
local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
set_option quotPrecheck false in
local notation "DerivedInstance" R:arg =>
  MorphismProperty.hasLocalizationOfLocallySmall
    (HomologicalComplex.quasiIso (SheafOfModules.{1} R) (ComplexShape.up ℤ))
    (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} R)))

private lemma and19_append
    {P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ P₉ P₁₀ P₁₁ P₁₂ P₁₃ P₁₄ P₁₅ P₁₆ P₁₇ P₁₈ P₁₉ Q : Prop}
    (h : P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆ ∧ P₇ ∧ P₈ ∧ P₉ ∧ P₁₀ ∧ P₁₁ ∧ P₁₂ ∧ P₁₃ ∧ P₁₄ ∧ P₁₅ ∧ P₁₆ ∧
      P₁₇ ∧ P₁₈ ∧ P₁₉) (hq : Q) :
    P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆ ∧ P₇ ∧ P₈ ∧ P₉ ∧ P₁₀ ∧ P₁₁ ∧ P₁₂ ∧ P₁₃ ∧ P₁₄ ∧ P₁₅ ∧ P₁₆ ∧
      P₁₇ ∧ P₁₈ ∧ P₁₉ ∧ Q :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hq⟩

private lemma and5_append {P₁ P₂ P₃ P₄ P₅ Q : Prop}
    (h : P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅) (hq : Q) :
    P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ Q :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, hq⟩

private lemma and6_append {P₁ P₂ P₃ P₄ P₅ P₆ Q : Prop}
    (h : P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆) (hq : Q) :
    P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆ ∧ Q :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, hq⟩

private lemma exists2_intro {α₁ : Type _} {P₁ : α₁ → Prop} {Q : ∀ a₁, P₁ a₁ → Prop}
    (a₁ : α₁) (h₁ : P₁ a₁) (hq : Q a₁ h₁) :
    ∃ a₁ h₁, Q a₁ h₁ :=
  ⟨a₁, h₁, hq⟩

private lemma exists4_intro {α₁ α₂ : Type _} {β : α₁ → α₂ → Type _}
    {γ : ∀ a₁ a₂, β a₁ a₂ → Type _} {Q : ∀ a₁ a₂ b, γ a₁ a₂ b → Prop}
    (a₁ : α₁) (a₂ : α₂) (b : β a₁ a₂) (c : γ a₁ a₂ b) (hq : Q a₁ a₂ b c) :
    ∃ a₁ a₂ b c, Q a₁ a₂ b c :=
  ⟨a₁, a₂, b, c, hq⟩

private lemma exists9_intro {α₁ α₂ α₃ : Type _}
    {P₁ : α₁ → Prop} {P₂ : α₂ → Prop} {P₃ : α₃ → Prop}
    {β₁ : α₁ → Type _} {β₂ : α₂ → Type _} {β₃ : α₃ → Type _}
    {Q : ∀ a₁ a₂ a₃, P₁ a₁ → P₂ a₂ → P₃ a₃ → β₁ a₁ → β₂ a₂ → β₃ a₃ → Prop}
    (a₁ : α₁) (a₂ : α₂) (a₃ : α₃) (h₁ : P₁ a₁) (h₂ : P₂ a₂) (h₃ : P₃ a₃)
    (b₁ : β₁ a₁) (b₂ : β₂ a₂) (b₃ : β₃ a₃)
    (hq : Q a₁ a₂ a₃ h₁ h₂ h₃ b₁ b₂ b₃) :
    ∃ a₁ a₂ a₃ h₁ h₂ h₃ b₁ b₂ b₃, Q a₁ a₂ a₃ h₁ h₂ h₃ b₁ b₂ b₃ :=
  ⟨a₁, a₂, a₃, h₁, h₂, h₃, b₁, b₂, b₃, hq⟩

private lemma exists4_and2_exists3_intro {α₁ α₂ α₃ α₄ : Type _}
    {R₁ : α₁ → Prop} {R₂ : α₂ → Prop} {P₁ P₂ P₃ : Prop}
    {Q : α₁ → α₂ → α₃ → α₄ → P₁ → P₂ → P₃ → Prop}
    (a₁ : α₁) (a₂ : α₂) (a₃ : α₃) (a₄ : α₄)
    (hr₁ : R₁ a₁) (hr₂ : R₂ a₂) (p₁ : P₁) (p₂ : P₂) (p₃ : P₃)
    (hq : Q a₁ a₂ a₃ a₄ p₁ p₂ p₃) :
    ∃ a₁ a₂ a₃ a₄, R₁ a₁ ∧ R₂ a₂ ∧ ∃ p₁ p₂ p₃, Q a₁ a₂ a₃ a₄ p₁ p₂ p₃ :=
  ⟨a₁, a₂, a₃, a₄, hr₁, hr₂, p₁, p₂, p₃, hq⟩

private lemma exists11_intro {α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ α₁₀ α₁₁ : Type _}
    {Q : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → α₈ → α₉ → α₁₀ → α₁₁ → Prop}
    (a₁ : α₁) (a₂ : α₂) (a₃ : α₃) (a₄ : α₄) (a₅ : α₅) (a₆ : α₆)
    (a₇ : α₇) (a₈ : α₈) (a₉ : α₉) (a₁₀ : α₁₀) (a₁₁ : α₁₁)
    (hq : Q a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁) :
    ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁, Q a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ :=
  ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, hq⟩

private lemma exists10_intro {α₁ α₂ α₃ α₄ α₅ : Type _}
    {β₁ : α₁ → Type _} {β₂ : α₂ → Type _} {β₃ : α₃ → Type _} {β₄ : α₄ → Type _} {β₅ : α₅ → Type _}
    {Q : ∀ a₁ a₂ a₃ a₄ a₅, β₁ a₁ → β₂ a₂ → β₃ a₃ → β₄ a₄ → β₅ a₅ → Prop}
    (a₁ : α₁) (a₂ : α₂) (a₃ : α₃) (a₄ : α₄) (a₅ : α₅)
    (b₁ : β₁ a₁) (b₂ : β₂ a₂) (b₃ : β₃ a₃) (b₄ : β₄ a₄) (b₅ : β₅ a₅)
    (hq : Q a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅) :
    ∃ a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅, Q a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ :=
  ⟨a₁, a₂, a₃, a₄, a₅, b₁, b₂, b₃, b₄, b₅, hq⟩

private lemma exists7_intro {α₁ α₂ α₃ α₄ α₅ : Type _}
    {P₁ : α₁ → α₂ → α₃ → α₄ → Prop} {P₂ : α₃ → α₅ → Prop}
    {Q : ∀ a₁ a₂ a₃ a₄ a₅, P₁ a₁ a₂ a₃ a₄ → P₂ a₃ a₅ → Prop}
    (a₁ : α₁) (a₂ : α₂) (a₃ : α₃) (a₄ : α₄) (a₅ : α₅)
    (h₁ : P₁ a₁ a₂ a₃ a₄) (h₂ : P₂ a₃ a₅)
    (hq : Q a₁ a₂ a₃ a₄ a₅ h₁ h₂) :
    ∃ a₁ a₂ a₃ a₄ a₅ h₁ h₂, Q a₁ a₂ a₃ a₄ a₅ h₁ h₂ :=
  ⟨a₁, a₂, a₃, a₄, a₅, h₁, h₂, hq⟩

set_option cleanup.letToHave false in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- Given the geometric comparison, push the indicated dual chain map
forward to obtain a smooth ambient comparison on the quotient substacks. The
presentation is the one built from the supplied form identifications: its
`V'`, `I'`, `V`, `I` are the pulled-back cotangent models and conormals `V'`,
`I'`, `Vh`, `Ih`; its sheaves `A'`, `B'`, `A`, `B` are `sourceA`, `sourceB`,
`targetA`, `targetB`; its form identifications and differentials are
heterogeneously equal to `eA'`, `eB'`, `eA`, `eB`, `δ'`, `δ`; its cones are
`yoneda.obj C'` and `yoneda.obj D`; and its cone maps are given by
`eB'.inv` applied to `eval'` and `eB.inv` applied to `eval`. -/
@[blueprint "smooth_ambient_cone_quotient_equivalence"]
theorem smoothAmbientConeQuotientEquivalence
    {B : Scheme.{0}}
    (S : StackOver B) (hS : IsAlgebraicStack S.X) (_ : IsSmoothOver S)
    (_ : ∃ a : SmoothAtlas S.X.toSchPseudofunctor,
      LocallyOfFiniteType (S.str ((a.map.app (.mk (Opposite.op a.U))).toFunctor.obj
        (show ULift.{1} (Discrete (a.U ⟶ a.U)) from ⟨⟨𝟙 a.U⟩⟩))))
    (P P' U U' : Over B)
    [LocallyOfFiniteType P.hom] [LocallyOfFiniteType P'.hom]
    [LocallyOfFiniteType U.hom] [LocallyOfFiniteType U'.hom]
    (p : (schemeStack P.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (p' : (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp' : IsRepresentableWith (HoldsViaSome @Smooth) p')
    (pBase : Pseudofunctor.StrongTrans.Modification (p.vcomp S.toBase) (schemeStackMap P.hom))
    (p'Base : Pseudofunctor.StrongTrans.Modification (p'.vcomp S.toBase) (schemeStackMap P'.hom))
    (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U) (q : P' ⟶ P)
    [IsClosedImmersion i.left] [IsClosedImmersion i'.left] [Etale h.left] [Smooth q.left]
    (overS :
      (show (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
        (schemeStackMap q.left).vcomp p) ≅ p')
    (sq : i' ≫ q = h ≫ i) (a : SmoothAtlas S.X.toSchPseudofunctor) :
    let RP := ringCatSheaf (SmallRing P.left)
    let RP' := ringCatSheaf (SmallRing P'.left)
    letI := derivedSheafLocallySmall.{1} RP
    letI := derivedSheafLocallySmall.{1} RP'
    letI locP : HasDerivedCategory.{1} (SheafOfModules.{1} RP) := DerivedInstance RP
    letI locP' : HasDerivedCategory.{1} (SheafOfModules.{1} RP') := DerivedInstance RP'
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P.left)
    let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'.left)
    let hArtinP := algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P.left)
    let qStack := schemeStackMap q.left
    ∀ (atlasP : SmoothAtlas (schemeStack P.left).toSchPseudofunctor)
      (hq : IsRepresentableWith (HoldsViaSome @Smooth) qStack),
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas
      (X := schemeStack P.left) (S := S.X) (f := p) hP hS a
    let A' := RelativeDmCotangentPresentation.ofSmoothAtlas
      (X := schemeStack P'.left) (S := S.X) (f := p') hP' hS a
    let AQ := RelativeDmCotangentPresentation.ofSmoothAtlas
      (X := schemeStack P'.left) (S := schemeStack P.left) (f := qStack) hP' hArtinP atlasP
    let L := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P.left) S.X
      p hP hS A locP
    let L' := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P'.left) S.X
      p' hP' hS A' locP'
    let Lq := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P'.left) (schemeStack P.left)
      qStack hP' hArtinP AQ locP'
    ∀ (Ω : P.left.Modules) (Ω' : P'.left.Modules) (Ωq : P'.left.Modules)
      (hΩ : Scheme.Modules.isFiniteLocallyFree P.left Ω)
      (hΩ' : Scheme.Modules.isFiniteLocallyFree P'.left Ω')
      (hΩq : Scheme.Modules.isFiniteLocallyFree P'.left Ωq)
      (model : uliftModulePresheaf.{1} P.left.ringCatSheaf.obj Ω.val ≅
        schemeEtaleZariskiModulePresheaf P.left ((DerivedCategory.homologyFunctor _ 0).obj L))
      (model' : uliftModulePresheaf.{1} P'.left.ringCatSheaf.obj Ω'.val ≅
        schemeEtaleZariskiModulePresheaf P'.left ((DerivedCategory.homologyFunctor _ 0).obj L'))
      (modelq : uliftModulePresheaf.{1} P'.left.ringCatSheaf.obj Ωq.val ≅
        schemeEtaleZariskiModulePresheaf P'.left ((DerivedCategory.homologyFunctor _ 0).obj Lq)),
    let idP' : (schemeStack P'.left).toSchPseudofunctor ⟶
        (schemeStack P'.left).toSchPseudofunctor := schemeStackMap (𝟙 P'.left)
    let idP'Iso : idP' ≅ 𝟙 (schemeStack P'.left).toSchPseudofunctor :=
      coneSchemeMapId P'.left
    -- Compare the ambient cotangent complexes over S, then change base to P.
    let μ := (@RelativeDmCotangentDescent (schemeStack P.left) S.X
      (schemeStack P'.left) S.X hP hP' hS hS p p'
      qStack (𝟙 S.X.toSchPseudofunctor) (overS ≪≫ (Bicategory.rightUnitor p').symm)
      A A' locP locP').val
    let μq := (@RelativeDmCotangentDescent (schemeStack P'.left) S.X
      (schemeStack P'.left) (schemeStack P.left) hP' hP' hS hArtinP p' qStack
      idP' p (whiskerRightIso idP'Iso p' ≪≫ (Bicategory.leftUnitor p') ≪≫ overS.symm)
      A' AQ locP' locP').val
    let Ωmap : (Scheme.Modules.pullback q.left).obj Ω ⟶ Ω' :=
      ((@flatSchemeDegreeZeroComparison P.left P'.left q.left inferInstance locP locP'
        L L' Ω Ω' model model').choose_spec.choose_spec μ).exists.choose
    let Ωmapq : (Scheme.Modules.pullback (𝟙 P'.left)).obj Ω' ⟶ Ωq :=
      ((@flatSchemeDegreeZeroComparison P'.left P'.left (𝟙 P'.left) inferInstance locP' locP'
        L' Lq Ω' Ωq model' modelq).choose_spec.choose_spec μq).exists.choose
    let Vq := (Scheme.Modules.pullback i'.left).obj Ωq
    let V := (Scheme.Modules.pullback i.left).obj Ω
    let V' := (Scheme.Modules.pullback i'.left).obj Ω'
    let C := (Over.mk i.left.normalConeToBase)
    let C' := (Over.mk i'.left.normalConeToBase)
    let D := (Over.pullback h.left).obj C
    ∀ (d : (Scheme.Hom.conormal i.left).obj ⟶ V) (d' : (Scheme.Hom.conormal i'.left).obj ⟶ V')
      (j : yoneda.obj C ⟶ LinearForms (Scheme.Hom.conormal i.left).obj (UnitModule U.left))
      (j' : yoneda.obj C' ⟶ LinearForms (Scheme.Hom.conormal i'.left).obj (UnitModule U'.left)),
    ∀ (chartLaws :
      @IsSmoothChartConormalDifferential S.X hS P.left U.left p hP a locP i.left _ Ω model d ∧
      @IsSmoothChartConormalDifferential S.X hS P'.left U'.left p' hP' a locP' i'.left _ Ω' model' d'),
    ∀ (hV : Scheme.Modules.isFiniteLocallyFree U.left V)
      (hV' : Scheme.Modules.isFiniteLocallyFree U'.left V')
      (hVq : Scheme.Modules.isFiniteLocallyFree U'.left Vq),
    let W : FiniteLocallyFreeSheaf U.left := ⟨V, hV⟩
    let W' : FiniteLocallyFreeSheaf U'.left := ⟨V', hV'⟩
    let Wq : FiniteLocallyFreeSheaf U'.left := ⟨Vq, hVq⟩
    let hb := Scheme.Modules.pullback h.left
    let I : Scheme.Modules _ := (Scheme.Hom.conormal i.left).obj
    let I' : Scheme.Modules _ := (Scheme.Hom.conormal i'.left).obj
    let Ih := hb.obj I
    let Vh := hb.obj V
    let eq := congrArg Over.Hom.left sq
    let f : Ih ⟶ I' := conormalSquareMap eq
    let dq : Vh ⟶ V' :=
      (Scheme.Modules.pullbackComp h.left i.left).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr eq.symm).hom.app Ω ≫
        (Scheme.Modules.pullbackComp i'.left q.left).inv.app Ω ≫
        (Scheme.Modules.pullback i'.left).map Ωmap
    let rq : V' ⟶ Vq :=
      (Scheme.Modules.pullback i'.left).map
        ((Scheme.Modules.pullbackId P'.left).inv.app Ω' ≫ Ωmapq)
    let K := DualTotal Wq
    let E' := DualTotal W'
    let E := (Over.pullback h.left).obj (DualTotal W)
    let baseChange := Over.mapPullbackAdj h.left
    let pointD := fun (T : Over U'.left) => (baseChange.homEquiv T C).symm
    let pointE := fun (T : Over U'.left) => (baseChange.homEquiv T (DualTotal W)).symm
    let one := Over.mk (𝟙 U'.left)
    let pointToBase := fun (T : Over U'.left) => (Over.mkIdTerminal (X := U'.left)).from T
    let transport := fun (T : Over U'.left) (M : U.left.Modules)
        (x : (PB ((Over.map h.left).obj T)).obj M ⟶
          (PB ((Over.map h.left).obj T)).obj (UnitModule U.left)) =>
      (Scheme.Modules.pullbackComp T.hom h.left).hom.app M ≫ x ≫
        (Scheme.Modules.pullbackComp T.hom h.left).inv.app (UnitModule U.left) ≫
        (PB T).map (Scheme.Modules.pullbackObjUnitIso h.left).hom
    let eval := fun (T : Over U'.left) (b : T ⟶ D) =>
      transport T I (j.app (op ((Over.map h.left).obj T)) (pointD T b))
    let eval' := fun (T : Over U'.left) (c : T ⟶ C') =>
      show (PB T).obj (Scheme.Hom.conormal i'.left).obj ⟶ (PB T).obj (UnitModule U'.left) from
        j'.app (op T) c
    let tangent := fun (T : Over U'.left) (v : T ⟶ E) =>
      let T0 := (Over.map h.left).obj T
      transport T V (totalSpaceDualHomEquiv W T0 (pointE T v) ≫
        (Scheme.Modules.pullbackObjUnitIso T0.hom).inv)
    let tangent' := fun (T : Over U'.left) (v : T ⟶ E') =>
      totalSpaceDualHomEquiv W' T v ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv
    let relativeTangent := fun (T : Over U'.left) (v : T ⟶ K) =>
      totalSpaceDualHomEquiv Wq T v ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv
    let linear := fun (T : Over U'.left) (r : Γ(T.left, ⊤)) =>
      Scheme.Modules.globalSectionsSmul ((PB T).obj (UnitModule U'.left)) r
    let linePt := fun (T : Over U'.left) (r : Γ(T.left, ⊤)) =>
      (show T ⟶ RelativeLine U'.left from
        Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
          (AffineSpace.homOfVector_over _ _))
    ∀ (act : DualTotal W ⨯ C ⟶ C) (act' : E' ⨯ C' ⟶ C')
      (actD : E ⨯ D ⟶ D) (α : C' ⟶ D)
      (κ : K ⟶ E') (u : E' ⟶ E)
      (zeroE : one ⟶ E) (zeroD : one ⟶ D) (zeroC' : one ⟶ C')
      (scaleC' : RelativeLine U'.left ⨯ C' ⟶ C')
      (scaleD : RelativeLine U'.left ⨯ D ⟶ D),
    ∀ (actionLaws :
      f ≫ d' = hb.map d ≫ dq ∧
      IsNormalConeTangentAction i.left (HodgeAtoms.normalConeAmbientGluingIso i.left) j W d act ∧
      IsNormalConeTangentAction i'.left (HodgeAtoms.normalConeAmbientGluingIso i'.left) j' W' d' act' ∧
      (∀ (O : P.left.affineOpens) (O' : P'.left.affineOpens)
        (le : O'.1 ≤ q.left ⁻¹ᵁ O.1),
        let φ := (q.left.app O.1 ≫ P'.left.presheaf.map (homOfLE le).op).hom
        ∃ hφ : i.left.ker.ideal O ≤ (i'.left.ker.ideal O').comap φ,
        ∀ (T : Scheme.{0}) (c : T ⟶ C'.left)
          (χ : T ⟶ Spec (CommRingCat.of (i'.left.ker.ideal O').AssociatedGraded)),
          c ≫ (HodgeAtoms.normalConeAmbientGluingIso i'.left).hom.left ≫
            pullback.fst (GradedChart i'.left).toBase i'.left = χ ≫ (GradedChart i'.left).cover.f O' →
          c ≫ α.left ≫ pullback.fst C.hom h.left ≫
            (HodgeAtoms.normalConeAmbientGluingIso i.left).hom.left ≫
            pullback.fst (GradedChart i.left).toBase i.left =
            χ ≫ Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map φ hφ)) ≫
              (GradedChart i.left).cover.f O) ∧
      (∀ (T : Over U'.left) (v : T ⟶ E) (c : T ⟶ D),
        pointD T (Act actD v c) = Act act (pointE T v) (pointD T c)) ∧
      (∀ (T : Over U'.left) (v : T ⟶ E') (k : T ⟶ K) (c : T ⟶ C'),
        tangent T (v ≫ u) = (PB T).map dq ≫ tangent' T v ∧
        tangent' T (k ≫ κ) = (PB T).map rq ≫ relativeTangent T k ∧
        eval T (c ≫ α) = (PB T).map f ≫ eval' T c) ∧
      (∀ (T : Over U'.left) (v : T ⟶ E') (c : T ⟶ C'),
        Act act' v c ≫ α = Act actD (v ≫ u) (c ≫ α)) ∧
      Smooth u.left ∧ Surjective u.left ∧
      totalSpaceDualHomEquiv W ((Over.map h.left).obj one) (pointE one zeroE) = 0 ∧
      IsPullback κ (pointToBase K) u zeroE ∧
      Smooth α.left ∧ Surjective α.left ∧
      IsPullback
        (Act act' (Limits.prod.fst (X := K) (Y := C') ≫ κ) Limits.prod.snd)
        Limits.prod.snd α α ∧
      eval one zeroD = 0 ∧
      eval' one zeroC' = 0 ∧
      IsPullback (Act act' κ (pointToBase K ≫ zeroC')) (pointToBase K) α zeroD ∧
      (∀ (T : Over U'.left) (r : Γ(T.left, ⊤)) (c : T ⟶ C') (b : T ⟶ D),
        eval' T (Act scaleC' (linePt T r) c) =
          eval' T c ≫ linear T r ∧
        eval T (Act scaleD (linePt T r) b) =
          eval T b ≫ linear T r ∧
        Act scaleC' (linePt T r) c ≫ α = Act scaleD (linePt T r) (c ≫ α)) ∧
      (∀ (T : Over U'.left) (r : Γ(T.left, ⊤)) (k : T ⟶ K),
        let orbit := Act act' κ (pointToBase K ≫ zeroC')
        let kScaled := (totalSpaceDualHomEquiv Wq T).symm
          (totalSpaceDualHomEquiv Wq T k ≫
            Scheme.Modules.globalSectionsSmul (UnitModule T.left) r)
        kScaled ≫ orbit = Act scaleC' (linePt T r) (k ≫ orbit))),
    let J := Scheme.fppfTopology.over U'.left
    let O := UnitModule U'.left
    ∀ (sourceA sourceB targetA targetB AK : Sheaf J AddCommGrpCat.{0})
      (eA' : sourceA.obj ⋙ forget AddCommGrpCat ≅ LinearForms V' O)
      (eB' : sourceB.obj ⋙ forget AddCommGrpCat ≅ LinearForms I' O)
      (eA : targetA.obj ⋙ forget AddCommGrpCat ≅ LinearForms Vh O)
      (eB : targetB.obj ⋙ forget AddCommGrpCat ≅ LinearForms Ih O)
      (eK : AK.obj ⋙ forget AddCommGrpCat ≅ LinearForms Vq O),
    ∀ (additiveLaws :
      LinearFormsModelAdditive eA' ∧ LinearFormsModelAdditive eB' ∧
      LinearFormsModelAdditive eA ∧ LinearFormsModelAdditive eB ∧
      LinearFormsModelAdditive eK),
    ∀ (δ' : sourceA ⟶ sourceB) (δ : targetA ⟶ targetB) (φ₀ : sourceA ⟶ targetA) (φ₁ : sourceB ⟶ targetB) (ν : AK ⟶ sourceA)
      (comm : δ' ≫ φ₁ = φ₀ ≫ δ) (zero : ν ≫ φ₀ = 0),
    ∀ (dualLaws :
      (ShortComplex.mk ν φ₀ zero).ShortExact ∧
      IsDualLinearFormsMap dq eA' eA φ₀ ∧
      IsDualLinearFormsMap rq eK eA' ν ∧
      IsDualLinearFormsMap f eB' eB φ₁ ∧
      IsDualLinearFormsMap d' eA' eB' δ' ∧
      IsDualLinearFormsMap (hb.map d) eA eB δ),
    ∃ (source target : LocallyDiscrete (Over U'.left)ᵒᵖ ⥤ᵖ Cat.{1, 1})
      (quotientMap : source ⟶ target)
      (presentation : SmoothAmbientConeQuotientPresentation U'.left source target),
      SmoothAmbientConeComparisonWitness S hS P P' U U' p p' hp hp' i i' h q overS sq a
        source target quotientMap presentation ∧
      presentation.V' = V' ∧ presentation.I' = I' ∧
      presentation.V = Vh ∧ presentation.I = Ih ∧
      presentation.A' = sourceA ∧ presentation.B' = sourceB ∧
      presentation.A = targetA ∧ presentation.B = targetB ∧
      HEq presentation.formsA' eA' ∧ HEq presentation.formsB' eB' ∧
      HEq presentation.formsA eA ∧ HEq presentation.formsB eB ∧
      HEq presentation.δ' δ' ∧ HEq presentation.δ δ ∧
      presentation.sourceCone = yoneda.obj C' ∧
      presentation.targetCone = yoneda.obj D ∧
      HEq presentation.sourceConeMap (fun T c => eB'.inv.app (op T) (eval' T c)) ∧
      HEq presentation.targetConeMap (fun T c => eB.inv.app (op T) (eval T c)) := by
  refine fun atlasP hq => ?_
  refine fun Ω Ω' Ωq hΩ hΩ' hΩq model model' modelq => ?_
  refine fun d d' j j' chartLaws hV hV' hVq => ?_
  refine fun act act' actD α κ u zeroE zeroD zeroC' scaleC' scaleD actionLaws => ?_
  refine fun sourceA sourceB targetA targetB AK eA' eB' eA eB eK additiveLaws => ?_
  refine fun δ' δ φ₀ φ₁ ν comm zero dualLaws => ?_
  have hatlas (R : SmoothAmbientConeQuotient.ConeQuotientSetup U'.left) :
      ∃ a : Cones.EquivariantMorphism R.coneScaling.1 R.quotientAction, a.φ = R.atlasTrans :=
    ⟨R.equivariantAtlasOf R.atlas_mul_comparison R.atlas_pull_comparison,
      R.equivariantAtlasOf_φ R.atlas_mul_comparison R.atlas_pull_comparison⟩
  have hCore :=
    quotientPresentationOfGradedComparison P P' U U' i i' h q hatlas
      (fun R => R.equivariantAtlas_fiberwiseTriv)
      (fun _ _ D => ⟨D.G_eq, D.G_eq_phi⟩) _ _ _ d d' j j' hV hV' hVq _ _ _
      act act' actD α κ u zeroE zeroD zeroC' scaleC' scaleD actionLaws
      sourceA sourceB targetA targetB AK eA' eB' eA eB eK additiveLaws
      δ' δ φ₀ φ₁ ν comm zero dualLaws
  obtain ⟨source, target, F, pres, hF, hData, rest⟩ := hCore.unfold
  refine exists4_intro source target F pres ⟨⟨hF, ?_⟩, rest⟩
  apply exists2_intro atlasP hq
  apply exists9_intro Ω Ω' Ωq hΩ hΩ' hΩq model model' modelq
  apply exists4_and2_exists3_intro d d' j j' chartLaws.1 chartLaws.2 hV hV' hVq
  apply exists11_intro act act' actD α κ u zeroE zeroD zeroC' scaleC' scaleD
  refine and19_append actionLaws ?_
  apply exists10_intro sourceA sourceB targetA targetB AK eA' eB' eA eB eK
  refine and5_append additiveLaws ?_
  apply exists7_intro δ' δ φ₀ φ₁ ν comm zero
  refine and6_append dualLaws ?_
  exact hData

end HodgeAtoms.Stack
