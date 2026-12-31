module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.conormal_transport.normalization
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.presentation_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section Ringed

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {A B : Sheaf J CommRingCat.{u + 1}} {A' B' : Sheaf K CommRingCat.{u + 1}}
  (φ : A ⟶ B) (φ' : A' ⟶ B') (g : Sheaf.RingedToposMorphism B B')
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]

/-- A conormal coefficient map agrees with the ring square on classes of local sections. -/
def isConormalSectionMap
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (c : (modulePullback B B' g).obj (cotangentKernelInQuotientRing φ) ⟶
        cotangentKernelInQuotientRing φ') : Prop :=
  ∀ (V : C) (U : D) (p : (g.geometric.L.obj
          ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
        (s : (cotangentKernelInSourceRing φ).val.obj (op V))
        (s' : (cotangentKernelInSourceRing φ').val.obj (op U)),
        cotangentKernelSectionValue φ' s' =
            cotangentPulledBackRingSections g.geometric a p (cotangentKernelSectionValue φ s) →
          (c.val.app (op U)).hom (modulePullbackPointValue g _ p (cotangentKernelSectionClass φ s)) =
            cotangentKernelSectionClass φ' s'

/-- Compatibility of the two square-zero projections in cotangent models with the
pullback of the kernel on sections. -/
def IsConormalBaseChange
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    {L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B))}
    {L' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B'))}
    (l : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ) ≅ L)
    (l' : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ') ≅ L')
    (d : (ringedToposTotalLeftPullback B B' g).obj L ⟶ L')
    : Prop :=
    ∀ (hs : Sheaf.IsLocallySurjective φ) (hq : cotangentStructureKernelSquareZero φ)
      (hs' : Sheaf.IsLocallySurjective φ') (hq' : cotangentStructureKernelSquareZero φ'),
    let e := cotangentSquareZeroQuotientTruncation.{u+1} φ hs hq
    let e' := cotangentSquareZeroQuotientTruncation.{u+1} φ' hs' hq'
    ∃ c : (modulePullback B B' g).obj (cotangentKernelInQuotientRing φ) ⟶
        cotangentKernelInQuotientRing φ',
      isConormalSectionMap φ φ' g a c ∧
      d ≫ l'.inv ≫ conormalTruncationMap e' =
        (ringedToposTotalLeftPullback B B' g).map (l.inv ≫ conormalTruncationMap e) ≫
          ringedToposSinglePullbackComparison g (-1) _ ≫
          (DerivedCategory.singleFunctor _ (-1)).map c

/-- The kernel map on sections also computes the conormal projection in arbitrary
cotangent presentations, without choosing truncation isomorphisms for the models. -/
theorem conormalTruncationMap_of_descent
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    {L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B))}
    {L' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B'))}
    (l : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ) ≅ L)
    (l' : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ') ≅ L')
    (d : (ringedToposTotalLeftPullback B B' g).obj L ⟶ L')
    (hd : (ringedToposTotalLeftPullback B B' g).map l.hom ≫ d ≫ l'.inv =
      ringedToposCotangentMap φ φ' g a comm)
    {e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧}
    {e' : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ')) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ'))⟦(1 : ℤ)⟧}
    (he : isCotangentConormalTruncation φ e) (he' : isCotangentConormalTruncation φ' e') :
    ∃ c : (modulePullback B B' g).obj (cotangentKernelInQuotientRing φ) ⟶
        cotangentKernelInQuotientRing φ',
      isConormalSectionMap φ φ' g a c ∧
      d ≫ l'.inv ≫ conormalTruncationMap e' =
        (ringedToposTotalLeftPullback B B' g).map (l.inv ≫ conormalTruncationMap e) ≫
          ringedToposSinglePullbackComparison g (-1) _ ≫
          (DerivedCategory.singleFunctor _ (-1)).map c := by
  obtain ⟨c, hc, hsq⟩ := exists_conormalTruncationMap_baseChange φ φ' g a comm he he'
  refine ⟨c, hc, ?_⟩
  have h₃ := ((Iso.inv_comp_eq ((ringedToposTotalLeftPullback B B' g).mapIso l)).mpr hd.symm).symm
  rw [← Category.assoc, h₃, Category.assoc, hsq, Functor.map_comp, Category.assoc]
  rfl

end Ringed

set_option hygiene false in
set_option quotPrecheck false in
/-- Modules on the small étale site of a stack. -/
local notation "EtaleModules" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

set_option backward.isDefEq.respectTransparency false in
/-- Descent to a thickening followed by its conormal projection is the pullback of
the original projection followed by a coefficient map with prescribed values on sections. -/
theorem traceKernel_curve_conormal {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hX' : IsDeligneMumford X') (hS' : IsDeligneMumford S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (γ : g ≫ f ≅ f' ≫ h)
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
    [HasDerivedCategory.{u + 1} (EtaleModules X)] [HasDerivedCategory.{u + 1} (EtaleModules X')] :
    let G := inducedEtaleRingedToposMorphism g hX hX'
    let F := inducedEtaleRingedToposMorphism f hS hX
    let F' := inducedEtaleRingedToposMorphism f' hS' hX'
    let H := inducedEtaleRingedToposMorphism h hS hS'
    let φ := F.structureMap
    let φ' := F'.structureMap
    let σ := (ringedToposIsoSymm (etaleRingedToposCompositionIso f g hS hX hX')).trans
      ((etaleRingedToposTwoCellIso hS hX' γ).trans
        (etaleRingedToposCompositionIso h f' hS hS' hX'))
    let a := RingedToposMorphism.squareBaseRingMap F F' H G σ
    let d := (RelativeDmCotangentDescent hX hX' hS.isAlgebraicStack hS'.isAlgebraicStack
      f f' g h γ A A').val
    IsConormalBaseChange φ φ' G a.1 (dmCotangentPresentationIso hX hS f A)
      (dmCotangentPresentationIso hX' hS' f' A') d := by
  intro G F F' H φ φ' σ a d
  unfold IsConormalBaseChange
  intro hs hq hs' hq' e e'
  have he := cotangentSquareZeroQuotientTruncation_isCotangentConormalTruncation φ hs hq
  have he' := cotangentSquareZeroQuotientTruncation_isCotangentConormalTruncation φ' hs' hq'
  exact conormalTruncationMap_of_descent φ φ' G a.1 a.2
    (dmCotangentPresentationIso hX hS f A) (dmCotangentPresentationIso hX' hS' f' A') d
    ((dmCotangentPresentationIso_descent hX hS hX' hS' (g := g) (h := h) γ A A').trans
      (ringedToposCotangentBaseChange_def F F' H G σ)) he he'

end HodgeAtoms.Stack
