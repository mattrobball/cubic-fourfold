module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_cone_realizes_obstruction_arrow

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConePresentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.presentationCompatibleSubconeInclusion
public import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

attribute [local instance] smallEtaleHasDerivedCategory


variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)


/-- A relative cone presentation together with its identifications with the dual resolution,
the quotient map, and the geometry of the pulled-back cone. -/
structure BehrendFantechiConeWitness
    {X B : StackOver S} {b : ℤ}
    (hX : DM X) (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) (r₁ r₀ : ℕ) : Type 2 where
  presentation : BehrendFantechiConePresentation hX hB p E r₁ r₀
  M₁ : StackFiniteLocallyFreeModule X.X
  M₀ : StackFiniteLocallyFreeModule X.X
  δ : M₀.carrier ⟶ M₁.carrier
  V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r₁ M₁
  V₀ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r₀ M₀
  bundleEq : presentation.bundle = ⟨V₁.total, V₁.proj.vcomp X.toBase⟩
  projectionEq : bundleEq ▸ presentation.projection =
    (Over.homMk V₁.proj rfl : StackOver.Hom ⟨V₁.total, V₁.proj.vcomp X.toBase⟩ X)
  /-- The two dual identifications of the finite locally free modules with the two
  terms of the dual resolution. -/
  dualIso₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
      (stackFiniteLocallyFree_toEtale M₀) ≅ (E.resolution.X 0).dual
  dualIso₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
      (stackFiniteLocallyFree_toEtale M₁) ≅ (E.resolution.X (-1)).dual
  /-- The dual identifications are compatible with the obstruction arrow. -/
  dualIsoEq : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
        (stackFiniteLocallyFree_toEtaleMap δ) ≫ dualIso₁.hom =
      dualIso₀.hom ≫ (MonoidalClosed.pre (E.resolution.d (-1) 0)).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X.X.toSchPseudofunctor)))
  /-- The canonical map from sections to the abelian quotient stack. -/
  quotientChartMap :
    let J := (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology
    let forgetMod := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
    let A₀ := forgetMod.obj M₀.carrier
    let A₁ := forgetMod.obj M₁.carrier
    let dAb : A₀ ⟶ A₁ := forgetMod.map δ
    let Q := abelianQuotientStack J A₀ A₁ dAb
    let F := A₁.obj ⋙ CategoryTheory.forget AddCommGrpCat
    let sections := ((CategoryTheory.Pseudofunctor.ofPresheaf.{1} F).comp
      (catObjectULift.{1})).comp (catULift.{1})
    sections ⟶ Q
  /-- The trivializations of the quotient chart; `quotientRestriction` is their
  compatibility with restriction. -/
  quotientTrivialization :
    let J := (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology
    let forgetMod := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
    let A₀ := forgetMod.obj M₀.carrier
    let A₁ := forgetMod.obj M₁.carrier
    let dAb : A₀ ⟶ A₁ := forgetMod.map δ
    let F := A₁.obj ⋙ CategoryTheory.forget AddCommGrpCat
    let sections := ((CategoryTheory.Pseudofunctor.ofPresheaf.{1} F).comp
      (catObjectULift.{1})).comp (catULift.{1})
    ∀ (U : X.X.toSchPseudofunctor.CoGrothendieck) (b : sections.obj ⟨op U⟩),
      QuotientObject.Trivialization J A₀ A₁ dAb U
        ((quotientChartMap.app ⟨op U⟩).toFunctor.obj b)
        (pt F (show ULift.{1}
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{1} F).obj ⟨op U⟩) from b).down)
  quotientRestriction :
    let forgetMod := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
    let A₀ := forgetMod.obj M₀.carrier
    let A₁ := forgetMod.obj M₁.carrier
    let F := A₁.obj ⋙ CategoryTheory.forget AddCommGrpCat
    let sections := ((CategoryTheory.Pseudofunctor.ofPresheaf.{1} F).comp
      (catObjectULift.{1})).comp (catULift.{1})
    ∀ {U V : X.X.toSchPseudofunctor.CoGrothendieck}
      (g : V ⟶ U)
      (b : sections.obj ⟨op U⟩) (W : (Over V)ᵒᵖ),
        ((quotientChartMap.naturality g.op.toLoc).hom.toNatTrans.app b).toIso.hom.hom.hom.app W
          ((quotientTrivialization V ((sections.map g.op.toLoc).toFunctor.obj b)).iso.hom.hom.hom.app W
            (abelianSheafToGrpSheafObjEquiv (A₀.over V) W 1)) =
        (quotientTrivialization U b).iso.hom.hom.hom.app (op ((Over.map g).obj W.unop))
          (abelianSheafToGrpSheafObjEquiv (A₀.over U) (op ((Over.map g).obj W.unop)) 1)
  /-- The chart comparison identifying the presenting quotient with the chart. -/
  quotientChartEquiv :
    let J := (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology
    let forgetMod := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
    let A₀ := forgetMod.obj M₀.carrier
    let A₁ := forgetMod.obj M₁.carrier
    let dAb : A₀ ⟶ A₁ := forgetMod.map δ
    let Q := abelianQuotientStack J A₀ A₁ dAb
    presentation.ambient.X.toSchPseudofunctor.CoGrothendieck ≌ Q.CoGrothendieck
  quotientChartSections :
    let forgetMod := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
    let A₁ := forgetMod.obj M₁.carrier
    let F := A₁.obj ⋙ CategoryTheory.forget AddCommGrpCat
    let sections := ((CategoryTheory.Pseudofunctor.ofPresheaf.{1} F).comp
      (catObjectULift.{1})).comp (catULift.{1})
    V₁.total.toSchPseudofunctor.CoGrothendieck ⥤ sections.CoGrothendieck
  /-- The chart equivalence lies over the cone projection. -/
  quotientHeQ :
    let J := (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology
    let forgetMod := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
    let A₀ := forgetMod.obj M₀.carrier
    let A₁ := forgetMod.obj M₁.carrier
    let dAb : A₀ ⟶ A₁ := forgetMod.map δ
    let Q := abelianQuotientStack J A₀ A₁ dAb
    quotientChartEquiv.functor ⋙ Pseudofunctor.CoGrothendieck.forget Q ≅
      Pseudofunctor.CoGrothendieck.map presentation.cone.p
  /-- The section functor lies over the bundle projection. -/
  quotientSectionProjection :
    let forgetMod := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
    let A₁ := forgetMod.obj M₁.carrier
    let F := A₁.obj ⋙ CategoryTheory.forget AddCommGrpCat
    let sections := ((CategoryTheory.Pseudofunctor.ofPresheaf.{1} F).comp
      (catObjectULift.{1})).comp (catULift.{1})
    quotientChartSections ⋙ Pseudofunctor.CoGrothendieck.forget sections =
      Pseudofunctor.CoGrothendieck.map V₁.proj
  /-- The bundle projection is the triangle of the quotient with the cone. -/
  quotientTriangle :
    let qMap : StackInGroupoids.Hom V₁.total presentation.ambient.X :=
      (bundleEq ▸ presentation.quotient).left
    (qMap ≫ presentation.cone.p : V₁.total.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ V₁.proj
  /-- The quotient map under the chart equivalence is the section map. -/
  quotientCommutation :
    let qMap : StackInGroupoids.Hom V₁.total presentation.ambient.X :=
      (bundleEq ▸ presentation.quotient).left
    Pseudofunctor.CoGrothendieck.map qMap ⋙ quotientChartEquiv.functor ≅
      quotientChartSections ⋙ Pseudofunctor.CoGrothendieck.map quotientChartMap
  /-- The section functor preserves the universal section. -/
  quotientUniversalSection :
    let forgetMod := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
    let A₁ := forgetMod.obj M₁.carrier
    let F := A₁.obj ⋙ CategoryTheory.forget AddCommGrpCat
    ∀ y, HEq (pt F (show ULift.{1}
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{1} F).obj
          ⟨op (quotientChartSections.obj y).base⟩)
        from (quotientChartSections.obj y).fiber).down)
      (V₁.universal.1 (op y))
  /-- The chart identities at the universal section. -/
  quotientCommutationLaw :
    let J := (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology
    let forgetMod := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))
    let A₀ := forgetMod.obj M₀.carrier
    let A₁ := forgetMod.obj M₁.carrier
    let dAb : A₀ ⟶ A₁ := forgetMod.map δ
    let Q := abelianQuotientStack J A₀ A₁ dAb
    let qMap : StackInGroupoids.Hom V₁.total presentation.ambient.X :=
      (bundleEq ▸ presentation.quotient).left
    ∀ y, (Pseudofunctor.CoGrothendieck.forget Q).map (quotientCommutation.hom.app y) ≫
        eqToHom (Functor.congr_obj quotientSectionProjection y) =
      quotientHeQ.hom.app ((Pseudofunctor.CoGrothendieck.map qMap).obj y) ≫
        (totalModificationComponent quotientTriangle y).hom
  /-- The geometric hypotheses for forming the intrinsic cone of this morphism. -/
  geometry : E.ConeHypotheses hX hB p r₁ r₀
  /-- The actual dual of the full obstruction arrow embeds the graded cone used
  by the zero-section calculation, with the chart map of the displayed bundle. -/
  realizesMorphism : BfConeRealizesObstructionArrow.{0, 0} hX.1 hB.1 p E presentation.cone V₁
    (bundleEq ▸ presentation.quotient).left
  /-- The projection from the inverse-image cone to the embedded cone. -/
  conePullbackMap : StackInGroupoids.Hom
    (presentation.cone.subcone.inverseImage presentation.quotient.left).toStack
    presentation.cone.subcone.toStack
  /-- The 2-Cartesian square of the inverse-image cone. -/
  conePullbackSquare :
    TwoCartesianSquare (presentationCompatibleSubconeInclusion presentation.cone)
      presentation.quotient.left
  conePullbackApex : conePullbackSquare.apex =
      (presentation.cone.subcone.inverseImage presentation.quotient.left).toStack.toSchPseudofunctor
  conePullbackFst : HEq conePullbackSquare.fst conePullbackMap
  conePullbackSnd :
    let P : presentation.bundle.X.toSchPseudofunctor.ObjectProperty :=
      (presentation.cone.subcone.inverseImage presentation.quotient.left).objects
    letI : P.IsClosedUnderMapObj :=
      (presentation.cone.subcone.inverseImage presentation.quotient.left).isClosedUnderMapObj
    HEq conePullbackSquare.snd P.ι
  coneDimension :
    let C₁ :=
      (presentation.cone.subcone.inverseImage presentation.quotient.left).toStackOver
        presentation.bundle
    ∀ x : GeometricPoint C₁.X, HasDimensionAt C₁ x (b + (r₀ : ℤ))


end HodgeAtoms.Stack
