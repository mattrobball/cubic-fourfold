module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.mixed_cone_specialization_gysin.api
public import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_snd
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
public import Mathlib.Algebra.Category.ModuleCat.Presheaf

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
  {hM : IsSeparatedDMFiniteType M} {hB : SmoothAlgebraicStackOfDimension B b}
  {p : StackOver.Hom M B} {E : RelativePerfectObstructionTheory p.left hM.1 hB.1}
  {r₁ r₀ : ℕ} {F : StackOver (Spec (CommRingCat.of k))} {hF : IsSeparatedDMFiniteType F}
  {w : StackOver.Hom F M} {s : ℕ} {N : StackFiniteLocallyFreeModule F.X}

/-- Pushing the cast induced by `h : P = Q` through the map of the composite with the
forgetful functor on abelian groups. -/
private theorem cast_mapComposite {P Q : (Pseudofunctor.CoGrothendieck F.X.toSchPseudofunctor)ᵒᵖ ⥤ AddCommGrpCat}
    (h : P = Q) {x y : (Pseudofunctor.CoGrothendieck F.X.toSchPseudofunctor)ᵒᵖ} (g : x ⟶ y)
    (v : (P ⋙ CategoryTheory.forget AddCommGrpCat).obj x) :
    cast (congrArg (fun R => (R ⋙ CategoryTheory.forget AddCommGrpCat).obj y) h)
        ((P ⋙ CategoryTheory.forget AddCommGrpCat).map g v) =
      (Q ⋙ CategoryTheory.forget AddCommGrpCat).map g
        (cast (congrArg (fun R => (R ⋙ CategoryTheory.forget AddCommGrpCat).obj x) h) v) := by
  cases h
  rfl

/-- The section of the biproduct bundle's second factor over the total space of the biproduct
bundle, given on a scheme slice by applying the second projection `(w* H.M₁) ⊕ N → N` to the
universal section. This is the section that the projection `pr` of the mixed cone comparison
is the total space of. -/
noncomputable def mixedConeSpecializationGysin_biprodSection
    {H : BehrendFantechiConeWitness hM hB p E r₁ r₀}
    (Lbundle : AlgebraicVectorBundleTotalSpaceZeroSection F.X hF.1 (r₁ + s)
      (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N)) :
    ∀ y : (cartesianBundleSectionStack F.X (bundleSectionSheaf F.X
        (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N))).1.toSchPseudofunctor.CoGrothendieck,
      ((bundleSectionSheaf F.X N).obj ⋙ CategoryTheory.forget AddCommGrpCat).obj
        (op ((map (cartesianBundleSectionStack F.X (bundleSectionSheaf F.X
          (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N))).2.1).obj y)) :=
  fun y => cast (congrArg (fun R => (R ⋙ CategoryTheory.forget AddCommGrpCat).obj
        (op ((map (cartesianBundleSectionStack F.X (bundleSectionSheaf F.X
          (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N))).2.1).obj y)))
      (bundleSectionSheaf_obj F.X N).symm)
    ((CategoryTheory.Functor.whiskerRight
        ((PresheafOfModules.toPresheaf _).map
          (stackFiniteLocallyFree_biprod_snd _ _).val)
        (CategoryTheory.forget AddCommGrpCat)).app
      (op ((map (cartesianBundleSectionStack F.X (bundleSectionSheaf F.X
        (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N))).2.1).obj y))
      (Lbundle.universal.1 (op y)))

/-- The section `mixedConeSpecializationGysin_biprodSection Lbundle` is natural: it is a
section of the `N`-bundle pulled back along the projection of the biproduct bundle. -/
theorem mixedConeSpecializationGysin_biprodSection_natural
    {H : BehrendFantechiConeWitness hM hB p E r₁ r₀}
    (Lbundle : AlgebraicVectorBundleTotalSpaceZeroSection F.X hF.1 (r₁ + s)
      (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N)) :
    ∀ {y' y : (cartesianBundleSectionStack F.X (bundleSectionSheaf F.X
        (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N))).1.toSchPseudofunctor.CoGrothendieck}
      (f : y' ⟶ y),
      mixedConeSpecializationGysin_biprodSection (hF := hF) Lbundle y' =
        ((bundleSectionSheaf F.X N).obj ⋙ CategoryTheory.forget AddCommGrpCat).map
          ((map (cartesianBundleSectionStack F.X (bundleSectionSheaf F.X
            (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N))).2.1).map f).op
          (mixedConeSpecializationGysin_biprodSection (hF := hF) Lbundle y) := by
  intro y' y f
  let total := stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N
  let p : (cartesianBundleSectionStack F.X (bundleSectionSheaf F.X total)).1.toSchPseudofunctor ⟶
      F.X.toSchPseudofunctor :=
    (cartesianBundleSectionStack F.X (bundleSectionSheaf F.X total)).2.1
  let sndMap : (PresheafOfModules.presheaf total.carrier.val) ⟶
      (PresheafOfModules.presheaf N.carrier.val) :=
    (PresheafOfModules.toPresheaf _).map (stackFiniteLocallyFree_biprod_snd _ _).val
  let φ := (Pseudofunctor.CoGrothendieck.map p).map f
  have huniq : Lbundle.universal.1 (op y') =
      ((PresheafOfModules.presheaf total.carrier.val) ⋙
          CategoryTheory.forget AddCommGrpCat).map φ.op (Lbundle.universal.1 (op y)) := by
    have h := Lbundle.universal.2 f.op
    have hcomp : (((map p).op ⋙
          (PresheafOfModules.presheaf total.carrier.val) ⋙ CategoryTheory.forget AddCommGrpCat).map
          f.op) (Lbundle.universal.1 (op y)) =
        ((PresheafOfModules.presheaf total.carrier.val) ⋙
            CategoryTheory.forget AddCommGrpCat).map φ.op (Lbundle.universal.1 (op y)) := by
      rfl
    rw [hcomp] at h
    exact h.symm
  show cast (congrArg (fun R => (R ⋙ CategoryTheory.forget AddCommGrpCat).obj
          (op ((map p).obj y'))) (bundleSectionSheaf_obj F.X N).symm)
        ((CategoryTheory.Functor.whiskerRight sndMap
          (CategoryTheory.forget AddCommGrpCat)).app (op ((map p).obj y'))
          (Lbundle.universal.1 (op y'))) =
      ((bundleSectionSheaf F.X N).obj ⋙ CategoryTheory.forget AddCommGrpCat).map φ.op
        (cast (congrArg (fun R => (R ⋙ CategoryTheory.forget AddCommGrpCat).obj
            (op ((map p).obj y))) (bundleSectionSheaf_obj F.X N).symm)
          ((CategoryTheory.Functor.whiskerRight sndMap
            (CategoryTheory.forget AddCommGrpCat)).app (op ((map p).obj y))
            (Lbundle.universal.1 (op y))))
  rw [huniq]
  rw [← cast_mapComposite (bundleSectionSheaf_obj F.X N).symm φ.op
    ((CategoryTheory.Functor.whiskerRight sndMap
      (CategoryTheory.forget AddCommGrpCat)).app (op ((map p).obj y))
      (Lbundle.universal.1 (op y)))]
  congr 1
  show (CategoryTheory.forget AddCommGrpCat).map (sndMap.app (op ((map p).obj y')))
      ((CategoryTheory.forget AddCommGrpCat).map
        ((PresheafOfModules.presheaf total.carrier.val).map φ.op) (Lbundle.universal.1 (op y))) =
    (CategoryTheory.forget AddCommGrpCat).map
      ((PresheafOfModules.presheaf N.carrier.val).map φ.op)
      ((CategoryTheory.forget AddCommGrpCat).map (sndMap.app (op ((map p).obj y)))
        (Lbundle.universal.1 (op y)))
  have hcomp : ∀ {a b c : AddCommGrpCat} (g : b ⟶ c) (h : a ⟶ b) (x : a),
      (CategoryTheory.forget AddCommGrpCat).map g
          ((CategoryTheory.forget AddCommGrpCat).map h x) =
        (CategoryTheory.forget AddCommGrpCat).map (h ≫ g) x :=
    fun g h x => rfl
  rw [hcomp (sndMap.app (op ((map p).obj y')))
        ((PresheafOfModules.presheaf total.carrier.val).map φ.op) _,
    hcomp ((PresheafOfModules.presheaf N.carrier.val).map φ.op)
      (sndMap.app (op ((map p).obj y))) _]
  have hnat : sndMap.app (op ((map p).obj y)) ≫
        (PresheafOfModules.presheaf N.carrier.val).map φ.op =
      (PresheafOfModules.presheaf total.carrier.val).map φ.op ≫ sndMap.app (op ((map p).obj y')) :=
    (sndMap.naturality φ.op).symm
  rw [hnat]

/-- The projection from the total space of the biproduct bundle on `F` to the total space of
`G.bundle`, covering the identity of `F`: on sections it evaluates the second projection
`(w* H.M₁) ⊕ N → N` on the universal section of the total bundle. This is the map `pr` of the
mixed cone comparison. -/
noncomputable def mixedConeSpecializationGysin_bundleProjection
    {H : BehrendFantechiConeWitness hM hB p E r₁ r₀}
    (G : NormalConeEmbeddingInBundle w hF s N)
    (Lbundle : AlgebraicVectorBundleTotalSpaceZeroSection F.X hF.1 (r₁ + s)
      (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N)) :
    StackOver.Hom (bundleTotalSpace hF.1 Lbundle) (bundleTotalSpace hF.1 G.bundle) := by
  classical
  let total := stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N
  let p : (cartesianBundleSectionStack F.X (bundleSectionSheaf F.X total)).1.toSchPseudofunctor ⟶
      F.X.toSchPseudofunctor :=
    (cartesianBundleSectionStack F.X (bundleSectionSheaf F.X total)).2.1
  refine Over.homMk (cartesianBundleSectionStack_lift (bundleSectionSheaf F.X N) p
    (mixedConeSpecializationGysin_biprodSection (hF := hF) Lbundle)
    (mixedConeSpecializationGysin_biprodSection_natural (hF := hF) Lbundle)) ?_
  set fPr := cartesianBundleSectionStack_lift (bundleSectionSheaf F.X N) p
    (mixedConeSpecializationGysin_biprodSection (hF := hF) Lbundle)
    (mixedConeSpecializationGysin_biprodSection_natural (hF := hF) Lbundle) with hfPr
  change fPr.vcomp (G.bundle.proj.vcomp F.toBase) = Lbundle.proj.vcomp F.toBase
  rw [vcomp_assoc_schemeStack fPr G.bundle.proj F.toBase]
  have hLp : fPr.vcomp G.bundle.proj = Lbundle.proj := by
    have h := cartesianBundleSectionStack_lift_proj (bundleSectionSheaf F.X N) p
      (mixedConeSpecializationGysin_biprodSection (hF := hF) Lbundle)
      (mixedConeSpecializationGysin_biprodSection_natural (hF := hF) Lbundle)
    rwa [← hfPr] at h
  rw [hLp]

/-- The underlying strong transformation of the projection composes with the projection of
`G.bundle` to the projection of the biproduct bundle. -/
theorem mixedConeSpecializationGysin_bundleProjection_proj
    {H : BehrendFantechiConeWitness hM hB p E r₁ r₀}
    (G : NormalConeEmbeddingInBundle w hF s N)
    (Lbundle : AlgebraicVectorBundleTotalSpaceZeroSection F.X hF.1 (r₁ + s)
      (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N)) :
    (mixedConeSpecializationGysin_bundleProjection G Lbundle).left.vcomp G.bundle.proj =
      Lbundle.proj := by
  classical
  let total := stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N
  let p : (cartesianBundleSectionStack F.X (bundleSectionSheaf F.X total)).1.toSchPseudofunctor ⟶
      F.X.toSchPseudofunctor :=
    (cartesianBundleSectionStack F.X (bundleSectionSheaf F.X total)).2.1
  show (cartesianBundleSectionStack_lift (bundleSectionSheaf F.X N) p
      (mixedConeSpecializationGysin_biprodSection (hF := hF) Lbundle)
      (mixedConeSpecializationGysin_biprodSection_natural (hF := hF) Lbundle)).vcomp
    G.bundle.proj =
    Lbundle.proj
  exact cartesianBundleSectionStack_lift_proj (bundleSectionSheaf F.X N) p
    (mixedConeSpecializationGysin_biprodSection (hF := hF) Lbundle)
    (mixedConeSpecializationGysin_biprodSection_natural (hF := hF) Lbundle)

end HodgeAtoms
