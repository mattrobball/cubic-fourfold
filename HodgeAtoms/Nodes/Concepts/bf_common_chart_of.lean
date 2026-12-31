module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
public import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Cell(" A ", " B "; " f ", " g ")" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor A) (G := StackInGroupoids.toSchPseudofunctor B)) f g

/-- For a finite locally free module `N` on `X`, a total space `V` of `N`, a marked cone
witness `G'` on `X`, and a carrier map `π : N.carrier ⟶ G'.M₁.carrier`, applying `π` to the
universal section of `V`, lifting to the section stack of `G'`, and transporting along the
bundle equality of `G'` gives a morphism `g' : U → G'.presentation.bundle` over `X` up to an
invertible 2-cell. The returned section `sπ` is the image of the universal section under `π`,
and `g'` realizes the corresponding Cell over `X`. -/
@[blueprint "bf_common_chart_of"]
theorem bfCommonChartOf {k : Type} [Field k]
    {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    {E' : RelativePerfectObstructionTheory p.left hX.1 hB.1} {r₁' r₀' : ℕ}
    (G' : BehrendFantechiConeWitness hX hB p E' r₁' r₀')
    {N : StackFiniteLocallyFreeModule X.X} {n : ℕ}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 n N)
    (π : N.carrier ⟶ G'.M₁.carrier) :
    ∃ (π0 : StackOver.Hom ⟨V.total, V.proj.vcomp X.toBase⟩
        ⟨G'.V₁.total, G'.V₁.proj.vcomp X.toBase⟩)
      (g' : StackOver.Hom ⟨V.total, V.proj.vcomp X.toBase⟩ G'.presentation.bundle)
      (sπ : ∀ y : V.total.toSchPseudofunctor.CoGrothendieck,
        ((bundleSectionSheaf X.X G'.M₁).obj ⋙ CategoryTheory.forget AddCommGrpCat).obj
          (Opposite.op ((Pseudofunctor.CoGrothendieck.map V.proj).obj y)))
      (hsπ : ∀ {y' y : V.total.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
        sπ y' = ((bundleSectionSheaf X.X G'.M₁).obj ⋙
          CategoryTheory.forget AddCommGrpCat).map
          ((Pseudofunctor.CoGrothendieck.map V.proj).map f).op (sπ y)),
      (g' = G'.bundleEq.symm ▸ π0) ∧
      π0.left = cartesianBundleSectionStack_lift (bundleSectionSheaf X.X G'.M₁) V.proj sπ hsπ ∧
      (∀ y, sπ y = ((bundleSectionSheaf_obj X.X G'.M₁).symm ▸
        (fun z : V.total.toSchPseudofunctor.CoGrothendieck =>
          π.val.app _ (V.universal.1 (Opposite.op z))) y)) ∧
      Nonempty Cell(V.total, X.X; g'.left.vcomp G'.presentation.projection.left, V.proj) := by
  let U : StackOver (Spec (CommRingCat.of k)) := ⟨V.total, V.proj.vcomp X.toBase⟩
  let φmod : N.carrier ⟶ G'.M₁.carrier := π
  let s0 : ∀ y : V.total.toSchPseudofunctor.CoGrothendieck,
      ((G'.M₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj
        (Opposite.op ((Pseudofunctor.CoGrothendieck.map V.proj).obj y))) :=
    fun y => φmod.val.app _ (V.universal.1 (Opposite.op y))
  have hs0 : ∀ {y' y : V.total.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      s0 y' = ((G'.M₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((Pseudofunctor.CoGrothendieck.map V.proj).map f).op) (s0 y) := by
    intro y' y f
    have huniv := V.universal.2 f.op
    have hnat := ConcreteCategory.congr_hom
      (φmod.val.naturality ((Pseudofunctor.CoGrothendieck.map V.proj).map f).op)
      (V.universal.1 (Opposite.op y))
    show φmod.val.app _ (V.universal.1 (Opposite.op y')) = _
    rw [← huniv]
    exact hnat
  let s : ∀ y : V.total.toSchPseudofunctor.CoGrothendieck,
      ((bundleSectionSheaf X.X G'.M₁).obj ⋙ CategoryTheory.forget AddCommGrpCat).obj
        (Opposite.op ((Pseudofunctor.CoGrothendieck.map V.proj).obj y)) :=
    (bundleSectionSheaf_obj X.X G'.M₁).symm ▸ s0
  have hs : ∀ {y' y : V.total.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      s y' = ((bundleSectionSheaf X.X G'.M₁).obj ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((Pseudofunctor.CoGrothendieck.map V.proj).map f).op (s y) := by
    have gen : ∀ {F F' : (Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor)ᵒᵖ ⥤ AddCommGrpCat} (h : F = F')
        (t : ∀ y : V.total.toSchPseudofunctor.CoGrothendieck,
          ((F ⋙ CategoryTheory.forget AddCommGrpCat).obj
            (Opposite.op ((Pseudofunctor.CoGrothendieck.map V.proj).obj y))))
        (ht : ∀ {y' y : V.total.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
          t y' = ((F ⋙ CategoryTheory.forget AddCommGrpCat).map
            ((Pseudofunctor.CoGrothendieck.map V.proj).map f).op) (t y)),
        ∀ {y' y : V.total.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
          (h ▸ t) y' = ((F' ⋙ CategoryTheory.forget AddCommGrpCat).map
            ((Pseudofunctor.CoGrothendieck.map V.proj).map f).op) ((h ▸ t) y) := by
      intro F F' h t ht y' y f
      subst h
      simpa using ht f
    intro y' y f
    exact gen (bundleSectionSheaf_obj X.X G'.M₁).symm s0 hs0 f
  have castApply : ∀ {F F' : (Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor)ᵒᵖ ⥤ AddCommGrpCat}
      (h : F = F')
      (t : ∀ y : V.total.toSchPseudofunctor.CoGrothendieck,
        ((F ⋙ CategoryTheory.forget AddCommGrpCat).obj
          (Opposite.op ((Pseudofunctor.CoGrothendieck.map V.proj).obj y)))),
      ∀ y, (h ▸ t) y = h ▸ (t y) := by
    intro F F' h t y
    subst h
    rfl
  let g0 := cartesianBundleSectionStack_lift (bundleSectionSheaf X.X G'.M₁) V.proj s hs
  have hproj : g0.vcomp G'.V₁.proj = V.proj :=
    cartesianBundleSectionStack_lift_proj _ _ _ _
  let π0 : StackOver.Hom U ⟨G'.V₁.total, G'.V₁.proj.vcomp X.toBase⟩ :=
    StackOver.Hom.mk' g0 (by
      intro T x
      have hx := congrArg (fun α : V.total.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor =>
        (X.toBase.app (.mk (Opposite.op T))).toFunctor.obj
          ((α.app (.mk (Opposite.op T))).toFunctor.obj x)) hproj
      exact congrArg (pt (yoneda.obj _)) hx)
  let g' : StackOver.Hom U G'.presentation.bundle := G'.bundleEq.symm ▸ π0
  have hρ : G'.bundleEq.symm ▸ (Over.homMk G'.V₁.proj rfl :
        StackOver.Hom ⟨G'.V₁.total, G'.V₁.proj.vcomp X.toBase⟩ X) =
      G'.presentation.projection := by
    have cancel : ∀ {Y Y' : StackOver (Spec (CommRingCat.of k))} (h : Y = Y')
        (ρ : StackOver.Hom Y X), h.symm ▸ (h ▸ ρ) = ρ := by
      intro Y Y' h ρ
      subst h
      rfl
    rw [← G'.projectionEq]
    exact cancel _ _
  have cellG' : Nonempty Cell(U.X, X.X; g'.left.vcomp G'.presentation.projection.left, V.proj) := by
    rw [← hρ]
    have gen : ∀ {Y Y' : StackOver (Spec (CommRingCat.of k))} (h : Y = Y')
        (π : StackOver.Hom U Y) (ρ : StackOver.Hom Y X)
        (hcomp : π.left.vcomp ρ.left = V.proj),
        Nonempty Cell(U.X, X.X; (h ▸ π).left.vcomp (h ▸ ρ).left, V.proj) := by
      intro Y Y' h π ρ hcomp
      subst h
      exact ⟨eqToIso hcomp⟩
    exact gen (Y := ⟨G'.V₁.total, G'.V₁.proj.vcomp X.toBase⟩)
      (Y' := G'.presentation.bundle) G'.bundleEq.symm π0
      (Over.homMk G'.V₁.proj rfl) hproj
  exact ⟨π0, g', s, hs, rfl, rfl, fun y =>
    castApply (bundleSectionSheaf_obj X.X G'.M₁).symm s0 y, cellG'⟩

end HodgeAtoms.Stack
