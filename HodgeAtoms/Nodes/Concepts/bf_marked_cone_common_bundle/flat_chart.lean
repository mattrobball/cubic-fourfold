module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
public import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle

import HodgeAtoms.Nodes.Concepts.bf_common_chart_of
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.projection_geometry
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.lift_section
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Cell(" A ", " B "; " f ", " g ")" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor A) (G := StackInGroupoids.toSchPseudofunctor B)) f g

set_option backward.isDefEq.respectTransparency false in
/-- A surjective carrier map yields a flat chart into the marked bundle.
We retain the formula for its value on the specified universal section. -/
theorem bfCommonFlatChartOf {k : Type} [Field k]
    {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    {E' : RelativePerfectObstructionTheory p.left hX.1 hB.1} {r₁' r₀' : ℕ}
    (G' : BehrendFantechiConeWitness hX hB p E' r₁' r₀')
    {N : StackFiniteLocallyFreeModule X.X} {n : ℕ}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 n N)
    (π : N.carrier ⟶ G'.M₁.carrier) [Epi (stackFiniteLocallyFree_toEtaleMap π)]
    (d : ℕ) (hr : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = r₁' + d) :
    ∃ (π0 : StackOver.Hom ⟨V.total, V.proj.vcomp X.toBase⟩
        ⟨G'.V₁.total, G'.V₁.proj.vcomp X.toBase⟩)
      (g' : StackOver.Hom ⟨V.total, V.proj.vcomp X.toBase⟩ G'.presentation.bundle),
      (g' = G'.bundleEq.symm ▸ π0) ∧ π0.left.vcomp G'.V₁.proj = V.proj ∧
      (∀ y : V.total.toSchPseudofunctor.CoGrothendieck,
        ∃ e : (Pseudofunctor.CoGrothendieck.map G'.V₁.proj).obj
            ((Pseudofunctor.CoGrothendieck.map π0.left).obj y) =
            (Pseudofunctor.CoGrothendieck.map V.proj).obj y,
          G'.V₁.universal.1 (op ((Pseudofunctor.CoGrothendieck.map π0.left).obj y)) =
            (G'.M₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
              (eqToHom e).op (π.val.app _ (V.universal.1 (op y)))) ∧
      IsFlatMorphismDMStacks g'.left ∧ IsPureRelativeDimensionDMStacks g'.left d ∧
      Nonempty Cell(V.total, X.X; g'.left.vcomp G'.presentation.projection.left, V.proj) := by
  let U : StackOver (Spec (CommRingCat.of k)) := ⟨V.total, V.proj.vcomp X.toBase⟩
  obtain ⟨-, -, s, hs, -, -, hv, -⟩ := bfCommonChartOf hX hB p G' V π
  obtain ⟨g0, hproj, hsec⟩ := exists_bundleMap_of_projected_section G'.V₁ V.proj
    (fun y => π.val.app _ (V.universal.1 (op y))) s hs hv
  have H := flatPure_bundle_projection_of_etale_epi X hX.1 hX.2.2 V G'.V₁ π
    (d := d) (fun x t => (hr x t).trans
      (congrArg (· + d) (G'.V₁.rank_eq x t).symm)) g0 hproj hsec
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
  refine ⟨π0, g', rfl, hproj, hsec, ?_, ?_, cellG'⟩
  · have gen {Y Z : StackOver (Spec (CommRingCat.of k))} (h : Y = Z)
        (a : StackOver.Hom U Y) (ha : IsFlatMorphismDMStacks a.left) :
        IsFlatMorphismDMStacks (h ▸ a : StackOver.Hom U Z).left := by
      subst h
      exact ha
    exact gen G'.bundleEq.symm π0 H.1
  · have gen {Y Z : StackOver (Spec (CommRingCat.of k))} (h : Y = Z)
        (a : StackOver.Hom U Y) (ha : IsPureRelativeDimensionDMStacks a.left d) :
        IsPureRelativeDimensionDMStacks (h ▸ a : StackOver.Hom U Z).left d := by
      subst h
      exact ha
    exact gen G'.bundleEq.symm π0 H.2

end HodgeAtoms.Stack
