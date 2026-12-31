module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.bf_cone_realizes_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.bigFlatSite
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.gradingHypotheses
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_property.of_slice_equivalence
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_modules_pullback
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.def.chow.eg_triple_chow_pullbacks.two_fiber_over_equiv
import HodgeAtoms.Nodes.def.chow.represented_slice_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_total_space_exists
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childA_dualModules
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childC_coneDimension
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.coneDimension_quotientPart
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childD_chartwiseNormalCone
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.presentationCompatibleSubconeInclusion
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart_fields

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- A realized cone on the ambient quotient stack of a quotient part, together with the
given finite locally free modules and dual identifications, produces a Behrend–Fantechi cone
witness whose bundle is the quotient part's bundle and whose inverse-image closed cone is the
inverse image of the given realized cone. -/
theorem openRestriction_coneWitness_of_realizedCone
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (h : E.ConeHypotheses hX hB p r₁ r₀)
    (M₁ M₀ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    (dualIso₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₀) ≅ (E.resolution.X 0).dual)
    (dualIso₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₁) ≅ (E.resolution.X (-1)).dual)
    (dualIsoEq : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫ dualIso₁.hom =
        dualIso₀.hom ≫ (MonoidalClosed.pre (E.resolution.d (-1) 0)).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.X.toSchPseudofunctor))))
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r₁ M₁)
    (V₀ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r₀ M₀)
    (Q : BehrendFantechiQuotientPart X hX.1 M₀ M₁ δ V₁)
    (hQeq : Q.ambient.toBase = Q.ambientProj.vcomp X.toBase)
    (cone : PresentationCompatibleClosedSubconeStack X Q.ambient.X)
    (hp : cone.p = Q.ambientProj)
    (hreal : BfConeRealizesObstructionArrow.{0, 0} hX.1 hB.1 p E cone V₁
      (Q.bundleEq ▸ Q.quotient).left) :
    ∃ G : BehrendFantechiConeWitness hX hB p E r₁ r₀,
      G.presentation.bundle = Q.bundle ∧
      HEq G.presentation.projection Q.projection ∧
      HEq (G.presentation.cone.subcone.inverseImage G.presentation.quotient.left)
        (cone.subcone.inverseImage Q.quotient.left) := by
  obtain ⟨r, ⟨sqAt⟩⟩ := cartier_inverseImage_isTwoCartesian Q.quotient cone.subcone
  obtain ⟨toX, htoXleft, htrans⟩ := translationQuotient_of_quotientPart hX.1 M₀ M₁ δ V₁ Q hQeq
  refine ⟨{
    presentation := {
      ambient := Q.ambient, cone := cone, bundle := Q.bundle,
      bundleDM := quotientPart_bundleDM hX V₁ Q, quotient := Q.quotient,
      projection := Q.projection,
      projectionFlat := quotientPart_projectionFlat hX V₁ Q,
      projectionDim := quotientPart_projectionDim hX V₁ Q,
      obstructionRanks := h.ranks,
      homotopy := quotientPart_homotopy hX V₁ Q (b + (r₀ : ℤ) - (r₁ : ℤ)),
      coneProjectionAgreement := quotientPart_coneProjectionAgreement hX V₁ Q cone hp,
      translationQuotient := ⟨toX, htoXleft.trans hp.symm, htrans⟩,
      chartwiseNormalCone := chartwiseNormalCone_of_realized hX.1 hB.1 p E M₁ M₀ δ
        V₁ Q hQeq cone hp hreal },
    M₁ := M₁, M₀ := M₀, δ := δ, V₁ := V₁, V₀ := V₀,
    bundleEq := Q.bundleEq, projectionEq := Q.projectionEq,
    dualIso₀ := dualIso₀, dualIso₁ := dualIso₁, dualIsoEq := dualIsoEq,
    quotientChartMap := Q.quotientChartMap,
    quotientTrivialization := Q.quotientTrivialization,
    quotientRestriction := Q.quotientRestriction,
    quotientChartEquiv := Q.quotientChartEquiv,
    quotientChartSections := Q.quotientChartSections,
    quotientHeQ := quotientPart_quotientHeQ_iso hX V₁ Q cone hp,
    quotientSectionProjection := Q.quotientSectionProjection,
    quotientTriangle := quotientPart_quotientTriangle_iso hX V₁ Q cone hp,
    quotientCommutation := Q.quotientCommutation,
    quotientUniversalSection := Q.quotientUniversalSection,
    quotientCommutationLaw := quotientPart_quotientCommutationLaw hX V₁ Q cone hp,
    geometry := h, realizesMorphism := hreal,
    conePullbackMap := r.left,
    conePullbackSquare := sqAt.square, conePullbackApex := sqAt.apex_eq,
    conePullbackFst := sqAt.fst_heq, conePullbackSnd := sqAt.snd_heq,
    coneDimension := quotientPart_inverseImage_hasDimensionAt X hX.1 M₁ M₀ δ V₁ V₀ Q
      cone.subcone (coneDimension_of_realized hX hB p E h M₁ M₀ δ V₁ Q hQeq cone hp hreal) },
    rfl, HEq.rfl, HEq.rfl⟩

/-- Given a quotient part `Q` for the pulled-back degree one and degree zero modules of a
marked cone witness `hE`, a flat bundle total-space map `gV` to the degree one total space
over an open morphism `j`, and a closed subcone on `Q.ambient` which realizes the
obstruction arrow of the pulled-back theory and whose inverse image is the inverse image of
the original marked cone along `gV`, there is a marked cone witness on the source of `j`
with a 2-Cartesian bundle map to the original degree one total space and the same
inverse-image cone. -/
theorem openRestriction_coneWitness_of_realizedConeData
    {K : Type} [Field K]
    {X U B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hU : IsSeparatedDMFiniteType U)
    (hB : SmoothAlgebraicStackOfDimension B b) (j : StackOver.Hom U X)
    (p : StackOver.Hom X B) (pU : StackOver.Hom U B)
    (e : (j.left ≫ p.left : U.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      pU.left ≫ (𝟙 B.X : StackInGroupoids.Hom B.X B.X))
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (EU : RelativePerfectObstructionTheory pU.left hU.1 hB.1)
    (termwise : let F := Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing U.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism j.left hX.1 hU.1); letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing U.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism j.left hX.1 hU.1)).choose; ∃ (eTerm : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ≅ EU.resolution), (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing U.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism j.left hX.1 hU.1)).app E.resolution ≫ DerivedCategory.Q.map eTerm.hom ≫ EU.morphism = (dmStackDerivedPullback j.left hX.1 hU.1).map E.morphism ≫ (RelativeDmCotangentDescent hX.1 hU.1 hB.1 hB.1 p.left pU.left j.left (𝟙 B.X) e E.presentation EU.presentation).val)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (hUgeo : EU.ConeHypotheses hU hB pU r₁ r₀)
    (W : AlgebraicVectorBundleTotalSpaceZeroSection U.X hU.1 r₁
      (stackFiniteLocallyFree_pullback j.left hE.M₁))
    (W₀ : AlgebraicVectorBundleTotalSpaceZeroSection U.X hU.1 r₀
      (stackFiniteLocallyFree_pullback j.left hE.M₀))
    (gV : StackInGroupoids.Hom W.total hE.V₁.total)
    (hcart : IsTwoCartesian gV W.proj hE.V₁.proj j.left)
    (Q : BehrendFantechiQuotientPart U hU.1
      (stackFiniteLocallyFree_pullback j.left hE.M₀)
      (stackFiniteLocallyFree_pullback j.left hE.M₁)
      (stackFiniteLocallyFree_pullbackMap j.left hE.δ) W)
    (hQeq : Q.ambient.toBase = Q.ambientProj.vcomp U.toBase)
    (cone : PresentationCompatibleClosedSubconeStack U Q.ambient.X)
    (hp : cone.p = Q.ambientProj)
    (hreal : BfConeRealizesObstructionArrow.{0, 0} hU.1 hB.1 pU EU cone W
      (Q.bundleEq ▸ Q.quotient).left)
    (hinv : cone.subcone.inverseImage (Q.bundleEq ▸ Q.quotient).left =
      ClosedSubstack.inverseImage
        (cast (congrArg (fun Y : StackOver (Spec (CommRingCat.of K)) => ClosedSubstack Y.X)
          hE.bundleEq)
          (hE.presentation.cone.subcone.inverseImage hE.presentation.quotient.left)) gV) :
    ∃ (G : BehrendFantechiConeWitness (E := EU) hU hB pU r₁ r₀),
      ∃ (k : StackInGroupoids.Hom G.presentation.bundle.X hE.V₁.total),
        IsTwoCartesian k G.presentation.projection.left hE.V₁.proj j.left ∧
        G.presentation.cone.subcone.inverseImage G.presentation.quotient.left =
          ClosedSubstack.inverseImage
            (cast (congrArg (fun Y : StackOver (Spec (CommRingCat.of K)) => ClosedSubstack Y.X)
              hE.bundleEq)
              (hE.presentation.cone.subcone.inverseImage hE.presentation.quotient.left)) k := by
  obtain ⟨eTerm, _hterm⟩ := termwise
  obtain ⟨dualIso₀, dualIso₁, hdual⟩ :=
    exists_dualModules_pullback hX.1 hU.1 j.left E.resolution EU.resolution
      E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero ⟨eTerm⟩
      hE.M₁ hE.M₀ hE.δ hE.dualIso₀ hE.dualIso₁ hE.dualIsoEq
  obtain ⟨G, hbundle, hproj, hcone⟩ :=
    openRestriction_coneWitness_of_realizedCone hU hB pU EU hUgeo
      (stackFiniteLocallyFree_pullback j.left hE.M₁)
      (stackFiniteLocallyFree_pullback j.left hE.M₀)
      (stackFiniteLocallyFree_pullbackMap j.left hE.δ)
      dualIso₀ dualIso₁ hdual W W₀ Q hQeq cone hp hreal
  have key : ∀ (T : StackOver (Spec (CommRingCat.of K))) (hT : T = Q.bundle)
      (pr : StackOver.Hom T U) (hpr : HEq pr Q.projection) (D : ClosedSubstack T.X)
      (hD : HEq D (cone.subcone.inverseImage Q.quotient.left))
      (V : StackOver (Spec (CommRingCat.of K))) (hV : Q.bundle = V)
      (q : StackOver.Hom V U) (hq : hV ▸ Q.projection = q)
      (gV' : StackInGroupoids.Hom V.X hE.V₁.total)
      (_ : IsTwoCartesian gV' q.left hE.V₁.proj j.left)
      (C : ClosedSubstack hE.V₁.total)
      (_ : cone.subcone.inverseImage (hV ▸ Q.quotient).left = C.inverseImage gV'),
      ∃ k : StackInGroupoids.Hom T.X hE.V₁.total,
        IsTwoCartesian k pr.left hE.V₁.proj j.left ∧ D = C.inverseImage k := by
    intro T hT pr hpr D hD V hV q hq gV' hc C hC
    subst hT
    cases hpr
    cases hD
    subst hV
    subst hq
    exact ⟨gV', hc, hC⟩
  exact ⟨G, key _ hbundle _ hproj _ hcone _ Q.bundleEq _ Q.projectionEq gV hcart _ hinv⟩

end HodgeAtoms.Stack
