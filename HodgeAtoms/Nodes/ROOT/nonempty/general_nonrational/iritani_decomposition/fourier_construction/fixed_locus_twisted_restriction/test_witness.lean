module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_bundle_squares
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.bundle_transport
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_local
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_criterion
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.realization_assembly
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_total_space_exists

public section
namespace HodgeAtoms
open AlgebraicGeometry CategoryTheory Limits Opposite HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The specified section criterion can be realized on the chosen bundle. -/
theorem bigJFixed_test_witness
    {K : Type} [Field K] {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (r₁ r₀ : ℕ) (M₁ : StackFiniteLocallyFreeModule X.X)
    (h : E.ConeHypotheses hX hB p r₁ r₀)
    (T : BigJFixedConeTest hX hB p E r₁ r₀ M₁)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r₁ M₁) :
    ∃ H : BehrendFantechiConeWitness hX hB p E r₁ r₀,
      H.presentation.bundle = bundleTotalSpace hX.1 V ∧
      HEq H.presentation.projection (Over.homMk V.proj rfl : StackOver.Hom (bundleTotalSpace hX.1 V) X) ∧
      HEq (fun z : H.presentation.bundle.X.toSchPseudofunctor.CoGrothendieck =>
        (H.presentation.cone.subcone.inverseImage H.presentation.quotient.left).objects.prop ⟨op z.base⟩ z.fiber)
        (fun z : V.total.toSchPseudofunctor.CoGrothendieck =>
          T.holds ((Pseudofunctor.CoGrothendieck.map V.proj).obj z) (V.universal.1 (op z))) := by
  obtain ⟨V₀⟩ := bundleGeometry_totalSpaceExists X.X hX.1 r₀ T.M₀ T.rank₀
  obtain ⟨Q, hQ⟩ := behrendFantechiQuotientPart_exists_over X hX.1 T.M₀ M₁ T.δ V
  obtain ⟨cone, hp, hreal, crit⟩ := exists_realizedCone_pointCriterion hX hB p E h M₁ T.M₀ T.δ
    T.P.differential T.P.neg_locallyFree T.P.zero_locallyFree T.P.iso _ rfl
    T.frameIso₀ T.frameIso₁ T.frameIsoEq V Q hQ
  let Good := fun (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
      (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
      (s : Fin n → M₁.carrier.val.obj (op c.point)) =>
    IsConormalFrame hX.1 hB.1 E.presentation T.P.differential (T.P.iso.hom ≫ E.morphism) M₁
      T.frameIso₁ c w s
  have hGood : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
      ∀ ⦃S : Scheme.{0}⦄ (f : S ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧
        Nonempty (restrictPoint x f ⟶ c.point) :=
    fun x => exists_isConormalFrame hX.1 hB.1
      (fun T t => ((sliceModel_baseChange p.left (Over.w p) hX.1 hX.2.2 hB.1).1 T t).2)
      E.presentation T.P E.morphism M₁ T.frameIso₁ x
  have hcrit := crit Good (fun _ _ _ _ hh => hh) hGood
  obtain ⟨G, hb, hπ, hC⟩ := openRestriction_coneWitness_of_realizedCone hX hB p E h M₁ T.M₀ T.δ
    T.dualIso₀ T.dualIso₁ T.dualIsoEq V V₀ Q hQ cone hp hreal
  have hbundle : G.presentation.bundle = bundleTotalSpace hX.1 V := hb.trans Q.bundleEq
  have hproj : HEq G.presentation.projection
      (Over.homMk V.proj rfl : StackOver.Hom (bundleTotalSpace hX.1 V) X) :=
    hπ.trans (heq_of_eqRec_hom_eq Q.bundleEq _ _ Q.projectionEq)
  have hC' : HEq (G.presentation.cone.subcone.inverseImage G.presentation.quotient.left)
      (cone.subcone.inverseImage (Q.bundleEq ▸ Q.quotient).left) :=
    hC.trans (heq_inverseImage_eqRec Q.bundleEq Q.quotient cone.subcone).symm
  have key : ∀ (T' : StackOver (Spec (CommRingCat.of K))) (hT : T' = bundleTotalSpace hX.1 V)
      (pr : StackOver.Hom T' X)
      (hpr : HEq pr (Over.homMk V.proj rfl : StackOver.Hom (bundleTotalSpace hX.1 V) X))
      (D : ClosedSubstack T'.X)
      (hD : HEq D (cone.subcone.inverseImage (Q.bundleEq ▸ Q.quotient).left)),
      HEq (fun z : T'.X.toSchPseudofunctor.CoGrothendieck =>
        D.objects.prop ⟨op z.base⟩ z.fiber)
        (fun z : V.total.toSchPseudofunctor.CoGrothendieck =>
          T.holds ((Pseudofunctor.CoGrothendieck.map V.proj).obj z) (V.universal.1 (op z))) := by
    intro T' hT pr hpr D hD
    subst hT
    cases hpr
    cases hD
    apply heq_of_eq
    funext z
    apply propext
    rw [T.holds_iff]
    exact hcrit z
  exact ⟨G, hbundle, hproj, key _ hbundle _ hproj _ hC'⟩

end HodgeAtoms
