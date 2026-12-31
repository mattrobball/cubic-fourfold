module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.mixed_cone_specialization_gysin
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback

import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.extended_rees_parameter_rigidity
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.deformation_common_affine_chart
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.rigid_affine_comparison_descent
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.tower_ideal
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.rees_smooth
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.polynomial_bundle
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle_locally_split_descent
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.free_atlas

public section

open Ideal.extendedReesAlgebra Opposite
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
  {hM : IsSeparatedDMFiniteType M} {hB : SmoothAlgebraicStackOfDimension B b}
  {p : StackOver.Hom M B} {E : RelativePerfectObstructionTheory p.left hM.1 hB.1}
  {r₁ r₀ : ℕ} (H : BehrendFantechiConeWitness hM hB p E r₁ r₀)
  {F : StackOver (Spec (CommRingCat.of k))} {hF : IsSeparatedDMFiniteType F}
  {w : StackOver.Hom F M} {s : ℕ} {N : StackFiniteLocallyFreeModule F.X}
  (G : NormalConeEmbeddingInBundle w hF s N)

/-- The projection from a bundle to its base induces a flat map of the two deformations
of the same centre, of relative dimension the rank of the bundle. -/
theorem coneSpecialization_towerMap :
      let V := bundleTotalSpace hM.1 H.V₁
      let π := bundleProj hM.1 H.V₁
      let total := stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback w.left H.M₁) N
      ∀ (z : StackOver.Hom F V), z.left = w.left.vcomp H.V₁.zero →
        ∀ (L : NormalConeEmbeddingInBundle z hF (r₁+s) total),
        ∃ (n : StackOver.Hom L.deformation.total G.deformation.total),
          n.left.vcomp G.deformation.parameter = L.deformation.parameter ∧
          Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
            (F := L.deformation.total.X.toSchPseudofunctor) (G := M.X.toSchPseudofunctor))
            (n.left.vcomp G.deformation.projection.left)
            (L.deformation.projection.left.vcomp π.left)) ∧
          IsFlatMorphismDMStacks n.left ∧
          IsPureRelativeDimensionDMStacks n.left r₁ := by
  intro V π total z hz L
  obtain ⟨U, hU, t, ht, ht', ⟨basis⟩⟩ := trivializingAffineAtlas M hM.1 hM.2.2 H.V₁
  let R : Type := Γ(U, ⊤)
  let P := MvPolynomial (Fin r₁) R
  let e := RingEquiv.refl R
  let a := Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ U.isoSpec.inv
  let v := (schemeStackMap a).vcomp t
  let q := Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := Fin r₁) (R := R)))
  let o := Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (RingHom.id R) (fun _ : Fin r₁ => 0)))
  obtain ⟨ha, m, sq, hm, sq₀, -⟩ := coneSpecialization_polynomialBundle H.V₁ t ht e basis
  have : IsIso a := ha
  have aet : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap a) :=
    schemeMap_isRepresentableWith a (by infer_instance)
  have asur : IsRepresentableWith (HoldsViaSome @Surjective) (schemeStackMap a) :=
    schemeMap_isRepresentableWith a (by infer_instance)
  have het := compositionRepresentableEtale _ t aet ht
  have hsur := compositionRepresentableSurjective _ t aet asur ht'
  let b₀ := yoneda.preimage (homOfStrongTrans (v.vcomp M.toBase))
  have hv : v.vcomp M.toBase = schemeStackMap b₀ :=
    (schemeStackMap_preimage_homOfStrongTrans _).symm
  have hb : m.vcomp V.toBase = schemeStackMap (q ≫ b₀) := by
    obtain ⟨cellIso⟩ := sq.twoCell
    rw [schemeStackMap_comp_eq, ← hv]
    have hπ : π.left.vcomp M.toBase = V.toBase := Over.w π
    rw [← hπ]
    apply strongTrans_eq_of_pt
    intro T x
    exact hom_eq (yoneda.obj _) ((M.toBase.app ⟨op T⟩).toFunctor.map
      ((cellIso.hom.as.app ⟨op T⟩).toNatTrans.app x))
  obtain ⟨D, d, l, hd, hs⟩ := exists_scheme_closed_chart w.left G.deformation.centreClosed v
  let I := (d.ker.ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso (.of R)).hom.hom
  let J := reesTowerIdeal I (Fin r₁)
  have : AlgebraicGeometry.IsClosedImmersion o :=
    AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _ fun x =>
      ⟨MvPolynomial.C x, by change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C x) = _; simp⟩
  have hs' : IsTwoCartesian l (schemeStackMap (d ≫ o)) z.left m := by
    rw [hz, schemeStackMap_comp_eq]
    exact isTwoCartesian_paste_top hs sq₀
  obtain ⟨j, hj, hc⟩ := towerReesChart G.deformation b₀ v hv het d l hs I rfl
  obtain ⟨i, hi, htI⟩ := towerReesChart L.deformation (q ≫ b₀) m hb hm (d ≫ o) l hs' J
    (towerCentreIdeal (σ := Fin r₁) d)
  let A := ↥J.extendedReesAlgebra
  let : Algebra R A := Algebra.compHom A (algebraMap R P)
  let x : StackOver.Hom L.deformation.total M :=
    CategoryStruct.comp (obj := Over (schemeStack (Spec (.of k)))) L.deformation.projection π
  have eq : Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      Spec.map (CommRingCat.ofHom (algebraMap P A)) ≫ q := by
    unfold q
    rw [← Spec.map_comp]
    rfl
  have hi' : IsTwoCartesian i (schemeStackMap (Spec.map (CommRingCat.ofHom (algebraMap R A))))
      x.left v := by
    rw [eq, schemeStackMap_comp_eq]
    exact isTwoCartesian_paste_top hi sq
  have hreg : Function.Injective (fun z : A => tInv J * z) := by
    intro x y h
    have he := congrArg J.extendedReesAlgebra.val h
    simp only [map_mul, Subalgebra.val_apply, coe_tInv] at he
    exact Subtype.ext ((LaurentPolynomial.isUnit_T (-1)).mul_left_cancel he)
  obtain ⟨f, hf, hsm⟩ := reesTowerSmooth I r₁
  have hr : ∀ (E : Type) [CommRing E] [Algebra R E] (g h : I.extendedReesAlgebra →ₐ[R] E),
      g (tInv I) = h (tInv I) → Function.Injective (fun z : E => g (tInv I) * z) → g = h := by
    intro E _ _ g h hgh hinj
    let u := AlgHom.liftEquiv R R I.extendedReesAlgebra E
    have ue (g : I.extendedReesAlgebra →ₐ[R] E) :
        u g (TensorProduct.tmul R 1 (tInv I)) = g (tInv I) := by
      rw [← AlgHom.liftEquiv_symm_apply, Equiv.symm_apply_apply]
    exact u.injective (extendedRees_parameterRigidity I (u g) (u h)
      (by rw [ue, ue, hgh]) (by simp only [ue]; exact hinj))
  obtain ⟨n, hn, hn', hcart⟩ := rigidAffineComparison_chart x G.deformation.projection
    L.deformation.parameter G.deformation.parameter b₀ v hv het hsur (tInv J) (tInv I)
    i j hi' hj (by rw [eq, Category.assoc]; exact htI) hc hreg hr f hf
  obtain ⟨hsm', hpure⟩ := (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hsm
  exact ⟨n, hn, hn', isFlat_and_pure_of_isTwoCartesian_of_locallyLiftable hcart
    (locallyLiftable_of_isRepresentableWith j (isRepresentableWith_fst_of_isTwoCartesian hj het)
      (isRepresentableWith_fst_of_isTwoCartesian hj hsur))
    schemeStackMap_isFlatMorphismDMStacks schemeStackMap_isPureRelativeDimensionDMStacks⟩
end HodgeAtoms
