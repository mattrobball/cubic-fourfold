module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_node_class_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_product_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_first
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_carries
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_point_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_ambient_curves_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class.intro.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_ambient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.refined_gysin_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.flat_base_change_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.etale_base_change
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.inverse_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.refined_gysin_first_chern
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».qrr_flow.grr.smoothing_ambient
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The map from the matched stack to `X` given by `x` on `P`. -/
local notation "matched(" test "," ι "," x "," X ")" =>
  ((show (StackOver.twoFibreProduct test ι).toOver ⟶ StackOver.toOver X from
    StackOver.twoFibreProductFst test ι ≫ x) : StackOver.Hom (StackOver.twoFibreProduct test ι) X)
/-- The universal prestable curve of the theory `T`, over the complex numbers. -/
local notation "curves(" T ")" => (StackOver.mk (PrestableTheory.C T)
  (Pseudofunctor.StrongTrans.vcomp (PrestableTheory.q T) (StableMapRelativePOTData.b (PrestableTheory.theory T))) :
    StackOver (Spec (.of ℂ)))
/-- The curve over the stable maps, over the complex numbers. -/
local notation "curve(" U "," X ")" => (StackOver.mk (StableMapMarkedCotangentPresentation.U U)
  (Pseudofunctor.StrongTrans.vcomp (StableMapMarkedCotangentPresentation.π U) (StackOver.toBase X)) :
    StackOver (Spec (.of ℂ)))
/-- The node of the curves glued over `D`, as a map to the universal prestable curve. -/
local notation "node(" N "," γ "," T ")" => Pseudofunctor.StrongTrans.vcomp
  (Pseudofunctor.StrongTrans.vcomp (OneNodeFamily.s N) (OneNodeFamily.l N))
  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (Over.Hom.left γ) (PrestableTheory.q T))

/-- **The nodal locus and the curves of the two pieces.** The virtual class of the stable maps, restricted
to the nodal locus of the universal curve and pulled back to the stable maps cut at one node, is the
virtual class of the maps from the glued curves, over the product of the stacks of prestable curves of
the two pieces. -/
theorem OneNodeCut.exists_nodeClass_isGluedVirtualClass {Y : SmoothProjectiveComplexVariety}
    {β₁ β₂ β : H₂(Y)} (hβ : β₁ + β₂ = β) {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {e : OneNodeMarks i₁ i₂ ≃ Fin k} (C : OneNodeCut Y β₁ β₂ β i₁ i₂ e) :
    ∃ c : rationalChowGroup (StackOver.twoFibreProduct C.test C.ι).X (OneNodeCut.dim Y β₁ β₂ n₁ n₂),
      C.glue.IsNodeClass c ∧
      IsGluedVirtualClass matched(C.test,C.ι,C.x,M(Y,n₁,β₁)) matched(C.test,C.ι,C.y,M(Y,n₂,β₂)) C.p
        c := by
  refine Classical.byContradiction fun goal => ?_
  obtain ⟨hY, hT, -, test, i, hi, -, hv₁, hv₂, g', G', j, hj, -, -, ⟨hf⟩, -, -⟩ := C.exists_diagonalModel
  obtain ⟨T, r₁, r₀, W, hd, hv⟩ := PrestableTheory.exists_virtualClass Y k β C.target_dm
  obtain ⟨T₁, T₂, D, hD, a₁, a₂, p, E, hE, -⟩ :=
    exists_prestableProduct C.left_dm C.right_dm C.product_dm C.x C.y C.product
  obtain ⟨e₁, e₂, -⟩ := hE.exists_sum
  have hk := oneNodeMarks_card e
  have hm : (n₁ : ℤ) - 3 + ((n₂ : ℤ) - 3) + (r₀ : ℤ) - r₁ = OneNodeCut.dim Y β₁ β₂ n₁ n₂ := by
    rw [OneNodeCut.dim_eq hβ n₁ n₂ k, ← hd]
    ring
  have back {X : StackOver (Spec (.of ℂ))} (z : StackOver.Hom C.P X) :
      Nonempty (Cell((StackOver.twoFibreProduct C.test C.ι).X, X.X;
        j.left.vcomp matched(test,i,z,X).left, matched(C.test,C.ι,z,X).left)) :=
    ⟨(Bicategory.associator (B := SchPseudofunctor.{0}) j.left (StackOver.twoFibreProductFst test i).left
        z.left).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hf z.left⟩
  exact goal (exists_nodeClass_of_etale C.target_dm
    (twoFibreProduct_dmFiniteType C.matching_dm C.values_dm C.product_dm C.ι C.test) C.glue W hd hv hD
    (by linarith) hm a₁ a₂ hE.cartesian matched(C.test,C.ι,p,D)
    (Bicategory.associator (B := SchPseudofunctor.{0}) (StackOver.twoFibreProductFst C.test C.ι).left
        C.x.left T₁.p ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ e₁ ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) _ p.left a₁.left).symm)
    (Bicategory.associator (B := SchPseudofunctor.{0}) (StackOver.twoFibreProductFst C.test C.ι).left
        C.y.left T₂.p ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ e₂ ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) _ p.left a₂.left).symm)
    fun μ μ₁ μ₂ γ H c hc => gluedMaps_etale hβ C.product_dm hD.1 C.x C.y C.product μ μ₁ μ₂ a₁ a₂
      hE.cartesian test i hi hv₁ hv₂ j hj _ _ C.p (back C.x) (back C.y) C.glue _ γ H _ _ c hc)

end HodgeAtoms
