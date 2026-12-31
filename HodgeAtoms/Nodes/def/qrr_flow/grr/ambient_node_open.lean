module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.ambient_node_lift
public import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_descent
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle_locally_split_descent
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_underlying
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.chart_map_flat
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_reduction.component_pullback.identity_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.section_divisor_descent
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack QRR
open scoped Classical
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" A "," B ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
  Pseudofunctor.StrongTrans.homCategory f g)
/-- The functor of a map of stacks on the objects over a scheme. -/
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)

/-- The pullback of a closed immersion of stacks to a scheme is represented by a closed subscheme with its Cartesian comparison. -/
theorem qrrClosedSchemeChart {Z C : StackInGroupoids.{0}} (i : StackInGroupoids.Hom Z C) (hi : Stack.IsClosedImmersion i)
    {T : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack T) C) :
    ∃ (U_Z : Scheme.{0}) (j : U_Z ⟶ T) (_ : AlgebraicGeometry.IsClosedImmersion j)
      (toZ : StackInGroupoids.Hom (schemeStack U_Z) Z),
      IsTwoCartesian toZ (schemeStackMap j) i t := by
  obtain ⟨R, hR⟩ := hi.2.2 T t
  let U_Z : Scheme.{0} := hR.1.pullback (𝟙 (yoneda.obj T))
  let j : U_Z ⟶ T := hR.1.snd (𝟙 (yoneda.obj T))
  let ePb : IsPullback (hR.1.fst (𝟙 (yoneda.obj T))) (yoneda.map j)
      R.toBase (𝟙 (yoneda.obj T)) := hR.1.isPullback (𝟙 (yoneda.obj T))
  have hj_ci : AlgebraicGeometry.IsClosedImmersion j := hR.2 _ _ _ ePb
  let eInv : R.space ⟶ yoneda.obj U_Z := ePb.lift (𝟙 R.space) R.toBase (by simp)
  let eIso : yoneda.obj U_Z ≅ R.space :=
    { hom := hR.1.fst (𝟙 (yoneda.obj T))
      inv := eInv
      hom_inv_id := ePb.hom_ext
        (by rw [Category.assoc, ePb.lift_fst, Category.comp_id, Category.id_comp])
        (by rw [Category.assoc, ePb.lift_snd, ePb.w, Category.comp_id, Category.id_comp])
      inv_hom_id := ePb.lift_fst _ _ _ }
  have hj_eq : yoneda.preimage (eIso.hom ≫ R.toBase) = j := by
    have hw : eIso.hom ≫ R.toBase = yoneda.map j := by
      have h := ePb.w
      rw [Category.comp_id] at h
      exact h
    rw [hw, Functor.preimage_map]
  have hcart := spaceRep_isTwoCartesian i t R eIso
  dsimp only at hcart
  rw [hj_eq] at hcart
  exact ⟨U_Z, j, hj_ci, _, hcart⟩

/-- A flat closed immersion of separated finite type Deligne-Mumford stacks over the complex numbers is an open immersion. -/
theorem qrrFlatClosedOpen {X Y : StackOver S₀} (hX : IsSeparatedDMFiniteType X)
    (hY : IsSeparatedDMFiniteType Y) (i : StackOver.Hom X Y) (hi : Stack.IsClosedImmersion i.left)
    (hf : IsFlatMorphismDMStacks i.left) :
    representableOpenImmersion Y.X.toSchPseudofunctor X.X.toSchPseudofunctor i.left := by
  obtain ⟨T,t,et,sur⟩ := hY.1.exists_etale_atlas
  have sm : IsRepresentableWith (HoldsViaSome @Smooth) t :=
    ⟨et.1, et.2.1, fun V s => by
      obtain ⟨R, p, hp⟩ := et.2.2 V s
      exact ⟨R, p, @AlgebraicGeometry.Etale.instSmooth _ _ _ hp⟩⟩
  have hT : IsLocallyNoetherian T :=
    isLocallyNoetherian_smoothAtlas_of_isFiniteTypeStack hY.2.2 ⟨T,t,sm,sur⟩
  obtain ⟨V,j,hj,a,sq⟩ := qrrClosedSchemeChart i.left hi t
  have ha := isRepresentableWith_fst_of_isTwoCartesian sq et
  have fj := flat_of_isFlatMorphismDMStacks_chart hX.1 hY.1 i.left hf a t ha et j sq.twoCell.some
  have oj := AlgebraicGeometry.IsOpenImmersion.of_flat_of_mono j
  exact representableOpenImmersion_of_isTwoCartesian_of_locallyLiftable sq
    (locallyLiftable_of_isRepresentableWith t et sur) (schemeStackMap_representableOpenImmersion j)

/-- The component of the nodal locus specified by a splitting is open in the full nodal locus of the actual universal curve. -/
theorem qrrAmbientNodeOpen {F A : SmoothProjectiveComplexVariety}
    {j : F.over ⟶ A.over} {n : ℕ} {β : H₂(F)}
    {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂)
    (s : d₁+d₂ ≠ 0 ∨ 3 ≤ n+1) :
    let π := (actualStabilizationStableRange A (n+1) (d₁+d₂) s).2.val.2.1
    ∀ (_ : IsFlatMorphismDMStacks π.left) (_ : IsPureRelativeDimensionDMStacks π.left 1)
      (B : GWSmoothingAmbient π),
    let Z := StackOver.twoFibreProduct B.toTotal B.inc
    ∃ u : StackOver.Hom D.U Z,
      Cell(D.U.X,M(A,n+2,d₁+d₂).X;u.left.vcomp (StackOver.twoFibreProductFst B.toTotal B.inc).left,D.node.left) ∧
      representableOpenImmersion Z.X.toSchPseudofunctor D.U.X.toSchPseudofunctor u.left := by
  intro π flat one B Z
  obtain ⟨u,⟨c⟩,hf,_⟩ := qrrAmbientNodeLift D s flat one B
  have hZ := twoFibreProduct_dmFiniteType B.nodesDM B.totalDM
    (stableMapDMRealization_dm A (n+2) (d₁+d₂)) B.inc B.toTotal
  let i := StackOver.twoFibreProductFst B.toTotal B.inc
  have hi := isClosedImmersion_twoFibreProductFst B.inc B.toTotal
    (((isStackRegularClosedImmersionOfCodimension_iff 2 _).1 B.regular).1)
  have ff := isClosedImmersion_fibrewise_fullyFaithful i.left hi
  have sq := isTwoCartesian_id_of_fullyFaithful u.left i.left
    (fun b => ⟨(ff b.as.unop).2, (ff b.as.unop).1⟩) c
  have hu := isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap sq)
    (((isStackRegularClosedImmersionOfCodimension_iff 2 _).1 D.regular).1)
  exact ⟨u,⟨c⟩,qrrFlatClosedOpen D.hU hZ u hu hf⟩

end HodgeAtoms
