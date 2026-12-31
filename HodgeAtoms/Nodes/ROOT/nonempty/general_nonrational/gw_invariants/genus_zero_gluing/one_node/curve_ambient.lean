module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.gw_smoothing_ambient
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.smooth_from_lifts.relative_dimension_exists
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_product_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.projective_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.base_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_ambient_curves_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.smoothing_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.smoothing_double

/-! # A smoothing family over the stack of prestable curves -/

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The universal prestable curve of the theory `T`, over the complex numbers. -/
local notation "curves(" T ")" => (StackOver.mk (PrestableTheory.C T)
  (Pseudofunctor.StrongTrans.vcomp (PrestableTheory.q T) (StableMapRelativePOTData.b (PrestableTheory.theory T))) :
    StackOver (Spec (.of ℂ)))
/-- The curve over the stable maps, over the complex numbers. -/
local notation "curve(" U "," X ")" => (StackOver.mk (StableMapMarkedCotangentPresentation.U U)
  (Pseudofunctor.StrongTrans.vcomp (StableMapMarkedCotangentPresentation.π U) (StackOver.toBase X)) :
    StackOver (Spec (.of ℂ)))

variable {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {k : ℕ} {T : PrestableTheory Y k β}

/-- **A smoothing family over the stack of prestable curves.** Embed `Y` in a projective space. The stable maps
to this space are smooth over the stack of prestable curves, because a map from a curve of genus zero to a
projective space is unobstructed. Their universal curve is a smoothing family for the universal curve of the
stable maps to `Y`, and it is pulled back from the universal prestable curve. -/
theorem PrestableTheory.CurveModel.exists_smoothingAmbient (μ : T.CurveModel)
    {hM : IsDeligneMumford M(Y,k,β).X} (U : StableMapMarkedCotangentPresentation Y k β hM)
    (π : StackOver.Hom curve(U,M(Y,k,β)) M(Y,k,β)) (hπ : π.left = U.π)
    (κ : StackOver.Hom curve(U,M(Y,k,β)) curves(T)) (hκ : IsTwoCartesian U.π κ.left T.p T.q) :
    ∃ (A : GWSmoothingAmbient π) (h : StackOver.Hom A.total curves(T)) (h₀ : StackOver.Hom A.base T.base)
      (s : ℤ) (l : ℕ), SmoothAlgebraicStackOfDimension A.total s ∧ SmoothAlgebraicStackOfDimension A.nodes (s - 2) ∧
      (k : ℤ) - 2 + l = s ∧ IsPureRelativeDimensionDMStacks h.left l ∧
      IsTwoCartesian h.left A.family.left T.q h₀.left ∧
      IsRepresentableWith (HoldsViaSome @Smooth) h.left ∧ IsRepresentableWith (HoldsViaSome @Smooth) h₀.left ∧
      IsRepresentableWith IsSeparatedHom h.left ∧ IsSeparatedDMFiniteType (StackOver.twoFibreProduct h h) ∧
      Nonempty (Cell(U.U, T.C; A.toTotal.left.vcomp h.left, κ.left)) := by
  obtain ⟨A, m, hA, j, hj⟩ := exists_projective_embedding Y
  obtain ⟨d, g, hg⟩ : ∃ (d : H₂(A)) (g : StackOver.Hom M(Y,k,β) M(A,k,d)), QrrFlowGRRPostcomp j g :=
    ⟨_, qrrFlowGRRPostcomp_exists Y A j k β⟩
  obtain ⟨T'⟩ := exists_prestableTheory A k d
  obtain ⟨μ'⟩ := T'.exists_curveModel
  obtain ⟨B, h, h₀, s, d1, d2, sq, sm, sm₀, ff, over⟩ :=
    μ.exists_smoothingAmbient_of_projective m hA hg μ' U π hπ κ hκ
  obtain ⟨s', l, d1', d2', hl, hp, sep, dbl⟩ := exists_relativeData_of_square sq rfl sm
    (μ.isRepresentableWith_isSeparatedHom_left B.baseDM.1 B.baseDM.2.1 h₀ ff) B.totalDM d1 d2 B.inc (μ.curves_smooth)
    (fun x => μ.isSeparatedDMFiniteType_twoFibreProduct B.totalDM B.baseDM x h₀)
  exact ⟨B, h, h₀, s', l, d1', d2', hl, hp, sq, sm, sm₀, sep, dbl, over⟩

end HodgeAtoms.Stack
