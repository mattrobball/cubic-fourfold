module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_carries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation

public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension

public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_unramified
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_criterion
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.mono_lift
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.representable_cancel
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.complement_dimension.total_atlas
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_dimension_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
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
/-- The node of the curves glued over `D`, as a map to the universal prestable curve. -/
local notation "node(" N "," γ "," T ")" => Pseudofunctor.StrongTrans.vcomp
  (Pseudofunctor.StrongTrans.vcomp (OneNodeFamily.s N) (OneNodeFamily.l N))
  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (Over.Hom.left γ) (PrestableTheory.q T))

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂}
  {T : PrestableTheory Y k β} {D : StackOver (Spec (.of ℂ))}
  {γ : StackOver.Hom D T.base} {a₁ : StackOver.Hom D T₁.base} {a₂ : StackOver.Hom D T₂.base}



theorem exists_nodalLocus_etale (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (alg : IsAlgebraicStack D.X) (cart : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (N : OneNodeFamily (pulledCurves γ.left T.q) (pulledCurves a₁.left T₁.q) (pulledCurves a₂.left T₂.q))
    (gl : N.IsGluingOf (m := μ.toCurveStackModel) (m₁ := μ₁.toCurveStackModel) (m₂ := μ₂.toCurveStackModel) H)
    {C M : StackOver (Spec (.of ℂ))} {π : StackOver.Hom C M} (A : GWSmoothingAmbient π)
    (h : StackOver.Hom A.total curves(T)) (h₀ : StackOver.Hom A.base T.base)
    (sq : IsTwoCartesian h.left A.family.left T.q h₀.left)
    (hsm : IsRepresentableWith (HoldsViaSome @Smooth) h₀.left)
    (smh : IsRepresentableWith (HoldsViaSome @Smooth) h.left) {b s : ℤ} {l : ℕ}
    (dimD : SmoothAlgebraicStackOfDimension D b) (hb : b + 2 = (k : ℤ) - 2)
    (_dimT : SmoothAlgebraicStackOfDimension A.total s) (dimN : SmoothAlgebraicStackOfDimension A.nodes (s - 2))
    (hs : (k : ℤ) - 2 + l = s) (pure : IsPureRelativeDimensionDMStacks h.left l) :
    ∃ n : StackInGroupoids.Hom (twoFibreProductStack h.left node(N,γ,T)) A.nodes.X,
      IsRepresentableWith (HoldsViaSome @Etale) n ∧
      Nonempty (Cell(twoFibreProductStack h.left node(N,γ,T), A.total.X; n.vcomp A.inc.left,
        TauCeti.Stack.twoFiberProduct.fst.{1, 0} h.left node(N,γ,T))) := by
  letI {X Y : SchPseudofunctor.{0}} : Category (Pseudofunctor.StrongTrans X Y) := Bicategory.homCategory X Y
  let u : StackInGroupoids.Hom D.X T.C := node(N,γ,T)
  let P : StackOver (Spec (.of ℂ)) := ⟨twoFibreProductStack h.left u,
    (TauCeti.Stack.twoFiberProduct.fst.{1,0} h.left u).vcomp A.total.toBase⟩
  let p : StackOver.Hom P A.total := Over.homMk (TauCeti.Stack.twoFiberProduct.fst.{1,0} h.left u) rfl
  let q : StackInGroupoids.Hom P.X D.X := TauCeti.Stack.twoFiberProduct.snd.{1,0} h.left u
  have car : IsTwoCartesian q p.left u h.left := isTwoCartesian_snd_fst h.left u
  have hu : u.vcomp curves(T).toBase ≅ D.toBase := by
    let z := N.s.vcomp N.l
    have hz : z.vcomp (pulledCurves γ.left T.q) ≅ 𝟙 D.X.toSchPseudofunctor :=
      Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) N.s N.overL.symm ≪≫ N.sectionL.symm
    have c : u.vcomp T.q ≅ γ.left :=
      Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) z (twoFibreProductComm γ.left T.q).symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hz γ.left ≪≫ Bicategory.leftUnitor (B := SchPseudofunctor.{0}) _
    exact (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c T.base.toBase ≪≫
      eqToIso (show γ.left.vcomp T.base.toBase = D.toBase from Over.w γ)
  have hq : q.vcomp D.toBase ≅ P.toBase :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q hu.symm ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (twoFibreProductComm h.left u).symm curves(T).toBase ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p.left (eqToIso (show h.left.vcomp curves(T).toBase = A.total.toBase from Over.w h))
  have sp := nodalProjection_smooth (P := P) (B := D) q
    (isRepresentableWith_fst_of_isTwoCartesian car smh) ⟨hq⟩ alg dimD.2.1
  have hd : ∀ x : GeometricPoint D.X,
      HasDimensionAt (⟨D.X, u.vcomp curves(T).toBase⟩ : StackOver (Spec (.of ℂ))) x b := by
    intro x
    have hx := dimD.2.2 x
    rw [hasDimensionAt_def] at hx ⊢
    obtain ⟨a, ha, rest⟩ := hx
    refine ⟨a, ?_, rest⟩
    have he : (⟨D.X, u.vcomp curves(T).toBase⟩ : StackOver (Spec (.of ℂ))).atlasStr a =
        D.atlasStr a := stackOver_str_eq_of_iso hu _
    rwa [he]
  have dimP : SmoothAlgebraicStackOfDimension P (s - 2) := by
    refine ⟨sp.1, sp.2, ?_⟩
    rw [show s - 2 = b + (l : ℤ) by omega]
    exact smoothArtinBaseChangeDimension (Y := P) (C := D) (E := curves(T)) (V := A.total)
      u h.left q p.left car ⟨eqToIso (show h.left.vcomp curves(T).toBase = A.total.toBase from Over.w h)⟩ smh l pure hd
  have hi : IsClosedImmersion A.inc.left :=
    ((isStackRegularClosedImmersionOfCodimension_iff 2 A.inc.left).mp A.regular).1
  obtain ⟨n, ⟨hn⟩⟩ := exists_factor_closedImmersion A.inc hi p
    (nodalProjection_lifts μ μ₁ μ₂ alg cart H N gl A h h₀ sq hsm smh sp.2)
  refine ⟨n.left, etale_of_unramified_equal_dimension n A.nodesDM dimP dimN ?_, ⟨hn⟩⟩
  apply isRepresentableWith_of_comp_fullyFaithful n.left A.inc.left A.nodes.X.isGroupoid
    (fun S => (isClosedImmersion_fibrewise_fullyFaithful A.inc.left hi S).symm)
  apply isRepresentableWith_of_iso hn.symm
  exact isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap car)
    (oneNodePoint_unramified μ μ₁ μ₂ alg cart H N gl)

end HodgeAtoms.Stack
