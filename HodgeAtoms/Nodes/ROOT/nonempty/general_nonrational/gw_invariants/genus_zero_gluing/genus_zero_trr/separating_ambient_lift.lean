module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cuts_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cuts_class
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.row_transport
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_reduction.component_pullback.identity_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.zero_section_closed.open_immersion_fibre
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor X ⟶ StackInGroupoids.toSchPseudofunctor Z)
  Pseudofunctor.StrongTrans.homCategory f g)
/-- The functor of a map of stacks on the objects over a scheme. -/
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)

/-- A lift of a flat map through a fully faithful map is flat, of the same relative dimension. -/
theorem flat_pure_of_lift {Q Z W : StackInGroupoids.{0}} (u : StackInGroupoids.Hom Q Z)
    (r : StackInGroupoids.Hom Z W) (u' : StackInGroupoids.Hom Q W) (c : Cell(Q,W;u.vcomp r,u'))
    (hr : ∀ T : Scheme.{0}, at(r,T).Faithful ∧ at(r,T).Full) {n : ℕ} (hf : IsFlatMorphismDMStacks u')
    (hn : IsPureRelativeDimensionDMStacks u' n) :
    IsFlatMorphismDMStacks u ∧ IsPureRelativeDimensionDMStacks u n := by
  obtain ⟨c⟩ := c
  exact isFlat_and_pure_of_isTwoCartesian_left
    (isTwoCartesian_id_of_fullyFaithful u r (fun b => ⟨(hr b.as.unop).2, (hr b.as.unop).1⟩) c) hf hn

variable {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {s : ℕ}
  {e : ∀ I : Finset (Fin s), OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) ≃ Fin (s + 3)}
  {hM : IsSeparatedDMFiniteType M(Y,(s + 3),β)} (A : TrrSeparatingAmbient Y β s e hM)
  {I : Finset (Fin s)} {δ₁ δ₂ : H₂(Y)} {Q : StackOver S₀} {x : StackOver.Hom Q M(Y,(I.card + 2),δ₁)}
  {y : StackOver.Hom Q M(Y,(Iᶜ.card + 3),δ₂)} {g : StackOver.Hom Q M(Y,(s + 3),β)}
  {G : OneNodeCutGluing Y (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) (e I) x y g}

/-- Over an algebraically closed field, the node of a gluing that separates the marks is a point of the stack of
separating nodes. -/
theorem TrrSeparatingAmbient.exists_point_of_isNode
    (ν : StackOver.Hom Q ⟨A.pres.U, A.pres.π.vcomp M(Y,(s + 3),β).toBase⟩) (hν : G.IsNode A.pres ν.left)
    (K : Type) [Field K] [IsAlgClosed K] (q : Q.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩) :
    let j := cmp(A.σ,A.ambient.inc;A.S,A.ambient.total)
    ∃ z : (StackOver.twoFibreProduct A.ambient.toTotal j).X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩,
      Nonempty (at((StackOver.twoFibreProductFst A.ambient.toTotal j).left,(Spec (.of K))).obj z ≅
        at(ν.left,(Spec (.of K))).obj q) := by
  intro j
  obtain ⟨k, τ, ⟨i⟩⟩ := exists_schemeOverStack_hom q
  let P := schemeOverStack (Over.mk k)
  let ν₁ : StackOver.Hom P ⟨A.pres.U, A.pres.π.vcomp M(Y,(s + 3),β).toBase⟩ :=
    (show P.toOver ⟶ StackOver.toOver _ from τ ≫ ν)
  obtain ⟨G₁, h₁⟩ := G.exists_pull τ (show P.toOver ⟶ StackOver.toOver _ from τ ≫ x)
    (show P.toOver ⟶ StackOver.toOver _ from τ ≫ y) (show P.toOver ⟶ StackOver.toOver _ from τ ≫ g) rfl rfl rfl
  have hn : G₁.IsNode A.pres ν₁.left := hν.pull rfl rfl G₁ h₁
  obtain ⟨w, hw⟩ := (A.separating K k ν₁).2 ⟨I, δ₁, δ₂, _, _, _, G₁, hn⟩
  let o : P.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩ := ⟨⟨𝟙 _⟩⟩
  obtain ⟨c⟩ := nonempty_iso_at hw (Spec (.of K)) o
  obtain ⟨z, ⟨i₁⟩, -⟩ := (twoFibreProduct_cartesian A.ambient.toTotal j).exists_obj_of_iso
    (at(ν₁.left,(Spec (.of K))).obj o) (at(w.left,(Spec (.of K))).obj o) c.symm
  exact ⟨z, ⟨i₁ ≪≫ at(ν.left,(Spec (.of K))).mapIso i⟩⟩

/-- **A cut stack over the separating nodes.** The class of the stable maps with a chosen separating node is the
pull-back, along a flat map to the stack of separating nodes of relative dimension zero, of the refined intersection
of the virtual class with the separating nodes. -/
theorem TrrSeparatingAmbient.exists_cut_map {m : ℤ} {c : rationalChowGroup Q.X m} (hc : G.IsNodeClass c) :
    let j := cmp(A.σ,A.ambient.inc;A.S,A.ambient.total)
    let Z := StackOver.twoFibreProduct A.ambient.toTotal j
    let hZ : IsSeparatedDMFiniteType Z :=
      twoFibreProduct_dmFiniteType A.sepDM A.ambient.totalDM A.curveDM j A.ambient.toTotal
    ∃ (hQ : IsSeparatedDMFiniteType Q) (u : StackOver.Hom Q Z)
      (_ : G.IsNode A.pres (u.left.vcomp (StackOver.twoFibreProductFst A.ambient.toTotal j).left))
      (flat : IsFlatMorphismDMStacks u.left) (zero : IsPureRelativeDimensionDMStacks u.left 0)
      (d : ℤ) (hd : d + (1 : ℕ) - (2 : ℕ) + (0 : ℕ) = m),
      c = rationalChowReindex hd (rationalChowFlatPullback hQ hZ u flat 0 zero _
        (refinedGysin A.sepDM A.ambient.totalDM A.curveDM j A.ambient.toTotal 2 A.regular _
          (rationalChowFlatPullback A.curveDM hM A.π A.flat 1 A.one d
            (virtualFundamentalClass Y (s + 3) β d)))) := by
  intro j Z hZ
  obtain ⟨hQ, u', hν, f', z', d, hd, hc⟩ :=
    hc.exists_of_ambient hM A.pres A.curveDM A.π A.π_eq A.flat A.one A.ambient
  let C : StackOver S₀ := ⟨A.pres.U, A.pres.π.vcomp M(Y,(s + 3),β).toBase⟩
  let pN := StackOver.twoFibreProductFst A.ambient.toTotal A.ambient.inc
  obtain ⟨r, h₁, h₂, hr⟩ := exists_clopen_centre_map A.ambient.inc A.σ j ⟨Iso.refl _⟩ A.isOpen A.ambient.toTotal
  have ic := ((isStackRegularClosedImmersionOfCodimension_iff 2 _).1 A.ambient.regular).1
  obtain ⟨u, cu⟩ := exists_lift_of_geometric_points hQ r hr pN.left
    (isClosedImmersion_fibrewise_fullyFaithful _
      (isClosedImmersion_twoFibreProductFst A.ambient.inc A.ambient.toTotal ic)) u' fun K _ _ q => by
    obtain ⟨z, ⟨i⟩⟩ := A.exists_point_of_isNode (G := G)
      (show Q.toOver ⟶ C.toOver from u' ≫ pN) hν K q
    obtain ⟨i₁⟩ := nonempty_iso_at h₁ (Spec (.of K)) z
    exact ⟨z, ⟨i₁ ≪≫ i⟩⟩
  obtain ⟨rf, r₀⟩ := representableOpenImmersion_flat_pure_zero _ hr
  obtain ⟨uf, u₀⟩ := flat_pure_of_lift u.left r.left u'.left cu
    (fun T => representableOpenImmersion_fibre_fullyFaithful r.left hr T) f' z'
  refine ⟨hQ, u, ?_, uf, u₀, d, hd, ?_⟩
  · obtain ⟨c₁⟩ := h₁
    obtain ⟨c₂⟩ := cu
    exact hν.of_iso _ ⟨Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u.left c₁.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) u.left r.left pN.left).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c₂ pN.left⟩
  · let a := rationalChowFlatPullback A.curveDM hM A.π A.flat 1 A.one d (virtualFundamentalClass Y (s + 3) β d)
    let hN := twoFibreProduct_dmFiniteType A.ambient.nodesDM A.ambient.totalDM A.curveDM A.ambient.inc
      A.ambient.toTotal
    have h₃ := refinedGysin_clopen_centre A.ambient.nodesDM A.sepDM A.ambient.totalDM A.curveDM A.ambient.inc A.σ j
      ⟨Iso.refl _⟩ A.isOpen 2 A.ambient.regular A.regular A.ambient.toTotal r h₁ h₂ rf r₀ (d + ((1 : ℕ) : ℤ)) a
    have h₄ := flatPullback_comp_of_cell hQ hZ hN u r u' uf rf f' 0 0 0 u₀ r₀ z' cu rfl _ _ (add_zero _)
      (refinedGysin A.ambient.nodesDM A.ambient.totalDM A.curveDM A.ambient.inc A.ambient.toTotal 2
        A.ambient.regular _ a)
      (refinedGysin A.sepDM A.ambient.totalDM A.curveDM j A.ambient.toTotal 2 A.regular _ a)
      ((rationalChowReindex_heq _ _).symm.trans (heq_of_eq h₃.symm))
    rw [hc]
    exact eq_of_heq ((rationalChowReindex_heq _ _).trans (h₄.symm.trans (rationalChowReindex_heq _ _).symm))

/-- The map of a cut stack to the separating nodes, for the class in a given degree. -/
theorem TrrSeparatingAmbient.exists_cut_map_of_degree {m : ℤ} {c : rationalChowGroup Q.X m} (hc : G.IsNodeClass c)
    (d : ℤ) (hd : d = m + 1) :
    let j := cmp(A.σ,A.ambient.inc;A.S,A.ambient.total)
    let Z := StackOver.twoFibreProduct A.ambient.toTotal j
    let hZ : IsSeparatedDMFiniteType Z :=
      twoFibreProduct_dmFiniteType A.sepDM A.ambient.totalDM A.curveDM j A.ambient.toTotal
    ∃ (hQ : IsSeparatedDMFiniteType Q) (u : StackOver.Hom Q Z)
      (_ : G.IsNode A.pres (u.left.vcomp (StackOver.twoFibreProductFst A.ambient.toTotal j).left))
      (flat : IsFlatMorphismDMStacks u.left) (zero : IsPureRelativeDimensionDMStacks u.left 0)
      (hd : d + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = m),
      c = rationalChowReindex hd (rationalChowFlatPullback hQ hZ u flat 0 zero _
        (refinedGysin A.sepDM A.ambient.totalDM A.curveDM j A.ambient.toTotal 2 A.regular _
          (rationalChowFlatPullback A.curveDM hM A.π A.flat 1 A.one d
            (virtualFundamentalClass Y (s + 3) β d)))) := by
  obtain ⟨hQ, u, node, flat, zero, d', hd', h⟩ := A.exists_cut_map hc
  obtain rfl : d' = d := by omega
  exact ⟨hQ, u, node, flat, zero, hd', h⟩

end HodgeAtoms
