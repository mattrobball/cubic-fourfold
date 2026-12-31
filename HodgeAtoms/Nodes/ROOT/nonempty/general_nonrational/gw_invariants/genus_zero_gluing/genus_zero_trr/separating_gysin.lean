module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_points
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.centre
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.refined_gysin_base_change
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.quotient_points
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.row_transport
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stratum_sets
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.flat_composite
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.zero_section_closed.open_immersion_fibre
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_unique_component_length_one
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.range_isOpen
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.representable_open_immersion_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.proper_morphism_dm_stacks_points_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_complement_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
/-- The functor of a map of stacks on the objects over a scheme. -/
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)
local notation "Cell(" A "," B ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
  Pseudofunctor.StrongTrans.homCategory f g)

/-- An isomorphism of maps of stacks gives isomorphic values on objects. -/
theorem nonempty_iso_at {A B : StackInGroupoids.{0}} {f g : StackInGroupoids.Hom A B} (h : Cell(A,B;f,g))
    (T : Scheme.{0}) (a : A.toSchPseudofunctor.obj ⟨op T⟩) : Nonempty (at(f,T).obj a ≅ at(g,T).obj a) :=
  ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp h.some ⟨op T⟩)).app a⟩

/-- A square of stacks with fully faithful vertical maps is 2-cartesian when it commutes and every object of the
lower left corner whose image comes from the upper right corner comes from the upper left corner. -/
theorem isTwoCartesian_of_fullyFaithful_sides {A B C D : StackInGroupoids.{0}} (top : StackInGroupoids.Hom A B)
    (left : StackInGroupoids.Hom A C) (right : StackInGroupoids.Hom B D) (bottom : StackInGroupoids.Hom C D)
    (cell : Cell(A,D;top.vcomp right,left.vcomp bottom))
    (hl : ∀ T : Scheme.{0}, at(left,T).Faithful ∧ at(left,T).Full)
    (hr : ∀ T : Scheme.{0}, at(right,T).Faithful ∧ at(right,T).Full)
    (h : ∀ (T : Scheme.{0}) (b : B.toSchPseudofunctor.obj ⟨op T⟩) (c : C.toSchPseudofunctor.obj ⟨op T⟩),
      Nonempty (at(right,T).obj b ≅ at(bottom,T).obj c) →
        ∃ a : A.toSchPseudofunctor.obj ⟨op T⟩, Nonempty (at(left,T).obj a ≅ c)) :
    IsTwoCartesian top left right bottom := by
  obtain ⟨cell⟩ := cell
  refine isTwoCartesian_of_lift_isEquivalence top left right bottom cell fun b => ?_
  obtain ⟨T⟩ := b
  let L := ((TauCeti.Stack.twoFiberProduct.lift.{1, 0} right bottom top left cell).app ⟨op T⟩).toFunctor
  obtain ⟨hl₁, hl₂⟩ := hl T
  obtain ⟨hr₁, hr₂⟩ := hr T
  have hfaith : L.Faithful := ⟨fun {x y f g} hfg => at(left,T).map_injective (congrArg (fun τ => τ.snd) hfg)⟩
  have hfull : L.Full := ⟨fun {x y} φ => by
    obtain ⟨f, hf⟩ := at(left,T).map_surjective (X := x) (Y := y) φ.snd
    have hs : (L.map f).snd = φ.snd := hf
    refine ⟨f, CategoricalPullback.hom_ext (at(right,T).map_injective ?_) hs⟩
    refine (cancel_mono (L.obj y).iso.hom).1 ((L.map f).w.trans (Eq.trans ?_ φ.w.symm))
    rw [hs]⟩
  have hess : L.EssSurj := ⟨fun z => by
    obtain ⟨a, ⟨e⟩⟩ := h T z.fst z.snd ⟨z.iso⟩
    let e₀ : at(right,T).obj (L.obj a).fst ≅ at(right,T).obj z.fst :=
      (L.obj a).iso ≪≫ at(bottom,T).mapIso e ≪≫ z.iso.symm
    refine ⟨a, ⟨CategoricalPullback.mkIso (at(right,T).preimageIso e₀) e ?_⟩⟩
    refine (congrArg (· ≫ z.iso.hom) (at(right,T).map_preimage e₀.hom)).trans ?_
    change ((L.obj a).iso.hom ≫ at(bottom,T).map e.hom ≫ z.iso.inv) ≫ z.iso.hom = _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
  exact { faithful := hfaith, full := hfull, essSurj := hess }

/-- An object of a stack whose points all lie in an open substack comes from this substack. -/
theorem exists_obj_of_points_mem_open {U N : StackOver S₀} {A : StackInGroupoids.{0}}
    (hN : IsSeparatedDMFiniteType N) (v : StackOver.Hom U N) (s : StackInGroupoids.Hom A N.X)
    (hs : representableOpenImmersion N.X.toSchPseudofunctor A.toSchPseudofunctor s)
    (hp : ∀ x, stackPointsMap v.left x ∈ Set.range (stackPointsMap s)) (T : Scheme.{0})
    (x : U.X.toSchPseudofunctor.obj ⟨op T⟩) :
    ∃ a : A.toSchPseudofunctor.obj ⟨op T⟩, Nonempty (at(s,T).obj a ≅ at(v.left,T).obj x) := by
  obtain ⟨a, h⟩ := exists_lift_through_open hN v (Pseudofunctor.StrongTrans.id N.X.toSchPseudofunctor) s hs
    fun x => by
      obtain ⟨y, hy⟩ := hp x
      exact ⟨y, hy.trans (congrFun (stackPointsMap_id N.X) _).symm⟩
  exact ⟨at(a,T).obj x, nonempty_iso_at h T x⟩

/-- The test of a regular immersion restricted to an open part of its centre is an open part of the full test. -/
theorem exists_clopen_centre_map {N S Y X : StackOver S₀} (i : StackOver.Hom N Y) (σ : StackOver.Hom S N)
    (j : StackOver.Hom S Y) (hj : Cell(S.X,Y.X;σ.left.vcomp i.left,j.left))
    (hσ : representableOpenImmersion N.X.toSchPseudofunctor S.X.toSchPseudofunctor σ.left)
    (g : StackOver.Hom X Y) :
    ∃ r : StackOver.Hom (StackOver.twoFibreProduct g j) (StackOver.twoFibreProduct g i),
      Cell((StackOver.twoFibreProduct g j).X,X.X;r.left.vcomp (StackOver.twoFibreProductFst g i).left,
        (StackOver.twoFibreProductFst g j).left) ∧
      IsTwoCartesian r.left (StackOver.twoFibreProductSnd g j).left (StackOver.twoFibreProductSnd g i).left
        σ.left ∧
      representableOpenImmersion (StackOver.twoFibreProduct g i).X.toSchPseudofunctor
        (StackOver.twoFibreProduct g j).X.toSchPseudofunctor r.left := by
  obtain ⟨e⟩ := hj
  obtain ⟨w, hw, ⟨e₁⟩⟩ := exists_isTwoCartesian_of_paste (twoFibreProduct_cartesian g i) e
    (twoFibreProduct_cartesian g j)
  obtain ⟨r, rfl⟩ := exists_over_hom (StackOver.twoFibreProductFst g i) (StackOver.twoFibreProductFst g j)
    (𝟙 X.toOver) w ⟨e₁ ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0})
      (StackOver.twoFibreProductFst g j).left).symm⟩
  exact ⟨r, ⟨e₁⟩, hw, representableOpenImmersion_of_twoCartesian hw hσ⟩

/-- **Refined Gysin restricts to an open part of the centre.** Let `S` be an open part of the centre `N` of a
regular closed immersion into `Y`, such that `S` is again a regular closed substack of `Y`. The refined Gysin
map of `S` is the refined Gysin map of `N` restricted to the part of the test over `S`. -/
theorem refinedGysin_clopen_centre {N S Y X : StackOver S₀} (hN : IsSeparatedDMFiniteType N)
    (hS : IsSeparatedDMFiniteType S) (hY : IsSeparatedDMFiniteType Y) (hX : IsSeparatedDMFiniteType X)
    (i : StackOver.Hom N Y) (σ : StackOver.Hom S N) (j : StackOver.Hom S Y)
    (hj : Cell(S.X,Y.X;σ.left.vcomp i.left,j.left))
    (hσ : representableOpenImmersion N.X.toSchPseudofunctor S.X.toSchPseudofunctor σ.left) (d : ℕ)
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hj' : IsStackRegularClosedImmersionOfCodimension d j.left) (g : StackOver.Hom X Y)
    (r : StackOver.Hom (StackOver.twoFibreProduct g j) (StackOver.twoFibreProduct g i))
    (h₁ : Cell((StackOver.twoFibreProduct g j).X,X.X;r.left.vcomp (StackOver.twoFibreProductFst g i).left,
      (StackOver.twoFibreProductFst g j).left))
    (h₂ : IsTwoCartesian r.left (StackOver.twoFibreProductSnd g j).left
      (StackOver.twoFibreProductSnd g i).left σ.left)
    (hr : IsFlatMorphismDMStacks r.left) (hr₀ : IsPureRelativeDimensionDMStacks r.left 0) (a : ℤ)
    (x : rationalChowGroup X.X a) :
    refinedGysin hS hY hX j g d hj' a x =
      rationalChowReindex (add_zero (a - d)) (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hS hY hX j g)
        (twoFibreProduct_dmFiniteType hN hY hX i g) r hr 0 hr₀ (a - d) (refinedGysin hN hY hX i g d hi a x)) := by
  have ic := ((isStackRegularClosedImmersionOfCodimension_iff d _).1 hi).1
  have jc := ((isStackRegularClosedImmersionOfCodimension_iff d _).1 hj').1
  have iff_ := isClosedImmersion_fibrewise_fullyFaithful i.left ic
  -- the open part of the target away from the rest of the centre
  let C₀ : Set (StackPoints N.X) := (Set.range (stackPointsMap σ.left))ᶜ
  have hC₀ : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology N.X) C₀ :=
    @IsOpen.isClosed_compl _ (dmFiniteTypeProperStacks.pointsTopology N.X) _
      (IntegralSubstack.representableOpenImmersion_points_range_isOpen σ.left hσ (stackPointsMap σ.left)
        fun T t s => stackPointsMap_pointOfScheme t σ.left s)
  obtain ⟨Z, hZ⟩ := exists_closedSubstack_with_point_range hY (stackPointsMap i.left '' C₀)
    (isClosedMap_stackPointsMap_of_isProper hN hY i
      (isProperMorphismDMStacks_of_isClosedImmersion hN hY i ic) _ hC₀)
  let W := (Z.openComplement Y).1
  let v : StackOver.Hom W Y := (Z.openComplement Y).2
  have hv : representableOpenImmersion Y.X.toSchPseudofunctor W.X.toSchPseudofunctor v.left :=
    chowLocalizationOpenComplementRepresentable Y Z
  obtain ⟨-, hW, -⟩ := chowLocalizationSequence Y Z hY
  have hrange : ∀ y, y ∈ Set.range (stackPointsMap v.left) ↔ y ∉ stackPointsMap i.left '' C₀ := fun y => by
    rw [← hZ]
    exact Set.ext_iff.1 (range_openComplement_eq Y Z) y
  obtain ⟨vf, v₀⟩ := representableOpenImmersion_flat_pure_zero _ hv
  let X₁ := StackOver.twoFibreProduct g v
  let p : StackOver.Hom X₁ X := StackOver.twoFibreProductFst g v
  let g₁ : StackOver.Hom X₁ W := StackOver.twoFibreProductSnd g v
  have hX₁ : IsSeparatedDMFiniteType X₁ := isSeparatedDM_of_cartesian hX hW hY (twoFibreProduct_cartesian g v)
  have hp : representableOpenImmersion X.X.toSchPseudofunctor X₁.X.toSchPseudofunctor p.left :=
    representableOpenImmersion_of_twoCartesian (twoFibreProduct_cartesian g v) hv
  obtain ⟨pf, p₀⟩ := representableOpenImmersion_flat_pure_zero _ hp
  let S₁ := StackOver.twoFibreProduct v j
  let i₁ : StackOver.Hom S₁ W := StackOver.twoFibreProductFst v j
  let v₁ : StackOver.Hom S₁ S := StackOver.twoFibreProductSnd v j
  let v₂ : StackOver.Hom S₁ N := (show S₁.toOver ⟶ N.toOver from v₁ ≫ σ)
  have hS₁ : IsSeparatedDMFiniteType S₁ := twoFibreProduct_dmFiniteType hS hY hW j v
  have hi₁ : IsStackRegularClosedImmersionOfCodimension d i₁.left :=
    isStackRegularClosedImmersionOfCodimension_twoFibreProductFst_of_flat hY.1 hW j hj' v vf
  have i₁c := ((isStackRegularClosedImmersionOfCodimension_iff d _).1 hi₁).1
  have baseS : IsTwoCartesian v₁.left i₁.left j.left v.left :=
    isTwoCartesian_swap (twoFibreProduct_cartesian v j)
  have baseN : IsTwoCartesian v₂.left i₁.left i.left v.left := by
    refine isTwoCartesian_of_fullyFaithful_sides _ _ _ _ ?_
      (isClosedImmersion_fibrewise_fullyFaithful i₁.left i₁c) iff_ fun T n w e => ?_
    · obtain ⟨e₁⟩ := nonempty_iso_of_isTwoCartesian baseS
      obtain ⟨e₂⟩ := hj
      exact ⟨Bicategory.associator (B := SchPseudofunctor.{0}) v₁.left σ.left i.left ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) v₁.left e₂ ≪≫ e₁⟩
    · obtain ⟨e⟩ := e
      obtain ⟨q, ⟨e₁⟩, -⟩ := (twoFibreProduct_cartesian i v).exists_obj_of_iso n w e
      obtain ⟨s, ⟨e₂⟩⟩ := exists_obj_of_points_mem_open hN (StackOver.twoFibreProductFst i v) σ.left hσ
        (fun x => by
          by_contra h
          have h' := congrFun (stackPointsMap_eq_of_nonempty_iso
            (nonempty_iso_of_isTwoCartesian (twoFibreProduct_cartesian i v))) x
          rw [stackPointsMap_vcomp_apply, stackPointsMap_vcomp_apply] at h'
          exact (hrange _).1 ⟨_, h'.symm⟩ ⟨_, h, rfl⟩) T q
      obtain ⟨e₃⟩ := nonempty_iso_at hj T s
      obtain ⟨a, -, ha⟩ := baseS.exists_obj_of_iso s w
        (e₃.symm ≪≫ at(i.left,T).mapIso (e₂ ≪≫ e₁) ≪≫ e)
      exact ⟨a, ha⟩
  have hg : Cell(X₁.X,Y.X;g₁.left.vcomp v.left,p.left.vcomp g.left) := by
    obtain ⟨e⟩ := nonempty_iso_of_isTwoCartesian (twoFibreProduct_cartesian g v)
    exact ⟨e.symm⟩
  -- the comparison for the open part of the centre
  obtain ⟨q', hq', ⟨sndS⟩⟩ := exists_cartesian_change_of_centre j i₁ g g₁ p v v₁ baseS hg
  have q'o := representableOpenImmersion_of_twoCartesian hq' hp
  obtain ⟨q'f, q'₀⟩ := representableOpenImmersion_flat_pure_zero _ q'o
  have q'e : q'.left.IsFiberwiseEquiv := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun T => by
    obtain ⟨h1, h2⟩ := representableOpenImmersion_fibre_fullyFaithful q'.left q'o T
    have h3 : (at(q'.left,T)).EssSurj := ⟨fun z => by
      obtain ⟨w, ⟨e⟩⟩ := exists_obj_of_points_mem_open hY j v.left hv (fun s => by
        rw [hrange]
        rintro ⟨n, hn, e⟩
        have e' := congrFun (stackPointsMap_eq_of_nonempty_iso hj) s
        rw [stackPointsMap_vcomp_apply] at e'
        exact hn ⟨s, (stackPointsMap_injective_of_fullyFaithful i.left (fun U =>
          have := (iff_ U).1
          have := (iff_ U).2
          Functor.FullyFaithful.ofFullyFaithful _) (e.trans e'.symm)).symm⟩) T
        (at((StackOver.twoFibreProductSnd g j).left,T).obj z)
      obtain ⟨e₁⟩ := nonempty_iso_at (nonempty_iso_of_isTwoCartesian (twoFibreProduct_cartesian g j)) T z
      obtain ⟨x₁, ⟨e₂⟩, -⟩ := (twoFibreProduct_cartesian g v).exists_obj_of_iso
        (at((StackOver.twoFibreProductFst g j).left,T).obj z) w (e₁ ≪≫ e.symm)
      obtain ⟨a, ha, -⟩ := hq'.exists_obj_of_iso z x₁ e₂.symm
      exact ⟨a, ha⟩⟩
    exact { }
  -- the comparison for the full centre
  let q : StackOver.Hom (StackOver.twoFibreProduct g₁ i₁) (StackOver.twoFibreProduct g i) :=
    (show (StackOver.twoFibreProduct g₁ i₁).toOver ⟶ (StackOver.twoFibreProduct g i).toOver from q' ≫ r)
  have hq : IsTwoCartesian q.left (StackOver.twoFibreProductFst g₁ i₁).left
      (StackOver.twoFibreProductFst g i).left p.left := by
    refine isTwoCartesian_of_fullyFaithful_sides _ _ _ _ ?_
      (isClosedImmersion_fibrewise_fullyFaithful _ (isClosedImmersion_twoFibreProductFst i₁ g₁ i₁c))
      (isClosedImmersion_fibrewise_fullyFaithful _ (isClosedImmersion_twoFibreProductFst i g ic))
      fun T z x₁ e => ?_
    · obtain ⟨e₁⟩ := h₁
      obtain ⟨e₂⟩ := nonempty_iso_of_isTwoCartesian hq'
      exact ⟨Bicategory.associator (B := SchPseudofunctor.{0}) q'.left r.left
          (StackOver.twoFibreProductFst g i).left ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q'.left e₁ ≪≫ e₂⟩
    · obtain ⟨e⟩ := e
      obtain ⟨e₁⟩ := nonempty_iso_at (nonempty_iso_of_isTwoCartesian (twoFibreProduct_cartesian g i)) T z
      obtain ⟨e₂⟩ := nonempty_iso_at hg T x₁
      obtain ⟨s, -, ⟨e₃⟩⟩ := baseN.exists_obj_of_iso (at((StackOver.twoFibreProductSnd g i).left,T).obj z)
        (at(g₁.left,T).obj x₁) (e₁.symm ≪≫ at(g.left,T).mapIso e ≪≫ e₂.symm)
      obtain ⟨a, ha, -⟩ := (twoFibreProduct_cartesian g₁ i₁).exists_obj_of_iso x₁ s e₃.symm
      exact ⟨a, ha⟩
  obtain ⟨qf, q₀⟩ := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hq) pf p₀
  have sndN : Cell((StackOver.twoFibreProduct g₁ i₁).X,N.X;
      (StackOver.twoFibreProductSnd g₁ i₁).left.vcomp v₂.left,
      q.left.vcomp (StackOver.twoFibreProductSnd g i).left) := by
    obtain ⟨e₁⟩ := nonempty_iso_of_isTwoCartesian h₂
    exact ⟨(Bicategory.associator (B := SchPseudofunctor.{0}) (StackOver.twoFibreProductSnd g₁ i₁).left
          v₁.left σ.left).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) sndS σ.left ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) q'.left (StackOver.twoFibreProductSnd g j).left σ.left ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q'.left e₁.symm ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) q'.left r.left
          (StackOver.twoFibreProductSnd g i).left).symm⟩
  have E₁ := LinearMap.congr_fun (refinedGysin_flat_ambient hN hY hS₁ hW hX hX₁ i i₁ g g₁ d p q v v₂ vf 0 v₀
    baseN hg hq sndN hi hi₁ pf 0 p₀ qf q₀ a) x
  have E₂ := LinearMap.congr_fun (refinedGysin_flat_ambient hS hY hS₁ hW hX hX₁ j i₁ g g₁ d p q' v v₁ vf 0 v₀
    baseS hg hq' ⟨sndS⟩ hj' hi₁ pf 0 p₀ q'f q'₀ a) x
  simp only [LinearMap.comp_apply] at E₁ E₂
  have E := rationalChowReindex_injective _ (E₂.symm.trans E₁)
  let hA := twoFibreProduct_dmFiniteType hS₁ hW hX₁ i₁ g₁
  let hB := twoFibreProduct_dmFiniteType hS hY hX j g
  let hD := twoFibreProduct_dmFiniteType hN hY hX i g
  refine (rationalChowFlatPullback_bijective_of_isFiberwiseEquiv hA hB q' q'e q'f q'₀ (a - d)).1 (E.trans ?_)
  refine eq_of_heq (HEq.symm ?_)
  exact flatPullback_comp_of_heq hA hB hD q' r q q'f hr qf 0 0 0 q'₀ hr₀ q₀ rfl rfl (a - d) (a - d)
    (add_zero _) _ _ (rationalChowReindex_heq _ _).symm

end HodgeAtoms.Stack
