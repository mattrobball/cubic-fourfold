module

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_points_dense_preimage
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_contracted_eq_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.dim_zero
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_component_contained
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_orders.chart_horizontal_orders.field_iso_chart_order.canonical_field_iso.isGenericPoint_map_of_denseRange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_points_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section
attribute [local irreducible] inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism
  structureSheafCommRing

/-- In the horizontal case of `0 ≤ k`, every scheme point generic in `E` maps to a
generic point of `W`. -/
theorem horizontal_hgen_of_hHoriz
    {K : Type u} [Field K]
    [(Spec (CommRingCat.of K)).IsSeparated]
    [CompactSpace (Spec (CommRingCat.of K))]
    [IsLocallyNoetherian (Spec (CommRingCat.of K))]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (g : StackOver.Hom X Y) (W : IntegralClosedSubstack Y)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X) (N : normalizationDatum X Z)
    (gNorm : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hgNorm : Nonempty
      ((gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫
          ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ g.left))
    (φZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (hcomm : Nonempty
      (((show Z.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from φZ.left) ≫
          (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver Y W.W).left)) ≅
        ((show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver X Z.W).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left))))
    (E : IntegralClosedSubstack N.source)
    (hHoriz : ∀ V : ClosedSubstack ν.source.X, V.objects.prop ≠ ⊤ →
      ¬ IsContainedInInverseImage
        ((ClosedSubstack.inclusionOver N.source E.W).left ≫ gNorm.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) V
        (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X))
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) E.W.toStack) (x : T)
    (hx : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology E.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme E.W.toStack T t x) Set.univ) :
    @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
        (t.vcomp (((E.W.inclusionOver N.source).left.vcomp N.nu.left).vcomp φZ.left)) x)
      Set.univ := by
  classical
  let : TopologicalSpace (dmFiniteTypeProperStacks.points E.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology E.W.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology N.source.X
  let : TopologicalSpace (dmFiniteTypeProperStacks.points ν.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology ν.source.X
  let : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  -- The composite stack morphism `Φ : N.source ⟶ ν.source`.
  let Φ : StackOver.Hom N.source ν.source :=
    (show N.source.toOver ⟶ ν.source.toOver from
      gNorm ≫ ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W)
  obtain ⟨φΦ, hφΦcont, hφΦmk⟩ := exists_continuous_points_map_mk Φ.left
  -- `ξ := pointOfScheme N.source T (t ≫ incl_E) x` is generic in `range E.W.pointsMap`.
  obtain ⟨ιE, hιEclosed, hιEmk⟩ := E.W.exists_isClosedEmbedding_points
  have hιE_eq : ιE = E.W.pointsMap := by
    funext q
    induction q using Quot.ind with
    | _ a => exact hιEmk ⟨a.S, a.isSpecOfField, a.x⟩
  have hEcont : Continuous E.W.pointsMap := by
    rw [← hιE_eq]
    exact hιEclosed.continuous
  have hptE : E.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme E.W.toStack T t x) =
      dmFiniteTypeProperStacks.pointOfScheme N.source.X T
        (t.vcomp (ClosedSubstack.inclusionOver N.source E.W).left) x := by
    have hmap := stackPointsMap_ofScheme_comp t (ClosedSubstack.inclusionOver N.source E.W).left x
    have hEq : E.W.pointsMap = stackPointsMap (ClosedSubstack.inclusionOver N.source E.W).left := by
      funext q
      induction q using Quot.ind with
      | _ a =>
        exact (stackPointsMap_mk (ClosedSubstack.inclusionOver N.source E.W).left
          a.S a.isSpecOfField a.x).symm
    exact hEq ▸ hmap
  have hξ : IsGenericPoint
      (dmFiniteTypeProperStacks.pointOfScheme N.source.X T
        (t.vcomp (ClosedSubstack.inclusionOver N.source E.W).left) x)
      (Set.range E.W.pointsMap) := by
    rw [← hptE]
    have h1 : closure ({E.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme E.W.toStack T t x)} :
        Set (dmFiniteTypeProperStacks.points N.source.X)) =
        closure (E.W.pointsMap '' {dmFiniteTypeProperStacks.pointOfScheme E.W.toStack T t x}) := by
      simp
    have h2 : E.W.pointsMap '' Set.univ = Set.range E.W.pointsMap := Set.image_univ
    show closure _ = Set.range E.W.pointsMap
    apply Set.Subset.antisymm
    · exact closure_minimal (Set.singleton_subset_iff.mpr (Set.mem_range_self _))
        (hιE_eq ▸ hιEclosed.isClosed_range)
    · rw [← h2, ← hx]
      exact (image_closure_subset_closure_image hEcont).trans (by simp)
  -- Horizontality: `φΦ ξ` is generic in `|ν.source|`.
  set ξ := dmFiniteTypeProperStacks.pointOfScheme N.source.X T
    (t.vcomp (ClosedSubstack.inclusionOver N.source E.W).left) x
  have hGen : @IsGenericPoint (dmFiniteTypeProperStacks.points ν.source.X)
      (dmFiniteTypeProperStacks.pointsTopology ν.source.X) (φΦ ξ) Set.univ := by
    by_contra hnot
    set η := φΦ ξ with hη_def
    set Cset : Set (dmFiniteTypeProperStacks.points ν.source.X) :=
      @closure _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X) {η} with hC_def
    obtain ⟨Dcl, hDcl⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible ν.source
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
      Cset isClosed_closure isIrreducible_singleton.closure
    obtain ⟨ιD, -, hιDmk⟩ := Dcl.W.exists_isClosedEmbedding_points
    have hιD_eq : ιD = Dcl.W.pointsMap := by
      funext q
      induction q using Quot.ind with
      | _ a => exact hιDmk ⟨a.S, a.isSpecOfField, a.x⟩
    have hDrange : Set.range Dcl.W.pointsMap = Cset := by
      apply Set.Subset.antisymm
      · rintro _ ⟨q0, rfl⟩
        obtain ⟨⟨Sq, hSq, xq⟩, rfl⟩ := Quot.exists_rep q0
        rw [← hιD_eq, hιDmk ⟨Sq, hSq, xq⟩]
        exact (hDcl ⟨Sq, hSq, xq.obj⟩).mp xq.property
      · intro q hqC
        obtain ⟨⟨Sq, hSq, xq⟩, rfl⟩ := Quot.exists_rep q
        have hxD : Dcl.W.objects.prop ⟨Opposite.op Sq⟩ xq :=
          (hDcl ⟨Sq, hSq, xq⟩).mpr hqC
        refine ⟨Quot.mk _ ⟨Sq, hSq, ⟨xq, hxD⟩⟩, ?_⟩
        rw [← hιD_eq]
        exact hιDmk ⟨Sq, hSq, ⟨xq, hxD⟩⟩
    have hφξ : @IsGenericPoint (dmFiniteTypeProperStacks.points ν.source.X)
        (dmFiniteTypeProperStacks.pointsTopology ν.source.X) η (Set.range Dcl.W.pointsMap) := by
      show @closure _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X) {η} =
        Set.range Dcl.W.pointsMap
      rw [hDrange, hC_def]
    have hcont : IsContainedInInverseImage Φ.left Dcl.W E.W :=
      isContainedInInverseImage_of_generic_range_pointsMap Φ Dcl E ξ φΦ hφΦcont hφΦmk hξ hφξ
    have hproper : Dcl.W.objects.prop ≠ ⊤ := by
      intro htop
      apply hnot
      show closure ({η} : Set (dmFiniteTypeProperStacks.points ν.source.X)) = Set.univ
      apply Set.eq_univ_of_forall
      intro q
      obtain ⟨⟨Sq, hSq, xq⟩, rfl⟩ := Quot.exists_rep q
      have hxD : Dcl.W.objects.prop ⟨Opposite.op Sq⟩ xq := by
        rw [htop]
        trivial
      exact (hDcl ⟨Sq, hSq, xq⟩).mp hxD
    have hcont2 : IsContainedInInverseImage
        ((ClosedSubstack.inclusionOver N.source E.W).left ≫ gNorm.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) Dcl.W
        (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X) := by
      refine (isContainedInInverseImage_iff _ Dcl.W _).mpr fun Tt x' _ => ?_
      have hxE : E.W.objects.prop Tt x'.obj := x'.property
      have h2 := (isContainedInInverseImage_iff Φ.left Dcl.W E.W).mp hcont Tt x'.obj hxE
      have h2' := (inverseImage_prop_iff Φ.left Dcl.W.objects Tt x'.obj).mp h2
      exact (inverseImage_prop_iff _ Dcl.W.objects Tt x').mpr h2'
    exact hHoriz Dcl.W hproper hcont2
  -- The normalization map `ν.nu` has dense range on point spaces.
  obtain ⟨fν, hfνcont, hfνeq⟩ := stackPoints_map_continuous ν.nu.left
  have hfν_ofScheme : ∀ (S : Scheme.{u}) (u : StackInGroupoids.Hom (schemeStack S) ν.source.X)
      (s : S), fν (dmFiniteTypeProperStacks.pointOfScheme ν.source.X S u s) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack S (u.vcomp ν.nu.left) s := by
    intro S u s
    have h1 : fν = stackPointsMap ν.nu.left := by
      funext y
      obtain ⟨a, rfl⟩ := Quot.exists_rep y
      exact (hfνeq a).trans (stackPointsMap_mk ν.nu.left a.S a.isSpecOfField a.x).symm
    rw [h1]
    exact stackPointsMap_ofScheme_comp u ν.nu.left s
  have hν_dense : @DenseRange _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) _ fν := by
    intro y
    by_contra hnot
    let U : Set (dmFiniteTypeProperStacks.points W.W.toStack) :=
      (@closure _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) (Set.range fν))ᶜ
    have hUopen : IsOpen U := isClosed_closure.isOpen_compl
    obtain ⟨ηW, hηW⟩ := integral_points_generic W
    have hηWU : ηW ∈ U := by
      by_contra hn
      have hsub : closure {ηW} ⊆ Uᶜ := closure_minimal (Set.singleton_subset_iff.mpr hn)
        hUopen.isClosed_compl
      rw [hηW] at hsub
      exact hsub (Set.mem_univ y) hnot
    have hUdense : @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) U := by
      intro z
      have hz : z ∈ closure {ηW} := by rw [hηW]; trivial
      exact closure_mono (Set.singleton_subset_iff.mpr hηWU) hz
    have hpreDense : @Dense _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X) (fν ⁻¹' U) :=
      normalization_points_dense_preimage Y W ν fν hfνcont hfν_ofScheme U hUopen hUdense
    obtain ⟨ηN, -⟩ := integral_points_generic ν.sourceWhole
    have : Nonempty (dmFiniteTypeProperStacks.points ν.source.X) :=
      ⟨ν.sourceWhole.W.pointsMap ηN⟩
    obtain ⟨z, hz⟩ := hpreDense.nonempty
    exact hz (subset_closure (Set.mem_range_self z))
  -- Map `hGen` forward along `ν.nu`.
  have hGenW : @IsGenericPoint (dmFiniteTypeProperStacks.points W.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) (fν (φΦ ξ)) Set.univ := by
    let : TopologicalSpace (dmFiniteTypeProperStacks.points ν.source.toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology ν.source.X
    let : TopologicalSpace (dmFiniteTypeProperStacks.points (ClosedSubstack.toStackOver Y W.W).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    exact isGenericPoint_map_of_denseRange hfνcont hν_dense hGen
  -- Identify `fν (φΦ ξ)` with the image along `N.nu ≫ φZ` by 2-commutativity and `incl_W`.
  have hφΦ_eq : φΦ ξ =
      dmFiniteTypeProperStacks.pointOfScheme ν.source.X T
        ((t.vcomp (ClosedSubstack.inclusionOver N.source E.W).left).vcomp Φ.left) x := by
    have h1 : φΦ = stackPointsMap Φ.left := by
      funext y
      obtain ⟨a, rfl⟩ := Quot.exists_rep y
      exact (hφΦmk a).trans (stackPointsMap_mk Φ.left a.S a.isSpecOfField a.x).symm
    rw [h1]
    change stackPointsMap Φ.left
      (StackPoints.ofScheme (t.vcomp (ClosedSubstack.inclusionOver N.source E.W).left) x) =
      StackPoints.ofScheme ((t.vcomp (ClosedSubstack.inclusionOver N.source E.W).left).vcomp Φ.left) x
    exact stackPointsMap_ofScheme_comp _ Φ.left x
  have hLHS : fν (φΦ ξ) =
      dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
        (((t.vcomp (ClosedSubstack.inclusionOver N.source E.W).left).vcomp Φ.left).vcomp ν.nu.left)
        x := by
    rw [hφΦ_eq]
    exact hfν_ofScheme T _ x
  obtain ⟨e1⟩ := hgNorm
  obtain ⟨e2⟩ := hcomm
  let inclW : StackInGroupoids.Hom W.W.toStack Y.X := (ClosedSubstack.inclusionOver Y W.W).left
  have hinjW := stackPointsMap_injective_of_fullyFaithful inclW
    (fun U => closedSubstack_inclusionOver_fullyFaithful Y W.W (op U))
  have hEqW :
      dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
        (((t.vcomp (ClosedSubstack.inclusionOver N.source E.W).left).vcomp Φ.left).vcomp ν.nu.left)
        x =
      dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
        (t.vcomp (((E.W.inclusionOver N.source).left.vcomp N.nu.left).vcomp φZ.left)) x := by
    apply hinjW
    change stackPointsMap inclW (StackPoints.ofScheme _ x) =
      stackPointsMap inclW (StackPoints.ofScheme _ x)
    rw [stackPointsMap_ofScheme_comp, stackPointsMap_ofScheme_comp]
    let tE : StackInGroupoids.Hom (schemeStack T) N.source.X :=
      t.vcomp (ClosedSubstack.inclusionOver N.source E.W).left
    let inclνW : StackInGroupoids.Hom ν.sourceWhole.W.toStack ν.source.X :=
      (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left
    let inclZ : StackInGroupoids.Hom Z.W.toStack X.X :=
      (ClosedSubstack.inclusionOver X Z.W).left
    have ofScheme_assoc : ∀ {A B C : StackInGroupoids.{u}}
        (a : StackInGroupoids.Hom (schemeStack T) A)
        (b : StackInGroupoids.Hom A B) (c : StackInGroupoids.Hom B C),
        StackPoints.ofScheme ((a.vcomp b).vcomp c) x =
          StackPoints.ofScheme (a.vcomp (b.vcomp c)) x :=
      fun a b c => StackPoints.ofScheme_eq_of_modification
        (Pseudofunctor.StrongTrans.associator a b c).hom.as x
    have ofScheme_whiskerLeft : ∀ {A B : StackInGroupoids.{u}}
        (a : (schemeStack T).toSchPseudofunctor ⟶ A.toSchPseudofunctor)
        {b₁ b₂ : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
        (m : b₁ ⟶ b₂),
        StackPoints.ofScheme (a ≫ b₁) x = StackPoints.ofScheme (a ≫ b₂) x :=
      fun {_ _} a {_ _} m => StackPoints.ofScheme_eq_of_modification (a ◁ m).as x
    have hstep1 :
        StackPoints.ofScheme (((tE.vcomp Φ.left).vcomp ν.nu.left).vcomp inclW) x =
        StackPoints.ofScheme (tE.vcomp (N.nu.left.vcomp (inclZ.vcomp g.left))) x := by
      have s1 : StackPoints.ofScheme (((tE.vcomp Φ.left).vcomp ν.nu.left).vcomp inclW) x =
          StackPoints.ofScheme ((tE.vcomp (Φ.left.vcomp ν.nu.left)).vcomp inclW) x :=
        (stackPointsMap_ofScheme_comp _ inclW x).symm.trans
          ((congrArg (stackPointsMap inclW) (ofScheme_assoc tE Φ.left ν.nu.left)).trans
            (stackPointsMap_ofScheme_comp _ inclW x))
      have s2 : StackPoints.ofScheme ((tE.vcomp (Φ.left.vcomp ν.nu.left)).vcomp inclW) x =
          StackPoints.ofScheme (tE.vcomp ((Φ.left.vcomp ν.nu.left).vcomp inclW)) x :=
        ofScheme_assoc tE (Φ.left.vcomp ν.nu.left) inclW
      have s3 : StackPoints.ofScheme (tE.vcomp ((Φ.left.vcomp ν.nu.left).vcomp inclW)) x =
          StackPoints.ofScheme (tE.vcomp (Φ.left.vcomp (ν.nu.left.vcomp inclW))) x :=
        ofScheme_whiskerLeft tE (Pseudofunctor.StrongTrans.associator Φ.left ν.nu.left inclW).hom
      have s4 : StackPoints.ofScheme (tE.vcomp (Φ.left.vcomp (ν.nu.left.vcomp inclW))) x =
          StackPoints.ofScheme (tE.vcomp (gNorm.left.vcomp (inclνW.vcomp (ν.nu.left.vcomp inclW)))) x :=
        ofScheme_whiskerLeft tE
          (Pseudofunctor.StrongTrans.associator gNorm.left inclνW (ν.nu.left.vcomp inclW)).hom
      have s5 : StackPoints.ofScheme (tE.vcomp (gNorm.left.vcomp (inclνW.vcomp (ν.nu.left.vcomp inclW)))) x =
          StackPoints.ofScheme (tE.vcomp (N.nu.left.vcomp (inclZ.vcomp g.left))) x :=
        ofScheme_whiskerLeft tE e1.hom
      exact s1.trans (s2.trans (s3.trans (s4.trans s5)))
    have hstep2 :
        StackPoints.ofScheme ((t.vcomp (((E.W.inclusionOver N.source).left.vcomp N.nu.left).vcomp φZ.left)).vcomp inclW) x =
        StackPoints.ofScheme (tE.vcomp (N.nu.left.vcomp (inclZ.vcomp g.left))) x := by
      have s1 :
          StackPoints.ofScheme ((t.vcomp (((E.W.inclusionOver N.source).left.vcomp N.nu.left).vcomp φZ.left)).vcomp inclW) x =
          StackPoints.ofScheme ((tE.vcomp (N.nu.left.vcomp φZ.left)).vcomp inclW) x := by
        have hinner :
            StackPoints.ofScheme (t.vcomp (((E.W.inclusionOver N.source).left.vcomp N.nu.left).vcomp φZ.left)) x =
            StackPoints.ofScheme (tE.vcomp (N.nu.left.vcomp φZ.left)) x :=
          (ofScheme_assoc t ((E.W.inclusionOver N.source).left.vcomp N.nu.left) φZ.left).symm.trans
            ((stackPointsMap_ofScheme_comp _ φZ.left x).symm.trans
              ((congrArg (stackPointsMap φZ.left)
                (ofScheme_assoc t (E.W.inclusionOver N.source).left N.nu.left).symm).trans
                ((stackPointsMap_ofScheme_comp _ φZ.left x).trans
                  (ofScheme_assoc tE N.nu.left φZ.left))))
        exact (stackPointsMap_ofScheme_comp _ inclW x).symm.trans
          ((congrArg (stackPointsMap inclW) hinner).trans
            (stackPointsMap_ofScheme_comp _ inclW x))
      have s2 : StackPoints.ofScheme ((tE.vcomp (N.nu.left.vcomp φZ.left)).vcomp inclW) x =
          StackPoints.ofScheme (tE.vcomp ((N.nu.left.vcomp φZ.left).vcomp inclW)) x :=
        ofScheme_assoc tE (N.nu.left.vcomp φZ.left) inclW
      have s3 : StackPoints.ofScheme (tE.vcomp ((N.nu.left.vcomp φZ.left).vcomp inclW)) x =
          StackPoints.ofScheme (tE.vcomp (N.nu.left.vcomp (φZ.left.vcomp inclW))) x :=
        ofScheme_whiskerLeft tE (Pseudofunctor.StrongTrans.associator N.nu.left φZ.left inclW).hom
      have s4 : StackPoints.ofScheme (tE.vcomp (N.nu.left.vcomp (φZ.left.vcomp inclW))) x =
          StackPoints.ofScheme (tE.vcomp (N.nu.left.vcomp (inclZ.vcomp g.left))) x :=
        ofScheme_whiskerLeft tE (N.nu.left ◁ e2.hom)
      exact s1.trans (s2.trans (s3.trans s4))
    exact hstep1.trans hstep2.symm
  rw [hLHS, hEqW] at hGenW
  exact hGenW

/-- In the horizontal case of `0 ≤ k`, the normalized section-divisor coefficient of the
pulled-back section at `E` is zero. -/
theorem oz_eq_zero_of_horizontal
    {K : Type u} [Field K]
    [(Spec (CommRingCat.of K)).IsSeparated]
    [CompactSpace (Spec (CommRingCat.of K))]
    [IsLocallyNoetherian (Spec (CommRingCat.of K))]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (g : StackOver.Hom X Y) (W : IntegralClosedSubstack Y)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X) (N : normalizationDatum X Z)
    (gNorm : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hgNorm : Nonempty
      ((gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫
          ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ g.left))
    (φZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (hcomm : Nonempty
      (((show Z.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from φZ.left) ≫
          (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver Y W.W).left)) ≅
        ((show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver X Z.W).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left))))
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F) (hs : s ≠ zeroRationalSection W.W.toStack F)
    (fZ : dmFiniteTypeProperStacks.points Z.W.toStack →
      dmFiniteTypeProperStacks.points W.W.toStack)
    (hfZ : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fZ)
    (hpointsZ : ∀ (S : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack S) Z.W.toStack) (x : S),
      fZ (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack S t x) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack S
          (Pseudofunctor.StrongTrans.vcomp t φZ.left) x)
    (hdenseZ : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack) (fZ ⁻¹' A))
    (sZ : rationalSection Z.W.toStack
      (rationalSectionPullbackTarget φZ.left
        (wholeIntegralClosedSubstack X Z).isDeligneMumford
        (wholeIntegralClosedSubstack Y W).isDeligneMumford F))
    (hsZ : sZ ≠ zeroRationalSection Z.W.toStack _)
    (hsZpull : sZ = rationalSectionPullback φZ.left
      (wholeIntegralClosedSubstack X Z).isDeligneMumford
      (wholeIntegralClosedSubstack Y W).isDeligneMumford F
      fZ hfZ hpointsZ hdenseZ s)
    (d : ℤ)
    (E : {E : IntegralClosedSubstack N.source //
      E.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d})
    (hHoriz : ∀ V : ClosedSubstack ν.source.X, V.objects.prop ≠ ⊤ →
      ¬ IsContainedInInverseImage
        ((ClosedSubstack.inclusionOver N.source E.1.W).left ≫ gNorm.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) V
        (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.1.W).X)) :
    firstChernNormalizedDivisor X Z
      (wholeIntegralClosedSubstack X Z).isDeligneMumford
    (let PZ := rationalSectionPullbackTarget φZ.left
        (wholeIntegralClosedSubstack X Z).isDeligneMumford
        (wholeIntegralClosedSubstack Y W).isDeligneMumford F; PZ)
      (isInvertible_rationalSectionPullbackTarget φZ.left
        (wholeIntegralClosedSubstack X Z).isDeligneMumford
        (wholeIntegralClosedSubstack Y W).isDeligneMumford F hF)
      sZ hsZ N d E = 0 := by
  let hZDM := (wholeIntegralClosedSubstack X Z).isDeligneMumford
  let hWDM := (wholeIntegralClosedSubstack Y W).isDeligneMumford
  let PZ := rationalSectionPullbackTarget φZ.left hZDM hWDM F
  let hPZ := isInvertible_rationalSectionPullbackTarget φZ.left hZDM hWDM F hF
  have hsPull : (rationalSectionPullback φZ.left hZDM hWDM F
      fZ hfZ hpointsZ hdenseZ s : rationalSection Z.W.toStack PZ) ≠
      zeroRationalSection Z.W.toStack PZ :=
    ne_of_eq_of_ne hsZpull.symm hsZ
  have hcongr := firstChernNormalizedDivisor_congr_section X Z hZDM PZ hPZ hPZ
    hsZ hsPull hsZpull N d E
  have h0 : firstChernNormalizedDivisor X Z hZDM PZ hPZ
      (rationalSectionPullback φZ.left hZDM hWDM F fZ hfZ hpointsZ hdenseZ s)
      hsPull N d E = 0 :=
    normalizedDivisor_coeff_zero_over_generic Z W F hF hZDM hWDM
      φZ.left fZ hfZ hpointsZ hdenseZ s hs hsPull N d E
      (fun T t x hx => horizontal_hgen_of_hHoriz g W ν Z N gNorm hgNorm φZ hcomm E.1 hHoriz
        T t x hx)
  exact hcongr.trans h0

end

end HodgeAtoms.Stack
