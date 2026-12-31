module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length.api

import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_closed_fundamental_class.mono_closed_substack_rep
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_closed_fundamental_class.fibre_product_inverse_image_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_witness_atlas_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.components_dominate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.etale_stalk_length
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_stalk_length_fibre
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.Algebra.Module.Equiv.Length
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.AlexandrovDiscrete
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.RingTheory.Nagata

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- On compatible étale atlases for a flat morphism `f : X → Y`, the generic stalk length of
`f⁻¹(Z)` along a maximal component `W` factors as the generic stalk length of `Z` along its
dominated maximal component `V₀` times the flat pullback length of `V₀` along `W`. -/
@[blueprint "dm_flat_pullback_closed_fundamental_class.atlas_multiplicity_product"]
theorem dmFlatPullback_atlasMultiplicityProduct {k : Type u} [Field k]
    {X Y : StackOver (Spec (CommRingCat.of k))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (f : StackOver.Hom X Y) (flat : IsFlatMorphismDMStacks f.left)
    (Z : ClosedSubstack Y.X) (n : ℤ)
    (αY : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 n)
    (hαY : IsClosedSubstackFundamentalCycle Y hY Z n αY)
    (V₀ : IntegralClosedSubstack Y)
    (hV₀_dim : V₀.dimension = WithBot.some (Int.toNat n : ℕ∞)) (hn : 0 ≤ n)
    (hV₀_Z : V₀.W ≤ Z)
    (hV₀_max : ∀ V' : IntegralClosedSubstack Y, V'.W ≤ Z → V₀.W ≤ V'.W → V'.W ≤ V₀.W)
    (W : IntegralClosedSubstack X)
    (hW_inv : W.W ≤ Z.inverseImage f.left)
    (hW_max : ∀ W' : IntegralClosedSubstack X,
      W'.W ≤ Z.inverseImage f.left → W.W ≤ W'.W → W'.W ≤ W.W)
    (hComp : IsInverseImageComponent f V₀ W)
    (m : ℚ) (hm : HasFlatPullbackLength f V₀ W m)
    (A_in : Scheme.{u}) (hA_in : IsLocallyNoetherian A_in)
    (p_in : StackInGroupoids.Hom (schemeStack A_in) (Z.inverseImage f.left).toStack) (a_in : A_in)
    (hpe_in : IsRepresentableWith (HoldsViaSome @Etale) p_in)
    (hps_in : IsRepresentableWith (HoldsViaSome @Surjective) p_in)
    (ha_in_gen : a_in ∈ genericPoints A_in)
    (hLie_in : IsSubstackGenericPointImage X.X W.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X A_in
        (p_in.vcomp ((Z.inverseImage f.left).inclusionOver X).left) a_in)) :
    αY ⟨V₀, hV₀_dim, hn⟩ * m =
      ((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A_in hA_in) a_in : ℚ) := by
  classical
  have hFieldSub : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun s₁ s₂ => ?_⟩, ⟨e.inv (Classical.arbitrary (PrimeSpectrum K))⟩⟩
    rw [← Scheme.hom_inv_apply e s₁, ← Scheme.hom_inv_apply e s₂,
      Subsingleton.elim (e.hom s₁) (e.hom s₂)]
  -- Step 1: Locally Noetherian étale surjective atlas `p_Z : h_{A_Z} ⟶ Z`, and flat base-change
  -- étale surjective atlas `p_inv' : h_{A_inv} ⟶ X ×_Y h_{A_Z}`.
  obtain ⟨A_Z, hA_Z, p_Z, hpZE, hpZS, -, -, -⟩ :=
    closedSubstack_witnessAtlas_exists hY Z V₀ hV₀_Z hV₀_max
  let PZ : Y.X.toSchPseudofunctor.ObjectProperty := Z.objects
  let _ : PZ.IsClosedUnderIsomorphisms := Z.isClosedUnderIsomorphisms
  let _ : PZ.IsClosedUnderMapObj := Z.isClosedUnderMapObj
  let p_ZY : StackInGroupoids.Hom (schemeStack A_Z) Y.X := p_Z.vcomp PZ.ι
  obtain ⟨A_inv, p_inv', hpInvE', hpInvS'⟩ :=
    exists_etale_surjective_atlas_of_dm_base_change hX hY f A_Z p_ZY
  let g : A_inv ⟶ A_Z :=
    yoneda.preimage (homOfStrongTrans (X := yoneda.obj A_inv) (Y := yoneda.obj A_Z)
      (p_inv'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left p_ZY)))
  have hg_flat : Flat g := flat A_Z p_ZY A_inv p_inv' hpInvE' hpInvS'
  have hg_eq : yoneda.map g = homOfStrongTrans (X := yoneda.obj A_inv) (Y := yoneda.obj A_Z)
      (p_inv'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left p_ZY)) := yoneda.map_preimage _
  have hp_inv'_snd : ∀ (S : Scheme.{u}) (u : S ⟶ A_inv),
      ((p_inv'.app ⟨op S⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ A_inv)) from ⟨⟨u⟩⟩)).snd =
        (show ULift.{u + 1} (Discrete (S ⟶ A_Z)) from ⟨⟨u ≫ g⟩⟩) := by
    intro S u
    have h := congrArg (fun τ : yoneda.obj A_inv ⟶ yoneda.obj A_Z => τ.app (op S) u) hg_eq
    change u ≫ g = pt (yoneda.obj A_Z) ((p_inv'.app ⟨op S⟩).toFunctor.obj ⟨⟨u⟩⟩).snd at h
    rcases hs : ((p_inv'.app ⟨op S⟩).toFunctor.obj ⟨⟨u⟩⟩).snd with ⟨⟨v⟩⟩
    rw [hs] at h
    exact congrArg (fun m' : S ⟶ A_Z => (⟨⟨m'⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ A_Z)))) h.symm
  let P_inv : StackInGroupoids.{u} := twoFibreProductStack f.left p_ZY
  let p_invX : StackInGroupoids.Hom (schemeStack A_inv) X.X :=
    p_inv'.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left p_ZY)
  -- Step 2: Lift `TauCeti.Stack.twoFiberProduct.fst : X ×_Y A_Z ⟶ X` to `π_inv : X ×_Y A_Z ⟶ f⁻¹(Z)`,
  -- and compose with `p_inv'` to get an étale surjective atlas `p_inv : A_inv ⟶ f⁻¹(Z)`.
  let Z_inv : ClosedSubstack X.X := Z.inverseImage f.left
  let P_Zinv : X.X.toSchPseudofunctor.ObjectProperty := Z_inv.objects
  let _ : P_Zinv.IsClosedUnderIsomorphisms := Z_inv.isClosedUnderIsomorphisms
  let _ : P_Zinv.IsClosedUnderMapObj := Z_inv.isClosedUnderMapObj
  obtain ⟨hπ_inv_mem, hπ_inv_et, hπ_inv_surj⟩ :=
    ((twoFibreProduct_inverseImage_isRepresentableWith f.left Z).1 A_Z p_Z hpZE hpZS)
  let π_inv : StackInGroupoids.Hom P_inv Z_inv.toStack :=
    Z_inv.lift (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left p_ZY) hπ_inv_mem
  let p_inv : StackInGroupoids.Hom (schemeStack A_inv) Z_inv.toStack :=
    p_inv'.vcomp π_inv
  have hp_inv_et : IsRepresentableWith (HoldsViaSome @Etale) p_inv :=
    compositionRepresentableEtale p_inv' π_inv hpInvE' hπ_inv_et
  have hp_inv_surj : IsRepresentableWith (HoldsViaSome @Surjective) p_inv :=
    compositionRepresentableSurjective p_inv' π_inv hpInvE' hpInvS' hπ_inv_surj
  -- Step 3: Pull back `V₀.W` along `p_ZY : h_{A_Z} ⟶ Y` to get a closed subscheme `i_V : A_V ↪ A_Z`,
  -- an étale surjective atlas `p_V : h_{A_V} ⟶ V₀`, hence `IsReduced A_V`.
  let PV : Y.X.toSchPseudofunctor.ObjectProperty := V₀.W.objects
  let _ : PV.IsClosedUnderIsomorphisms := V₀.W.isClosedUnderIsomorphisms
  let _ : PV.IsClosedUnderMapObj := V₀.W.isClosedUnderMapObj
  have hV_ci : IsClosedImmersion (X := V₀.W.toStack) (Y := Y.X) PV.ι :=
    V₀.W.isClosedImmersion
  obtain ⟨R_V, hR_V⟩ := hV_ci.2.2 A_Z p_ZY
  have hrepBaseV : yoneda.relativelyRepresentable R_V.toBase := hR_V.rep
  let A_V : Scheme.{u} := hrepBaseV.pullback (𝟙 (yoneda.obj A_Z))
  let i_V : A_V ⟶ A_Z := hrepBaseV.snd (𝟙 (yoneda.obj A_Z))
  have hpbV : IsPullback (hrepBaseV.fst (𝟙 (yoneda.obj A_Z))) (yoneda.map i_V)
      R_V.toBase (𝟙 (yoneda.obj A_Z)) := hrepBaseV.isPullback (𝟙 (yoneda.obj A_Z))
  have hi_V : AlgebraicGeometry.IsClosedImmersion i_V :=
    hR_V.property (𝟙 (yoneda.obj A_Z)) (hrepBaseV.fst (𝟙 (yoneda.obj A_Z))) i_V hpbV
  have _ : AlgebraicGeometry.IsClosedImmersion i_V := hi_V
  have _ : IsIso (hrepBaseV.fst (𝟙 (yoneda.obj A_Z))) := hpbV.isIso_fst_of_isIso
  let e_V : yoneda.obj A_V ≅ R_V.space := asIso (hrepBaseV.fst (𝟙 (yoneda.obj A_Z)))
  have he_V : e_V.hom ≫ R_V.toBase = yoneda.map i_V := by
    simpa [e_V] using hpbV.w
  have hiV_factor : ∀ (S : Scheme.{u}) (h : S ⟶ A_Z),
      V₀.W.objects.prop ⟨op S⟩ ((p_Z.app ⟨op S⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ A_Z)) from ⟨⟨h⟩⟩)).obj ↔
        ∃ w : S ⟶ A_V, w ≫ i_V = h := by
    intro S h
    constructor
    · intro hv
      let c : CategoricalPullback (PV.ι.app ⟨op S⟩).toFunctor (p_ZY.app ⟨op S⟩).toFunctor :=
        { fst := ⟨(p_ZY.app ⟨op S⟩).toFunctor.obj ⟨⟨h⟩⟩, hv⟩
          snd := show ULift.{u + 1} (Discrete (S ⟶ A_Z)) from ⟨⟨h⟩⟩
          iso := Iso.refl _ }
      have _ : (R_V.equiv (op S)).IsEquivalence := R_V.isEquivalence (op S)
      let x_obj := (R_V.equiv (op S)).objPreimage c
      let α : (R_V.equiv (op S)).obj x_obj ≅ c := (R_V.equiv (op S)).objObjPreimageIso c
      let x_pt : R_V.space.obj (op S) := pt R_V.space x_obj
      have hx_pt : R_V.toBase.app (op S) x_pt = h := hom_eq (yoneda.obj A_Z) α.hom.snd
      refine ⟨e_V.inv.app (op S) x_pt, ?_⟩
      calc (e_V.inv.app (op S) x_pt) ≫ i_V
          = (yoneda.map i_V).app (op S) (e_V.inv.app (op S) x_pt) := rfl
        _ = (e_V.hom ≫ R_V.toBase).app (op S) (e_V.inv.app (op S) x_pt) := by rw [← he_V]
        _ = R_V.toBase.app (op S) ((e_V.inv ≫ e_V.hom).app (op S) x_pt) := rfl
        _ = R_V.toBase.app (op S) x_pt := by simp
        _ = h := hx_pt
    · rintro ⟨w, rfl⟩
      let x_pt : R_V.space.obj (op S) := e_V.hom.app (op S) w
      let c := (R_V.equiv (op S)).obj
        (show ULift.{u + 1} (Discrete (R_V.space.obj (op S))) from ⟨⟨x_pt⟩⟩)
      have hpt : pt (yoneda.obj A_Z) c.snd = w ≫ i_V := by
        change (e_V.hom ≫ R_V.toBase).app (op S) w = w ≫ i_V
        rw [he_V]
        rfl
      have hsnd : c.snd = (show ULift.{u + 1} (Discrete (S ⟶ A_Z)) from ⟨⟨w ≫ i_V⟩⟩) := by
        rcases hs : c.snd with ⟨⟨m'⟩⟩
        rw [hs] at hpt
        exact congrArg (fun z : S ⟶ A_Z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ A_Z)))) hpt
      have _ := V₀.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op S⟩
      have h1 : V₀.W.objects.prop ⟨op S⟩ ((p_ZY.app ⟨op S⟩).toFunctor.obj c.snd) :=
        (PV.prop ⟨op S⟩).prop_of_iso c.iso c.fst.property
      rwa [hsnd] at h1
  have hqV_mem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack A_V).toSchPseudofunctor.obj T),
      V₀.W.objects.prop T ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i_V)).vcomp
        (p_Z.vcomp PZ.ι)).app T).toFunctor.obj w) := by
    intro T w
    rcases T with ⟨T⟩
    rcases w with ⟨⟨h⟩⟩
    exact (hiV_factor T.unop (h ≫ i_V)).mpr ⟨h, rfl⟩
  let p_V : StackInGroupoids.Hom (schemeStack A_V) V₀.W.toStack :=
    V₀.W.lift ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i_V)).vcomp
      (p_Z.vcomp PZ.ι)) hqV_mem
  have hpV_rep := mono_closedSubstack_isRepresentableWith hV₀_Z i_V p_Z hqV_mem hiV_factor
  have hpVE : IsRepresentableWith (HoldsViaSome @Etale) p_V := hpV_rep.1 hpZE
  have hpVS : IsRepresentableWith (HoldsViaSome @Surjective) p_V := hpV_rep.2 hpZS
  have hA_V_red : IsReduced A_V := V₀.etaleAtlases_reduced A_V p_V hpVE hpVS
  -- Step 4: Form `A_fV = A_inv ×_{A_Z} A_V`.
  let A_fV : Scheme.{u} := Limits.pullback g i_V
  let j_fV : A_fV ⟶ A_inv := Limits.pullback.fst g i_V
  let g' : A_fV ⟶ A_V := Limits.pullback.snd g i_V
  have _ : Flat g := hg_flat
  have _ : AlgebraicGeometry.IsClosedImmersion j_fV := inferInstance
  have _ : Flat g' := inferInstance
  -- Step 5: Find `p ∈ genericPoints A_inv` lying over `W`, lift to `a_Z = g p`, `a_V`, `q`.
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Z_inv.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z_inv.toStack
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points V₀.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack
  obtain ⟨f_pts, hf_cont, hf_field⟩ := stackPoints_map_continuous (X := X.X) (Y := Y.X) f.left
  have hf_compat : ∀ w : A_inv,
      f_pts (dmFiniteTypeProperStacks.pointOfScheme X.X A_inv p_invX w) =
        dmFiniteTypeProperStacks.pointOfScheme Y.X A_Z p_ZY (g w) := by
    intro w
    let zU := (p_inv'.app (.mk (op A_inv))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A_inv ⟶ A_inv)) from ⟨⟨𝟙 A_inv⟩⟩)
    have hzU_snd : zU.snd =
        ((schemeStack A_Z).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A_Z ⟶ A_Z)) from ⟨⟨𝟙 A_Z⟩⟩) := by
      have h := hp_inv'_snd A_inv (𝟙 A_inv)
      rw [Category.id_comp] at h
      rw [h]
      exact ULift.ext (Discrete.ext (Category.comp_id g).symm)
    let L := Spec (A_inv.residueField w)
    let hL : IsSpecOfField L := ⟨A_inv.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let cw : L ⟶ A_inv := A_inv.fromSpecResidueField w
    let cgw : Spec (A_Z.residueField (g w)) ⟶ A_Z := A_Z.fromSpecResidueField (g w)
    let rw_ : L ⟶ Spec (A_Z.residueField (g w)) := Spec.map (g.residueFieldMap w)
    have hcomm : rw_ ≫ cgw = cw ≫ g := by simp [rw_, cgw, cw]
    have hLHS : f_pts (dmFiniteTypeProperStacks.pointOfScheme X.X A_inv p_invX w) =
        (Quot.mk _ ⟨L, hL,
          (f.left.app ⟨op L⟩).toFunctor.obj
            ((X.X.toSchPseudofunctor.map cw.op.toLoc).toFunctor.obj zU.fst)⟩ :
          StackPoints Y.X) :=
      hf_field ⟨L, hL, (X.X.toSchPseudofunctor.map cw.op.toLoc).toFunctor.obj zU.fst⟩
    rw [hLHS]
    refine Quot.sound ⟨L, hL, 𝟙 L, rw_, ⟨?_⟩⟩
    let FY := Y.X.toSchPseudofunctor
    let idZ : (schemeStack A_Z).toSchPseudofunctor.obj (.mk (op A_Z)) := ⟨⟨𝟙 A_Z⟩⟩
    exact (Cat.Hom.toNatIso (FY.mapId (.mk (op L)))).app _ ≪≫
      (Cat.Hom.toNatIso (f.left.naturality cw.op.toLoc)).app zU.fst ≪≫
      (FY.map cw.op.toLoc).toFunctor.mapIso zU.iso ≪≫
      (FY.map cw.op.toLoc).toFunctor.mapIso
        ((p_ZY.app (.mk (op A_inv))).toFunctor.mapIso (eqToIso hzU_snd)) ≪≫
      (FY.map cw.op.toLoc).toFunctor.mapIso
        ((Cat.Hom.toNatIso (p_ZY.naturality g.op.toLoc)).app idZ) ≪≫
      (Cat.Hom.toNatIso (FY.mapComp g.op.toLoc cw.op.toLoc)).symm.app
        ((p_ZY.app (.mk (op A_Z))).toFunctor.obj idZ) ≪≫
      eqToIso (by rw [hcomm] : (FY.map (cw ≫ g).op.toLoc).toFunctor.obj
          ((p_ZY.app (.mk (op A_Z))).toFunctor.obj idZ) =
        (FY.map (rw_ ≫ cgw).op.toLoc).toFunctor.obj
          ((p_ZY.app (.mk (op A_Z))).toFunctor.obj idZ)) ≪≫
      (Cat.Hom.toNatIso (FY.mapComp cgw.op.toLoc rw_.op.toLoc)).app
        ((p_ZY.app (.mk (op A_Z))).toFunctor.obj idZ)
  have hp_inv_pt_eq : ∀ w : A_inv,
      dmFiniteTypeProperStacks.pointOfScheme X.X A_inv
        (p_inv.vcomp (Z_inv.inclusionOver X).left) w =
      dmFiniteTypeProperStacks.pointOfScheme X.X A_inv p_invX w := fun _ => rfl
  obtain ⟨p, hp_gen, hp_lie⟩ : ∃ p : A_inv, p ∈ genericPoints A_inv ∧
      IsSubstackGenericPointImage X.X W.W
        (dmFiniteTypeProperStacks.pointOfScheme X.X A_inv
          (p_inv.vcomp (Z_inv.inclusionOver X).left) p) := by
    let A_atlas : SmoothAtlas Z_inv.toStack.toSchPseudofunctor :=
      { U := A_inv
        map := p_inv
        isSmooth := ⟨hp_inv_et.1, hp_inv_et.2.1, fun S s => by
          obtain ⟨R, π, hπ⟩ := hp_inv_et.2.2 S s
          have _ : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
          exact ⟨R, π, inferInstance⟩⟩
        isSurjective := hp_inv_surj }
    have hp_surj : Function.Surjective (StackPoints.ofScheme p_inv) :=
      smoothAtlas_pointOfScheme_surjective Z_inv.toStack A_atlas
    obtain ⟨η_W, hη_W⟩ := integral_points_generic W
    obtain ⟨⟨S_η, hS_η, w_η⟩, hη_eq⟩ := Quot.exists_rep (show StackPoints W.W.toStack from η_W)
    let q_η : dmFiniteTypeProperStacks.points Z_inv.toStack :=
      Quot.mk _ ⟨S_η, hS_η, ⟨w_η.obj, hW_inv ⟨op S_η⟩ w_η.obj w_η.property⟩⟩
    obtain ⟨p₀, hp₀⟩ := hp_surj q_η
    let C : Set A_inv := irreducibleComponent p₀
    have hC_mem : C ∈ irreducibleComponents A_inv := irreducibleComponent_mem_irreducibleComponents p₀
    have hC_closed : IsClosed C := isClosed_of_mem_irreducibleComponents C hC_mem
    let p : A_inv := hC_mem.1.genericPoint
    have hp_C : IsGenericPoint p C := hC_mem.1.isGenericPoint_genericPoint hC_closed
    have hp_gen : p ∈ genericPoints A_inv := by
      change closure ({p} : Set A_inv) ∈ irreducibleComponents A_inv
      rw [hp_C]; exact hC_mem
    have hp_spec : p ⤳ p₀ := hp_C.specializes mem_irreducibleComponent
    let gX : A_inv → dmFiniteTypeProperStacks.points X.X :=
      fun s => dmFiniteTypeProperStacks.pointOfScheme X.X A_inv
        (p_inv.vcomp (Z_inv.inclusionOver X).left) s
    have hgX_cont : Continuous gX :=
      continuous_iSup_rng (i := A_inv) (continuous_iSup_rng
        (i := p_inv.vcomp (Z_inv.inclusionOver X).left) continuous_coinduced_rng)
    have hgp₀ : gX p₀ = W.W.pointsMap η_W := by
      have h1 : Z_inv.pointsMap (StackPoints.ofScheme p_inv p₀) = gX p₀ := rfl
      rw [← h1, hp₀, ← hη_eq]
      rfl
    have hgp_spec : gX p ⤳ W.W.pointsMap η_W := hgp₀ ▸ hp_spec.map hgX_cont
    let K : Set (dmFiniteTypeProperStacks.points X.X) := closure {gX p}
    obtain ⟨W', hW'_pts⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible X hX K
      isClosed_closure isIrreducible_singleton.closure
    have hW'_sub : W'.W ≤ Z_inv := by
      have hK_sub : K ⊆ Set.range Z_inv.pointsMap :=
        closure_minimal (Set.singleton_subset_iff.mpr ⟨StackPoints.ofScheme p_inv p, rfl⟩)
          (ClosedSubstack.pointsMap_isClosed_range Z_inv)
      intro T' x hx
      refine IntegralClosedSubstack.map_mem_of_fieldPoints W' (W'.W.inclusionOver X).left Z_inv
        (fun a => ?_) T' ⟨x, hx⟩
      obtain ⟨q, hq⟩ := hK_sub ((hW'_pts ⟨a.S, a.isSpecOfField, a.x.obj⟩).mp a.x.property)
      obtain ⟨b, rfl⟩ := Quot.exists_rep (show StackPoints Z_inv.toStack from q)
      exact ClosedSubstack.mem_of_points_eq Z_inv ⟨a.S, a.isSpecOfField, a.x.obj⟩
        ⟨b.S, b.isSpecOfField, b.x.obj⟩ hq.symm b.x.property
    have hW_sub_K : Set.range W.W.pointsMap ⊆ K := by
      rintro _ ⟨z, rfl⟩
      have hz : z ∈ closure ({η_W} : Set _) := by rw [hη_W]; exact Set.mem_univ z
      have h1 := image_closure_subset_closure_image W.W.pointsMap_embedding.continuous
        ⟨z, hz, rfl⟩
      rw [Set.image_singleton] at h1
      exact (isClosed_closure.closure_subset_iff.2
        (Set.singleton_subset_iff.2 hgp_spec.mem_closure)) h1
    have hW_le_W' : W.W ≤ W'.W := by
      intro T' x hx
      refine IntegralClosedSubstack.map_mem_of_fieldPoints W (W.W.inclusionOver X).left W'.W
        (fun a => (hW'_pts ⟨a.S, a.isSpecOfField, a.x.obj⟩).mpr
          (hW_sub_K ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩, rfl⟩)) T' ⟨x, hx⟩
    have hW'_le_W : W'.W ≤ W.W := hW_max W' hW'_sub hW_le_W'
    have hK_sub_W : K ⊆ Set.range W.W.pointsMap := by
      intro q hq
      obtain ⟨⟨S_q, hS_q, x_q⟩, rfl⟩ := Quot.exists_rep (show StackPoints X.X from q)
      have hxW : W.W.objects.prop ⟨op S_q⟩ x_q := hW'_le_W ⟨op S_q⟩ x_q ((hW'_pts ⟨S_q, hS_q, x_q⟩).mpr hq)
      exact ⟨Quot.mk _ ⟨S_q, hS_q, ⟨x_q, hxW⟩⟩, rfl⟩
    obtain ⟨w', hw'⟩ := hK_sub_W (subset_closure (Set.mem_singleton (gX p)))
    have hw'_gen : IsGenericPoint w' Set.univ := by
      rw [IsGenericPoint, W.W.pointsMap_embedding.closure_eq_preimage_closure_image,
        Set.image_singleton, hw']
      exact Set.eq_univ_of_forall fun u => hW_sub_K ⟨u, rfl⟩
    obtain ⟨⟨T, hT, u⟩, hu_eq⟩ := Quot.exists_rep (show StackPoints W.W.toStack from w')
    let t : StackInGroupoids.Hom (schemeStack T) W.W.toStack :=
      pointTrans W.W.toStack.toSchPseudofunctor T u
    let x : T := Classical.choice (hFieldSub hT).2
    have htx : dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t x = w' := by
      rw [← hu_eq]
      refine Quot.sound ⟨Spec (T.residueField x), ⟨T.residueField x, Field.toIsField _,
        ⟨Iso.refl _⟩⟩, 𝟙 _, T.fromSpecResidueField x, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId
          (.mk (op (Spec (T.residueField x)))))).app _ ≪≫
        (W.W.toStack.toSchPseudofunctor.map (T.fromSpecResidueField x).op.toLoc).toFunctor.mapIso
          ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId (.mk (op T)))).app u)
    refine ⟨p, hp_gen, T, t, x, htx.symm ▸ hw'_gen, ?_⟩
    change W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t x) = _
    rw [htx, hw']
  let a_Z : A_Z := g p
  have haZ_gen : a_Z ∈ genericPoints A_Z := by
    rw [TauCeti.mem_genericPoints_iff] at hp_gen ⊢
    intro a' ha'
    obtain ⟨p', hp', hgp'⟩ := Flat.generalizingMap g ha'
    rw [hp_gen p' hp'] at hgp'
    exact hgp'.symm
  have hLie_Z : IsSubstackGenericPointImage Y.X V₀.W
      (dmFiniteTypeProperStacks.pointOfScheme Y.X A_Z p_ZY a_Z) := by
    obtain ⟨T, t, x, htx_gen, htx_eq⟩ := hp_lie
    have hpt_aZ : dmFiniteTypeProperStacks.pointOfScheme Y.X A_Z p_ZY a_Z =
        f_pts (W.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t x)) := by
      change dmFiniteTypeProperStacks.pointOfScheme Y.X A_Z p_ZY (g p) = _
      rw [← hf_compat p, ← hp_inv_pt_eq p, ← htx_eq]
      rfl
    obtain ⟨⟨S_w, hS_w, w_pt⟩, hw_eq⟩ :=
      Quot.exists_rep (show StackPoints W.W.toStack from
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t x)
    have hfaZ_inV : dmFiniteTypeProperStacks.pointOfScheme Y.X A_Z p_ZY a_Z ∈
        Set.range V₀.W.pointsMap := by
      dsimp only at hw_eq
      rw [hpt_aZ, ← hw_eq]
      have h1 : W.W.pointsMap (Quot.mk _ ⟨S_w, hS_w, w_pt⟩) =
          (Quot.mk _ ⟨S_w, hS_w, w_pt.obj⟩ : StackPoints X.X) := rfl
      rw [h1, hf_field ⟨S_w, hS_w, w_pt.obj⟩]
      exact ⟨Quot.mk _ ⟨S_w, hS_w, ⟨_,
        (isContainedInInverseImage_iff f.left V₀.W W.W).mp hComp.1 ⟨op S_w⟩ w_pt.obj w_pt.property⟩⟩, rfl⟩
    obtain ⟨η_V, hη_V⟩ := hfaZ_inV
    let K_V : Set (dmFiniteTypeProperStacks.points Y.X) := closure {V₀.W.pointsMap η_V}
    obtain ⟨V₁, hV₁_pts⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible Y hY K_V
      isClosed_closure isIrreducible_singleton.closure
    have hV₁_le_V₀ : V₁.W ≤ V₀.W := by
      have hKV_sub : K_V ⊆ Set.range V₀.W.pointsMap :=
        closure_minimal (Set.singleton_subset_iff.mpr ⟨η_V, rfl⟩)
          (ClosedSubstack.pointsMap_isClosed_range V₀.W)
      intro T' y hy
      refine IntegralClosedSubstack.map_mem_of_fieldPoints V₁ (V₁.W.inclusionOver Y).left V₀.W
        (fun a => ?_) T' ⟨y, hy⟩
      obtain ⟨q, hq⟩ := hKV_sub ((hV₁_pts ⟨a.S, a.isSpecOfField, a.x.obj⟩).mp a.x.property)
      obtain ⟨b, rfl⟩ := Quot.exists_rep (show StackPoints V₀.W.toStack from q)
      exact ClosedSubstack.mem_of_points_eq V₀.W ⟨a.S, a.isSpecOfField, a.x.obj⟩
        ⟨b.S, b.isSpecOfField, b.x.obj⟩ hq.symm b.x.property
    have hW_in_V₁ : IsContainedInInverseImage f.left V₁.W W.W := by
      apply (isContainedInInverseImage_iff f.left V₁.W W.W).mpr
      intro T' x' hx'
      refine IntegralClosedSubstack.map_mem_of_fieldPoints W
        ((W.W.inclusionOver X).left.vcomp f.left) V₁.W (fun a => ?_) T' ⟨x', hx'⟩
      change V₁.W.objects.prop ⟨op a.S⟩ ((f.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj)
      rw [hV₁_pts ⟨a.S, a.isSpecOfField, (f.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩]
      let q_W : dmFiniteTypeProperStacks.points W.W.toStack :=
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩
      have hq_mem : q_W ∈ closure ({dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t x} : Set _) := by
        rw [htx_gen]; exact Set.mem_univ q_W
      have hImg := image_closure_subset_closure_image
        (hf_cont.comp W.W.pointsMap_embedding.continuous) ⟨q_W, hq_mem, rfl⟩
      rw [Set.image_singleton] at hImg
      have hEq1 : (f_pts ∘ W.W.pointsMap) (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t x) =
          V₀.W.pointsMap η_V := by
        change f_pts _ = _; rw [← hpt_aZ, ← hη_V]
      have hEq2 : (f_pts ∘ W.W.pointsMap) q_W =
          (show dmFiniteTypeProperStacks.points Y.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (f.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩) :=
        hf_field ⟨a.S, a.isSpecOfField, a.x.obj⟩
      rw [hEq1, hEq2] at hImg
      exact hImg
    have hV₀_le_V₁ : V₀.W ≤ V₁.W := by
      rcases flat_components_dominate hX hY f flat V₀ W hComp V₁.W hV₁_le_V₀ with h | hnot
      · exact h
      · exact False.elim (hnot hW_in_V₁)
    have hηV_gen : IsGenericPoint η_V Set.univ := by
      rw [IsGenericPoint, V₀.W.pointsMap_embedding.closure_eq_preimage_closure_image,
        Set.image_singleton]
      refine Set.eq_univ_of_forall fun u => ?_
      obtain ⟨⟨S_u, hS_u, y_u⟩, rfl⟩ := Quot.exists_rep (show StackPoints V₀.W.toStack from u)
      exact (hV₁_pts ⟨S_u, hS_u, y_u.obj⟩).mp (hV₀_le_V₁ ⟨op S_u⟩ y_u.obj y_u.property)
    obtain ⟨⟨T_V, hT_V, v_pt⟩, hv_eq⟩ := Quot.exists_rep (show StackPoints V₀.W.toStack from η_V)
    let t_V : StackInGroupoids.Hom (schemeStack T_V) V₀.W.toStack :=
      pointTrans V₀.W.toStack.toSchPseudofunctor T_V v_pt
    let x_V : T_V := Classical.choice (hFieldSub hT_V).2
    have htxV : dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack T_V t_V x_V = η_V := by
      rw [← hv_eq]
      refine Quot.sound ⟨Spec (T_V.residueField x_V), ⟨T_V.residueField x_V, Field.toIsField _,
        ⟨Iso.refl _⟩⟩, 𝟙 _, T_V.fromSpecResidueField x_V, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (V₀.W.toStack.toSchPseudofunctor.mapId
          (.mk (op (Spec (T_V.residueField x_V)))))).app _ ≪≫
        (V₀.W.toStack.toSchPseudofunctor.map (T_V.fromSpecResidueField x_V).op.toLoc).toFunctor.mapIso
          ((Cat.Hom.toNatIso (V₀.W.toStack.toSchPseudofunctor.mapId (.mk (op T_V)))).app v_pt)
    refine ⟨T_V, t_V, x_V, htxV.symm ▸ hηV_gen, ?_⟩
    change V₀.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack T_V t_V x_V) = _
    rw [htxV, hη_V]
  have hαY_eq : αY ⟨V₀, hV₀_dim, hn⟩ =
      ((Module.length (A_Z.presheaf.stalk a_Z) (A_Z.presheaf.stalk a_Z)).toNat : ℚ) := by
    have h1 := ((hαY ⟨V₀, hV₀_dim, hn⟩).1 ⟨hV₀_Z, hV₀_max⟩).2 A_Z hA_Z p_Z a_Z hpZE hpZS
      ⟨haZ_gen, hLie_Z⟩
    simpa [SchemeFundamentalCyclePreparation.genericComponentLengthCycle, haZ_gen] using h1
  obtain ⟨a_V, haV_eq⟩ : ∃ a_V : A_V, i_V a_V = a_Z := by
    obtain ⟨T_V, t_V, x_V, -, hEqV⟩ := hLie_Z
    let S_a : Scheme.{u} := Spec (A_Z.residueField a_Z)
    have hS_a : IsSpecOfField S_a := ⟨A_Z.residueField a_Z, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let c_a : S_a ⟶ A_Z := A_Z.fromSpecResidueField a_Z
    have hva : V₀.W.objects.prop ⟨op S_a⟩ ((p_Z.app ⟨op S_a⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S_a ⟶ A_Z)) from ⟨⟨c_a⟩⟩)).obj := by
      have hnat := (Cat.Hom.toNatIso (p_ZY.naturality c_a.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (A_Z ⟶ A_Z)) from ⟨⟨𝟙 A_Z⟩⟩)
      have hcomp : ((schemeStack A_Z).toSchPseudofunctor.map c_a.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A_Z ⟶ A_Z)) from ⟨⟨𝟙 A_Z⟩⟩) =
          (show ULift.{u + 1} (Discrete (S_a ⟶ A_Z)) from ⟨⟨c_a⟩⟩) :=
        ULift.ext (Discrete.ext (Category.comp_id c_a))
      have _ := V₀.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op S_a⟩
      dsimp only at hcomp
      change V₀.W.objects.prop ⟨op S_a⟩ ((p_ZY.app ⟨op S_a⟩).toFunctor.obj ⟨⟨c_a⟩⟩)
      rw [← hcomp]
      refine (PV.prop ⟨op S_a⟩).prop_of_iso hnat.symm ?_
      let b_V : StackFieldPoint Y.X.toSchPseudofunctor :=
        ⟨Spec (T_V.residueField x_V), ⟨T_V.residueField x_V, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          ((V₀.W.toStack.toSchPseudofunctor.map (T_V.fromSpecResidueField x_V).op.toLoc).toFunctor.obj
            ((t_V.app ⟨op T_V⟩).toFunctor.obj ⟨⟨𝟙 T_V⟩⟩)).obj⟩
      have hbV_in : V₀.W.objects.prop ⟨op b_V.S⟩ b_V.x :=
        ((V₀.W.toStack.toSchPseudofunctor.map (T_V.fromSpecResidueField x_V).op.toLoc).toFunctor.obj
          ((t_V.app ⟨op T_V⟩).toFunctor.obj ⟨⟨𝟙 T_V⟩⟩)).property
      exact ClosedSubstack.mem_of_points_eq V₀.W
        ⟨S_a, hS_a, (Y.X.toSchPseudofunctor.map c_a.op.toLoc).toFunctor.obj
          ((p_ZY.app ⟨op A_Z⟩).toFunctor.obj ⟨⟨𝟙 A_Z⟩⟩)⟩
        b_V hEqV.symm hbV_in
    obtain ⟨w, hw⟩ := (hiV_factor S_a c_a).mp hva
    have ha_range : a_Z ∈ Set.range c_a := by
      rw [A_Z.range_fromSpecResidueField a_Z]; exact Set.mem_singleton a_Z
    obtain ⟨s, hs⟩ := ha_range
    refine ⟨w s, ?_⟩
    have h1 : (w ≫ i_V) s = a_Z := by rw [hw]; exact hs
    simpa [Scheme.Hom.comp_apply] using h1
  have haV_gen : a_V ∈ genericPoints A_V := by
    rw [TauCeti.mem_genericPoints_iff] at haZ_gen ⊢
    intro v' hv'
    have hsp : i_V v' ⤳ a_Z := haV_eq ▸ hv'.map i_V.continuous
    exact i_V.isClosedEmbedding.injective ((haZ_gen (i_V v') hsp).trans haV_eq.symm)
  have hlen_V : Module.length (A_V.presheaf.stalk a_V) (A_V.presheaf.stalk a_V) = 1 := by
    have _ : IsReduced A_V := hA_V_red
    have hField : IsField (A_V.presheaf.stalk a_V) :=
      AlgebraicGeometry.isField_stalk_of_closure_mem_irreducibleComponents A_V a_V haV_gen
    let _ := hField.toField
    exact Module.length_eq_one_iff.mpr inferInstance
  obtain ⟨q, hqp, hqaV⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := g) (g := i_V) p a_V haV_eq.symm
  -- Step 6: Stalk length product on `A_inv` over `A_Z` and `A_fV = A_inv ×_{A_Z} A_V`.
  have hLenProd : Module.length (A_inv.presheaf.stalk p) (A_inv.presheaf.stalk p) =
      Module.length (A_Z.presheaf.stalk a_Z) (A_Z.presheaf.stalk a_Z) *
        Module.length (A_fV.presheaf.stalk q) (A_fV.presheaf.stalk q) := by
    have h1 := flatSchemeStalkLengthFibre g a_Z (g.asFiber p)
    have h1p : g.fiberι a_Z (g.asFiber p) = p := g.fiberι_asFiber p
    rw [h1p] at h1
    let a_V' : A_V := g' q
    have haV'_eq : a_V' = a_V := hqaV
    have haV'_aZ : i_V a_V' = a_Z := by rw [haV'_eq, haV_eq]
    have hlen_V' : Module.length (A_V.presheaf.stalk a_V') (A_V.presheaf.stalk a_V') = 1 := by
      rw [haV'_eq]; exact hlen_V
    have h2 := flatSchemeStalkLengthFibre g' a_V' (g'.asFiber q)
    have h2q : g'.fiberι a_V' (g'.asFiber q) = q := g'.fiberι_asFiber q
    rw [h2q, hlen_V', one_mul] at h2
    let π : g'.fiber a_V' ⟶ g.fiber (i_V a_V') :=
      Limits.pullback.map _ _ _ _ j_fV (Spec.map (i_V.residueFieldMap a_V')) i_V
        Limits.pullback.condition.symm (by simp)
    have hPB := isPullback_fiberToSpecResidueField_of_isPullback
      (IsPullback.of_hasPullback g i_V) a_V'
    have _ : IsIso π := hPB.isIso_fst_of_isIso
    have hπ : π ≫ g.fiberι (i_V a_V') = g'.fiberι a_V' ≫ j_fV := by
      dsimp only [π, Scheme.Hom.fiberι, Limits.pullback.map]
      exact Limits.pullback.lift_fst ..
    have hpoint : π (g'.asFiber q) = (g.fiberHomeo (i_V a_V')).symm ⟨p, haV'_aZ.symm⟩ :=
      (g.fiberι (i_V a_V')).isEmbedding.injective (by
        rw [← Scheme.Hom.comp_apply, hπ, Scheme.Hom.comp_apply,
          Scheme.Hom.fiberι_fiberHomeo_symm, g'.fiberι_asFiber q, hqp])
    have hIsoLen := RingEquiv.length_self_eq
      (asIso (π.stalkMap (g'.asFiber q))).commRingCatIsoToRingEquiv
    rw [hpoint] at hIsoLen
    have hFibEq : Module.length ((g.fiber (i_V a_V')).presheaf.stalk
          ((g.fiberHomeo (i_V a_V')).symm ⟨p, haV'_aZ.symm⟩))
          ((g.fiber (i_V a_V')).presheaf.stalk
            ((g.fiberHomeo (i_V a_V')).symm ⟨p, haV'_aZ.symm⟩)) =
        Module.length ((g.fiber a_Z).presheaf.stalk (g.asFiber p))
          ((g.fiber a_Z).presheaf.stalk (g.asFiber p)) := by
      have hsub : ∀ (y : A_Z) (hy : g p = y),
          Module.length ((g.fiber y).presheaf.stalk ((g.fiberHomeo y).symm ⟨p, hy⟩))
            ((g.fiber y).presheaf.stalk ((g.fiberHomeo y).symm ⟨p, hy⟩)) =
          Module.length ((g.fiber (g p)).presheaf.stalk (g.asFiber p))
            ((g.fiber (g p)).presheaf.stalk (g.asFiber p)) := by
        intro y hy
        subst hy
        have hEqPt : (g.fiberHomeo (g p)).symm ⟨p, rfl⟩ = g.asFiber p :=
          (g.fiberι (g p)).isEmbedding.injective (by
            rw [Scheme.Hom.fiberι_fiberHomeo_symm, g.fiberι_asFiber p])
        rw [hEqPt]
      exact hsub (i_V a_V') haV'_aZ.symm
    rw [h1, h2, ← hFibEq, ← hIsoLen]
  -- Step 7: Compare `A_inv` at `p` with `A_in` at `a_in`, and `A_fV` at `q` with `A_m` at `x_m`.
  have hLenIn : Module.length (A_inv.presheaf.stalk p) (A_inv.presheaf.stalk p) =
      Module.length (A_in.presheaf.stalk a_in) (A_in.presheaf.stalk a_in) := by
    obtain ⟨T₁, t₁, x₁, hGen₁, hImg₁⟩ := hp_lie
    obtain ⟨T₂, t₂, x₂, hGen₂, hImg₂⟩ := hLie_in
    have hGenEq : StackPoints.ofScheme t₁ x₁ = StackPoints.ofScheme t₂ x₂ :=
      integralSubstack_genericPoint_eq X W t₁ x₁ hGen₁ t₂ x₂ hGen₂
    have hImg₁' : StackPoints.ofScheme (t₁.vcomp (W.W.inclusionOver X).left) x₁ =
        StackPoints.ofScheme (p_inv.vcomp (Z_inv.inclusionOver X).left) p := hImg₁
    have hImg₂' : StackPoints.ofScheme (t₂.vcomp (W.W.inclusionOver X).left) x₂ =
        StackPoints.ofScheme (p_in.vcomp (Z_inv.inclusionOver X).left) a_in := hImg₂
    have hptEq : StackPoints.ofScheme p_inv p = StackPoints.ofScheme p_in a_in := by
      apply Z_inv.pointsMap_injective
      change StackPoints.ofScheme (p_inv.vcomp (Z_inv.inclusionOver X).left) p =
        StackPoints.ofScheme (p_in.vcomp (Z_inv.inclusionOver X).left) a_in
      rw [← hImg₁', ← hImg₂']
      exact congrArg W.W.pointsMap hGenEq
    obtain ⟨D, u, v, c, _, hue, hve, hucp, hvca, _, _⟩ :=
      pointedEtaleChartRefinement p_inv p_in hp_inv_et hpe_in p a_in hptEq
    exact (etaleStalkLengthInvariant u hue c p hucp).symm.trans
      (etaleStalkLengthInvariant v hve c a_in hvca)
  have hm_eq : m = ((Module.length (A_fV.presheaf.stalk q) (A_fV.presheaf.stalk q)).toNat : ℚ) := by
    obtain ⟨-, A_m, hA_m, p_m, hpmE, hpmS, x_m, hx_m_gen, hx_m_lie, rfl⟩ :=
      (HasFlatPullbackLength_iff f V₀ W m).mp hm
    have hm_len : ((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A_m hA_m) x_m : ℚ) =
        ((Module.length (A_m.presheaf.stalk x_m) (A_m.presheaf.stalk x_m)).toNat : ℚ) := by
      simp [SchemeFundamentalCyclePreparation.genericComponentLengthCycle, hx_m_gen]
    rw [hm_len]
    suffices hStalkEq : Module.length (A_m.presheaf.stalk x_m) (A_m.presheaf.stalk x_m) =
        Module.length (A_fV.presheaf.stalk q) (A_fV.presheaf.stalk q) by
      rw [hStalkEq]
    let V_inv : ClosedSubstack X.X := V₀.W.inverseImage f.left
    let P_Vinv : X.X.toSchPseudofunctor.ObjectProperty := V_inv.objects
    let _ : P_Vinv.IsClosedUnderIsomorphisms := V_inv.isClosedUnderIsomorphisms
    let _ : P_Vinv.IsClosedUnderMapObj := V_inv.isClosedUnderMapObj
    have hVinv_le_Zinv : V_inv ≤ Z_inv := by
      intro T' x' hx'
      exact (Z.mem_inverseImage_iff f.left T' x').mpr
        (hV₀_Z T' _ ((V₀.W.mem_inverseImage_iff f.left T' x').mp hx'))
    have hjfV_factor : ∀ (S : Scheme.{u}) (h : S ⟶ A_inv),
        V_inv.objects.prop ⟨op S⟩ ((p_inv.app ⟨op S⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S ⟶ A_inv)) from ⟨⟨h⟩⟩)).obj ↔
          ∃ w : S ⟶ A_fV, w ≫ j_fV = h := by
      intro S h
      constructor
      · intro hv
        have hV1 : V₀.W.objects.prop ⟨op S⟩ ((f.left.app ⟨op S⟩).toFunctor.obj
            ((p_inv'.app ⟨op S⟩).toFunctor.obj ⟨⟨h⟩⟩).fst) :=
          (V₀.W.mem_inverseImage_iff f.left ⟨op S⟩ _).mp hv
        have hV2 : V₀.W.objects.prop ⟨op S⟩ ((p_Z.app ⟨op S⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S ⟶ A_Z)) from ⟨⟨h ≫ g⟩⟩)).obj := by
          have _ := V₀.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op S⟩
          have h2 := (PV.prop ⟨op S⟩).prop_of_iso ((p_inv'.app ⟨op S⟩).toFunctor.obj ⟨⟨h⟩⟩).iso hV1
          rwa [hp_inv'_snd S h] at h2
        obtain ⟨u, hu⟩ := (hiV_factor S (h ≫ g)).mp hV2
        exact ⟨Limits.pullback.lift h u hu.symm, Limits.pullback.lift_fst _ _ _⟩
      · rintro ⟨w, rfl⟩
        refine (V₀.W.mem_inverseImage_iff f.left ⟨op S⟩ _).mpr ?_
        have h1 : ((p_inv'.app ⟨op S⟩).toFunctor.obj ⟨⟨w ≫ j_fV⟩⟩).snd =
            (show ULift.{u + 1} (Discrete (S ⟶ A_Z)) from ⟨⟨(w ≫ g') ≫ i_V⟩⟩) := by
          rw [hp_inv'_snd S (w ≫ j_fV), Category.assoc, Limits.pullback.condition, ← Category.assoc]
        have hV_mem : V₀.W.objects.prop ⟨op S⟩ ((p_ZY.app ⟨op S⟩).toFunctor.obj
            ((p_inv'.app ⟨op S⟩).toFunctor.obj ⟨⟨w ≫ j_fV⟩⟩).snd) := by
          rw [h1]
          exact (hiV_factor S ((w ≫ g') ≫ i_V)).mpr ⟨w ≫ g', rfl⟩
        have _ := V₀.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op S⟩
        exact (PV.prop ⟨op S⟩).prop_of_iso ((p_inv'.app ⟨op S⟩).toFunctor.obj ⟨⟨w ≫ j_fV⟩⟩).iso.symm hV_mem
    have hjX_mem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (w : (schemeStack A_fV).toSchPseudofunctor.obj T),
        V_inv.objects.prop T ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map j_fV)).vcomp
          (p_inv.vcomp P_Zinv.ι)).app T).toFunctor.obj w) := by
      intro T w
      rcases T with ⟨T⟩
      rcases w with ⟨⟨h⟩⟩
      exact (hjfV_factor T.unop (h ≫ j_fV)).mpr ⟨h, rfl⟩
    let p_fV_closed : StackInGroupoids.Hom (schemeStack A_fV) V_inv.toStack :=
      V_inv.lift ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map j_fV)).vcomp
        (p_inv.vcomp P_Zinv.ι)) hjX_mem
    have hp_fV_et : IsRepresentableWith (HoldsViaSome @Etale) p_fV_closed :=
      (mono_closedSubstack_isRepresentableWith hVinv_le_Zinv j_fV p_inv hjX_mem hjfV_factor).1 hp_inv_et
    -- Equivalence `π_V : twoFibreProductStack f.left (V₀.W.inclusionOver Y).left ⟶ V_inv.toStack`.
    let P_V : StackInGroupoids.{u} := twoFibreProductStack f.left (V₀.W.inclusionOver Y).left
    obtain ⟨hπV_mem, hπV_et, hπV_surj⟩ :=
      ((twoFibreProduct_inverseImage_isRepresentableWith f.left V₀.W).2 V₀.W)
    let π_V : StackInGroupoids.Hom P_V V_inv.toStack :=
      V_inv.lift (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (V₀.W.inclusionOver Y).left) hπV_mem
    let p_m_closed : StackInGroupoids.Hom (schemeStack A_m) V_inv.toStack := p_m.vcomp π_V
    have hp_m_et : IsRepresentableWith (HoldsViaSome @Etale) p_m_closed :=
      compositionRepresentableEtale p_m π_V hpmE hπV_et
    have hptEq : StackPoints.ofScheme p_m_closed x_m = StackPoints.ofScheme p_fV_closed q := by
      apply V_inv.pointsMap_injective
      obtain ⟨T₁, t₁, x₁, hGen₁, hImg₁⟩ := hx_m_lie
      obtain ⟨T₂, t₂, x₂, hGen₂, hImg₂⟩ := hp_lie
      have hGenEq : StackPoints.ofScheme t₁ x₁ = StackPoints.ofScheme t₂ x₂ :=
        integralSubstack_genericPoint_eq X W t₁ x₁ hGen₁ t₂ x₂ hGen₂
      have hImg₁' : StackPoints.ofScheme (t₁.vcomp (W.W.inclusionOver X).left) x₁ =
          StackPoints.ofScheme (p_m_closed.vcomp (V_inv.inclusionOver X).left) x_m := hImg₁
      have hImg₂' : StackPoints.ofScheme (t₂.vcomp (W.W.inclusionOver X).left) x₂ =
          StackPoints.ofScheme p_invX p := hImg₂
      have hjX_q : StackPoints.ofScheme (p_fV_closed.vcomp (V_inv.inclusionOver X).left) q =
          StackPoints.ofScheme p_invX p := by
        let L := Spec (A_fV.residueField q)
        let hL : IsSpecOfField L := ⟨A_fV.residueField q, Field.toIsField _, ⟨Iso.refl _⟩⟩
        let cq : L ⟶ A_fV := A_fV.fromSpecResidueField q
        let cp : Spec (A_inv.residueField p) ⟶ A_inv := A_inv.fromSpecResidueField p
        let rq : L ⟶ Spec (A_inv.residueField p) :=
          Spec.map (j_fV.residueFieldMap q) ≫
            Spec.map (eqToHom (congrArg (fun z => A_inv.residueField z) hqp.symm))
        have hcomm : rq ≫ cp = cq ≫ j_fV := by
          have h1 := Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField j_fV q
          generalize hqp = hp_eq at rq ⊢
          subst hp_eq
          simp only [rq, cp, cq, eqToHom_refl, Spec.map_id]
          exact h1
        refine Quot.sound ⟨L, hL, 𝟙 L, rq, ⟨?_⟩⟩
        let FX := X.X.toSchPseudofunctor
        let idInv : (schemeStack A_inv).toSchPseudofunctor.obj (.mk (op A_inv)) := ⟨⟨𝟙 A_inv⟩⟩
        have hobj : ((p_fV_closed.vcomp (V_inv.inclusionOver X).left).app (.mk (op A_fV))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (A_fV ⟶ A_fV)) from ⟨⟨𝟙 A_fV⟩⟩) =
            (p_invX.app (.mk (op A_fV))).toFunctor.obj
              (((schemeStack A_inv).toSchPseudofunctor.map j_fV.op.toLoc).toFunctor.obj idInv) := by
          change (p_invX.app (.mk (op A_fV))).toFunctor.obj ⟨⟨𝟙 A_fV ≫ j_fV⟩⟩ =
            (p_invX.app (.mk (op A_fV))).toFunctor.obj ⟨⟨j_fV ≫ 𝟙 A_inv⟩⟩
          rw [Category.id_comp, Category.comp_id]
        exact (Cat.Hom.toNatIso (FX.mapId (.mk (op L)))).app _ ≪≫
          (FX.map cq.op.toLoc).toFunctor.mapIso (eqToIso hobj) ≪≫
          (FX.map cq.op.toLoc).toFunctor.mapIso
            ((Cat.Hom.toNatIso (p_invX.naturality j_fV.op.toLoc)).app idInv) ≪≫
          (Cat.Hom.toNatIso (FX.mapComp j_fV.op.toLoc cq.op.toLoc)).symm.app
            ((p_invX.app (.mk (op A_inv))).toFunctor.obj idInv) ≪≫
          eqToIso (by rw [hcomm] : (FX.map (cq ≫ j_fV).op.toLoc).toFunctor.obj
              ((p_invX.app (.mk (op A_inv))).toFunctor.obj idInv) =
            (FX.map (rq ≫ cp).op.toLoc).toFunctor.obj
              ((p_invX.app (.mk (op A_inv))).toFunctor.obj idInv)) ≪≫
          (Cat.Hom.toNatIso (FX.mapComp cp.op.toLoc rq.op.toLoc)).app
            ((p_invX.app (.mk (op A_inv))).toFunctor.obj idInv)
      change StackPoints.ofScheme (p_m_closed.vcomp (V_inv.inclusionOver X).left) x_m =
        StackPoints.ofScheme (p_fV_closed.vcomp (V_inv.inclusionOver X).left) q
      rw [← hImg₁', hjX_q, ← hImg₂']
      exact congrArg W.W.pointsMap hGenEq
    obtain ⟨D, u, v, c, _, hue, hve, hucm, hvcq, _, _⟩ :=
      pointedEtaleChartRefinement p_m_closed p_fV_closed hp_m_et hp_fV_et x_m q hptEq
    exact (etaleStalkLengthInvariant u hue c x_m hucm).symm.trans
      (etaleStalkLengthInvariant v hve c q hvcq)
  have hRHS : ((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A_in hA_in) a_in : ℚ) =
      ((Module.length (A_in.presheaf.stalk a_in) (A_in.presheaf.stalk a_in)).toNat : ℚ) := by
    simp [SchemeFundamentalCyclePreparation.genericComponentLengthCycle, ha_in_gen]
  rw [hαY_eq, hm_eq, hRHS, ← hLenIn, hLenProd, ENat.toNat_mul, Nat.cast_mul]

end HodgeAtoms.Stack
