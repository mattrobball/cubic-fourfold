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


import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle_locally_split_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.two_fibre_product_lift_fst_snd_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».qrr_flow.grr.character_dimension.scheme_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import StacksFrontier.AlgebraicGeometry.Descent.SurjectiveEtaleDescent
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_regular_dm
import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_over_c_independence
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.atlas_str_vcomp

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

private theorem nodalTestProjectionEq {P : SchPseudofunctor.{0}}
    {F : SchemePresheaf.{0}} {U T : Scheme.{0}} (a : yoneda.obj U ⟶ F)
    (q : F ⟶ yoneda.obj T) (e : Pseudofunctor.ofPresheaf.{1} F ⟶ P)
    (r : P ⟶ Pseudofunctor.ofPresheaf.{1} (yoneda.obj T))
    (he : e ≫ r ≅ ofPresheafHom q) :
    homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
      (((ofPresheafHom a) ≫ e) ≫ r) = a ≫ q := by
  have ec : ((ofPresheafHom a) ≫ e) ≫ r ≅ (ofPresheafHom a) ≫ ofPresheafHom q :=
    (α_ (ofPresheafHom a) e r) ≪≫ Bicategory.whiskerLeftIso (ofPresheafHom a) he
  have hmap {F G : SchemePresheaf.{0}} (m : F ⟶ G) :
      homOfStrongTrans (ofPresheafHom m) = m :=
    Pseudofunctor.eq_of_ofPresheafMap_modification
      (mapNatTransHomOfStrongTransIso (ofPresheafHom m)).hom.as
  have h := homOfStrongTrans_functorial.2.1 (ofPresheafHom a) (ofPresheafHom q)
  rw [hmap, hmap] at h
  exact (homOfStrongTrans_functorial.2.2 ec).trans h

private theorem nodalTestChart {X Y : StackInGroupoids.{0}} {T : Scheme.{0}}
    (f : StackInGroupoids.Hom X Y) (t : StackInGroupoids.Hom (schemeStack T) Y)
    (R : SpaceRep f t) (π : EtalePresentation R.space) :
    ∃ p : StackInGroupoids.Hom (schemeStack π.U) (twoFibreProductStack f t),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p ∧
      yoneda.preimage (homOfStrongTrans (X := yoneda.obj π.U) (Y := yoneda.obj T)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f t))) =
        yoneda.preimage (π.a ≫ R.toBase) := by
  let W := StackInGroupoids.ofSheaf ⟨R.space, R.isAlgebraicSpace.isSheaf⟩
  let e : StackInGroupoids.Hom W (twoFibreProductStack f t) := R.bicategoricalEquivalence.hom
  have he : StackInGroupoids.Hom.IsFiberwiseEquiv (X := W) (Y := twoFibreProductStack f t) e :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).2 fun S =>
      Bicategory.Equivalence.isEquivalence_hom_app R.bicategoricalEquivalence ⟨op S⟩
  obtain ⟨heE, heS⟩ := isRepresentableWith_etale_surjective_of_equiv e he
  let a : StackInGroupoids.Hom (schemeStack π.U) W := ofPresheafHom π.a
  obtain ⟨haE, haS⟩ := etalePresentation_representable π
  refine ⟨a.vcomp e, compositionRepresentableEtale a e haE heE,
    compositionRepresentableSurjective a e haE haS heS, ?_⟩
  exact congrArg (fun m : yoneda.obj π.U ⟶ yoneda.obj T => yoneda.preimage m)
    (nodalTestProjectionEq π.a R.toBase R.bicategoricalEquivalence.hom
      (TauCeti.Stack.twoFiberProduct.snd.{1,0} f t) R.bicategoricalEquivalenceToBase)

private theorem nodalEtaleDescent {X Y : StackInGroupoids.{0}} {U : Scheme.{0}}
    (f : StackInGroupoids.Hom X Y) (q : StackInGroupoids.Hom (schemeStack U) X)
    (hqE : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hqS : IsRepresentableWith (HoldsViaSome @Surjective) q)
    (hf : IsRepresentableWith (HoldsViaSome @Unramified) f)
    (h : IsRepresentableWith (HoldsViaSome @Etale) (q.vcomp f)) :
    IsRepresentableWith (HoldsViaSome @Etale) f := by
  refine ⟨hf.1, hf.2.1, fun T t => ?_⟩
  obtain ⟨R, π, _⟩ := hf.2.2 T t
  obtain ⟨R', π', hw⟩ := h.2.2 T t
  obtain ⟨p, hpE, hpS, ep⟩ := nodalTestChart f t R π
  obtain ⟨a, haE, haS, ea⟩ := nodalTestChart (q.vcomp f) t R' π'
  obtain ⟨hπE, hπS⟩ :=
    twoFiberProductCompMap_isRepresentableWith (f := f) (q := q) hqE hqS t
  let b := a.vcomp (twoFiberProductCompMap f q t)
  have hbE := compositionRepresentableEtale a (twoFiberProductCompMap f q t) haE hπE
  have hbS := compositionRepresentableSurjective a (twoFiberProductCompMap f q t) haE haS hπS
  obtain ⟨C, c₁, c₂, hc₁, hs₁, hc₂, _, eq⟩ := delta_flat_common_cover_over_base
    (T := T) (G := twoFibreProductStack f t)
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f t) p b hpE hpS hbE hbS
  have eb := (preimage_homOfStrongTrans_twoFiberProductCompMap f q t a).trans ea
  rw [ep, eb] at eq
  have : Etale (c₁ ≫ yoneda.preimage (π.a ≫ R.toBase)) := by
    rw [eq]
    infer_instance
  exact ⟨R, π, Stacks.Etale.etale_of_comp_surjective_etale c₁ _⟩

theorem etale_of_unramified_equal_dimension {P B : StackOver (Spec (.of ℂ))}
    {d : ℤ} (f : StackOver.Hom P B) (dm : IsSeparatedDMFiniteType B)
    (hP : SmoothAlgebraicStackOfDimension P d) (hB : SmoothAlgebraicStackOfDimension B d)
    (hf : IsRepresentableWith (HoldsViaSome @Unramified) f.left) :
    IsRepresentableWith (HoldsViaSome @Etale) f.left := by
  obtain ⟨V, v, hvE, hvS⟩ := dm.1.exists_etale_atlas
  let cB : SmoothAtlas B.X.toSchPseudofunctor := ⟨V, v, isRepresentableWith_smooth_of_etale hvE, hvS⟩
  obtain ⟨R, π, hw⟩ := hf.2.2 V v
  obtain ⟨p, hpE, hpS, ep⟩ := nodalTestChart f.left v R π
  let w := yoneda.preimage (π.a ≫ R.toBase)
  have hws : p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f.left v) = schemeStackMap w := by
    exact (delta_flat_strongTrans_eq_schemeStackMap
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f.left v))).trans
        (congrArg schemeStackMap ep)
  let q : StackInGroupoids.Hom (twoFibreProductStack f.left v) P.X :=
    TauCeti.Stack.twoFiberProduct.fst.{1, 0} f.left v
  have hqE := isRepresentableEtale_twoFiberProduct_fst hvE P.X.isGroupoid f.left
  have hqS := twoFiberProductFst_isRepresentableWith_gen f.left v P.X.isGroupoid (schemeStack V).isGroupoid hvS
  have haE := compositionRepresentableEtale p q hpE hqE
  have haS := compositionRepresentableSurjective p q hpE hpS hqS
  let c : SmoothAtlas P.X.toSchPseudofunctor :=
    ⟨π.U, p.vcomp q, isRepresentableWith_smooth_of_etale haE, haS⟩
  have comm : @Iso _ Pseudofunctor.StrongTrans.homCategory ((p.vcomp q).vcomp f.left) ((schemeStackMap w).vcomp v) := by
    rw [← hws]
    exact @Bicategory.associator SchPseudofunctor.{0} _ _ _ _ _ p q f.left ≪≫
      @Bicategory.whiskerLeftIso SchPseudofunctor.{0} _ _ _ _ p _ _ (twoFibreProductComm.{0, 1} f.left v) ≪≫
      (@Bicategory.associator SchPseudofunctor.{0} _ _ _ _ _ p
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f.left v) v).symm
  have hstr := atlasStr_eq_comp_of_iso f c cB w ⟨comm⟩
  have he : Etale w := by
    rcases lt_or_ge d 0 with hd | hd
    · have : IsEmpty V := isEmpty_atlas_of_hasDimensionAt_neg hB.1 dm.2.2 cB hvE hvS hB.2.2 hd
      have : IsEmpty π.U := Function.isEmpty (β := V) w
      infer_instance
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    have sB : Smooth (B.atlasStr cB) := (isSmoothOver_iff_forall_atlas B hB.1).mp hB.2.1 cB
    have sP : Smooth (P.atlasStr c) := (isSmoothOver_iff_forall_atlas P hP.1).mp hP.2.1 c
    have : SmoothOfRelativeDimension n (B.atlasStr cB) :=
      smoothOfRelativeDimension_of_atlas hB.1 _ cB.map (vcomp_eq_schemeStackMap_atlasStr cB)
        hvE hvS sB rfl hB.2.2
    have : SmoothOfRelativeDimension n (P.atlasStr c) :=
      smoothOfRelativeDimension_of_atlas hP.1 _ c.map (vcomp_eq_schemeStackMap_atlasStr c)
        haE haS sP rfl hP.2.2
    exact scheme_etale_of_unramified_of_smooth_equal_relDim n w _ _ hstr.symm
  exact nodalEtaleDescent f.left (p.vcomp q) haE haS hf
    (isRepresentableWith_of_iso comm.symm
      (compositionRepresentableEtale _ v (schemeStackMap_representableEtale w) hvE))

end HodgeAtoms.Stack
