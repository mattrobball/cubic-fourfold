module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_spread_space_rep
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_to_base_properties
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_finite_scheme_rep
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_cartesian_of_rep

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_to_base_lft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_to_base_qs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.holdsViaSome_quasiCompact_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.separated_stack_scheme_pair_qc.scheme_to_stack_fibre_projection_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import Mathlib.AlgebraicGeometry.FunctionField

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Spreading a finite scheme fibre of a composite at the generic point of a
chart to a scheme representation of the pullback over a neighbourhood of
that generic point. Here `W` and `V` are integral closed substacks, and
representable etale means representable by algebraic spaces with the etale
property read on some etale presentation, i.e.
`IsRepresentableWith (HoldsViaSome @Etale)`. Route: get an algebraic-space
representation of the composite against the chart
(`atlasCompositeChartPullbackSpreadSpaceRep`); read LFT/QS/QC of its
projection to the chart from properness of `q` and affinity of `H`
(`atlasCompositeChartPullbackToBaseProperties`); shrink so the space is a
scheme finite over an open neighbourhood of the generic point
(`atlasCompositeChartPullbackFiniteSchemeRep`); the finite morphism gives
LFT/QS/QC, and the scheme model yields the 2-Cartesian square
(`atlasCompositeChartPullbackCartesianOfRep`). This is
`genericChartPullbackSpreadSchemeRep` with `q` replaced by the composite
`aH ≫ q` from the affine integral scheme `H`.
Step of `atlasCompositeChartPullbackCore`. -/
@[blueprint "atlas_composite_chart_pullback_spread_scheme_rep"]
theorem atlasCompositeChartPullbackSpreadSchemeRep {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (H : Scheme.{u}) (hHint : IsIntegral H) (hHaff : IsAffine H)
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (haH : IsRepresentableWith (HoldsViaSome @Etale) aH)
    (hgenH : ∃ η : H, η ∈ genericPoints H ∧
      IsSubstackGenericPointImage S.X W.W
        (dmFiniteTypeProperStacks.pointOfScheme S.X H
          (aH.vcomp (W.W.inclusionOver S).left) η))
    (U_V0 : Scheme.{u}) (hUV0 : IsIntegral U_V0) (hUV0ne : Nonempty U_V0)
    (aV0 : StackInGroupoids.Hom (schemeStack U_V0) V.W.toStack)
    (haV0 : IsRepresentableWith (HoldsViaSome @Etale) aV0)
    (Lf : Type u) [Field Lf]
    (a : U_V0.residueField (genericPoint U_V0) →+* Lf)
    (Rgen : SpaceRep (aH.vcomp q.left)
      (pointTrans V.W.toStack.toSchPseudofunctor (Spec (CommRingCat.of Lf))
        ((aV0.app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj
          (ULift.up (Discrete.mk
            (Spec.map (CommRingCat.ofHom a) ≫
              U_V0.fromSpecResidueField (genericPoint U_V0)))))))
    (Tgen : Scheme.{u}) (egen : yoneda.obj Tgen ≅ Rgen.space)
    (hfinGen : IsFinite (yoneda.preimage (egen.hom ≫ Rgen.toBase))) :
    ∃ (U1 : Scheme.{u}) (_ : IsIntegral U1) (i1 : U1 ⟶ U_V0) (P : Scheme.{u})
      (h0 : P ⟶ U1)
      (ρ0 : P ⟶ H)
      (aV1 : StackInGroupoids.Hom (schemeStack U1) V.W.toStack),
      IsOpenImmersion i1 ∧ Nonempty U1 ∧
      i1.base (genericPoint U1) = genericPoint U_V0 ∧
      aV1 = (HodgeAtoms.schemeStackMap i1).vcomp aV0 ∧
      LocallyOfFiniteType h0 ∧ QuasiSeparated h0 ∧ QuasiCompact h0 ∧
      IsTwoCartesian (HodgeAtoms.schemeStackMap ρ0)
        (HodgeAtoms.schemeStackMap h0) (aH.vcomp q.left) aV1 := by
  -- Shrink `U_V0` to an affine open neighbourhood of its generic point so that
  -- quasi-compactness on an étale presentation follows over an affine base.
  let η0 : U_V0 := genericPoint U_V0
  let i0 := U_V0.affineCover.idx η0
  let U_aff : Scheme.{u} := U_V0.affineCover.X i0
  let j : U_aff ⟶ U_V0 := U_V0.affineCover.f i0
  have hUaff_aff : IsAffine U_aff := inferInstance
  have hUaff_ne : Nonempty U_aff := by
    obtain ⟨x, -⟩ := U_V0.affineCover.covers η0
    exact ⟨x⟩
  have : IsIntegral U_V0 := hUV0
  have : Nonempty U_aff := hUaff_ne
  have hUaff_int : IsIntegral U_aff := isIntegral_of_isOpenImmersion j
  have hgen_aff : j.base (genericPoint U_aff) = genericPoint U_V0 :=
    genericPoint_eq_of_isOpenImmersion j
  let aV0_aff : StackInGroupoids.Hom (schemeStack U_aff) V.W.toStack :=
    (HodgeAtoms.schemeStackMap j).vcomp aV0
  let a_aff : U_aff.residueField (genericPoint U_aff) →+* Lf :=
    (inv (j.residueFieldMap (genericPoint U_aff)) ≫
      (U_V0.residueFieldCongr hgen_aff).hom ≫
      CommRingCat.ofHom a).hom
  have hpt_eq :
      (Spec.map (CommRingCat.ofHom a_aff) ≫
        U_aff.fromSpecResidueField (genericPoint U_aff)) ≫ j =
      Spec.map (CommRingCat.ofHom a) ≫ U_V0.fromSpecResidueField (genericPoint U_V0) := by
    dsimp [a_aff]
    rw [Category.assoc,
      ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField j (genericPoint U_aff)]
    have h1 : Spec.map (inv (j.residueFieldMap (genericPoint U_aff)) ≫
        ((U_V0.residueFieldCongr hgen_aff).hom ≫ CommRingCat.ofHom a)) =
        Spec.map ((U_V0.residueFieldCongr hgen_aff).hom ≫ CommRingCat.ofHom a) ≫
        Spec.map (inv (j.residueFieldMap (genericPoint U_aff))) := Spec.map_comp _ _
    have h2 : Spec.map (inv (j.residueFieldMap (genericPoint U_aff))) ≫
        Spec.map (j.residueFieldMap (genericPoint U_aff)) = 𝟙 _ := by
      rw [← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id]
    have h3 : Spec.map ((U_V0.residueFieldCongr hgen_aff).hom ≫ CommRingCat.ofHom a) =
        Spec.map (CommRingCat.ofHom a) ≫ Spec.map (U_V0.residueFieldCongr hgen_aff).hom :=
      Spec.map_comp _ _
    rw [h1, Category.assoc, reassoc_of% h2, h3, Category.assoc,
      Scheme.residueFieldCongr_fromSpecResidueField]
  have hobj_eq :
      (aV0.app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (Spec.map (CommRingCat.ofHom a) ≫
          U_V0.fromSpecResidueField (genericPoint U_V0)))) =
      (aV0_aff.app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (Spec.map (CommRingCat.ofHom a_aff) ≫
          U_aff.fromSpecResidueField (genericPoint U_aff)))) := by
    have hmap : ((HodgeAtoms.schemeStackMap j).app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (Spec.map (CommRingCat.ofHom a_aff) ≫
          U_aff.fromSpecResidueField (genericPoint U_aff)))) =
        ULift.up (Discrete.mk ((Spec.map (CommRingCat.ofHom a_aff) ≫
          U_aff.fromSpecResidueField (genericPoint U_aff)) ≫ j)) :=
      schemeStackMap_app_obj_point j _
    change _ = (aV0.app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj
      (((HodgeAtoms.schemeStackMap j).app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj _)
    rw [hmap, hpt_eq]
  have hrun : ∀ (β : V.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of Lf))⟩)
      (Rβ : SpaceRep (aH.vcomp q.left)
        (pointTrans V.W.toStack.toSchPseudofunctor (Spec (CommRingCat.of Lf)) β))
      (eβ : yoneda.obj Tgen ≅ Rβ.space),
      IsFinite (yoneda.preimage (eβ.hom ≫ Rβ.toBase)) →
      β = (aV0_aff.app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (Spec.map (CommRingCat.ofHom a_aff) ≫
          U_aff.fromSpecResidueField (genericPoint U_aff)))) →
      ∃ (U1 : Scheme.{u}) (_ : IsIntegral U1) (i1 : U1 ⟶ U_V0) (P : Scheme.{u})
        (h0 : P ⟶ U1)
        (ρ0 : P ⟶ H)
        (aV1 : StackInGroupoids.Hom (schemeStack U1) V.W.toStack),
        IsOpenImmersion i1 ∧ Nonempty U1 ∧
        i1.base (genericPoint U1) = genericPoint U_V0 ∧
        aV1 = (HodgeAtoms.schemeStackMap i1).vcomp aV0 ∧
        LocallyOfFiniteType h0 ∧ QuasiSeparated h0 ∧ QuasiCompact h0 ∧
        IsTwoCartesian (HodgeAtoms.schemeStackMap ρ0)
          (HodgeAtoms.schemeStackMap h0) (aH.vcomp q.left) aV1 := by
    rintro _ Rβ eβ hfinβ rfl
    obtain ⟨R⟩ := atlasCompositeChartPullbackSpreadSpaceRep W V q H aH U_aff aV0_aff
    have hRlft : HoldsViaSome @LocallyOfFiniteType R.toBase :=
      atlasCompositeChartPullbackToBaseLft W V q hq H hHaff aH haH U_aff aV0_aff R
    have hRqs : HoldsViaSome @QuasiSeparated R.toBase :=
      atlasCompositeChartPullbackToBaseQs W V q hq H hHaff aH haH U_aff aV0_aff R
    have hdiag : ∀ (S' : Scheme.{u})
        (x y : StackInGroupoids.Hom (schemeStack S') V.W.toStack),
        (V.W.toStackOver X).str ((x.app (.mk (op S'))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S' ⟶ S')) from ⟨⟨𝟙 S'⟩⟩)) =
          (V.W.toStackOver X).str ((y.app (.mk (op S'))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S' ⟶ S')) from ⟨⟨𝟙 S'⟩⟩)) →
        ∀ RR : SpaceRep x y, IsQuasiCompactHom RR.isomToBase := by
      intro S' x y hstr RR
      have hprop : IsProperHom RR.isomToBase :=
        (closedSubstack_inherits_stack_properties X V).2.1.2 S' x y hstr RR
      exact ((isProperHom_iff RR.isomToBase).mp hprop).2.1.1
    have ha : QuasiCompact ((V.W.toStackOver X).str
        (((aH.vcomp q.left).app (.mk (op H))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (H ⟶ H)) from ⟨⟨𝟙 H⟩⟩))) := by
      have := hHaff
      infer_instance
    have hQC : IsQuasiCompactHom R.toBase :=
      scheme_to_stack_fibre_projection_quasi_compact hdiag (aH.vcomp q.left) aV0_aff ha R
    have hRqc : HoldsViaSome @QuasiCompact R.toBase :=
      holdsViaSome_quasiCompact_of_isAffine hUaff_aff R.toBase R.isAlgebraicSpace hQC
    obtain ⟨U2, hU2, i2, P, h0, ρ0, aV2, R2, e, hi2, hU2ne, hgen2, haV2eq, hfin, hh0, hρ0⟩ :=
      atlasCompositeChartPullbackFiniteSchemeRep W V q H aH U_aff hUaff_int hUaff_ne aV0_aff R
        hRlft hRqs hRqc Lf a_aff Rβ Tgen eβ hfinβ
    have haV2_comp : aV2 = (HodgeAtoms.schemeStackMap (i2 ≫ j)).vcomp aV0 := by
      rw [haV2eq, schemeStackMap_comp_eq i2 j]
      have hvassoc : ∀ {A B C D : SchPseudofunctor.{u}}
          (f : A.StrongTrans B) (g : B.StrongTrans C) (h : C.StrongTrans D),
          f.vcomp (g.vcomp h) = (f.vcomp g).vcomp h := by
        clear * -
        intro A B C D f g h
        dsimp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
          Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax,
          Oplax.OplaxTrans.vcomp, Pseudofunctor.StrongTrans.toOplax]
        congr 1
        funext a b k
        apply Iso.ext
        apply Cat.Hom₂.ext
        ext x
        dsimp only [Oplax.StrongTrans.toOplax, Iso.trans, Iso.symm,
          Bicategory.whiskerRightIso, Bicategory.whiskerLeftIso,
          Bicategory.whiskerLeft, Bicategory.whiskerRight, Bicategory.associator,
          Bicategory.homCategory, Cat.bicategory, Cat.Hom.isoMk, Cat.Hom.instCategory,
          Functor.associator, Functor.whiskerLeft, Functor.whiskerRight,
          Cat.Hom.comp_toFunctor, Functor.comp_obj, Functor.comp_map,
          NatTrans.vcomp, CategoryStruct.comp]
        simp [Category.assoc]
      exact hvassoc (HodgeAtoms.schemeStackMap i2) (HodgeAtoms.schemeStackMap j) aV0
    have : IsOpenImmersion i2 := hi2
    have hcart : IsTwoCartesian (HodgeAtoms.schemeStackMap ρ0)
        (HodgeAtoms.schemeStackMap h0) (aH.vcomp q.left) aV2 :=
      atlasCompositeChartPullbackCartesianOfRep W V q H aH U2 aV2 R2 P h0 ρ0 e hh0 hρ0
    refine ⟨U2, hU2, i2 ≫ j, P, h0, ρ0, aV2, inferInstance, hU2ne, ?_, haV2_comp,
      ?lft, ?qs, ?qc, hcart⟩
    · simp [hgen2, hgen_aff]
    · have : IsFinite h0 := hfin
      infer_instance
    · have : IsFinite h0 := hfin
      infer_instance
    · have : IsFinite h0 := hfin
      infer_instance
  exact hrun _ Rgen egen hfinGen hobj_eq

end HodgeAtoms.Stack
