module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.AffineScheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.def.stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.comp_scheme_map
import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.exists_open_isFinite_preimage_of_isFinite_generic_fibre
import HodgeAtoms.Nodes.def.stack_layer.separated_space_hom.rel_closed_immersion
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.atlas_common_refinement.etale_atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.pointTrans_schemeStackMap_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.space_rep_of_modification
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_finite_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.exists_finite_neighborhood_preimage_finite
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.isFinite_restrict_of_locallyQuasiFinite_of_genericFiber_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Restrict
import StacksFrontier.AlgebraicGeometry.GenericFlatness.Morphism

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- After a further affine open shrink of the chart around its generic point (composed
back to the original chart U1), the representing algebraic space of the composite
pullback becomes separated and remains finite on some étale presentation. The finite
scheme representative of the generic fibre is essential for separatedness:
HoldsViaSome IsFinite alone is not enough (affine line with doubled origin). Step of
`atlas_composite_chart_pullback_finite_after_shrink`. -/
@[blueprint "isSeparatedHom_after_shrink_of_finite_generic_scheme_rep"]
theorem isSeparatedHom_after_shrink_of_finite_generic_scheme_rep {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (H : Scheme.{u})
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (U1 : Scheme.{u}) (hU1 : IsIntegral U1)
    (aV1 : StackInGroupoids.Hom (schemeStack U1) V.W.toStack)
    (U2 : Scheme.{u}) (_hU2 : IsIntegral U2) (_hU2aff : IsAffine U2)
    (_hU2ne : Nonempty U2)
    (i2 : U2 ⟶ U1) (_hi2 : IsOpenImmersion i2)
    (_hgen2 : i2.base (genericPoint U2) = genericPoint U1)
    (aV2 : StackInGroupoids.Hom (schemeStack U2) V.W.toStack)
    (_haV2 : aV2 = (HodgeAtoms.schemeStackMap i2).vcomp aV1)
    (R2 : SpaceRep (aH.vcomp q.left) aV2)
    (_hFin : HoldsViaSome @IsFinite R2.toBase)
    (Lf : Type u) [Field Lf]
    (a1 : U1.residueField (genericPoint U1) →+* Lf)
    (R1 : SpaceRep (aH.vcomp q.left)
      (pointTrans V.W.toStack.toSchPseudofunctor (Spec (CommRingCat.of Lf))
        ((aV1.app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj
          (ULift.up (Discrete.mk
            (Spec.map (CommRingCat.ofHom a1) ≫
              U1.fromSpecResidueField (genericPoint U1)))))))
    (T1 : Scheme.{u}) (e1 : yoneda.obj T1 ≅ R1.space)
    (_hfin1 : IsFinite (yoneda.preimage (e1.hom ≫ R1.toBase))) :
    ∃ (U3 : Scheme.{u}) (_ : IsIntegral U3) (_ : IsAffine U3) (i3 : U3 ⟶ U2)
      (i31 : U3 ⟶ U1)
      (aV3 : StackInGroupoids.Hom (schemeStack U3) V.W.toStack)
      (R3 : SpaceRep (aH.vcomp q.left) aV3),
      IsOpenImmersion i3 ∧ IsOpenImmersion i31 ∧ i31 = i3 ≫ i2 ∧ Nonempty U3 ∧
      i31.base (genericPoint U3) = genericPoint U1 ∧
      aV3 = (HodgeAtoms.schemeStackMap i31).vcomp aV1 ∧
      IsSeparatedHom R3.toBase ∧
      HoldsViaSome @IsFinite R3.toBase := by
  classical
  -- Pullback of an etale presentation along a base change of the representation,
  -- with the two component equations of the pulled-back atlas.
  have helper : ∀ {F G : SchPseudofunctor.{u}} {ν : F.StrongTrans G} {T U2 : Scheme.{u}}
      {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep ν t)
      (π : EtalePresentation R.space) (i2 : U2 ⟶ T)
      (Rc : SpaceRep ν ((HodgeAtoms.schemeStackMap i2).vcomp t))
      (e : Rc.space ≅ pullback R.toBase (yoneda.map i2))
      (he : e.hom ≫ pullback.snd R.toBase (yoneda.map i2) = Rc.toBase),
      ∃ (π2 : EtalePresentation Rc.space)
        (eU : π2.U ≅ pullback (yoneda.preimage (π.a ≫ R.toBase)) i2),
        π2.a ≫ Rc.toBase =
          yoneda.map (eU.hom ≫
            pullback.snd (yoneda.preimage (π.a ≫ R.toBase)) i2) ∧
        π2.a ≫ e.hom ≫ pullback.fst R.toBase (yoneda.map i2) =
          yoneda.map (eU.hom ≫ pullback.fst (yoneda.preimage (π.a ≫ R.toBase)) i2) ≫ π.a ∧
        π2.a ≫ e.hom ≫ pullback.snd R.toBase (yoneda.map i2) =
          yoneda.map (eU.hom ≫ pullback.snd (yoneda.preimage (π.a ≫ R.toBase)) i2) := by
    intro F G ν T U2 t R π i2 Rc e he
    set f : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase) with hfdef
    have hf : π.a ≫ R.toBase = yoneda.map f := (yoneda.map_preimage _).symm
    set a_lift : yoneda.obj (pullback f i2) ⟶ pullback R.toBase (yoneda.map i2) :=
      pullback.lift (yoneda.map (pullback.fst f i2) ≫ π.a) (yoneda.map (pullback.snd f i2)) (by
        rw [Category.assoc, hf, ← yoneda.map_comp, ← yoneda.map_comp, pullback.condition]) with ha_lift
    have hsch : IsPullback (yoneda.map (pullback.fst f i2)) (yoneda.map (pullback.snd f i2))
        (yoneda.map f) (yoneda.map i2) := (IsPullback.of_hasPullback f i2).map yoneda
    have hw : yoneda.map (pullback.fst f i2) ≫ π.a =
        a_lift ≫ pullback.fst R.toBase (yoneda.map i2) := (pullback.lift_fst _ _ _).symm
    have hcompat : ∀ (s : PullbackCone π.a (pullback.fst R.toBase (yoneda.map i2))),
        s.fst ≫ yoneda.map f =
          (s.snd ≫ pullback.snd R.toBase (yoneda.map i2)) ≫ yoneda.map i2 := by
      intro s
      calc s.fst ≫ yoneda.map f = s.fst ≫ (π.a ≫ R.toBase) := by rw [← hf]
        _ = (s.snd ≫ pullback.fst R.toBase (yoneda.map i2)) ≫ R.toBase := by
          rw [← Category.assoc, s.condition]
        _ = (s.snd ≫ pullback.snd R.toBase (yoneda.map i2)) ≫ yoneda.map i2 := by
          rw [Category.assoc, pullback.condition, ← Category.assoc]
    have hsq : IsPullback (yoneda.map (pullback.fst f i2)) a_lift π.a
        (pullback.fst R.toBase (yoneda.map i2)) := by
      refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
        (fun s => hsch.lift s.fst (s.snd ≫ pullback.snd R.toBase (yoneda.map i2)) (hcompat s))
        (fun s => hsch.lift_fst _ _ _) (fun s => by
          apply pullback.hom_ext
          · calc ((hsch.lift s.fst (s.snd ≫ pullback.snd R.toBase (yoneda.map i2)) (hcompat s) ≫
                  a_lift) ≫ pullback.fst R.toBase (yoneda.map i2))
                = s.fst ≫ π.a := by
                  rw [Category.assoc, ← hw, ← Category.assoc, hsch.lift_fst]
              _ = s.snd ≫ pullback.fst R.toBase (yoneda.map i2) := s.condition
          · calc ((hsch.lift s.fst (s.snd ≫ pullback.snd R.toBase (yoneda.map i2)) (hcompat s) ≫
                  a_lift) ≫ pullback.snd R.toBase (yoneda.map i2))
                = s.snd ≫ pullback.snd R.toBase (yoneda.map i2) := by
                  rw [Category.assoc, ha_lift, pullback.lift_snd, hsch.lift_snd]) ?_⟩⟩
      intro s m hm1 hm2
      apply hsch.hom_ext
      · rw [hm1, hsch.lift_fst]
      · calc m ≫ yoneda.map (pullback.snd f i2)
            = m ≫ a_lift ≫ pullback.snd R.toBase (yoneda.map i2) := by
              rw [← Category.assoc, ha_lift, Category.assoc, pullback.lift_snd]
          _ = s.snd ≫ pullback.snd R.toBase (yoneda.map i2) := by
              rw [← Category.assoc, hm2]
          _ = hsch.lift s.fst (s.snd ≫ pullback.snd R.toBase (yoneda.map i2)) (hcompat s) ≫
              yoneda.map (pullback.snd f i2) := (hsch.lift_snd _ _ _).symm
    have hatlas : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas a_lift :=
      etaleAtlas_baseChange hsq π.isEtaleAtlas
    refine ⟨⟨pullback f i2, a_lift ≫ e.inv, hatlas.comp_iso e.symm⟩, Iso.refl _, ?_, ?_, ?_⟩
    · have hesnd : e.inv ≫ Rc.toBase = pullback.snd R.toBase (yoneda.map i2) := by
        rw [← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      change (a_lift ≫ e.inv) ≫ Rc.toBase = _
      simp only [Iso.refl_hom, Category.id_comp]
      rw [Category.assoc, hesnd, ha_lift, pullback.lift_snd]
    · simp only [Iso.refl_hom, Category.id_comp]
      calc (a_lift ≫ e.inv) ≫ e.hom ≫ pullback.fst R.toBase (yoneda.map i2)
          = a_lift ≫ pullback.fst R.toBase (yoneda.map i2) := by
            rw [← Category.assoc (a_lift ≫ e.inv) e.hom (pullback.fst R.toBase (yoneda.map i2)),
              Category.assoc a_lift e.inv e.hom, Iso.inv_hom_id, Category.comp_id]
        _ = yoneda.map (pullback.fst f i2) ≫ π.a := pullback.lift_fst _ _ _
    · simp only [Iso.refl_hom, Category.id_comp]
      calc (a_lift ≫ e.inv) ≫ e.hom ≫ pullback.snd R.toBase (yoneda.map i2)
          = a_lift ≫ pullback.snd R.toBase (yoneda.map i2) := by
            rw [← Category.assoc (a_lift ≫ e.inv) e.hom (pullback.snd R.toBase (yoneda.map i2)),
              Category.assoc a_lift e.inv e.hom, Iso.inv_hom_id, Category.comp_id]
        _ = yoneda.map (pullback.snd f i2) := pullback.lift_snd _ _ _
  -- The finite presentation of R2 and its relation scheme.
  obtain ⟨π, hπfin⟩ := (holdsViaSome_iff_exists R2.toBase).mp _hFin
  set f : π.U ⟶ U2 := yoneda.preimage (π.a ≫ R2.toBase) with hfdef
  have hf : π.a ≫ R2.toBase = yoneda.map f := (yoneda.map_preimage _).symm
  haveI : IsFinite f := hπfin
  haveI : IsIntegral U2 := _hU2
  haveI : Nonempty U2 := _hU2ne
  haveI : IsOpenImmersion i2 := _hi2
  set hrep := π.isEtaleAtlas.relativelyRepresentable with hrepdef
  set Rel : Scheme.{u} := hrep.pullback π.a with hReldef
  set p1 : Rel ⟶ π.U := hrep.fst' π.a with hp1def
  set p2 : Rel ⟶ π.U := hrep.snd π.a with hp2def
  have hpcond : p1 ≫ f = p2 ≫ f := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_comp, ← hf, ← Category.assoc, ← Category.assoc,
      (hrep.isPullback' π.a).w]
  haveI : Etale p2 := π.isEtaleAtlas.etale_snd π.a
  set ψ : Rel ⟶ pullback f f := pullback.lift p1 p2 hpcond with hψdef
  have hψ1 : ψ ≫ pullback.fst f f = p1 := pullback.lift_fst _ _ _
  have hψ2 : ψ ≫ pullback.snd f f = p2 := pullback.lift_snd _ _ _
  set gRel : Rel ⟶ U2 := p2 ≫ f with hgReldef
  have hgRelψ : gRel = ψ ≫ pullback.fst f f ≫ f := by
    rw [← Category.assoc, hψ1]; exact hpcond.symm
  have hψmono : Mono ψ := by
    refine ⟨fun {Z} a b h => ?_⟩
    apply hrep.hom_ext'
    · show a ≫ p1 = b ≫ p1
      rw [← hψ1, ← Category.assoc, ← Category.assoc, h]
    · show a ≫ p2 = b ≫ p2
      rw [← hψ2, ← Category.assoc, ← Category.assoc, h]
  haveI := hψmono
  haveI : IsSeparated ψ := IsSeparated.isSeparated_of_mono ψ
  haveI : QuasiSeparated gRel :=
    hgRelψ ▸ inferInstanceAs (QuasiSeparated (ψ ≫ pullback.fst f f ≫ f))
  have : IsSeparated gRel :=
    hgRelψ ▸ inferInstanceAs (IsSeparated (ψ ≫ pullback.fst f f ≫ f))
  haveI : LocallyOfFiniteType gRel := inferInstance
  -- The generic fibre of `gRel` is finite, from the finite scheme representative
  -- of the generic fibre over `Lf`.
  have hgfRel : IsFinite (pullback.snd gRel (U2.fromSpecResidueField (genericPoint U2))) := by
    set η2 := genericPoint U2 with hη2def
    haveI : IsIso (i2.residueFieldMap η2) := inferInstance
    have hgen' : i2 η2 = genericPoint U1 := _hgen2
    set eRes : U2.residueField η2 ≅ U1.residueField (genericPoint U1) :=
      (asIso (i2.residueFieldMap η2)).symm.trans (eqToIso (congrArg U1.residueField hgen'))
      with heResdef
    set a2 : U2.residueField η2 →+* Lf := a1.comp eRes.hom.hom with ha2def
    set m2 : Spec (CommRingCat.of Lf) ⟶ U2 :=
      Spec.map (CommRingCat.ofHom a2) ≫ U2.fromSpecResidueField η2 with hm2def
    have hm2i2 : m2 ≫ i2 =
        Spec.map (CommRingCat.ofHom a1) ≫ U1.fromSpecResidueField (genericPoint U1) := by
      have hres2 : (i2.residueFieldMap η2) ≫ eRes.hom =
          eqToHom (congrArg U1.residueField hgen') := by
        rw [heResdef, Iso.trans_hom, Iso.symm_hom, ← Category.assoc]
        show ((asIso (i2.residueFieldMap η2)).hom ≫
          (asIso (i2.residueFieldMap η2)).inv) ≫ (eqToIso _).hom = _
        rw [Iso.hom_inv_id, Category.id_comp]
        rfl
      have hcomp : (i2.residueFieldMap η2) ≫ CommRingCat.ofHom a2 =
          eqToHom (congrArg U1.residueField hgen') ≫ CommRingCat.ofHom a1 := by
        have hof : CommRingCat.ofHom a2 = eRes.hom ≫ CommRingCat.ofHom a1 := by
          apply ConcreteCategory.hom_ext
          intro x
          rfl
        calc (i2.residueFieldMap η2) ≫ CommRingCat.ofHom a2
            = (i2.residueFieldMap η2) ≫ (eRes.hom ≫ CommRingCat.ofHom a1) :=
              congrArg ((i2.residueFieldMap η2) ≫ ·) hof
          _ = eqToHom (congrArg U1.residueField hgen') ≫ CommRingCat.ofHom a1 :=
              (Category.assoc _ _ _).symm.trans (congrArg (· ≫ CommRingCat.ofHom a1) hres2)
      have hfrom : Spec.map (eqToHom (congrArg U1.residueField hgen')) ≫
          U1.fromSpecResidueField (i2 η2) = U1.fromSpecResidueField (genericPoint U1) := by
        rw [Spec.map_eqToHom]
        apply eq_of_heq
        exact (eqToHom_comp_heq _ _).trans (by exact hgen' ▸ HEq.rfl)
      have e1 : m2 ≫ i2 = Spec.map (CommRingCat.ofHom a2) ≫ Spec.map (i2.residueFieldMap η2) ≫
          U1.fromSpecResidueField (i2 η2) := by
        rw [hm2def, Category.assoc,
          Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField i2 η2]
      rw [e1, ← Category.assoc, ← Spec.map_comp]
      erw [congrArg Spec.map hcomp]
      erw [Spec.map_comp]
      rw [Category.assoc]
      erw [hfrom]
      rfl
    obtain ⟨Rc2, eRc2, heRc2⟩ := spaceRep_comp_schemeStackMap (aH.vcomp q.left) aV2 R2 m2
    obtain ⟨πLf, eLfU, hprojLf, hfstLf, hsndLf⟩ := helper R2 π m2 Rc2 eRc2 heRc2
    obtain ⟨mPt⟩ := pointTrans_schemeStackMap_modification U1 (Spec (CommRingCat.of Lf))
      (Spec.map (CommRingCat.ofHom a1) ≫ U1.fromSpecResidueField (genericPoint U1)) aV1
    have mPt' : Pseudofunctor.StrongTrans.Modification
        (pointTrans V.W.toStack.toSchPseudofunctor (Spec (CommRingCat.of Lf))
          ((aV1.app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj
            (ULift.up (Discrete.mk
              (Spec.map (CommRingCat.ofHom a1) ≫ U1.fromSpecResidueField (genericPoint U1))))))
        (((HodgeAtoms.schemeStackMap m2).vcomp (HodgeAtoms.schemeStackMap i2)).vcomp aV1) := by
      rw [← schemeStackMap_comp_eq m2 i2, hm2i2]
      exact mPt
    have mchain : Pseudofunctor.StrongTrans.Modification
        (pointTrans V.W.toStack.toSchPseudofunctor (Spec (CommRingCat.of Lf))
          ((aV1.app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj
            (ULift.up (Discrete.mk
              (Spec.map (CommRingCat.ofHom a1) ≫ U1.fromSpecResidueField (genericPoint U1))))))
        ((HodgeAtoms.schemeStackMap m2).vcomp aV2) := by
      rw [_haV2]
      exact mPt'.vcomp (Pseudofunctor.StrongTrans.associator _ _ _).hom.as
    obtain ⟨RA, eiA, htbA⟩ := spaceRep_of_modification (fun T => V.W.toStack.isGroupoid T)
      mchain Rc2
    obtain ⟨esp, hesp⟩ := space_representation_iso_over_base RA R1
    set g1f : T1 ⟶ Spec (CommRingCat.of Lf) := yoneda.preimage (e1.hom ≫ R1.toBase) with hg1fdef
    haveI : IsFinite g1f := _hfin1
    set a1pf : yoneda.obj πLf.U ⟶ R1.space := (πLf.a ≫ eiA.inv) ≫ esp.hom with ha1pf
    set α : πLf.U ⟶ T1 := yoneda.preimage (a1pf ≫ e1.inv) with hαdef
    have hα : yoneda.map α = a1pf ≫ e1.inv := yoneda.map_preimage _
    have hg1f : yoneda.map g1f = e1.hom ≫ R1.toBase := yoneda.map_preimage _
    have hαfin : α ≫ g1f = eLfU.hom ≫ pullback.snd f m2 := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, hα, hg1f]
      calc (a1pf ≫ e1.inv) ≫ (e1.hom ≫ R1.toBase)
          = ((a1pf ≫ e1.inv) ≫ e1.hom) ≫ R1.toBase := (Category.assoc _ _ _).symm
        _ = (a1pf ≫ (e1.inv ≫ e1.hom)) ≫ R1.toBase :=
            congrArg (· ≫ R1.toBase) (Category.assoc _ _ _)
        _ = a1pf ≫ R1.toBase := by rw [Iso.inv_hom_id, Category.comp_id]
        _ = ((πLf.a ≫ eiA.inv) ≫ esp.hom) ≫ R1.toBase := by rw [ha1pf]
        _ = (πLf.a ≫ eiA.inv) ≫ (esp.hom ≫ R1.toBase) := Category.assoc _ _ _
        _ = (πLf.a ≫ eiA.inv) ≫ RA.toBase :=
            congrArg (fun k => (πLf.a ≫ eiA.inv) ≫ k) hesp
        _ = (πLf.a ≫ eiA.inv) ≫ (eiA.hom ≫ Rc2.toBase) :=
            congrArg (fun k => (πLf.a ≫ eiA.inv) ≫ k) htbA
        _ = ((πLf.a ≫ eiA.inv) ≫ eiA.hom) ≫ Rc2.toBase := (Category.assoc _ _ _).symm
        _ = (πLf.a ≫ (eiA.inv ≫ eiA.hom)) ≫ Rc2.toBase :=
            congrArg (· ≫ Rc2.toBase) (Category.assoc _ _ _)
        _ = πLf.a ≫ Rc2.toBase := by rw [Iso.inv_hom_id, Category.comp_id]
        _ = yoneda.map (eLfU.hom ≫ pullback.snd f m2) := hprojLf
    haveI : IsFinite (α ≫ g1f) := by rw [hαfin]; infer_instance
    haveI : IsFinite α := IsFinite.of_comp α g1f
    -- The relation scheme of the pulled-back presentation, identified with the
    -- fibre square of `α`.
    set hrepLf := πLf.isEtaleAtlas.relativelyRepresentable with hrepLfdef
    set RelLf : Scheme.{u} := hrepLf.pullback πLf.a with hRelLfdef
    set q1 : RelLf ⟶ πLf.U := hrepLf.fst' πLf.a with hq1def
    set q2 : RelLf ⟶ πLf.U := hrepLf.snd πLf.a with hq2def
    have hqcond : q1 ≫ α = q2 ≫ α := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, yoneda.map_comp, hα, ha1pf, ← Category.assoc, ← Category.assoc,
        ← Category.assoc, (hrepLf.isPullback' πLf.a).w, Category.assoc, Category.assoc,
        Category.assoc]
      simp only [hq2def, Category.assoc]
    set δα : RelLf ⟶ pullback α α := pullback.lift q1 q2 hqcond with hδαdef
    have hδα1 : δα ≫ pullback.fst α α = q1 := pullback.lift_fst _ _ _
    have hδα2 : δα ≫ pullback.snd α α = q2 := pullback.lift_snd _ _ _
    have hinvα : yoneda.map α ≫ e1.hom ≫ esp.inv ≫ eiA.hom = πLf.a := by
      simp only [hα, ha1pf, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
        Iso.inv_hom_id, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    set δinv : pullback α α ⟶ RelLf := hrepLf.lift' (pullback.fst α α) (pullback.snd α α) (by
      calc yoneda.map (pullback.fst α α) ≫ πLf.a
          = yoneda.map (pullback.fst α α) ≫ yoneda.map α ≫ e1.hom ≫ esp.inv ≫ eiA.hom := by
            rw [← hinvα]
        _ = yoneda.map (pullback.snd α α) ≫ πLf.a := by
            rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← yoneda.map_comp,
              pullback.condition, yoneda.map_comp, Category.assoc, Category.assoc,
              Category.assoc, hinvα]) with hδinvdef
    have hδinv1 : δinv ≫ q1 = pullback.fst α α := hrepLf.lift'_fst _ _ _
    have hδinv2 : δinv ≫ q2 = pullback.snd α α := hrepLf.lift'_snd _ _ _
    have hδαinv : δα ≫ δinv = 𝟙 RelLf := by
      apply hrepLf.hom_ext'
      · show (δα ≫ δinv) ≫ q1 = (𝟙 RelLf) ≫ q1
        rw [Category.assoc, hδinv1, hδα1, Category.id_comp]
      · show (δα ≫ δinv) ≫ q2 = (𝟙 RelLf) ≫ q2
        rw [Category.assoc, hδinv2, hδα2, Category.id_comp]
    have hδinvα : δinv ≫ δα = 𝟙 (pullback α α) := by
      apply pullback.hom_ext
      · rw [Category.assoc, hδα1, hδinv1, Category.id_comp]
      · rw [Category.assoc, hδα2, hδinv2, Category.id_comp]
    set eRel : RelLf ≅ pullback α α := ⟨δα, δinv, hδαinv, hδinvα⟩ with heReldef
    haveI : IsIso δα := ⟨δinv, hδαinv, hδinvα⟩
    have hRelLfFin : IsFinite (q2 ≫ α ≫ g1f) := by
      have heq : q2 ≫ α ≫ g1f = δα ≫ pullback.snd α α ≫ α ≫ g1f := by
        rw [← Category.assoc, ← Category.assoc, hδα2, Category.assoc]
      rw [heq]
      infer_instance
    -- Identify RelLf with the base change of Rel along m2.
    set PB : Scheme.{u} := pullback gRel m2 with hPBdef
    set fstPB : PB ⟶ Rel := pullback.fst gRel m2 with hfstPBdef
    set sndPB : PB ⟶ Spec (CommRingCat.of Lf) := pullback.snd gRel m2 with hsndPBdef
    have hPBcond : fstPB ≫ gRel = sndPB ≫ m2 := pullback.condition
    have ht1 : yoneda.map (q1 ≫ eLfU.hom ≫ pullback.fst f m2) ≫ π.a =
        yoneda.map q1 ≫ πLf.a ≫ eRc2.hom ≫ pullback.fst R2.toBase (yoneda.map m2) := by
      calc yoneda.map (q1 ≫ eLfU.hom ≫ pullback.fst f m2) ≫ π.a
          = yoneda.map q1 ≫ yoneda.map (eLfU.hom ≫ pullback.fst f m2) ≫ π.a := by
            rw [yoneda.map_comp q1 (eLfU.hom ≫ pullback.fst f m2), Category.assoc]
        _ = yoneda.map q1 ≫ πLf.a ≫ eRc2.hom ≫ pullback.fst R2.toBase (yoneda.map m2) := by
            rw [← hfstLf]
    have ht2 : yoneda.map (q2 ≫ eLfU.hom ≫ pullback.fst f m2) ≫ π.a =
        yoneda.map q2 ≫ πLf.a ≫ eRc2.hom ≫ pullback.fst R2.toBase (yoneda.map m2) := by
      calc yoneda.map (q2 ≫ eLfU.hom ≫ pullback.fst f m2) ≫ π.a
          = yoneda.map q2 ≫ yoneda.map (eLfU.hom ≫ pullback.fst f m2) ≫ π.a := by
            rw [yoneda.map_comp q2 (eLfU.hom ≫ pullback.fst f m2), Category.assoc]
        _ = yoneda.map q2 ≫ πLf.a ≫ eRc2.hom ≫ pullback.fst R2.toBase (yoneda.map m2) := by
            rw [← hfstLf]
    set δRel : RelLf ⟶ Rel := hrep.lift' (q1 ≫ eLfU.hom ≫ pullback.fst f m2)
      (q2 ≫ eLfU.hom ≫ pullback.fst f m2) (by
        rw [ht1, ht2, ← Category.assoc, ← Category.assoc,
          (hrepLf.isPullback' πLf.a).w, Category.assoc, Category.assoc]) with hδReldef
    have hδRel1 : δRel ≫ p1 = q1 ≫ eLfU.hom ≫ pullback.fst f m2 := hrep.lift'_fst _ _ _
    have hδRel2 : δRel ≫ p2 = q2 ≫ eLfU.hom ≫ pullback.fst f m2 := hrep.lift'_snd _ _ _
    have hδRelcond : δRel ≫ gRel = (q2 ≫ α ≫ g1f) ≫ m2 := by
      calc δRel ≫ gRel = δRel ≫ p2 ≫ f := by rw [hgReldef]
        _ = q2 ≫ eLfU.hom ≫ pullback.fst f m2 ≫ f :=
            (Category.assoc δRel p2 f).symm.trans
              ((congrArg (· ≫ f) hδRel2).trans
                ((Category.assoc q2 (eLfU.hom ≫ pullback.fst f m2) f).trans
                  (congrArg (q2 ≫ ·) (Category.assoc eLfU.hom (pullback.fst f m2) f))))
        _ = q2 ≫ eLfU.hom ≫ pullback.snd f m2 ≫ m2 :=
            congrArg (fun k => q2 ≫ eLfU.hom ≫ k) pullback.condition
        _ = (q2 ≫ α ≫ g1f) ≫ m2 := by
            rw [hαfin, Category.assoc q2 (eLfU.hom ≫ pullback.snd f m2) m2,
              Category.assoc eLfU.hom (pullback.snd f m2) m2]
    set δPB : RelLf ⟶ PB := pullback.lift δRel (q2 ≫ α ≫ g1f) hδRelcond with hδPBdef
    have hδPB1 : δPB ≫ fstPB = δRel := pullback.lift_fst _ _ _
    have hδPB2 : δPB ≫ sndPB = q2 ≫ α ≫ g1f := pullback.lift_snd _ _ _
    set lift1 : PB ⟶ pullback f m2 := pullback.lift (fstPB ≫ p1) sndPB (by
      calc (fstPB ≫ p1) ≫ f = fstPB ≫ gRel := by rw [hgReldef, Category.assoc, hpcond]
        _ = sndPB ≫ m2 := hPBcond) with hlift1def
    set lift2 : PB ⟶ pullback f m2 := pullback.lift (fstPB ≫ p2) sndPB (by
      calc (fstPB ≫ p2) ≫ f = fstPB ≫ gRel := by rw [hgReldef, Category.assoc]
        _ = sndPB ≫ m2 := hPBcond) with hlift2def
    have hlift1fst : lift1 ≫ pullback.fst f m2 = fstPB ≫ p1 := pullback.lift_fst _ _ _
    have hlift1snd : lift1 ≫ pullback.snd f m2 = sndPB := pullback.lift_snd _ _ _
    have hlift2fst : lift2 ≫ pullback.fst f m2 = fstPB ≫ p2 := pullback.lift_fst _ _ _
    have hlift2snd : lift2 ≫ pullback.snd f m2 = sndPB := pullback.lift_snd _ _ _
    set u1 : PB ⟶ πLf.U := lift1 ≫ eLfU.inv with hu1def
    set u2 : PB ⟶ πLf.U := lift2 ≫ eLfU.inv with hu2def
    have hinv1 : yoneda.map eLfU.inv ≫ (yoneda.map (eLfU.hom ≫ pullback.fst f m2) ≫ π.a) =
        yoneda.map (pullback.fst f m2) ≫ π.a := by
      rw [← Category.assoc, ← yoneda.map_comp,
        ← Category.assoc eLfU.inv eLfU.hom (pullback.fst f m2), Iso.inv_hom_id,
        Category.id_comp]
    have hinv2 : yoneda.map eLfU.inv ≫ yoneda.map (eLfU.hom ≫ pullback.snd f m2) =
        yoneda.map (pullback.snd f m2) := by
      rw [← yoneda.map_comp,
        ← Category.assoc eLfU.inv eLfU.hom (pullback.snd f m2), Iso.inv_hom_id,
        Category.id_comp]
    have hu1fst : yoneda.map u1 ≫ πLf.a ≫ eRc2.hom ≫ pullback.fst R2.toBase (yoneda.map m2) =
        yoneda.map (fstPB ≫ p1) ≫ π.a := by
      calc yoneda.map u1 ≫ πLf.a ≫ eRc2.hom ≫ pullback.fst R2.toBase (yoneda.map m2)
          = yoneda.map lift1 ≫ (yoneda.map eLfU.inv ≫
              (yoneda.map (eLfU.hom ≫ pullback.fst f m2) ≫ π.a)) := by
            rw [hu1def, yoneda.map_comp, hfstLf,
              Category.assoc (yoneda.map lift1) (yoneda.map eLfU.inv)
                (yoneda.map (eLfU.hom ≫ pullback.fst f m2) ≫ π.a)]
        _ = yoneda.map lift1 ≫ yoneda.map (pullback.fst f m2) ≫ π.a :=
            congrArg (fun k => yoneda.map lift1 ≫ k) hinv1
        _ = yoneda.map (fstPB ≫ p1) ≫ π.a := by
            rw [← Category.assoc, ← yoneda.map_comp, hlift1fst]
    have hu1snd : yoneda.map u1 ≫ πLf.a ≫ eRc2.hom ≫ pullback.snd R2.toBase (yoneda.map m2) =
        yoneda.map sndPB := by
      calc yoneda.map u1 ≫ πLf.a ≫ eRc2.hom ≫ pullback.snd R2.toBase (yoneda.map m2)
          = yoneda.map lift1 ≫ (yoneda.map eLfU.inv ≫
              yoneda.map (eLfU.hom ≫ pullback.snd f m2)) := by
            rw [hu1def, yoneda.map_comp, hsndLf,
              Category.assoc (yoneda.map lift1) (yoneda.map eLfU.inv)
                (yoneda.map (eLfU.hom ≫ pullback.snd f m2))]
        _ = yoneda.map lift1 ≫ yoneda.map (pullback.snd f m2) :=
            congrArg (fun k => yoneda.map lift1 ≫ k) hinv2
        _ = yoneda.map sndPB := by
            rw [← yoneda.map_comp, hlift1snd]
    have hu2fst : yoneda.map u2 ≫ πLf.a ≫ eRc2.hom ≫ pullback.fst R2.toBase (yoneda.map m2) =
        yoneda.map (fstPB ≫ p2) ≫ π.a := by
      calc yoneda.map u2 ≫ πLf.a ≫ eRc2.hom ≫ pullback.fst R2.toBase (yoneda.map m2)
          = yoneda.map lift2 ≫ (yoneda.map eLfU.inv ≫
              (yoneda.map (eLfU.hom ≫ pullback.fst f m2) ≫ π.a)) := by
            rw [hu2def, yoneda.map_comp, hfstLf,
              Category.assoc (yoneda.map lift2) (yoneda.map eLfU.inv)
                (yoneda.map (eLfU.hom ≫ pullback.fst f m2) ≫ π.a)]
        _ = yoneda.map lift2 ≫ yoneda.map (pullback.fst f m2) ≫ π.a :=
            congrArg (fun k => yoneda.map lift2 ≫ k) hinv1
        _ = yoneda.map (fstPB ≫ p2) ≫ π.a := by
            rw [← Category.assoc, ← yoneda.map_comp, hlift2fst]
    have hu2snd : yoneda.map u2 ≫ πLf.a ≫ eRc2.hom ≫ pullback.snd R2.toBase (yoneda.map m2) =
        yoneda.map sndPB := by
      calc yoneda.map u2 ≫ πLf.a ≫ eRc2.hom ≫ pullback.snd R2.toBase (yoneda.map m2)
          = yoneda.map lift2 ≫ (yoneda.map eLfU.inv ≫
              yoneda.map (eLfU.hom ≫ pullback.snd f m2)) := by
            rw [hu2def, yoneda.map_comp, hsndLf,
              Category.assoc (yoneda.map lift2) (yoneda.map eLfU.inv)
                (yoneda.map (eLfU.hom ≫ pullback.snd f m2))]
        _ = yoneda.map lift2 ≫ yoneda.map (pullback.snd f m2) :=
            congrArg (fun k => yoneda.map lift2 ≫ k) hinv2
        _ = yoneda.map sndPB := by
            rw [← yoneda.map_comp, hlift2snd]
    have hδinvPBcond : yoneda.map u1 ≫ πLf.a = yoneda.map u2 ≫ πLf.a := by
      apply (cancel_mono eRc2.hom).mp
      apply pullback.hom_ext
      · rw [Category.assoc (yoneda.map u1 ≫ πLf.a) eRc2.hom
            (pullback.fst R2.toBase (yoneda.map m2)),
          Category.assoc (yoneda.map u1) πLf.a (eRc2.hom ≫ pullback.fst R2.toBase (yoneda.map m2)),
          Category.assoc (yoneda.map u2 ≫ πLf.a) eRc2.hom
            (pullback.fst R2.toBase (yoneda.map m2)),
          Category.assoc (yoneda.map u2) πLf.a (eRc2.hom ≫ pullback.fst R2.toBase (yoneda.map m2)),
          hu1fst, hu2fst, yoneda.map_comp, yoneda.map_comp,
          Category.assoc, Category.assoc, (hrep.isPullback' π.a).w]
      · rw [Category.assoc (yoneda.map u1 ≫ πLf.a) eRc2.hom
            (pullback.snd R2.toBase (yoneda.map m2)),
          Category.assoc (yoneda.map u1) πLf.a (eRc2.hom ≫ pullback.snd R2.toBase (yoneda.map m2)),
          Category.assoc (yoneda.map u2 ≫ πLf.a) eRc2.hom
            (pullback.snd R2.toBase (yoneda.map m2)),
          Category.assoc (yoneda.map u2) πLf.a (eRc2.hom ≫ pullback.snd R2.toBase (yoneda.map m2)),
          hu1snd, hu2snd]
    set δinvPB : PB ⟶ RelLf := hrepLf.lift' u1 u2 hδinvPBcond with hδinvPBdef
    have hδinvPB1 : δinvPB ≫ q1 = u1 := hrepLf.lift'_fst _ _ _
    have hδinvPB2 : δinvPB ≫ q2 = u2 := hrepLf.lift'_snd _ _ _
    have hδlift1 : δPB ≫ lift1 = q1 ≫ eLfU.hom := by
      apply pullback.hom_ext
      · rw [Category.assoc, hlift1fst, ← Category.assoc, hδPB1, hδRel1, Category.assoc]
      · apply yoneda.map_injective
        calc yoneda.map (δPB ≫ lift1) ≫ yoneda.map (pullback.snd f m2)
            = yoneda.map q2 ≫ yoneda.map (eLfU.hom ≫ pullback.snd f m2) := by
              rw [yoneda.map_comp, Category.assoc, ← yoneda.map_comp, hlift1snd,
                ← yoneda.map_comp, hδPB2, yoneda.map_comp q2 (α ≫ g1f), hαfin]
          _ = yoneda.map q1 ≫ yoneda.map (eLfU.hom ≫ pullback.snd f m2) := by
              rw [← hprojLf, ← Category.assoc (yoneda.map q2) πLf.a Rc2.toBase,
                ← Category.assoc (yoneda.map q1) πLf.a Rc2.toBase,
                (hrepLf.isPullback' πLf.a).w]
          _ = yoneda.map (q1 ≫ eLfU.hom) ≫ yoneda.map (pullback.snd f m2) := by
              rw [yoneda.map_comp, ← Category.assoc, ← yoneda.map_comp]
    have hδlift2 : δPB ≫ lift2 = q2 ≫ eLfU.hom := by
      apply pullback.hom_ext
      · rw [Category.assoc, hlift2fst, ← Category.assoc, hδPB1, hδRel2, Category.assoc]
      · apply yoneda.map_injective
        calc yoneda.map (δPB ≫ lift2) ≫ yoneda.map (pullback.snd f m2)
            = yoneda.map q2 ≫ yoneda.map (eLfU.hom ≫ pullback.snd f m2) := by
              rw [yoneda.map_comp, Category.assoc, ← yoneda.map_comp, hlift2snd,
                ← yoneda.map_comp, hδPB2, yoneda.map_comp q2 (α ≫ g1f), hαfin]
          _ = yoneda.map (q2 ≫ eLfU.hom) ≫ yoneda.map (pullback.snd f m2) := by
              rw [yoneda.map_comp, ← Category.assoc, ← yoneda.map_comp]
    have hδinvPBδPB : δinvPB ≫ δPB = 𝟙 PB := by
      apply pullback.hom_ext
      · have hδRel' : δinvPB ≫ δRel = fstPB := by
          apply hrep.hom_ext'
          · show (δinvPB ≫ δRel) ≫ p1 = fstPB ≫ p1
            calc (δinvPB ≫ δRel) ≫ p1 = u1 ≫ eLfU.hom ≫ pullback.fst f m2 := by
                  rw [Category.assoc, hδRel1, ← Category.assoc, hδinvPB1]
              _ = fstPB ≫ p1 := by
                  rw [hu1def, Category.assoc lift1 eLfU.inv (eLfU.hom ≫ pullback.fst f m2),
                    ← Category.assoc eLfU.inv eLfU.hom (pullback.fst f m2), Iso.inv_hom_id,
                    Category.id_comp, hlift1fst]
          · show (δinvPB ≫ δRel) ≫ p2 = fstPB ≫ p2
            calc (δinvPB ≫ δRel) ≫ p2 = u2 ≫ eLfU.hom ≫ pullback.fst f m2 := by
                  rw [Category.assoc, hδRel2, ← Category.assoc, hδinvPB2]
              _ = fstPB ≫ p2 := by
                  rw [hu2def, Category.assoc lift2 eLfU.inv (eLfU.hom ≫ pullback.fst f m2),
                    ← Category.assoc eLfU.inv eLfU.hom (pullback.fst f m2), Iso.inv_hom_id,
                    Category.id_comp, hlift2fst]
        rw [Category.assoc, hδPB1, hδRel', Category.id_comp]
      · calc δinvPB ≫ δPB ≫ sndPB = u2 ≫ α ≫ g1f := by
              rw [hδPB2, ← Category.assoc, hδinvPB2]
          _ = sndPB := by
              rw [hu2def, Category.assoc lift2 eLfU.inv (α ≫ g1f), hαfin,
                ← Category.assoc eLfU.inv eLfU.hom (pullback.snd f m2), Iso.inv_hom_id,
                Category.id_comp, hlift2snd]
          _ = (𝟙 PB) ≫ sndPB := (Category.id_comp _).symm
    have hδPBδinvPB : δPB ≫ δinvPB = 𝟙 RelLf := by
      apply hrepLf.hom_ext'
      · show (δPB ≫ δinvPB) ≫ q1 = (𝟙 RelLf) ≫ q1
        rw [Category.assoc, hδinvPB1, hu1def, ← Category.assoc, hδlift1,
          Category.assoc q1 eLfU.hom eLfU.inv, Iso.hom_inv_id, Category.comp_id,
          Category.id_comp]
      · show (δPB ≫ δinvPB) ≫ q2 = (𝟙 RelLf) ≫ q2
        rw [Category.assoc, hδinvPB2, hu2def, ← Category.assoc, hδlift2,
          Category.assoc q2 eLfU.hom eLfU.inv, Iso.hom_inv_id, Category.comp_id,
          Category.id_comp]
    set ePB : RelLf ≅ PB := ⟨δPB, δinvPB, hδPBδinvPB, hδinvPBδPB⟩ with hePBdef
    haveI : IsIso δinvPB := ⟨δPB, hδinvPBδPB, hδPBδinvPB⟩
    have hfinLf : IsFinite (pullback.snd gRel m2) := by
      have heq : pullback.snd gRel m2 = δinvPB ≫ (q2 ≫ α ≫ g1f) := by
        calc pullback.snd gRel m2 = δinvPB ≫ δPB ≫ sndPB := by
              rw [← Category.assoc, hδinvPBδPB, Category.id_comp]
          _ = δinvPB ≫ (q2 ≫ α ≫ g1f) := by rw [hδPB2]
      rw [heq]
      haveI : IsFinite (q2 ≫ α ≫ g1f) := hRelLfFin
      infer_instance
    have hfinG : IsFinite (pullback.snd (pullback.snd gRel (U2.fromSpecResidueField η2))
        (Spec.map (CommRingCat.ofHom a2))) := by
      have heq := pullbackLeftPullbackSndIso_hom_snd gRel (U2.fromSpecResidueField η2)
        (Spec.map (CommRingCat.ofHom a2))
      rw [← heq]
      exact MorphismProperty.IsStableUnderComposition.comp_mem _ _ inferInstance hfinLf
    exact genericChartPullbackFiniteDescent a2 _ hfinG
  -- Spread finiteness of `gRel` from the generic fibre to a neighbourhood.
  have hflatRel : ∃ Wf : U2.Opens, genericPoint U2 ∈ Wf ∧ Flat (gRel ∣_ Wf) := by
    obtain ⟨Wf, hWfdense, hWfflat, -⟩ := Stacks.GenericFlatness.exists_dense_flat f
    have hηWf : genericPoint U2 ∈ Wf :=
      ((genericPoint_spec U2).mem_open_set_iff Wf.isOpen).mpr (by simpa using hWfdense.nonempty)
    refine ⟨Wf, hηWf, ?_⟩
    rw [hgReldef, morphismRestrict_comp]
    have hp2 : Flat p2 := (Etale.iff_flat_and_formallyUnramified.mp ‹Etale p2›).1
    have hp2r : Flat (p2 ∣_ f ⁻¹ᵁ Wf) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (isPullback_morphismRestrict p2 (f ⁻¹ᵁ Wf)).flip hp2
    exact @Flat.comp _ _ _ (p2 ∣_ f ⁻¹ᵁ Wf) (f ∣_ Wf) hp2r hWfflat
  obtain ⟨V'', hηV'', hfinV'', hpbV''⟩ :=
    exists_open_isFinite_preimage_of_isFinite_genericFiber gRel hflatRel hgfRel
  obtain ⟨U3o, hU3aff, hηU3, hU3le⟩ :
      ∃ W0 : U2.Opens, IsAffineOpen W0 ∧ genericPoint U2 ∈ W0 ∧ W0 ≤ V'' := by
    obtain ⟨-, ⟨W0, hW0, rfl⟩, hxW0, hW0V'⟩ :=
      U2.isBasis_affineOpens.exists_subset_of_mem_open hηV'' V''.is_open'
    exact ⟨W0, hW0, hxW0, hW0V'⟩
  set U3 : Scheme.{u} := U3o.toScheme with hU3def
  set i3 : U3 ⟶ U2 := U3o.ι with hi3def
  set i31 : U3 ⟶ U1 := i3 ≫ i2 with hi31def
  haveI : IsAffine U3 := hU3aff
  haveI : Nonempty U3 := ⟨⟨genericPoint U2, hηU3⟩⟩
  haveI : IsIntegral U3 := isIntegral_of_isOpenImmersion i3
  haveI : IsOpenImmersion i3 := inferInstance
  have hgenOpens : ∀ {X : Scheme.{u}} [IsIntegral X] (W : X.Opens)
      (hηW : genericPoint X ∈ W),
      IsGenericPoint (⟨genericPoint X, hηW⟩ : W.toScheme) Set.univ := by
    intro X _ W hηW
    have hηgen : IsGenericPoint (⟨genericPoint X, hηW⟩ : W.toScheme) Set.univ := by
      rw [isGenericPoint_iff_specializes]
      intro y
      constructor
      · intro _
        exact Set.mem_univ y
      · intro _
        rw [specializes_iff_forall_open]
        intro O hO hyO
        have h1 : (genericPoint X : X) ⤳ y.val :=
          (genericPoint_spec X).specializes (Set.mem_univ _)
        set O' : W.toScheme.Opens := ⟨O, hO⟩ with hO'def
        have hyO' : y.val ∈ W.ι ''ᵁ O' := ⟨y, hyO, rfl⟩
        have h2 := h1.mem_open (W.ι ''ᵁ O').isOpen hyO'
        obtain ⟨z, hzO, hz⟩ := h2
        have hzy : z = ⟨genericPoint X, hηW⟩ := by
          apply Subtype.ext
          simp only [Scheme.Opens.ι_apply] at hz
          exact hz
        rw [← hzy]
        exact hzO
    exact hηgen
  have hgenU3 : genericPoint U3 = ⟨genericPoint U2, hηU3⟩ :=
    (genericPoint_spec U3).eq (hgenOpens U3o hηU3)
  have hgen31 : i31.base (genericPoint U3) = genericPoint U1 := by
    change i31 (genericPoint U3) = genericPoint U1
    rw [hgenU3]
    exact (Scheme.Hom.comp_apply i3 i2 ⟨genericPoint U2, hηU3⟩).trans
      ((congrArg (fun q : U2 => i2 q) (Scheme.Opens.ι_apply U3o ⟨genericPoint U2, hηU3⟩)).trans
        _hgen2)
  -- The representation over U3, transported to the chart over U1.
  obtain ⟨Rc3, eRc3, heRc3⟩ := spaceRep_comp_schemeStackMap (aH.vcomp q.left) aV2 R2 i3
  obtain ⟨π3, eU3, hproj3, hfst3, hsnd3⟩ := helper R2 π i3 Rc3 eRc3 heRc3
  set aV3 : (schemeStack U3).toSchPseudofunctor.StrongTrans
      V.W.toStack.toSchPseudofunctor :=
    (HodgeAtoms.schemeStackMap i31).vcomp aV1 with haV3def
  have m3 : Pseudofunctor.StrongTrans.Modification aV3
      ((HodgeAtoms.schemeStackMap i3).vcomp aV2) := by
    rw [haV3def, hi31def, schemeStackMap_comp_eq i3 i2, _haV2]
    exact (Pseudofunctor.StrongTrans.associator _ _ _).hom.as
  obtain ⟨R3, ei3, htb3⟩ := spaceRep_of_modification (fun T => V.W.toStack.isGroupoid T) m3 Rc3
  set π3R : EtalePresentation R3.space :=
    ⟨π3.U, π3.a ≫ ei3.inv, π3.isEtaleAtlas.comp_iso ei3.symm⟩ with hπ3Rdef
  have hπ3R : π3R.a ≫ R3.toBase =
      yoneda.map (eU3.hom ≫ pullback.snd f i3) := by
    change (π3.a ≫ ei3.inv) ≫ R3.toBase = _
    calc (π3.a ≫ ei3.inv) ≫ R3.toBase
        = (π3.a ≫ ei3.inv) ≫ (ei3.hom ≫ Rc3.toBase) :=
          congrArg (fun k => (π3.a ≫ ei3.inv) ≫ k) htb3
      _ = ((π3.a ≫ ei3.inv) ≫ ei3.hom) ≫ Rc3.toBase := (Category.assoc _ _ _).symm
      _ = (π3.a ≫ (ei3.inv ≫ ei3.hom)) ≫ Rc3.toBase :=
          congrArg (· ≫ Rc3.toBase) (Category.assoc _ _ _)
      _ = π3.a ≫ Rc3.toBase := by rw [Iso.inv_hom_id, Category.comp_id]
      _ = yoneda.map (eU3.hom ≫ pullback.snd f i3) := hproj3
  have hholds : HoldsViaSome @IsFinite R3.toBase := by
    refine ⟨π3R, ?_⟩
    rw [hπ3R, yoneda.preimage_map]
    infer_instance
  -- Finiteness of the restricted relation map over U3.
  set W : Scheme.{u} := (gRel ⁻¹ᵁ U3o).toScheme with hWdef
  set ιW : W ⟶ Rel := (gRel ⁻¹ᵁ U3o).ι with hιWdef
  set gRelW : W ⟶ U3 := gRel.resLE U3o (gRel ⁻¹ᵁ U3o) le_rfl with hgRelWdef
  have hgRelWι : gRelW ≫ U3o.ι = ιW ≫ gRel := Scheme.Hom.resLE_comp_ι _ _
  have hfinW3 : IsFinite gRelW := by
    set mW : W ⟶ (gRel ⁻¹ᵁ V'').toScheme :=
      Scheme.homOfLE Rel (gRel.preimage_mono hU3le) with hmWdef
    have hmWι : mW ≫ (gRel ⁻¹ᵁ V'').ι = ιW :=
      Scheme.homOfLE_ι Rel (gRel.preimage_mono hU3le)
    have hmWcond : mW ≫ (gRel.resLE V'' (gRel ⁻¹ᵁ V'') le_rfl) =
        gRelW ≫ Scheme.homOfLE U2 hU3le := by
      apply (cancel_mono V''.ι).mp
      calc (mW ≫ gRel.resLE V'' (gRel ⁻¹ᵁ V'') le_rfl) ≫ V''.ι
          = ιW ≫ gRel := by
            rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, hmWι]
        _ = (gRelW ≫ Scheme.homOfLE U2 hU3le) ≫ V''.ι := by
            rw [Category.assoc, Scheme.homOfLE_ι, hgRelWι]
    set PB2 : Scheme.{u} :=
      pullback (gRel.resLE V'' (gRel ⁻¹ᵁ V'') le_rfl) (Scheme.homOfLE U2 hU3le) with hPB2def
    set φW : W ⟶ PB2 := pullback.lift mW gRelW hmWcond with hφWdef
    have hφW1 : φW ≫ pullback.fst _ _ = mW := pullback.lift_fst _ _ _
    have hφW2 : φW ≫ pullback.snd _ _ = gRelW := pullback.lift_snd _ _ _
    have hsqW : IsPullback ιW gRelW gRel U3o.ι := by
      rw [hgRelWdef, Scheme.Hom.resLE_eq_morphismRestrict]
      exact (isPullback_morphismRestrict gRel U3o).flip
    set ψW : PB2 ⟶ W := hsqW.lift (pullback.fst _ _ ≫ (gRel ⁻¹ᵁ V'').ι)
      (pullback.snd _ _) (by
        calc (pullback.fst _ _ ≫ (gRel ⁻¹ᵁ V'').ι) ≫ gRel
            = pullback.snd _ _ ≫ U3o.ι := by
              rw [Category.assoc, ← Scheme.Hom.resLE_comp_ι gRel le_rfl, ← Category.assoc,
                pullback.condition, Category.assoc, Scheme.homOfLE_ι U2 hU3le]) with hψWdef
    have hψW1 : ψW ≫ ιW = pullback.fst _ _ ≫ (gRel ⁻¹ᵁ V'').ι := hsqW.lift_fst _ _ _
    have hψW2 : ψW ≫ gRelW = pullback.snd _ _ := hsqW.lift_snd _ _ _
    have hφψ : φW ≫ ψW = 𝟙 W := by
      apply hsqW.hom_ext
      · rw [Category.assoc, hψW1, ← Category.assoc, hφW1, hmWι, Category.id_comp]
      · rw [Category.assoc, hψW2, hφW2, Category.id_comp]
    have hψφ : ψW ≫ φW = 𝟙 PB2 := by
      apply pullback.hom_ext
      · apply (cancel_mono (gRel ⁻¹ᵁ V'').ι).mp
        rw [Category.assoc ψW φW (pullback.fst _ _), hφW1,
          Category.assoc ψW mW (gRel ⁻¹ᵁ V'').ι, hmWι, hψW1, Category.id_comp]
      · rw [Category.assoc, hφW2, hψW2, Category.id_comp]
    haveI : IsIso φW := ⟨ψW, hφψ, hψφ⟩
    have heq : gRelW =
        φW ≫ pullback.snd (gRel.resLE V'' (gRel ⁻¹ᵁ V'') le_rfl) (Scheme.homOfLE U2 hU3le) :=
      (pullback.lift_snd _ _ _).symm
    rw [heq]
    haveI : IsFinite (gRel.resLE V'' (gRel ⁻¹ᵁ V'') le_rfl) := hfinV''
    infer_instance
  -- Relation scheme for π3R via W.
  set lift1W : W ⟶ pullback f i3 := pullback.lift (ιW ≫ p1) gRelW (by
    calc (ιW ≫ p1) ≫ f = ιW ≫ gRel := by rw [Category.assoc, hpcond]
      _ = gRelW ≫ i3 := hgRelWι.symm) with hlift1Wdef
  set lift2W : W ⟶ pullback f i3 := pullback.lift (ιW ≫ p2) gRelW (by
    calc (ιW ≫ p2) ≫ f = ιW ≫ gRel := by rw [Category.assoc]
      _ = gRelW ≫ i3 := hgRelWι.symm) with hlift2Wdef
  have hlift1Wfst : lift1W ≫ pullback.fst f i3 = ιW ≫ p1 := pullback.lift_fst _ _ _
  have hlift1Wsnd : lift1W ≫ pullback.snd f i3 = gRelW := pullback.lift_snd _ _ _
  have hlift2Wfst : lift2W ≫ pullback.fst f i3 = ιW ≫ p2 := pullback.lift_fst _ _ _
  have hlift2Wsnd : lift2W ≫ pullback.snd f i3 = gRelW := pullback.lift_snd _ _ _
  set p1' : W ⟶ π3.U := lift1W ≫ eU3.inv with hp1'def
  set p2' : W ⟶ π3.U := lift2W ≫ eU3.inv with hp2'def
  set r3R : π3.U ⟶ U3 := yoneda.preimage (π3R.a ≫ R3.toBase) with hr3Rdef
  have hr3 : r3R = eU3.hom ≫ pullback.snd f i3 := by rw [hr3Rdef, hπ3R, yoneda.preimage_map]
  have hp1'r3 : p1' ≫ r3R = gRelW := by
    rw [hr3, hp1'def, ← Category.assoc, Category.assoc lift1W eU3.inv eU3.hom,
      Iso.inv_hom_id, Category.comp_id, pullback.lift_snd]
  have hp2'r3 : p2' ≫ r3R = gRelW := by
    rw [hr3, hp2'def, ← Category.assoc, Category.assoc lift2W eU3.inv eU3.hom,
      Iso.inv_hom_id, Category.comp_id, pullback.lift_snd]
  set ψ' : W ⟶ pullback r3R r3R := pullback.lift p1' p2' (by rw [hp1'r3, hp2'r3]) with hψ'def
  have hψ'1 : ψ' ≫ pullback.fst r3R r3R = p1' := pullback.lift_fst _ _ _
  have hψ'2 : ψ' ≫ pullback.snd r3R r3R = p2' := pullback.lift_snd _ _ _
  have hp1'comp : p1' ≫ eU3.hom ≫ pullback.fst f i3 = ιW ≫ p1 := by
    rw [hp1'def, ← Category.assoc, Category.assoc lift1W eU3.inv eU3.hom,
      Iso.inv_hom_id, Category.comp_id, pullback.lift_fst]
  have hp2'comp : p2' ≫ eU3.hom ≫ pullback.fst f i3 = ιW ≫ p2 := by
    rw [hp2'def, ← Category.assoc, Category.assoc lift2W eU3.inv eU3.hom,
      Iso.inv_hom_id, Category.comp_id, pullback.lift_fst]
  have hψ'mono : Mono ψ' := by
    refine ⟨fun {Z} a b h => ?_⟩
    apply (cancel_mono ιW).mp
    apply hrep.hom_ext'
    · show (a ≫ ιW) ≫ p1 = (b ≫ ιW) ≫ p1
      calc (a ≫ ιW) ≫ p1 = a ≫ p1' ≫ eU3.hom ≫ pullback.fst f i3 := by
            rw [Category.assoc a ιW p1, ← hp1'comp]
        _ = b ≫ p1' ≫ eU3.hom ≫ pullback.fst f i3 := by
            have key : ∀ {Z : Scheme.{u}} (t : Z ⟶ W),
                t ≫ p1' = (t ≫ ψ') ≫ pullback.fst r3R r3R := fun t => by
              rw [← hψ'1, Category.assoc]
            rw [← Category.assoc a p1' (eU3.hom ≫ pullback.fst f i3),
              ← Category.assoc b p1' (eU3.hom ≫ pullback.fst f i3), key a, key b, h]
        _ = (b ≫ ιW) ≫ p1 := by
            rw [Category.assoc b ιW p1, ← hp1'comp]
    · show (a ≫ ιW) ≫ p2 = (b ≫ ιW) ≫ p2
      calc (a ≫ ιW) ≫ p2 = a ≫ p2' ≫ eU3.hom ≫ pullback.fst f i3 := by
            rw [Category.assoc a ιW p2, ← hp2'comp]
        _ = b ≫ p2' ≫ eU3.hom ≫ pullback.fst f i3 := by
            have key : ∀ {Z : Scheme.{u}} (t : Z ⟶ W),
                t ≫ p2' = (t ≫ ψ') ≫ pullback.snd r3R r3R := fun t => by
              rw [← hψ'2, Category.assoc]
            rw [← Category.assoc a p2' (eU3.hom ≫ pullback.fst f i3),
              ← Category.assoc b p2' (eU3.hom ≫ pullback.fst f i3), key a, key b, h]
        _ = (b ≫ ιW) ≫ p2 := by
            rw [Category.assoc b ιW p2, ← hp2'comp]
  haveI : IsFinite r3R := by rw [hr3]; infer_instance
  haveI : IsFinite (p1' ≫ r3R) := by rw [hp1'r3]; exact hfinW3
  haveI : IsFinite p1' := IsFinite.of_comp p1' r3R
  haveI : IsFinite (ψ' ≫ pullback.fst r3R r3R) := by rw [hψ'1]; infer_instance
  haveI : IsFinite ψ' := IsFinite.of_comp ψ' (pullback.fst r3R r3R)
  have hψ'closed : AlgebraicGeometry.IsClosedImmersion ψ' :=
    (AlgebraicGeometry.IsClosedImmersion.iff_isProper_and_mono ψ').mpr
      ⟨inferInstance, hψ'mono⟩
  -- SEP hypotheses for π3R.
  have hinv1' : yoneda.map eU3.inv ≫ (yoneda.map (eU3.hom ≫ pullback.fst f i3) ≫ π.a) =
      yoneda.map (pullback.fst f i3) ≫ π.a := by
    rw [← Category.assoc, ← yoneda.map_comp,
      ← Category.assoc eU3.inv eU3.hom (pullback.fst f i3), Iso.inv_hom_id, Category.id_comp]
  have hinv2' : yoneda.map eU3.inv ≫ yoneda.map (eU3.hom ≫ pullback.snd f i3) =
      yoneda.map (pullback.snd f i3) := by
    rw [← yoneda.map_comp,
      ← Category.assoc eU3.inv eU3.hom (pullback.snd f i3), Iso.inv_hom_id, Category.id_comp]
  have hp1'fst3 : yoneda.map p1' ≫ π3.a ≫ eRc3.hom ≫
        pullback.fst R2.toBase (yoneda.map i3) =
      yoneda.map (ιW ≫ p1) ≫ π.a := by
    calc yoneda.map p1' ≫ π3.a ≫ eRc3.hom ≫ pullback.fst R2.toBase (yoneda.map i3)
        = yoneda.map lift1W ≫ (yoneda.map eU3.inv ≫
            (yoneda.map (eU3.hom ≫ pullback.fst f i3) ≫ π.a)) := by
          rw [hp1'def, yoneda.map_comp, hfst3,
            Category.assoc (yoneda.map lift1W) (yoneda.map eU3.inv)
              (yoneda.map (eU3.hom ≫ pullback.fst f i3) ≫ π.a)]
      _ = yoneda.map lift1W ≫ yoneda.map (pullback.fst f i3) ≫ π.a :=
          congrArg (fun k => yoneda.map lift1W ≫ k) hinv1'
      _ = yoneda.map (ιW ≫ p1) ≫ π.a := by
          rw [← Category.assoc, ← yoneda.map_comp, hlift1Wfst]
  have hp2'fst3 : yoneda.map p2' ≫ π3.a ≫ eRc3.hom ≫
        pullback.fst R2.toBase (yoneda.map i3) =
      yoneda.map (ιW ≫ p2) ≫ π.a := by
    calc yoneda.map p2' ≫ π3.a ≫ eRc3.hom ≫ pullback.fst R2.toBase (yoneda.map i3)
        = yoneda.map lift2W ≫ (yoneda.map eU3.inv ≫
            (yoneda.map (eU3.hom ≫ pullback.fst f i3) ≫ π.a)) := by
          rw [hp2'def, yoneda.map_comp, hfst3,
            Category.assoc (yoneda.map lift2W) (yoneda.map eU3.inv)
              (yoneda.map (eU3.hom ≫ pullback.fst f i3) ≫ π.a)]
      _ = yoneda.map lift2W ≫ yoneda.map (pullback.fst f i3) ≫ π.a :=
          congrArg (fun k => yoneda.map lift2W ≫ k) hinv1'
      _ = yoneda.map (ιW ≫ p2) ≫ π.a := by
          rw [← Category.assoc, ← yoneda.map_comp, hlift2Wfst]
  have hp1'snd3 : yoneda.map p1' ≫ π3.a ≫ eRc3.hom ≫
        pullback.snd R2.toBase (yoneda.map i3) =
      yoneda.map gRelW := by
    calc yoneda.map p1' ≫ π3.a ≫ eRc3.hom ≫ pullback.snd R2.toBase (yoneda.map i3)
        = yoneda.map lift1W ≫ (yoneda.map eU3.inv ≫
            yoneda.map (eU3.hom ≫ pullback.snd f i3)) := by
          rw [hp1'def, yoneda.map_comp, hsnd3,
            Category.assoc (yoneda.map lift1W) (yoneda.map eU3.inv)
              (yoneda.map (eU3.hom ≫ pullback.snd f i3))]
      _ = yoneda.map lift1W ≫ yoneda.map (pullback.snd f i3) :=
          congrArg (fun k => yoneda.map lift1W ≫ k) hinv2'
      _ = yoneda.map gRelW := by
          rw [← yoneda.map_comp, hlift1Wsnd]
  have hp2'snd3 : yoneda.map p2' ≫ π3.a ≫ eRc3.hom ≫
        pullback.snd R2.toBase (yoneda.map i3) =
      yoneda.map gRelW := by
    calc yoneda.map p2' ≫ π3.a ≫ eRc3.hom ≫ pullback.snd R2.toBase (yoneda.map i3)
        = yoneda.map lift2W ≫ (yoneda.map eU3.inv ≫
            yoneda.map (eU3.hom ≫ pullback.snd f i3)) := by
          rw [hp2'def, yoneda.map_comp, hsnd3,
            Category.assoc (yoneda.map lift2W) (yoneda.map eU3.inv)
              (yoneda.map (eU3.hom ≫ pullback.snd f i3))]
      _ = yoneda.map lift2W ≫ yoneda.map (pullback.snd f i3) :=
          congrArg (fun k => yoneda.map lift2W ≫ k) hinv2'
      _ = yoneda.map gRelW := by
          rw [← yoneda.map_comp, hlift2Wsnd]
  have hcond3 : yoneda.map p1' ≫ π3R.a = yoneda.map p2' ≫ π3R.a := by
    apply (cancel_mono ei3.hom).mp
    have hcancel1 : (yoneda.map p1' ≫ π3R.a) ≫ ei3.hom = yoneda.map p1' ≫ π3.a := by
      show (yoneda.map p1' ≫ (π3.a ≫ ei3.inv)) ≫ ei3.hom = yoneda.map p1' ≫ π3.a
      rw [← Category.assoc, Category.assoc (yoneda.map p1' ≫ π3.a) ei3.inv ei3.hom,
        Iso.inv_hom_id, Category.comp_id]
    have hcancel2 : (yoneda.map p2' ≫ π3R.a) ≫ ei3.hom = yoneda.map p2' ≫ π3.a := by
      show (yoneda.map p2' ≫ (π3.a ≫ ei3.inv)) ≫ ei3.hom = yoneda.map p2' ≫ π3.a
      rw [← Category.assoc, Category.assoc (yoneda.map p2' ≫ π3.a) ei3.inv ei3.hom,
        Iso.inv_hom_id, Category.comp_id]
    rw [hcancel1, hcancel2]
    apply (cancel_mono eRc3.hom).mp
    apply pullback.hom_ext
    · rw [Category.assoc (yoneda.map p1' ≫ π3.a) eRc3.hom
          (pullback.fst R2.toBase (yoneda.map i3)),
        Category.assoc (yoneda.map p1') π3.a
          (eRc3.hom ≫ pullback.fst R2.toBase (yoneda.map i3)),
        Category.assoc (yoneda.map p2' ≫ π3.a) eRc3.hom
          (pullback.fst R2.toBase (yoneda.map i3)),
        Category.assoc (yoneda.map p2') π3.a
          (eRc3.hom ≫ pullback.fst R2.toBase (yoneda.map i3)),
        hp1'fst3, hp2'fst3, yoneda.map_comp, yoneda.map_comp,
        Category.assoc, Category.assoc, (hrep.isPullback' π.a).w]
    · rw [Category.assoc (yoneda.map p1' ≫ π3.a) eRc3.hom
          (pullback.snd R2.toBase (yoneda.map i3)),
        Category.assoc (yoneda.map p1') π3.a
          (eRc3.hom ≫ pullback.snd R2.toBase (yoneda.map i3)),
        Category.assoc (yoneda.map p2' ≫ π3.a) eRc3.hom
          (pullback.snd R2.toBase (yoneda.map i3)),
        Category.assoc (yoneda.map p2') π3.a
          (eRc3.hom ≫ pullback.snd R2.toBase (yoneda.map i3)),
        hp1'snd3, hp2'snd3]
  have hext3 : ∀ {Z : Scheme.{u}} (a b : Z ⟶ W), a ≫ p1' = b ≫ p1' → a ≫ p2' = b ≫ p2' →
      a = b := by
    intro Z a b h1 h2
    apply (cancel_mono ιW).mp
    apply hrep.hom_ext'
    · show (a ≫ ιW) ≫ p1 = (b ≫ ιW) ≫ p1
      calc (a ≫ ιW) ≫ p1 = a ≫ p1' ≫ eU3.hom ≫ pullback.fst f i3 := by
            rw [Category.assoc a ιW p1, ← hp1'comp]
        _ = b ≫ p1' ≫ eU3.hom ≫ pullback.fst f i3 := by
            rw [← Category.assoc a p1' (eU3.hom ≫ pullback.fst f i3),
              ← Category.assoc b p1' (eU3.hom ≫ pullback.fst f i3), h1]
        _ = (b ≫ ιW) ≫ p1 := by
            rw [Category.assoc b ιW p1, ← hp1'comp]
    · show (a ≫ ιW) ≫ p2 = (b ≫ ιW) ≫ p2
      calc (a ≫ ιW) ≫ p2 = a ≫ p2' ≫ eU3.hom ≫ pullback.fst f i3 := by
            rw [Category.assoc a ιW p2, ← hp2'comp]
        _ = b ≫ p2' ≫ eU3.hom ≫ pullback.fst f i3 := by
            rw [← Category.assoc a p2' (eU3.hom ≫ pullback.fst f i3),
              ← Category.assoc b p2' (eU3.hom ≫ pullback.fst f i3), h2]
        _ = (b ≫ ιW) ≫ p2 := by
            rw [Category.assoc b ιW p2, ← hp2'comp]
  have hlift3 : ∀ {Z : Scheme.{u}} (t1 t2 : Z ⟶ π3R.U),
      yoneda.map t1 ≫ π3R.a = yoneda.map t2 ≫ π3R.a →
      ∃ δ : Z ⟶ W, δ ≫ p1' = t1 ∧ δ ≫ p2' = t2 := by
    intro Z t1 t2 ht
    have ht1' : yoneda.map (t1 ≫ eU3.hom ≫ pullback.fst f i3) ≫ π.a =
        yoneda.map t1 ≫ π3R.a ≫ ei3.hom ≫ eRc3.hom ≫ pullback.fst R2.toBase (yoneda.map i3) := by
      calc yoneda.map (t1 ≫ eU3.hom ≫ pullback.fst f i3) ≫ π.a
          = yoneda.map t1 ≫ yoneda.map (eU3.hom ≫ pullback.fst f i3) ≫ π.a := by
            rw [yoneda.map_comp t1 (eU3.hom ≫ pullback.fst f i3), Category.assoc]
        _ = yoneda.map t1 ≫ π3.a ≫ eRc3.hom ≫ pullback.fst R2.toBase (yoneda.map i3) := by
            rw [← hfst3]
        _ = yoneda.map t1 ≫ π3R.a ≫ ei3.hom ≫ eRc3.hom ≫ pullback.fst R2.toBase (yoneda.map i3) := by
            show yoneda.map t1 ≫ π3.a ≫ eRc3.hom ≫ pullback.fst R2.toBase (yoneda.map i3) =
              yoneda.map t1 ≫ (π3.a ≫ ei3.inv) ≫ ei3.hom ≫ eRc3.hom ≫
                pullback.fst R2.toBase (yoneda.map i3)
            rw [← Category.assoc (yoneda.map t1) (π3.a ≫ ei3.inv)
                (ei3.hom ≫ eRc3.hom ≫ pullback.fst R2.toBase (yoneda.map i3)),
              ← Category.assoc (yoneda.map t1) π3.a ei3.inv,
              ← Category.assoc ((yoneda.map t1 ≫ π3.a) ≫ ei3.inv) ei3.hom
                (eRc3.hom ≫ pullback.fst R2.toBase (yoneda.map i3)),
              Category.assoc (yoneda.map t1 ≫ π3.a) ei3.inv ei3.hom, Iso.inv_hom_id,
              Category.comp_id,
              Category.assoc (yoneda.map t1) π3.a
                (eRc3.hom ≫ pullback.fst R2.toBase (yoneda.map i3))]
    have ht2' : yoneda.map (t2 ≫ eU3.hom ≫ pullback.fst f i3) ≫ π.a =
        yoneda.map t2 ≫ π3R.a ≫ ei3.hom ≫ eRc3.hom ≫ pullback.fst R2.toBase (yoneda.map i3) := by
      calc yoneda.map (t2 ≫ eU3.hom ≫ pullback.fst f i3) ≫ π.a
          = yoneda.map t2 ≫ yoneda.map (eU3.hom ≫ pullback.fst f i3) ≫ π.a := by
            rw [yoneda.map_comp t2 (eU3.hom ≫ pullback.fst f i3), Category.assoc]
        _ = yoneda.map t2 ≫ π3.a ≫ eRc3.hom ≫ pullback.fst R2.toBase (yoneda.map i3) := by
            rw [← hfst3]
        _ = yoneda.map t2 ≫ π3R.a ≫ ei3.hom ≫ eRc3.hom ≫ pullback.fst R2.toBase (yoneda.map i3) := by
            show yoneda.map t2 ≫ π3.a ≫ eRc3.hom ≫ pullback.fst R2.toBase (yoneda.map i3) =
              yoneda.map t2 ≫ (π3.a ≫ ei3.inv) ≫ ei3.hom ≫ eRc3.hom ≫
                pullback.fst R2.toBase (yoneda.map i3)
            rw [← Category.assoc (yoneda.map t2) (π3.a ≫ ei3.inv)
                (ei3.hom ≫ eRc3.hom ≫ pullback.fst R2.toBase (yoneda.map i3)),
              ← Category.assoc (yoneda.map t2) π3.a ei3.inv,
              ← Category.assoc ((yoneda.map t2 ≫ π3.a) ≫ ei3.inv) ei3.hom
                (eRc3.hom ≫ pullback.fst R2.toBase (yoneda.map i3)),
              Category.assoc (yoneda.map t2 ≫ π3.a) ei3.inv ei3.hom, Iso.inv_hom_id,
              Category.comp_id,
              Category.assoc (yoneda.map t2) π3.a
                (eRc3.hom ≫ pullback.fst R2.toBase (yoneda.map i3))]
    have ht1snd : yoneda.map (t1 ≫ eU3.hom ≫ pullback.snd f i3) =
        yoneda.map t1 ≫ π3R.a ≫ ei3.hom ≫ eRc3.hom ≫ pullback.snd R2.toBase (yoneda.map i3) := by
      calc yoneda.map (t1 ≫ eU3.hom ≫ pullback.snd f i3)
          = yoneda.map t1 ≫ yoneda.map (eU3.hom ≫ pullback.snd f i3) := by
            rw [yoneda.map_comp t1 (eU3.hom ≫ pullback.snd f i3)]
        _ = yoneda.map t1 ≫ π3.a ≫ eRc3.hom ≫ pullback.snd R2.toBase (yoneda.map i3) := by
            rw [← hsnd3]
        _ = yoneda.map t1 ≫ π3R.a ≫ ei3.hom ≫ eRc3.hom ≫ pullback.snd R2.toBase (yoneda.map i3) := by
            show yoneda.map t1 ≫ π3.a ≫ eRc3.hom ≫ pullback.snd R2.toBase (yoneda.map i3) =
              yoneda.map t1 ≫ (π3.a ≫ ei3.inv) ≫ ei3.hom ≫ eRc3.hom ≫
                pullback.snd R2.toBase (yoneda.map i3)
            rw [← Category.assoc (yoneda.map t1) (π3.a ≫ ei3.inv)
                (ei3.hom ≫ eRc3.hom ≫ pullback.snd R2.toBase (yoneda.map i3)),
              ← Category.assoc (yoneda.map t1) π3.a ei3.inv,
              ← Category.assoc ((yoneda.map t1 ≫ π3.a) ≫ ei3.inv) ei3.hom
                (eRc3.hom ≫ pullback.snd R2.toBase (yoneda.map i3)),
              Category.assoc (yoneda.map t1 ≫ π3.a) ei3.inv ei3.hom, Iso.inv_hom_id,
              Category.comp_id,
              Category.assoc (yoneda.map t1) π3.a
                (eRc3.hom ≫ pullback.snd R2.toBase (yoneda.map i3))]
    have ht2snd : yoneda.map (t2 ≫ eU3.hom ≫ pullback.snd f i3) =
        yoneda.map t2 ≫ π3R.a ≫ ei3.hom ≫ eRc3.hom ≫ pullback.snd R2.toBase (yoneda.map i3) := by
      calc yoneda.map (t2 ≫ eU3.hom ≫ pullback.snd f i3)
          = yoneda.map t2 ≫ yoneda.map (eU3.hom ≫ pullback.snd f i3) := by
            rw [yoneda.map_comp t2 (eU3.hom ≫ pullback.snd f i3)]
        _ = yoneda.map t2 ≫ π3.a ≫ eRc3.hom ≫ pullback.snd R2.toBase (yoneda.map i3) := by
            rw [← hsnd3]
        _ = yoneda.map t2 ≫ π3R.a ≫ ei3.hom ≫ eRc3.hom ≫ pullback.snd R2.toBase (yoneda.map i3) := by
            show yoneda.map t2 ≫ π3.a ≫ eRc3.hom ≫ pullback.snd R2.toBase (yoneda.map i3) =
              yoneda.map t2 ≫ (π3.a ≫ ei3.inv) ≫ ei3.hom ≫ eRc3.hom ≫
                pullback.snd R2.toBase (yoneda.map i3)
            rw [← Category.assoc (yoneda.map t2) (π3.a ≫ ei3.inv)
                (ei3.hom ≫ eRc3.hom ≫ pullback.snd R2.toBase (yoneda.map i3)),
              ← Category.assoc (yoneda.map t2) π3.a ei3.inv,
              ← Category.assoc ((yoneda.map t2 ≫ π3.a) ≫ ei3.inv) ei3.hom
                (eRc3.hom ≫ pullback.snd R2.toBase (yoneda.map i3)),
              Category.assoc (yoneda.map t2 ≫ π3.a) ei3.inv ei3.hom, Iso.inv_hom_id,
              Category.comp_id,
              Category.assoc (yoneda.map t2) π3.a
                (eRc3.hom ≫ pullback.snd R2.toBase (yoneda.map i3))]
    set δRel : Z ⟶ Rel := hrep.lift' (t1 ≫ eU3.hom ≫ pullback.fst f i3)
      (t2 ≫ eU3.hom ≫ pullback.fst f i3) (by
        rw [ht1', ht2',
          ← Category.assoc (yoneda.map t1) π3R.a (ei3.hom ≫ eRc3.hom ≫ pullback.fst R2.toBase (yoneda.map i3)),
          ← Category.assoc (yoneda.map t2) π3R.a (ei3.hom ≫ eRc3.hom ≫ pullback.fst R2.toBase (yoneda.map i3)),
          ht]) with hδReldef
    have hδRel1 : δRel ≫ p1 = t1 ≫ eU3.hom ≫ pullback.fst f i3 := hrep.lift'_fst _ _ _
    have hδRel2 : δRel ≫ p2 = t2 ≫ eU3.hom ≫ pullback.fst f i3 := hrep.lift'_snd _ _ _
    have hsqW : IsPullback ιW gRelW gRel U3o.ι := by
      rw [hgRelWdef, Scheme.Hom.resLE_eq_morphismRestrict]
      exact (isPullback_morphismRestrict gRel U3o).flip
    have hδRelcond : δRel ≫ gRel = (t1 ≫ eU3.hom ≫ pullback.snd f i3) ≫ i3 := by
      calc δRel ≫ gRel = (t2 ≫ eU3.hom ≫ pullback.snd f i3) ≫ i3 := by
            rw [hgReldef, ← Category.assoc δRel p2 f, hδRel2,
              ← Category.assoc t2 eU3.hom (pullback.fst f i3),
              Category.assoc (t2 ≫ eU3.hom) (pullback.fst f i3) f, pullback.condition,
              ← Category.assoc (t2 ≫ eU3.hom) (pullback.snd f i3) i3,
              Category.assoc t2 eU3.hom (pullback.snd f i3)]
        _ = (t1 ≫ eU3.hom ≫ pullback.snd f i3) ≫ i3 := by
            have hsnd21 : t2 ≫ eU3.hom ≫ pullback.snd f i3 =
                t1 ≫ eU3.hom ≫ pullback.snd f i3 := by
              apply yoneda.map_injective
              rw [ht2snd, ht1snd,
                ← Category.assoc (yoneda.map t2) π3R.a
                  (ei3.hom ≫ eRc3.hom ≫ pullback.snd R2.toBase (yoneda.map i3)),
                ← Category.assoc (yoneda.map t1) π3R.a
                  (ei3.hom ≫ eRc3.hom ≫ pullback.snd R2.toBase (yoneda.map i3)), ht]
            rw [hsnd21]
    set δW : Z ⟶ W := hsqW.lift δRel (t1 ≫ eU3.hom ≫ pullback.snd f i3) hδRelcond with hδWdef
    have hδW1 : δW ≫ ιW = δRel := hsqW.lift_fst _ _ _
    have hδW2 : δW ≫ gRelW = t1 ≫ eU3.hom ≫ pullback.snd f i3 := hsqW.lift_snd _ _ _
    have hδlift1W : δW ≫ lift1W = t1 ≫ eU3.hom := by
      apply pullback.hom_ext
      · rw [Category.assoc, hlift1Wfst, ← Category.assoc, hδW1, hδRel1, Category.assoc]
      · rw [Category.assoc, hlift1Wsnd, hδW2, Category.assoc t1 eU3.hom (pullback.snd f i3)]
    have hδlift2W : δW ≫ lift2W = t2 ≫ eU3.hom := by
      apply pullback.hom_ext
      · rw [Category.assoc, hlift2Wfst, ← Category.assoc, hδW1, hδRel2, Category.assoc]
      · apply yoneda.map_injective
        calc yoneda.map (δW ≫ lift2W) ≫ yoneda.map (pullback.snd f i3)
            = yoneda.map (t1 ≫ eU3.hom ≫ pullback.snd f i3) := by
              rw [yoneda.map_comp, Category.assoc, ← yoneda.map_comp, hlift2Wsnd, ← yoneda.map_comp, hδW2]
          _ = yoneda.map (t2 ≫ eU3.hom) ≫ yoneda.map (pullback.snd f i3) := by
              have hsnd21 : t2 ≫ eU3.hom ≫ pullback.snd f i3 =
                  t1 ≫ eU3.hom ≫ pullback.snd f i3 := by
                apply yoneda.map_injective
                rw [ht2snd, ht1snd,
                  ← Category.assoc (yoneda.map t2) π3R.a
                    (ei3.hom ≫ eRc3.hom ≫ pullback.snd R2.toBase (yoneda.map i3)),
                  ← Category.assoc (yoneda.map t1) π3R.a
                    (ei3.hom ≫ eRc3.hom ≫ pullback.snd R2.toBase (yoneda.map i3)), ht]
              rw [← hsnd21, yoneda.map_comp, yoneda.map_comp, yoneda.map_comp t2 eU3.hom, Category.assoc]
    refine ⟨δW, ?_, ?_⟩
    · apply (cancel_mono eU3.hom).mp
      calc (δW ≫ p1') ≫ eU3.hom = δW ≫ lift1W := by
            rw [hp1'def, ← Category.assoc δW lift1W eU3.inv,
              Category.assoc (δW ≫ lift1W) eU3.inv eU3.hom, Iso.inv_hom_id, Category.comp_id]
        _ = t1 ≫ eU3.hom := hδlift1W
    · apply (cancel_mono eU3.hom).mp
      calc (δW ≫ p2') ≫ eU3.hom = δW ≫ lift2W := by
            rw [hp2'def, ← Category.assoc δW lift2W eU3.inv,
              Category.assoc (δW ≫ lift2W) eU3.inv eU3.hom, Iso.inv_hom_id, Category.comp_id]
        _ = t2 ≫ eU3.hom := hδlift2W
  have hsep : IsSeparatedHom R3.toBase :=
    isSeparatedHom_of_schemeRelClosedImmersion R3.isAlgebraicSpace R3.toBase π3R
      p1' p2' hcond3 hext3 hlift3 ψ' hψ'1 hψ'2 hψ'closed
  refine ⟨U3, inferInstance, hU3aff, i3, i31, aV3, R3, inferInstance, inferInstance, rfl,
    inferInstance, hgen31, rfl, hsep, hholds⟩

end HodgeAtoms.Stack
