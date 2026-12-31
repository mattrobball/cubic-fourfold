module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.AffineScheme
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.space_rep_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.pointTrans_schemeStackMap_modification
import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.comp_scheme_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_finite_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.exists_finite_neighborhood_preimage_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.isFinite_restrict_of_locallyQuasiFinite_of_genericFiber_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.isFinite_restrict_of_le_finite_neighborhood
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.KeyFormula.EtaleResidueFieldComparison
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiSeparatedTfae03KM
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleQuasiFinite
import HodgeAtoms.Nodes.«def».stack_layer.quasi_separated_atlas
import TauCeti.AlgebraicGeometry.Fibers.Finite
import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.MilnorChainLocalization

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Finiteness after shrinking: the algebraic-space representation of the
2-fibre product over `U'` given by `R'`, whose projection to `U'` is a
separated morphism of algebraic spaces to a scheme (`IsSeparatedHom`) and
is locally of finite type, quasi-separated and quasi-compact read on some
étale presentation (`HoldsViaSome`), whose fibre over the generic point
read over `Lf` is the finite scheme `Tgen`, restricts to an
algebraic-space representation of the 2-fibre product over a smaller
affine integral open `U''` of `U_V` whose projection is a separated
morphism of algebraic spaces to a scheme and is finite read on some
étale presentation.
Route: take an étale presentation atlas `A ⟶ U'` of `R'` carrying all three
properties; its generic fibre is finite by base change of the representation
to `Spec Lf` and comparison with `Rgen` (`spaceRep_pointTrans_baseChange_rep`
transported by `spaceRep_of_modification`); shrink `U'` by
`finiteNeighborhoodSchemePackaging`/`exists_finite_neighborhood_preimage_finite`
so the whole preimage in `A` is finite over the shrunk affine open, restrict
the representation along that open (base change of a representation along
`schemeStackMap`), and read finiteness on the restricted atlas; separatedness
restricts along the open immersion. Step 2 of
`genericChartPullbackFiniteSchemeRep`. -/
@[blueprint "generic_chart_pullback_finite_after_shrink"]
theorem genericChartPullbackFiniteAfterShrink {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (U_V : Scheme.{u}) (hUV : AlgebraicGeometry.IsIntegral U_V) (hUVne : Nonempty U_V)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (Lf : Type u) [Field Lf]
    (a : U_V.residueField (genericPoint U_V) →+* Lf)
    (Rgen : SpaceRep q.left
      (pointTrans V.W.toStack.toSchPseudofunctor (Spec (CommRingCat.of Lf))
        ((aV.app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj
          (ULift.up (Discrete.mk
            (Spec.map (CommRingCat.ofHom a) ≫
              U_V.fromSpecResidueField (genericPoint U_V)))))))
    (Tgen : Scheme.{u}) (egen : yoneda.obj Tgen ≅ Rgen.space)
    (hfinGen : IsFinite (yoneda.preimage (egen.hom ≫ Rgen.toBase)))
    (U' : Scheme.{u}) (hU' : AlgebraicGeometry.IsIntegral U') (iU : U' ⟶ U_V)
    (aV' : StackInGroupoids.Hom (schemeStack U') V.W.toStack)
    (hiU : IsOpenImmersion iU) (hne' : Nonempty U')
    (hgen' : iU.base (genericPoint U') = genericPoint U_V)
    (hae' : aV' = (HodgeAtoms.schemeStackMap iU).vcomp aV)
    (R' : SpaceRep q.left aV')
    (hRlft : HoldsViaSome @LocallyOfFiniteType R'.toBase)
    (hRqs : HoldsViaSome @QuasiSeparated R'.toBase)
    (hRqc : HoldsViaSome @QuasiCompact R'.toBase)
    (hRsep : IsSeparatedHom R'.toBase) :
    ∃ (U'' : Scheme.{u}) (_ : AlgebraicGeometry.IsIntegral U'') (_ : IsAffine U'') (i2 : U'' ⟶ U_V)
      (R'' : SpaceRep q.left ((HodgeAtoms.schemeStackMap i2).vcomp aV)),
      IsOpenImmersion i2 ∧ Nonempty U'' ∧
      i2.base (genericPoint U'') = genericPoint U_V ∧
      IsSeparatedHom R''.toBase ∧
      HoldsViaSome @IsFinite R''.toBase := by
  classical
  -- Reduce to an affine open neighbourhood of the generic point so we can refine
  -- a quasi-compact étale presentation to one that is also quasi-separated.
  suffices hAff : ∀ (U' : Scheme.{u}) [IsAffine U'] (hU' : AlgebraicGeometry.IsIntegral U') (iU : U' ⟶ U_V)
      (aV' : StackInGroupoids.Hom (schemeStack U') V.W.toStack)
      (hiU : IsOpenImmersion iU) (hne' : Nonempty U')
      (hgen' : iU.base (genericPoint U') = genericPoint U_V)
      (hae' : aV' = (HodgeAtoms.schemeStackMap iU).vcomp aV)
      (R' : SpaceRep q.left aV')
      (hRlft : HoldsViaSome @LocallyOfFiniteType R'.toBase)
      (hRqc : HoldsViaSome @QuasiCompact R'.toBase)
      (hRsep : IsSeparatedHom R'.toBase),
      ∃ (U'' : Scheme.{u}) (_ : AlgebraicGeometry.IsIntegral U'') (_ : IsAffine U'') (i2 : U'' ⟶ U_V)
        (R'' : SpaceRep q.left ((HodgeAtoms.schemeStackMap i2).vcomp aV)),
        IsOpenImmersion i2 ∧ Nonempty U'' ∧
        i2.base (genericPoint U'') = genericPoint U_V ∧
        IsSeparatedHom R''.toBase ∧
        HoldsViaSome @IsFinite R''.toBase by
    haveI : AlgebraicGeometry.IsIntegral U' := hU'
    haveI : IsOpenImmersion iU := hiU
    obtain ⟨U0, hU0aff, hηU0, -⟩ :
        ∃ W0 : U'.Opens, IsAffineOpen W0 ∧ (genericPoint U' : U') ∈ W0 ∧ W0 ≤ ⊤ := by
      obtain ⟨-, ⟨W0, hW0, rfl⟩, hxW0, hW0V⟩ :=
        U'.isBasis_affineOpens.exists_subset_of_mem_open
          (Set.mem_univ (genericPoint U' : U')) isOpen_univ
      exact ⟨W0, hW0, hxW0, hW0V⟩
    haveI : IsAffine U0.toScheme := hU0aff
    obtain ⟨Rc, eRc, heRc⟩ := spaceRep_comp_schemeStackMap q.left aV' R' U0.ι
    have ht_mod : Pseudofunctor.StrongTrans.Modification
        ((HodgeAtoms.schemeStackMap (U0.ι ≫ iU)).vcomp aV)
        ((HodgeAtoms.schemeStackMap U0.ι).vcomp aV') := by
      rw [HodgeAtoms.Stack.schemeStackMap_comp_eq, hae']
      exact (Pseudofunctor.StrongTrans.associator
        (HodgeAtoms.schemeStackMap U0.ι) (HodgeAtoms.schemeStackMap iU) aV).hom.as
    obtain ⟨R0, ei, htb⟩ := spaceRep_of_modification
      (fun T => V.W.toStack.isGroupoid T) ht_mod Rc
    have heRcInv : eRc.inv ≫ Rc.toBase =
        Limits.pullback.snd R'.toBase (yoneda.map U0.ι) := by
      rw [← heRc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hpullProp : ∀ (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange],
        HoldsViaSome P R'.toBase → HoldsViaSome P R0.toBase := by
      intro P _ hP
      obtain ⟨π0, hπ0⟩ := (holdsViaSome_iff_exists R'.toBase).mp hP
      set f : π0.U ⟶ U' := yoneda.preimage (π0.a ≫ R'.toBase) with hfdef
      have hfmap : yoneda.map f = π0.a ≫ R'.toBase := by
        rw [hfdef, yoneda.map_preimage]
      set c : yoneda.obj (Limits.pullback f U0.ι) ⟶
          Limits.pullback R'.toBase (yoneda.map U0.ι) :=
        Limits.pullback.lift (yoneda.map (Limits.pullback.fst f U0.ι) ≫ π0.a)
          (yoneda.map (Limits.pullback.snd f U0.ι)) (by
            rw [Category.assoc, ← hfmap, ← yoneda.map_comp, ← yoneda.map_comp,
              Limits.pullback.condition]) with hcdef
      have hsnd : c ≫ Limits.pullback.snd R'.toBase (yoneda.map U0.ι) =
          yoneda.map (Limits.pullback.snd f U0.ι) := by
        rw [hcdef]
        exact Limits.pullback.lift_snd _ _ _
      have hfst : c ≫ Limits.pullback.fst R'.toBase (yoneda.map U0.ι) =
          yoneda.map (Limits.pullback.fst f U0.ι) ≫ π0.a := by
        rw [hcdef]
        exact Limits.pullback.lift_fst _ _ _
      have sq2 : IsPullback (yoneda.map (Limits.pullback.fst f U0.ι)) c π0.a
          (Limits.pullback.fst R'.toBase (yoneda.map U0.ι)) := by
        have hout : IsPullback (yoneda.map (Limits.pullback.fst f U0.ι))
            (c ≫ Limits.pullback.snd R'.toBase (yoneda.map U0.ι)) (π0.a ≫ R'.toBase)
            (yoneda.map U0.ι) := by
          rw [hsnd, ← hfmap]
          exact (IsPullback.of_hasPullback f U0.ι).map yoneda
        exact (IsPullback.paste_vert_iff
          (IsPullback.of_hasPullback R'.toBase (yoneda.map U0.ι)) hfst.symm).mp hout
      have hcEt : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas c := by
        have hEt : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
          MorphismProperty.relative_isStableUnderBaseChange _
        have hSurj : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderBaseChange :=
          MorphismProperty.relative_isStableUnderBaseChange _
        exact ⟨(MorphismProperty.presheaf @Etale.{u}).of_isPullback sq2 π0.isEtaleAtlas.etale,
          (MorphismProperty.presheaf @Surjective.{u}).of_isPullback sq2
            π0.isEtaleAtlas.surjective⟩
      have hmap : ((c ≫ eRc.inv) ≫ ei.inv) ≫ R0.toBase =
          yoneda.map (Limits.pullback.snd f U0.ι) := by
        calc ((c ≫ eRc.inv) ≫ ei.inv) ≫ R0.toBase
            = (c ≫ eRc.inv) ≫ ei.inv ≫ (ei.hom ≫ Rc.toBase) := by
              rw [htb, Category.assoc]
              rfl
          _ = c ≫ eRc.inv ≫ Rc.toBase :=
              congrArg (fun z => (c ≫ eRc.inv) ≫ z)
                (Iso.inv_hom_id_assoc ei Rc.toBase)
          _ = c ≫ Limits.pullback.snd R'.toBase (yoneda.map U0.ι) :=
              congrArg (fun z => c ≫ z) heRcInv
          _ = yoneda.map (Limits.pullback.snd f U0.ι) := hsnd
      refine ⟨⟨Limits.pullback f U0.ι, (c ≫ eRc.inv) ≫ ei.inv,
        (hcEt.comp_iso eRc.symm).comp_iso ei.symm⟩, ?_⟩
      rw [hmap, yoneda.preimage_map]
      exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback f U0.ι) hπ0
    have hsep0 : IsSeparatedHom R0.toBase := by
      let Q : MorphismProperty (SchemePresheaf.{u}) :=
        MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion
      haveI : Q.RespectsIso :=
        MorphismProperty.relative_respectsIso
          (P := @AlgebraicGeometry.IsClosedImmersion.{u}) (F := yoneda)
      haveI : Q.IsStableUnderBaseChange :=
        MorphismProperty.relative_isStableUnderBaseChange _
      have hQΔ : Q (Limits.pullback.diagonal R'.toBase) :=
        (isSeparatedHom_iff R'.toBase).mp hRsep
      have hsq := Stacks.CategoryTheory.Limits.isPullback_diagonal_pullback_snd
        R'.toBase (yoneda.map U0.ι)
      have hQsnd : Q (Limits.pullback.diagonal
          (Limits.pullback.snd R'.toBase (yoneda.map U0.ι))) :=
        MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq hQΔ
      have hSndDiag : Q.diagonal
          (Limits.pullback.snd R'.toBase (yoneda.map U0.ι)) :=
        (MorphismProperty.diagonal_iff).mpr hQsnd
      have hRcDiag : Q.diagonal Rc.toBase := by
        rw [← heRc]
        exact (Q.diagonal.cancel_left_of_respectsIso eRc.hom _).mpr hSndDiag
      have hFinDiag : Q.diagonal R0.toBase := by
        rw [htb]
        exact (Q.diagonal.cancel_left_of_respectsIso ei.hom _).mpr hRcDiag
      exact (isSeparatedHom_iff R0.toBase).mpr
        ((MorphismProperty.diagonal_iff).mp hFinDiag)
    haveI : Nonempty U0.toScheme := ⟨⟨genericPoint U', hηU0⟩⟩
    haveI hint0 : AlgebraicGeometry.IsIntegral U0.toScheme := isIntegral_of_isOpenImmersion U0.ι
    have hgenU0 : genericPoint U0.toScheme =
        (⟨genericPoint U', hηU0⟩ : U0.toScheme) := by
      have hηV : IsGenericPoint (⟨genericPoint U', hηU0⟩ : U0.toScheme) Set.univ := by
        rw [isGenericPoint_iff_specializes]
        intro y
        constructor
        · intro _
          exact Set.mem_univ y
        · intro _
          rw [specializes_iff_forall_open]
          intro O hO hyO
          have h1 : (genericPoint U' : U') ⤳ y.val :=
            (genericPoint_spec U').specializes (Set.mem_univ _)
          set O' : U0.toScheme.Opens := ⟨O, hO⟩
          have hyO' : y.val ∈ U0.ι ''ᵁ O' := ⟨y, hyO, rfl⟩
          obtain ⟨z, hzO, hz⟩ := h1.mem_open (U0.ι ''ᵁ O').isOpen hyO'
          have hzy : z = ⟨genericPoint U', hηU0⟩ := by
            apply Subtype.ext
            simp only [Scheme.Opens.ι_apply] at hz
            exact hz
          rw [← hzy]
          exact hzO
      exact (genericPoint_spec U0.toScheme).eq hηV
    refine hAff U0.toScheme hint0 (U0.ι ≫ iU) _ inferInstance ⟨⟨genericPoint U', hηU0⟩⟩ ?_ rfl
      R0 (hpullProp _ hRlft) (hpullProp _ hRqc) hsep0
    rw [hgenU0]
    simp only [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
    exact hgen'
  clear U' hU' iU aV' hiU hne' hgen' hae' R' hRlft hRqs hRqc hRsep
  intro U' _ hU' iU aV' hiU hne' hgen' hae' R' hRlft hRqc hRsep
  haveI : AlgebraicGeometry.IsIntegral U' := hU'
  haveI : IsOpenImmersion iU := hiU
  -- Refine the QC atlas of `R'` to a QCQS atlas over the affine base `U'`,
  -- carrying LFT by presentation independence.
  obtain ⟨π0, hπ0qc⟩ := (holdsViaSome_iff_exists R'.toBase).mp hRqc
  obtain ⟨π, hπqc, hπqs⟩ := quasiSeparated_atlas R'.toBase π0 hπ0qc
  set fA : π.U ⟶ U' := yoneda.preimage (π.a ≫ R'.toBase) with hfAdef
  have hfAmap : yoneda.map fA = π.a ≫ R'.toBase := by
    rw [hfAdef, yoneda.map_preimage]
  haveI : QuasiCompact fA := hπqc
  haveI : QuasiSeparated fA := hπqs
  haveI : LocallyOfFiniteType fA := by
    have h := (holdsViaSome_iff_holdsViaEvery
      (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      R'.isAlgebraicSpace R'.toBase).mp hRlft
    exact h π
  -- The point `Spec Lf ⟶ U_V` at the generic point, lifted through `iU`.
  have hmUpt : (Spec.map (CommRingCat.ofHom a) ≫ U_V.fromSpecResidueField (genericPoint U_V)) (IsLocalRing.closedPoint Lf) = genericPoint U_V := by
    show U_V.fromSpecResidueField (genericPoint U_V)
      ((Spec.map (CommRingCat.ofHom a)) (IsLocalRing.closedPoint Lf)) =
        genericPoint U_V
    exact Scheme.fromSpecResidueField_apply _ _
  set s : Spec (CommRingCat.of Lf) ⟶ U' := IsOpenImmersion.lift iU (Spec.map (CommRingCat.ofHom a) ≫ U_V.fromSpecResidueField (genericPoint U_V)) (by
    intro z hz
    obtain ⟨y, rfl⟩ := hz
    refine ⟨genericPoint U', ?_⟩
    rw [hgen']
    have hsub : Subsingleton (Spec (CommRingCat.of Lf)) := inferInstance
    rw [hsub.elim y (IsLocalRing.closedPoint Lf)]
    exact hmUpt.symm) with hsdef
  have hsU : s ≫ iU = (Spec.map (CommRingCat.ofHom a) ≫ U_V.fromSpecResidueField (genericPoint U_V)) := IsOpenImmersion.lift_fac iU (Spec.map (CommRingCat.ofHom a) ≫ U_V.fromSpecResidueField (genericPoint U_V)) _
  have hspt : s (IsLocalRing.closedPoint Lf) = genericPoint U' := by
    have hinj : Function.Injective iU :=
      Stacks.Chow.injective_base_of_isOpenImmersion iU
    apply hinj
    calc iU (s (IsLocalRing.closedPoint Lf)) =
          (s ≫ iU) (IsLocalRing.closedPoint Lf) :=
        (Scheme.Hom.comp_apply s iU _).symm
      _ = (Spec.map (CommRingCat.ofHom a) ≫ U_V.fromSpecResidueField (genericPoint U_V)) (IsLocalRing.closedPoint Lf) := by rw [hsU]
      _ = genericPoint U_V := hmUpt
      _ = iU (genericPoint U') := hgen'.symm
  obtain ⟨σ, hsσ⟩ := Stacks.AlgebraicGeometry.Scheme.exists_eq_SpecMap_comp_fromSpecResidueField s hspt
  set a' : U'.residueField (genericPoint U') →+* Lf := σ.hom with ha'def
  have hs_eq : s = Spec.map (CommRingCat.ofHom a') ≫
      U'.fromSpecResidueField (genericPoint U') := hsσ
  -- Pullback of the atlas presentation along any `w : W ⟶ U'`.
  have πpull : ∀ (W : Scheme.{u}) (w : W ⟶ U'),
      ∃ πw : EtalePresentation (Limits.pullback R'.toBase (yoneda.map w)),
        IsFinite (Limits.pullback.snd fA w) →
          IsFinite (yoneda.preimage
            (πw.a ≫ Limits.pullback.snd R'.toBase (yoneda.map w))) := by
    intro W w
    set c : yoneda.obj (Limits.pullback fA w) ⟶
        Limits.pullback R'.toBase (yoneda.map w) :=
      Limits.pullback.lift (yoneda.map (Limits.pullback.fst fA w) ≫ π.a)
        (yoneda.map (Limits.pullback.snd fA w)) (by
          rw [Category.assoc, ← hfAmap, ← yoneda.map_comp, ← yoneda.map_comp,
            Limits.pullback.condition]) with hcdef
    have sqY : IsPullback (yoneda.map (Limits.pullback.fst fA w))
        (yoneda.map (Limits.pullback.snd fA w)) (π.a ≫ R'.toBase) (yoneda.map w) := by
      rw [← hfAmap]
      exact (IsPullback.of_hasPullback fA w).map yoneda
    have hsnd : c ≫ Limits.pullback.snd R'.toBase (yoneda.map w) =
        yoneda.map (Limits.pullback.snd fA w) := by
      rw [hcdef]
      exact Limits.pullback.lift_snd _ _ _
    have hfst : c ≫ Limits.pullback.fst R'.toBase (yoneda.map w) =
        yoneda.map (Limits.pullback.fst fA w) ≫ π.a := by
      rw [hcdef]
      exact Limits.pullback.lift_fst _ _ _
    have sq2 : IsPullback (yoneda.map (Limits.pullback.fst fA w)) c π.a
        (Limits.pullback.fst R'.toBase (yoneda.map w)) := by
      have hout : IsPullback (yoneda.map (Limits.pullback.fst fA w))
          (c ≫ Limits.pullback.snd R'.toBase (yoneda.map w)) (π.a ≫ R'.toBase)
          (yoneda.map w) := by
        rw [hsnd]
        exact sqY
      have e : yoneda.map (Limits.pullback.fst fA w) ≫ π.a =
          c ≫ Limits.pullback.fst R'.toBase (yoneda.map w) := hfst.symm
      exact (IsPullback.paste_vert_iff
        (IsPullback.of_hasPullback R'.toBase (yoneda.map w)) e).mp hout
    have hcEt : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas c := by
      have hEt : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
        MorphismProperty.relative_isStableUnderBaseChange _
      have hSurj : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderBaseChange :=
        MorphismProperty.relative_isStableUnderBaseChange _
      exact ⟨(MorphismProperty.presheaf @Etale.{u}).of_isPullback sq2 π.isEtaleAtlas.etale,
        (MorphismProperty.presheaf @Surjective.{u}).of_isPullback sq2
          π.isEtaleAtlas.surjective⟩
    set πw0 : EtalePresentation (Limits.pullback R'.toBase (yoneda.map w)) :=
      ⟨Limits.pullback fA w, c, hcEt⟩ with hπw0def
    have hπw0a : πw0.a = c := rfl
    refine ⟨πw0, fun hfin => ?_⟩
    rw [hπw0a, hsnd, yoneda.preimage_map]
    exact hfin
  -- Finite generic fibre of the atlas map.
  have hgenFin : IsFinite (Limits.pullback.snd fA
      (U'.fromSpecResidueField (genericPoint U'))) := by
    classical
    -- Base change of `R'` to `Spec Lf` along `s`, transported to the
    -- pointTrans form of `Rgen`.
    obtain ⟨Rcs, eRcs, heRcs⟩ := spaceRep_comp_schemeStackMap q.left aV' R' s
    obtain ⟨hm1⟩ := pointTrans_schemeStackMap_modification U_V
      (Spec (CommRingCat.of Lf)) (Spec.map (CommRingCat.ofHom a) ≫ U_V.fromSpecResidueField (genericPoint U_V)) aV
    have hm2 : Pseudofunctor.StrongTrans.Modification
        ((HodgeAtoms.schemeStackMap (Spec.map (CommRingCat.ofHom a) ≫ U_V.fromSpecResidueField (genericPoint U_V))).vcomp aV)
        ((HodgeAtoms.schemeStackMap s).vcomp aV') := by
      rw [← hsU, HodgeAtoms.Stack.schemeStackMap_comp_eq, hae']
      exact (Pseudofunctor.StrongTrans.associator
        (HodgeAtoms.schemeStackMap s) (HodgeAtoms.schemeStackMap iU) aV).hom.as
    obtain ⟨RA, eiA, htbA⟩ := spaceRep_of_modification
      (fun T => V.W.toStack.isGroupoid T) (hm1.vcomp hm2) Rcs
    obtain ⟨e_sp, he_sp⟩ := space_representation_iso_over_base RA Rgen
    have heRcsInv : eRcs.inv ≫ Rcs.toBase =
        Limits.pullback.snd R'.toBase (yoneda.map s) := by
      rw [← heRcs, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    -- The pulled-back atlas along `s`, inline (as in `πpull`).
    set cs : yoneda.obj (Limits.pullback fA s) ⟶
        Limits.pullback R'.toBase (yoneda.map s) :=
      Limits.pullback.lift (yoneda.map (Limits.pullback.fst fA s) ≫ π.a)
        (yoneda.map (Limits.pullback.snd fA s)) (by
          rw [Category.assoc, ← hfAmap, ← yoneda.map_comp, ← yoneda.map_comp,
            Limits.pullback.condition]) with hcsdef
    have sqYs : IsPullback (yoneda.map (Limits.pullback.fst fA s))
        (yoneda.map (Limits.pullback.snd fA s)) (π.a ≫ R'.toBase) (yoneda.map s) := by
      rw [← hfAmap]
      exact (IsPullback.of_hasPullback fA s).map yoneda
    have hsnds : cs ≫ Limits.pullback.snd R'.toBase (yoneda.map s) =
        yoneda.map (Limits.pullback.snd fA s) := by
      rw [hcsdef]
      exact Limits.pullback.lift_snd _ _ _
    have hfsts : cs ≫ Limits.pullback.fst R'.toBase (yoneda.map s) =
        yoneda.map (Limits.pullback.fst fA s) ≫ π.a := by
      rw [hcsdef]
      exact Limits.pullback.lift_fst _ _ _
    have sq2s : IsPullback (yoneda.map (Limits.pullback.fst fA s)) cs π.a
        (Limits.pullback.fst R'.toBase (yoneda.map s)) := by
      have hout : IsPullback (yoneda.map (Limits.pullback.fst fA s))
          (cs ≫ Limits.pullback.snd R'.toBase (yoneda.map s)) (π.a ≫ R'.toBase)
          (yoneda.map s) := by
        rw [hsnds]
        exact sqYs
      have e : yoneda.map (Limits.pullback.fst fA s) ≫ π.a =
          cs ≫ Limits.pullback.fst R'.toBase (yoneda.map s) := hfsts.symm
      exact (IsPullback.paste_vert_iff
        (IsPullback.of_hasPullback R'.toBase (yoneda.map s)) e).mp hout
    have hcEt_s : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas cs := by
      have hEt : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
        MorphismProperty.relative_isStableUnderBaseChange _
      have hSurj : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderBaseChange :=
        MorphismProperty.relative_isStableUnderBaseChange _
      exact ⟨(MorphismProperty.presheaf @Etale.{u}).of_isPullback sq2s π.isEtaleAtlas.etale,
        (MorphismProperty.presheaf @Surjective.{u}).of_isPullback sq2s
          π.isEtaleAtlas.surjective⟩
    -- The comparison map `ψs` to the finite scheme `Tgen`.
    set ψ := cs ≫ eRcs.inv ≫ eiA.inv ≫ e_sp.hom with hψdef
    set ψs := yoneda.preimage (ψ ≫ egen.inv) with hψsdef
    have hψsmap : yoneda.map ψs = ψ ≫ egen.inv := yoneda.map_preimage _
    set ggen := yoneda.preimage (egen.hom ≫ Rgen.toBase) with hgdef
    have hgmap : yoneda.map ggen = egen.hom ≫ Rgen.toBase := yoneda.map_preimage _
    haveI : IsFinite ggen := hfinGen
    have hψseq : ψs ≫ ggen = Limits.pullback.snd fA s := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, hψsmap, hgmap,
        ← Category.assoc (ψ ≫ egen.inv) egen.hom Rgen.toBase,
        Category.assoc ψ egen.inv egen.hom, Iso.inv_hom_id, Category.comp_id]
      calc ψ ≫ Rgen.toBase
          = cs ≫ eRcs.inv ≫ eiA.inv ≫ (e_sp.hom ≫ Rgen.toBase) := by
            rw [hψdef]; simp only [Category.assoc]
        _ = cs ≫ eRcs.inv ≫ eiA.inv ≫ RA.toBase :=
            congrArg (fun z => cs ≫ eRcs.inv ≫ eiA.inv ≫ z) he_sp
        _ = cs ≫ eRcs.inv ≫ Rcs.toBase := by
            rw [htbA]
            exact congrArg (fun z => cs ≫ eRcs.inv ≫ z)
              (Iso.inv_hom_id_assoc eiA Rcs.toBase)
        _ = cs ≫ Limits.pullback.snd R'.toBase (yoneda.map s) := by
            rw [heRcsInv]
        _ = yoneda.map (Limits.pullback.snd fA s) := hsnds
    -- `ψs` is étale.
    have hψsEt : Etale ψs := by
      have hΘmap : yoneda.map ψs =
          cs ≫ (eRcs.inv ≫ eiA.inv ≫ e_sp.hom ≫ egen.inv) := by
        rw [hψsmap, hψdef]; simp only [Category.assoc]
      have hatlas : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas
          (cs ≫ (eRcs.inv ≫ eiA.inv ≫ e_sp.hom ≫ egen.inv)) :=
        hcEt_s.comp_iso (eRcs.symm ≪≫ eiA.symm ≪≫ e_sp ≪≫ egen.symm)
      have hEt2 : MorphismProperty.presheaf @Etale (yoneda.map ψs) := by
        rw [hΘmap]; exact hatlas.etale
      have hrep := hEt2.rep
      have hg2 : Etale (hrep.snd (𝟙 (yoneda.obj Tgen))) := hEt2.property_snd _
      have hfstiso : IsIso (hrep.fst (𝟙 (yoneda.obj Tgen))) :=
        (hrep.isPullback _).isIso_fst_of_isIso
      have hw2 : hrep.fst (𝟙 (yoneda.obj Tgen)) ≫ yoneda.map ψs =
          yoneda.map (hrep.snd (𝟙 (yoneda.obj Tgen))) := hrep.w _
      set φs := CategoryTheory.Yoneda.fullyFaithful.preimageIso
        (asIso (hrep.fst (𝟙 (yoneda.obj Tgen)))) with hφsdef
      have hφs : yoneda.map φs.hom = hrep.fst (𝟙 (yoneda.obj Tgen)) := by simp [φs]
      have hψseq2 : ψs = φs.inv ≫ hrep.snd (𝟙 (yoneda.obj Tgen)) := by
        apply yoneda.map_injective
        calc yoneda.map ψs = yoneda.map φs.inv ≫ (yoneda.map φs.hom ≫ yoneda.map ψs) := by
              simp [← Category.assoc]
          _ = yoneda.map φs.inv ≫ yoneda.map (hrep.snd (𝟙 (yoneda.obj Tgen))) := by
              rw [hφs, hw2]
          _ = yoneda.map (φs.inv ≫ hrep.snd (𝟙 (yoneda.obj Tgen))) :=
              (yoneda.map_comp _ _).symm
      rw [hψseq2]
      haveI := hg2
      infer_instance
    -- `ψs` is quasi-compact, `Tgen` has finitely many points.
    haveI : QuasiSeparated ggen := by infer_instance
    have hQCψs : QuasiCompact ψs := by
      have h1 : QuasiCompact (Limits.pullback.snd fA s) :=
        MorphismProperty.IsStableUnderBaseChange.of_isPullback
          (IsPullback.of_hasPullback fA s) (by infer_instance)
      rw [← hψseq] at h1
      haveI := h1
      exact QuasiCompact.of_comp ψs ggen
    have hfinPts : Finite Tgen := by
      have hpre : (ggen ⁻¹' {IsLocalRing.closedPoint Lf}).Finite :=
        ggen.finite_preimage_singleton_of_isFinite_fiberToSpecResidueField _
      have huniv : (ggen ⁻¹' {IsLocalRing.closedPoint Lf}) = Set.univ := by
        ext t
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        exact Subsingleton.elim _ _
      rw [huniv] at hpre
      exact Set.finite_univ_iff.mp hpre
    haveI : Etale ψs := hψsEt
    haveI : QuasiCompact ψs := hQCψs
    have hfinP : Finite (↥(Limits.pullback fA s : Scheme.{u})) := by
      have hfib : ∀ t : Tgen, (ψs.base ⁻¹' {t}).Finite :=
        fun t => Stacks.AlgebraicGeometry.finite_preimage_singleton_of_etale_of_quasiCompact ψs t
      have huniv : (Set.univ : Set (↥(Limits.pullback fA s : Scheme.{u}))) =
          ⋃ t ∈ (Set.univ : Set Tgen), ψs.base ⁻¹' {t} := by
        ext x
        simp
      rw [← Set.finite_univ_iff, huniv]
      exact Set.Finite.biUnion (Set.finite_univ_iff.mpr hfinPts) (fun t _ => hfib t)
    haveI : Finite (↥(Limits.pullback fA s : Scheme.{u})) := hfinP
    haveI : IsLocallyArtinian Tgen :=
      IsLocallyArtinian.of_locallyQuasiFinite (f := ggen)
    have hfinψs : IsFinite ψs := IsFinite.of_locallyQuasiFinite ψs
    have hfinLf : IsFinite (Limits.pullback.snd fA s) := by
      rw [← hψseq]
      exact MorphismProperty.IsStableUnderComposition.comp_mem _ _ hfinψs
        inferInstance
    -- Descend along `a'`.
    apply genericChartPullbackFiniteDescent a'
      (Limits.pullback.snd fA (U'.fromSpecResidueField (genericPoint U')))
    have hhom := Limits.pullbackLeftPullbackSndIso_hom_snd fA
      (U'.fromSpecResidueField (genericPoint U')) (Spec.map (CommRingCat.ofHom a'))
    have hfinLf' : IsFinite (Limits.pullback.snd fA
        (Spec.map (CommRingCat.ofHom a') ≫
          U'.fromSpecResidueField (genericPoint U'))) := by
      rw [← hs_eq]
      exact hfinLf
    have hisoFin : IsFinite ((Limits.pullbackLeftPullbackSndIso fA
        (U'.fromSpecResidueField (genericPoint U'))
        (Spec.map (CommRingCat.ofHom a'))).hom ≫ Limits.pullback.snd fA
        (Spec.map (CommRingCat.ofHom a') ≫
          U'.fromSpecResidueField (genericPoint U'))) :=
      MorphismProperty.IsStableUnderComposition.comp_mem _ _ inferInstance hfinLf'
    exact hhom ▸ hisoFin
  -- Shrink twice: finite on a neighbourhood of the generic fibre, then
  -- whole preimage finite, then affine.
  obtain ⟨V0, hV0η, W, hWpts, hWV0, hfinW⟩ :=
    exists_finite_neighborhood_of_genericFiber_finite fA hgenFin
  obtain ⟨V', hV'le, hηV', hfinV', -⟩ :=
    exists_finite_neighborhood_preimage_finite fA hV0η hWpts hWV0 hfinW
  obtain ⟨V'', hV''aff, hηV'', hV''le⟩ :
      ∃ W0 : U'.Opens, IsAffineOpen W0 ∧ (genericPoint U' : U') ∈ W0 ∧ W0 ≤ V' := by
    obtain ⟨-, ⟨W0, hW0, rfl⟩, hxW0, hW0V⟩ :=
      U'.isBasis_affineOpens.exists_subset_of_mem_open hηV' V'.is_open'
    exact ⟨W0, hW0, hxW0, hW0V⟩
  haveI : IsAffine V''.toScheme := hV''aff
  have hfinV'' : IsFinite (fA.resLE V'' (fA ⁻¹ᵁ V'') le_rfl) := by
    have h := isFinite_restrict_of_le_finite_neighborhood fA hV''le
      (W := fA ⁻¹ᵁ V') le_rfl hfinV' (fun x hx => hV''le hx)
    rwa [Scheme.Hom.resLE_eq_morphismRestrict]
  have hpullV'' : IsPullback (fA ⁻¹ᵁ V'').ι (fA.resLE V'' (fA ⁻¹ᵁ V'') le_rfl)
      fA V''.ι :=
    Stacks.AlgebraicGeometry.isPullback_ι_resLE fA V'' (fA ⁻¹ᵁ V'') rfl
  -- Restrict the representation along `V''.ι`.
  obtain ⟨Rc, eRc, heRc⟩ := spaceRep_comp_schemeStackMap q.left aV' R' V''.ι
  -- Transport along the modification identifying the two chart forms.
  have ht_mod : Pseudofunctor.StrongTrans.Modification
      ((HodgeAtoms.schemeStackMap (V''.ι ≫ iU)).vcomp aV)
      ((HodgeAtoms.schemeStackMap V''.ι).vcomp aV') := by
    rw [HodgeAtoms.Stack.schemeStackMap_comp_eq, hae']
    exact (Pseudofunctor.StrongTrans.associator
      (HodgeAtoms.schemeStackMap V''.ι) (HodgeAtoms.schemeStackMap iU) aV).hom.as
  obtain ⟨R'', ei, htb⟩ := spaceRep_of_modification
    (fun T => V.W.toStack.isGroupoid T) ht_mod Rc
  have hfinRc : IsFinite (Limits.pullback.snd fA V''.ι) := by
    rw [← hpullV''.isoPullback_inv_snd]
    exact MorphismProperty.IsStableUnderComposition.comp_mem _ _ inferInstance
      hfinV''
  have hfinFinal : HoldsViaSome @IsFinite R''.toBase := by
    obtain ⟨πw, hπw⟩ := πpull V''.toScheme V''.ι
    have heRcInv : eRc.inv ≫ Rc.toBase =
        Limits.pullback.snd R'.toBase (yoneda.map V''.ι) := by
      rw [← heRc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hmap : ((πw.a ≫ eRc.inv) ≫ ei.inv) ≫ R''.toBase =
        πw.a ≫ Limits.pullback.snd R'.toBase (yoneda.map V''.ι) := by
      calc ((πw.a ≫ eRc.inv) ≫ ei.inv) ≫ R''.toBase
          = (πw.a ≫ eRc.inv) ≫ ei.inv ≫ (ei.hom ≫ Rc.toBase) := by
            rw [htb, Category.assoc]
            rfl
        _ = πw.a ≫ eRc.inv ≫ Rc.toBase :=
            congrArg (fun z => (πw.a ≫ eRc.inv) ≫ z)
              (Iso.inv_hom_id_assoc ei Rc.toBase)
        _ = πw.a ≫ Limits.pullback.snd R'.toBase (yoneda.map V''.ι) :=
            congrArg (fun z => πw.a ≫ z) heRcInv
    refine ⟨⟨πw.U, (πw.a ≫ eRc.inv) ≫ ei.inv,
      (πw.isEtaleAtlas.comp_iso eRc.symm).comp_iso ei.symm⟩, ?_⟩
    rw [hmap]
    exact hπw hfinRc
  have hsepFinal : IsSeparatedHom R''.toBase := by
    classical
    let Q : MorphismProperty (SchemePresheaf.{u}) :=
      MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion
    haveI : Q.RespectsIso :=
      MorphismProperty.relative_respectsIso (P := @AlgebraicGeometry.IsClosedImmersion.{u}) (F := yoneda)
    haveI : Q.IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange _
    have hQΔ : Q (Limits.pullback.diagonal R'.toBase) :=
      (isSeparatedHom_iff R'.toBase).mp hRsep
    have hsq := Stacks.CategoryTheory.Limits.isPullback_diagonal_pullback_snd
      R'.toBase (yoneda.map V''.ι)
    have hQsnd : Q (Limits.pullback.diagonal
        (Limits.pullback.snd R'.toBase (yoneda.map V''.ι))) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq hQΔ
    have hSndDiag : Q.diagonal
        (Limits.pullback.snd R'.toBase (yoneda.map V''.ι)) :=
      (MorphismProperty.diagonal_iff).mpr hQsnd
    have hRcDiag : Q.diagonal Rc.toBase := by
      rw [← heRc]
      exact (Q.diagonal.cancel_left_of_respectsIso eRc.hom _).mpr hSndDiag
    have hFinDiag : Q.diagonal R''.toBase := by
      rw [htb]
      exact (Q.diagonal.cancel_left_of_respectsIso ei.hom _).mpr hRcDiag
    exact (isSeparatedHom_iff R''.toBase).mpr
      ((MorphismProperty.diagonal_iff).mp hFinDiag)
  haveI : Nonempty V''.toScheme := ⟨⟨genericPoint U', hηV''⟩⟩
  haveI hint'' : AlgebraicGeometry.IsIntegral V''.toScheme := isIntegral_of_isOpenImmersion V''.ι
  have hgenV'' : genericPoint V''.toScheme =
      (⟨genericPoint U', hηV''⟩ : V''.toScheme) := by
    have hηV : IsGenericPoint (⟨genericPoint U', hηV''⟩ : V''.toScheme) Set.univ := by
      rw [isGenericPoint_iff_specializes]
      intro y
      constructor
      · intro _
        exact Set.mem_univ y
      · intro _
        rw [specializes_iff_forall_open]
        intro O hO hyO
        have h1 : (genericPoint U' : U') ⤳ y.val :=
          (genericPoint_spec U').specializes (Set.mem_univ _)
        set O' : V''.toScheme.Opens := ⟨O, hO⟩ with hO'def
        have hyO' : y.val ∈ V''.ι ''ᵁ O' := ⟨y, hyO, rfl⟩
        have h2 := h1.mem_open (V''.ι ''ᵁ O').isOpen hyO'
        obtain ⟨z, hzO, hz⟩ := h2
        have hzy : z = ⟨genericPoint U', hηV''⟩ := by
          apply Subtype.ext
          simp only [Scheme.Opens.ι_apply] at hz
          exact hz
        rw [← hzy]
        exact hzO
    exact (genericPoint_spec V''.toScheme).eq hηV
  refine ⟨V''.toScheme, hint'', hV''aff, V''.ι ≫ iU, R'', ?_, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · exact ⟨⟨genericPoint U', hηV''⟩⟩
  · rw [hgenV'']
    simp only [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
    exact hgen'
  · exact hsepFinal
  · exact hfinFinal

end HodgeAtoms.Stack
