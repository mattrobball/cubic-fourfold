module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_local_cover_lifting
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_site_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_section_pair_fibre_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.def.stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change.points_lift_of_presheaf_isPullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.def.stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open scoped Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false in
/-- Chart-level core of `induced_etale_chart_cover_index`: for a covering family `(cov i)` of
the terminal object of the small étale site of `X`, there is a family of charts of the small
étale site of `X'` indexed by the same type which covers the terminal object there and carries,
for every `i`, a section pair of the section-pair sheaf of `cov i` over its own chart. -/
@[blueprint "etale_chart_cover_core"]
theorem etaleChartCoverCore {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {I : Type (u + 1)} (cov : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hcov : (etaleTopology X.toSchPseudofunctor).CoversTop cov) :
    ∃ (W : I → AlgebraicSpaceEtaleObject X'.toSchPseudofunctor),
      (etaleTopology X'.toSchPseudofunctor).CoversTop W ∧
      ∀ i, Nonempty (((sectionPairFunctor g hX hX').obj (cov i)).obj.obj (op (W i))) := by
  obtain ⟨A0, p0, hp0Et, hp0Surj⟩ := hX'.exists_etale_atlas
  let Aobj : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor :=
    ⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj A0, p0, hp0Et⟩
  have hFibre : ∀ i, ∃ (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
      (s : (sectionPairPresheaf g (cov i) hX hX').obj (op W)),
      ∀ (T' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
        (τ : (sectionPairPresheaf g (cov i) hX hX').obj (op T')),
        Nonempty ((sectionPairPresheaf (𝟙 X'.toSchPseudofunctor) Aobj hX' hX').obj
          (op T')) →
        Nonempty (T' ⟶ W) := by
    intro i
    obtain ⟨U, s, hU⟩ := etaleSectionPair_fibreChart g (𝟙 X'.toSchPseudofunctor) hX hX' hX'
      (cov i) A0 p0 hp0Et
    refine ⟨U, s, fun T' τ hatlas => ?_⟩
    let e : @Iso _
        (Pseudofunctor.StrongTrans.homCategory
          (F := (ofAlgSpace T'.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp T'.v g)
        (Pseudofunctor.StrongTrans.vcomp T'.v
          (Pseudofunctor.StrongTrans.vcomp (𝟙 X'.toSchPseudofunctor) g)) :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) T'.v
        (Pseudofunctor.StrongTrans.leftUnitor g).symm
    let τ' : (sectionPairPresheaf
        (Pseudofunctor.StrongTrans.vcomp (𝟙 X'.toSchPseudofunctor) g) (cov i) hX hX').obj
        (op T') :=
      ⟨τ.1, τ.2 ≪≫ e⟩
    obtain ⟨t, _ht⟩ := hU T' τ' hatlas
    exact ⟨⟨t.1, (Pseudofunctor.StrongTrans.rightUnitor T'.v).symm ≪≫ t.2.symm⟩⟩
  choose W s hW using hFibre
  have hPull : ∀ {W1 : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor}
      {Vloc T : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (s1 : (sectionPairPresheaf g Vloc hX hX').obj (op W1)) (a : T ⟶ Vloc)
      (t : Points T.V.obj) (w : Points W1.V.obj),
      Points.map (EtaleSiteHom.φ a).hom t = Points.map s1.1.hom w →
      ∃ (T' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (b : T' ⟶ W1)
        (τ : (sectionPairPresheaf g T hX hX').obj (op T')) (t' : Points T'.V.obj),
        Points.map (EtaleSiteHom.φ b).hom t' = w := by
    intro W1 Vloc T s1 a t w ht
    have hP := isAlgebraicSpace_pullback (EtaleSiteHom.φ a).hom s1.1.hom T.V.property
      W1.V.property Vloc.V.property
    let Pspace : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u} :=
      ⟨Limits.pullback (EtaleSiteHom.φ a).hom s1.1.hom, hP⟩
    let pT : Pspace ⟶ T.V :=
      ObjectProperty.homMk (Limits.pullback.fst (EtaleSiteHom.φ a).hom s1.1.hom)
    let pW : Pspace ⟶ W1.V :=
      ObjectProperty.homMk (Limits.pullback.snd (EtaleSiteHom.φ a).hom s1.1.hom)
    have hpb : IsPullback pW.hom pT.hom s1.1.hom (EtaleSiteHom.φ a).hom :=
      (IsPullback.of_hasPullback (EtaleSiteHom.φ a).hom s1.1.hom).flip
    have hpW : IsEtaleSpaceHom pW :=
      isEtaleSpaceHom_of_isPullback_fst pW pT s1.1 (EtaleSiteHom.φ a) hpb
        (etaleSiteHom_isEtale X hX a)
    let T' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor :=
      { V := Pspace
        v := ofPresheafHom (Limits.pullback.snd (EtaleSiteHom.φ a).hom s1.1.hom) ≫ W1.v
        isEtale := compositionRepresentableEtale _ W1.v
          ((isEtaleSpaceHom_iff pW).1 hpW) W1.isEtale }
    let b : T' ⟶ W1 := ⟨pW, Iso.refl _⟩
    let hT := ofPresheafHom pT.hom
    let hWp := ofPresheafHom pW.hom
    let ha := ofPresheafHom (EtaleSiteHom.φ a).hom
    let hs := ofPresheafHom s1.1.hom
    let e1 := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) hT a.iso
    let e2 := (Pseudofunctor.StrongTrans.associator hT ha Vloc.v).symm
    have hw : pT.hom ≫ (EtaleSiteHom.φ a).hom = pW.hom ≫ s1.1.hom :=
      Limits.pullback.condition
    let e3 := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
      (Pseudofunctor.ofPresheafMapCompIsoOfEq hw) Vloc.v
    let e4 := Pseudofunctor.StrongTrans.associator hWp hs Vloc.v
    let e5 := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) hWp s1.2
    let e6 := (Pseudofunctor.StrongTrans.associator hWp W1.v g).symm
    let τiso : @Iso _
        (Pseudofunctor.StrongTrans.homCategory
          (F := (ofAlgSpace Pspace).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp hT T.v)
        (Pseudofunctor.StrongTrans.vcomp T'.v g) :=
      e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5 ≪≫ e6
    let τ : (sectionPairPresheaf g T hX hX').obj (op T') := ⟨pT, τiso⟩
    obtain ⟨t', ht'⟩ := points_lift_of_presheaf_isPullback hpb w t ht.symm
    exact ⟨T', b, τ, t', ht'⟩
  refine ⟨W, ?_, fun i => ⟨s i⟩⟩
  intro Q
  apply etaleTopology_sieve_mem_of_pointSurj
  · intro T' f _
    exact etaleSiteHom_isEtale X' hX' f
  · intro x
    obtain ⟨Z0, fQ, fA, z0, hz0⟩ := atlasOpenChart_site_point_lift Aobj hp0Surj Q x
    obtain ⟨U, p, hpEt, _hpSurj, π, R, hWloc, f, _hfφ, hcovloc, φloc, sloc, _hs1,
      _hpts⟩ := sectionPairLocalCoverLifting g hX hX' Z0
    let Vloc : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      ⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj U, p, hpEt⟩
    obtain ⟨W1, b1, hb1, w1, hw1⟩ :=
      etaleTopology_pointSurj_of_mem X' hX' hcovloc z0
    obtain ⟨_, a1, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hb1
    let s1 := (sectionPairPresheaf g Vloc hX hX').map a1.op sloc
    obtain ⟨T, aU, haU, tpoint, htpoint⟩ :=
      etaleTopology_pointSurj_of_mem X hX (hcov Vloc) (Points.map s1.1.hom w1)
    obtain ⟨i0, ⟨d⟩⟩ := (Sieve.mem_ofObjects_iff cov aU).1 haU
    obtain ⟨T', b, τT, t', ht'⟩ := hPull s1 aU tpoint w1 htpoint
    let τcov : ((sectionPairFunctor g hX hX').obj (cov i0)).obj.obj (op T') :=
      ((sectionPairFunctor g hX hX').map d).hom.app (op T') τT
    have hatlas : Nonempty ((sectionPairPresheaf (𝟙 X'.toSchPseudofunctor) Aobj hX' hX').obj
        (op T')) := by
      refine ⟨⟨(b ≫ a1 ≫ f ≫ fA).φ, ?_⟩⟩
      exact (b ≫ a1 ≫ f ≫ fA).iso.symm ≪≫
        (Pseudofunctor.StrongTrans.rightUnitor T'.v).symm
    obtain ⟨arr⟩ := hW i0 T' τcov hatlas
    refine ⟨T', b ≫ a1 ≫ f ≫ fQ, ⟨i0, ⟨arr⟩⟩, t', ?_⟩
    change Points.map ((EtaleSiteHom.φ b).hom ≫ (EtaleSiteHom.φ a1).hom ≫
      (EtaleSiteHom.φ f).hom ≫ (EtaleSiteHom.φ fQ).hom) t' = x
    rw [pointsMap_comp, pointsMap_comp, pointsMap_comp, ht']
    have hw1' : Points.map (EtaleSiteHom.φ f).hom
        (Points.map (EtaleSiteHom.φ a1).hom w1) = z0 := by
      have h := hw1
      change Points.map ((EtaleSiteHom.φ a1).hom ≫ (EtaleSiteHom.φ f).hom) w1 = z0 at h
      rwa [pointsMap_comp] at h
    rw [hw1', hz0]


end HodgeAtoms.Stack
