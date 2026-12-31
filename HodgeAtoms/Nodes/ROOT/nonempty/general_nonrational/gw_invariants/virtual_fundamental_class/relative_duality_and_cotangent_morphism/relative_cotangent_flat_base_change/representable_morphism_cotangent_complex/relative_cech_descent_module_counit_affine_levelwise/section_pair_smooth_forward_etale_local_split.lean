module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.section_pair_local_atlas_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

universe u

/-- Étale-local split of the forward map of a section-pair cover, for a smooth morphism of
Deligne–Mumford stacks: a jointly surjective étale covering family of `V`, with a split section
pair over each member of the family. -/
@[blueprint "section_pair_smooth_forward_etale_local_split"]
theorem sectionPairSmoothForwardEtaleLocalSplit
    {Y Z : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Z Y)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (_hg : IsRepresentableWith (HoldsViaSome @Smooth) g)
    (V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) :
    ∃ (A : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack A) Y)
      (hp : IsRepresentableWith (HoldsViaSome @Etale) p),
      ∃ (ι : Type u) (W : ι → AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
        (b : ∀ i, W i ⟶ V),
        Presieve.ofArrows W b ∈
            (etalePrecoverage Z.toSchPseudofunctor).coverings V ∧
          ∀ i, ∃ (s : (sectionPairPresheaf g ⟨AlgSpace.ofScheme.obj A, p, hp⟩ hY hZ).obj
              (op (W i)))
            (σ : (AlgSpace.ofScheme.obj A) ⟶ (W i).V),
            σ ≫ s.1 = 𝟙 (AlgSpace.ofScheme.obj A) := by
  obtain ⟨U0, p0, hp0Et, hp0Surj, π, R, hW, f0, hf0_eq, hf0_cover, φ0, s0, hs0_eq, hs0_point⟩ :=
    sectionPairLocalCoverLifting g hY hZ V
  let Vchart : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj U0, p0, hp0Et⟩
  let W0 : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor :=
    ⟨⟨R.space, R.isAlgebraicSpace⟩, (ofPresheafHom (R.toBase ≫ π.a)).vcomp V.v, hW⟩
  have hR_etale : HoldsViaSome @Etale R.toBase := by
    obtain ⟨R', hR'⟩ := hp0Et.2.2 π.U _
    exact holdsViaSome_toBase_of_spaceRep_iso hR'
  have hR_surj : HoldsViaSome @Surjective R.toBase := by
    obtain ⟨R', hR'⟩ := hp0Surj.2.2 π.U _
    exact holdsViaSome_toBase_of_spaceRep_iso hR'
  have hf0_etale : IsEtaleSpaceHom f0.φ := by
    have h := isEtaleSpaceHom_comp_etaleAtlas (S := W0.V) (C := V.V)
      R.toBase hR_etale π.a π.isEtaleAtlas
    have heq : f0.φ = (ObjectProperty.homMk (R.toBase ≫ π.a) : W0.V ⟶ V.V) := by
      apply ObjectProperty.hom_ext
      exact hf0_eq
    rw [heq]
    exact h
  have hf0_surj : Function.Surjective (Points.map f0.φ.hom) := by
    rw [hf0_eq]
    exact points_map_comp_etaleAtlas_surjective R.toBase hR_surj π.a π.isEtaleAtlas
  have hφ0_eq : φ0.hom = R.toSource := by
    ext b x
    change φ0.hom.app b x = R.toSource.app b x
    rw [R.toSource_app]
    exact (hs0_point b x).1
  have hvis_etale : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom π.a).vcomp V.v) :=
    compositionRepresentableEtale _ _
      ((isEtaleSpaceHom_iff _).mp
        (isEtaleSpaceHom_of_etaleAtlas (ObjectProperty.homMk π.a) π.isEtaleAtlas)) V.isEtale
  have ht_smooth : IsRepresentableWith (HoldsViaSome @Smooth)
      (((ofPresheafHom π.a).vcomp V.v).vcomp g) := by
    apply compositionRepresentable_of_comp (P₁ := @Etale) (P₂ := @Smooth) (P₃ := @Smooth)
    · intro X Y Z k l hk hl
      letI : Etale k := hk
      letI : Smooth k := inferInstance
      letI : Smooth l := hl
      infer_instance
    · exact hvis_etale
    · exact _hg
  have hφ0_smooth : HoldsViaSome @Smooth φ0.hom := by
    rw [hφ0_eq]
    exact holdsViaSome_smooth_toSource R (schemeStack U0).isGroupoid ht_smooth
  obtain ⟨A, qA, tA, hqA_etale, htA_eq, htA_points⟩ :=
    exists_etale_section_of_holdsViaSome_smooth (F := W0.V.obj) W0.V.property φ0.hom hφ0_smooth
  let pA : StackInGroupoids.Hom (schemeStack A) Y :=
    (ofPresheafHom (yoneda.map qA) :
      (schemeStack A).toSchPseudofunctor ⟶ (schemeStack U0).toSchPseudofunctor).vcomp p0
  have hpA : IsRepresentableWith (HoldsViaSome @Etale) pA := by
    apply compositionRepresentableEtale
    · exact schemeMap_isRepresentableWith qA (P := @Etale) hqA_etale
    · exact hp0Et
  let Achart : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj A, pA, hpA⟩
  let k : Achart ⟶ Vchart :=
    { φ := AlgSpace.ofScheme.map qA
      iso := Iso.refl _ }
  let P : SchemePresheaf.{u} := Limits.pullback φ0.hom (yoneda.map qA)
  have hP : IsAlgebraicSpace P :=
    pullback_is_algebraic_space W0.V.property (IsAlgebraicSpace.yoneda_obj U0) φ0.hom A
      (yoneda.map qA)
  let WAlg : AlgSpace.{u} := ⟨P, hP⟩
  let pr1 : WAlg ⟶ W0.V := ObjectProperty.homMk (Limits.pullback.fst φ0.hom (yoneda.map qA))
  let pr2 : WAlg ⟶ AlgSpace.ofScheme.obj A :=
    ObjectProperty.homMk (Limits.pullback.snd φ0.hom (yoneda.map qA))
  have hqA_space : IsEtaleSpaceHom (AlgSpace.ofScheme.map qA) := by
    apply (isEtaleSpaceHom_iff _).mpr
    rw [AlgSpace.ofScheme_map_hom]
    exact schemeMap_isRepresentableWith qA (P := @Etale) hqA_etale
  have hpull : IsPullback pr1.hom pr2.hom φ0.hom (yoneda.map qA) :=
    IsPullback.of_hasPullback φ0.hom (yoneda.map qA)
  have hpr1_etale : IsEtaleSpaceHom pr1 :=
    isEtaleSpaceHom_of_isPullback_fst pr1 pr2 φ0 (AlgSpace.ofScheme.map qA) hpull hqA_space
  let W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor :=
    ⟨WAlg, (ofPresheafHom pr1.hom).vcomp W0.v,
      compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).mp hpr1_etale) W0.isEtale⟩
  let pr1_site : W ⟶ W0 := ⟨pr1, Iso.refl _⟩
  let b : W ⟶ V := pr1_site ≫ f0
  let s_res := (sectionPairPresheaf g Vchart hY hZ).map pr1_site.op s0
  have hs_res_fst : s_res.1 = pr1 ≫ φ0 := by
    show pr1 ≫ s0.1 = pr1 ≫ φ0
    rw [hs0_eq]
  have ha : pr2 ≫ k.φ = s_res.1 := by
    rw [hs_res_fst]
    apply ObjectProperty.hom_ext
    exact (Limits.pullback.condition (f := φ0.hom) (g := yoneda.map qA)).symm
  obtain ⟨qsec, hqsec_fst, -⟩ := sectionPair_uniqueLift g hY hZ k W s_res pr2 ha
  let σpre : yoneda.obj A ⟶ P := Limits.pullback.lift tA (𝟙 _) htA_eq
  let σ : AlgSpace.ofScheme.obj A ⟶ WAlg := ObjectProperty.homMk σpre
  have hσ : σ ≫ pr2 = 𝟙 (AlgSpace.ofScheme.obj A) := by
    apply ObjectProperty.hom_ext
    exact Limits.pullback.lift_snd _ _ _
  refine ⟨A, pA, hpA, PUnit.{u + 1}, fun _ => W, fun _ => b, ?_, fun _ => ⟨qsec, σ, ?_⟩⟩
  · refine ⟨?_, ?_⟩
    · rintro _ f ⟨i, rfl⟩
      exact isEtaleSpaceHom_comp _ _ hpr1_etale hf0_etale
    · intro x
      obtain ⟨y0, hy0⟩ := hf0_surj x
      obtain ⟨a, ha⟩ := htA_points y0
      obtain ⟨z, hz⟩ := points_lift_of_presheaf_isPullback hpull y0 a ha
      refine ⟨W, b, Presieve.ofArrows.mk (⟨⟩ : PUnit.{u + 1}), z, ?_⟩
      show Points.map b.φ.hom z = x
      change Points.map (pr1.hom ≫ f0.φ.hom) z = x
      rw [pointsMap_comp, hz, hy0]
  · rw [hqsec_fst.1]
    exact hσ

end HodgeAtoms.Stack
