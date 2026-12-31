module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.affine_diagonal_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_affine_cover_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement.relativeDmCotangentCommonRefinement_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.chart_map_at

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

universe u

local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)


set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The smooth-chart conormal differential law determines the differential. -/
@[blueprint "smooth_chart_conormal_differential_unique"]
theorem smoothChartConormalDifferentialUnique
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {P U : Scheme.{u}}
    (p : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (hP : IsDeligneMumford (schemeStack P))
    (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i] (Ω : P.Modules)
    (_hΩ : Scheme.Modules.isFiniteLocallyFree P Ω)
    (model :
      let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
      let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) hP hS a
      let L := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p hP hS A locP
      uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
        schemeEtaleZariskiModulePresheaf P ((H₀).obj L))
    {d₁ d₂ : i.conormal.obj ⟶ (Scheme.Modules.pullback i).obj Ω}
    (h₁ : @IsSmoothChartConormalDifferential S hS P U p hP a locP i _ Ω model d₁)
    (h₂ : @IsSmoothChartConormalDifferential S hS P U p hP a locP i _ Ω model d₂) :
    d₁ = d₂ := by
  -- The identity chart object of the scheme stack of `P`.
  let Uobj : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj P, HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 P)),
      schemeMap_isRepresentableWith (𝟙 P) (P := @Etale) inferInstance⟩
  let Ppres := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S)
    (f := p) hP hS a
  obtain ⟨cover⟩ := relativeDmCotangent_affineCover_exists (P := Ppres) Uobj (Iso.refl _)
  -- The chart algebra for one member of the cover.
  have hchart_eq : ∀ (V : {V : Ppres.base.U.Opens // IsAffineOpen V}) (j : cover.I V),
      (Scheme.Modules.pullback (pullback.snd (cover.p V j) i)).map d₁ =
        (Scheme.Modules.pullback (pullback.snd (cover.p V j) i)).map d₂ := by
    intro V j
    haveI := cover.affine V j
    haveI : Smooth (cover.p V j) := cover.smooth V j
    -- The base-change morphism to the affine open of the atlas.
    let vV : (schemeStack V.val.toScheme).toSchPseudofunctor ⟶ S.toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map V.val.ι) ≫ Ppres.base.map
    have hv : IsRepresentableWith (HoldsViaSome @Smooth) vV := cover.smoothBase V
    let a0 : (schemeStack P).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom
        ((Iso.refl (AlgSpace.ofScheme.obj P)).inv.hom) ≫ Uobj.v
    have ha0 : a0 ≅ 𝟙 (schemeStack P).toSchPseudofunctor := by
      show (HodgeAtoms.Stack.ofPresheafHom (𝟙 ((AlgSpace.ofScheme.obj P).obj)) ≫
          Uobj.v) ≅ 𝟙 (schemeStack P).toSchPseudofunctor
      rw [← strongTrans_id_ofPresheafHom_algSpace]
      exact Bicategory.leftUnitor _ ≪≫ eqToIso (by
        show HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 P)) = 𝟙 _
        rw [yoneda.map_id]
        exact (strongTrans_id_ofPresheafHom_algSpace
          (A := AlgSpace.ofScheme.obj P)).symm)
    let schr : (schemeStack (cover.W V j)).toSchPseudofunctor ⟶
        (schemeStack P).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map (cover.p V j))
    let schs : (schemeStack (cover.W V j)).toSchPseudofunctor ⟶
        (schemeStack V.val.toScheme).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map (cover.t V j))
    let a1 : (schemeStack (cover.W V j)).toSchPseudofunctor ⟶
        (schemeStack P).toSchPseudofunctor := schr ≫ a0
    let chartW := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p vV a1 schs (cover.square V j)
    have hchartW : IsRepresentableWith (HoldsViaSome @Etale) chartW := cover.etaleX V j
    have erW : chartW ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p vV ≅
        schemeStackMap (cover.p V j) :=
      TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p vV a1 schs (cover.square V j) ≪≫
        Bicategory.whiskerLeftIso schr ha0 ≪≫ Bicategory.rightUnitor schr
    have esW : chartW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p vV ≅
        schemeStackMap (cover.t V j) :=
      TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} p vV a1 schs (cover.square V j)
    obtain ⟨e₁, aV₁, hlaw₁⟩ := h₁.chart_compatible (CommRingCat.of Γ(Ppres.base.U, V.val))
      V.val.toScheme V.property.isoSpec vV hv (cover.W V j) chartW hchartW
      (cover.p V j) (cover.t V j) erW esW
    obtain ⟨e₂, aV₂, hlaw₂⟩ := h₂.chart_compatible (CommRingCat.of Γ(Ppres.base.U, V.val))
      V.val.toScheme V.property.isoSpec vV hv (cover.W V j) chartW hchartW
      (cover.p V j) (cover.t V j) erW esW
    have he : e₁.hom = e₂.hom := lawHomUnique hS p hP a i Ω model _ _ _ vV _ chartW _ _ erW esW
      d₁ d₂ aV₁ aV₂ e₁ e₂ hlaw₁ hlaw₂
    have hcomp₁ := hlaw₁.conormal_comp
    rw [he] at hcomp₁
    refine (cancel_mono ((Scheme.Modules.pullbackComp (pullback.snd (cover.p V j) i) i).hom.app Ω ≫
      (Scheme.Modules.pullbackCongr (pullback.condition).symm).hom.app Ω ≫
      (Scheme.Modules.pullbackComp (pullback.fst (cover.p V j) i) (cover.p V j)).inv.app Ω ≫
      (Scheme.Modules.pullback (pullback.fst (cover.p V j) i)).map e₂.hom)).mp ?_
    exact hcomp₁.trans hlaw₂.conormal_comp.symm
  haveI : Ω.IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree Ω _hΩ
  haveI : ((Scheme.Modules.pullback i).obj Ω).IsQuasicoherent := by
    infer_instance
  apply Scheme.Modules.Hom.ext_of_coversTop Scheme.fppfTopology_le_fpqcTopology _ _
    (Y := fun (k : Σ V : {V : Ppres.base.U.Opens // IsAffineOpen V}, cover.I V) =>
      Over.mk (pullback.snd (cover.p k.1 k.2) i))
  · intro T
    rw [CategoryTheory.GrothendieckTopology.mem_over_iff]
    have hmemP : CategoryTheory.Presieve.ofArrows
        (fun (k : Σ V : {V : Ppres.base.U.Opens // IsAffineOpen V}, cover.I V) =>
          cover.W k.1 k.2)
        (fun (k : Σ V : {V : Ppres.base.U.Opens // IsAffineOpen V}, cover.I V) =>
          cover.p k.1 k.2) ∈ Scheme.fppfPrecoverage P := by
      show CategoryTheory.Presieve.ofArrows _ _ ∈
        Scheme.precoverage (@AlgebraicGeometry.Flat ⊓
          @AlgebraicGeometry.LocallyOfFinitePresentation) P
      rw [Scheme.ofArrows_mem_precoverage_iff]
      refine ⟨fun x => ?_, fun k => ?_⟩
      · obtain ⟨V, j, y, hy⟩ := cover.jointlySurjective x
        exact ⟨⟨V, j⟩, y, hy⟩
      · haveI : Smooth (cover.p k.1 k.2) := cover.smooth k.1 k.2
        exact ⟨inferInstance, inferInstance⟩
    have hmemU : CategoryTheory.Presieve.ofArrows
        (fun (k : Σ V : {V : Ppres.base.U.Opens // IsAffineOpen V}, cover.I V) =>
          Limits.pullback (cover.p k.1 k.2) i)
        (fun (k : Σ V : {V : Ppres.base.U.Opens // IsAffineOpen V}, cover.I V) =>
          pullback.snd (cover.p k.1 k.2) i) ∈ Scheme.fppfPrecoverage U :=
      CategoryTheory.Precoverage.mem_coverings_of_isPullback _ hmemP i _ _
        (fun k => (IsPullback.of_hasPullback _ _).flip)
    have hmemT : CategoryTheory.Presieve.ofArrows
        (fun (k : Σ V : {V : Ppres.base.U.Opens // IsAffineOpen V}, cover.I V) =>
          Limits.pullback (pullback.snd (cover.p k.1 k.2) i) T.hom)
        (fun (k : Σ V : {V : Ppres.base.U.Opens // IsAffineOpen V}, cover.I V) =>
          pullback.snd (pullback.snd (cover.p k.1 k.2) i) T.hom) ∈
        Scheme.fppfPrecoverage T.left :=
      CategoryTheory.Precoverage.mem_coverings_of_isPullback _ hmemU T.hom _ _
        (fun k => (IsPullback.of_hasPullback _ _).flip)
    have hmem : CategoryTheory.Sieve.ofArrows
        (fun (k : Σ V : {V : Ppres.base.U.Opens // IsAffineOpen V}, cover.I V) =>
          Limits.pullback (pullback.snd (cover.p k.1 k.2) i) T.hom)
        (fun (k : Σ V : {V : Ppres.base.U.Opens // IsAffineOpen V}, cover.I V) =>
          pullback.snd (pullback.snd (cover.p k.1 k.2) i) T.hom) ∈
        Scheme.fppfTopology T.left :=
      CategoryTheory.Precoverage.generate_mem_toGrothendieck hmemT
    refine Scheme.fppfTopology.superset_covering ?_ hmem
    intro Z f hf
    obtain ⟨k, b, rfl⟩ := (CategoryTheory.Sieve.mem_ofArrows_iff _ _ f).mp hf
    refine ⟨Over.mk ((b ≫ pullback.snd (pullback.snd (cover.p k.1 k.2) i) T.hom) ≫ T.hom),
      Over.homMk (b ≫ pullback.snd (pullback.snd (cover.p k.1 k.2) i) T.hom) (by simp), 𝟙 Z,
      ⟨k, ⟨Over.homMk (b ≫ pullback.fst (pullback.snd (cover.p k.1 k.2) i) T.hom) (by
        simp only [Over.mk_hom, Category.assoc, pullback.condition])⟩⟩, by simp⟩
  · intro k
    exact hchart_eq k.1 k.2

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
