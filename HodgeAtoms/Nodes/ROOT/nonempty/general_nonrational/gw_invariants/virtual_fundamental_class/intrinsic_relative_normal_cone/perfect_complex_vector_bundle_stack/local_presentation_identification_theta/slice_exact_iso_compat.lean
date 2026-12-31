module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5.api.totalPullbackTwoMorphismComparison_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity.api
public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
import TauCeti.Algebra.Homology.HomotopyCategory.Functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.totalPullbackCompositionComparison_cochain_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.totalPullbackTwoMorphismComparison_cochain_app

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

/-- Cochain-level compatibility of `totalPullbackCompositionComparison` with
`ringedToposPullbackCochainComparison`. -/
private theorem totalPullbackCompositionComparison_cochain
    {C D E : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    (f : Sheaf.RingedToposMorphism R S) (g : Sheaf.RingedToposMorphism S T)
    [(Sheaf.modulePullback R S f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(Sheaf.modulePullback S T g).Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(Sheaf.modulePullback R T (Sheaf.RingedToposMorphism.comp f g)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R T (Sheaf.RingedToposMorphism.comp f g)).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    (Sheaf.totalPullbackCompositionComparison f g).hom.app (DerivedCategory.Q.obj X) ≫
        (Sheaf.ringedToposTotalLeftPullback S T g).map
          ((Sheaf.ringedToposPullbackCochainComparison R S f).app X) ≫
        (Sheaf.ringedToposPullbackCochainComparison S T g).app
          (((Sheaf.modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) =
      (Sheaf.ringedToposPullbackCochainComparison R T (Sheaf.RingedToposMorphism.comp f g)).app X ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso
            (Sheaf.modulePullbackCompIso f g).symm (ComplexShape.up ℤ)).inv.app X) := by
  exact totalPullbackCompositionComparison_cochain_app f g X

/-- Cochain-level compatibility of `totalPullbackTwoMorphismComparison` with
`ringedToposPullbackCochainComparison`. -/
private theorem totalPullbackTwoMorphismComparison_cochain
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    {f f' : Sheaf.RingedToposMorphism R S}
    [(Sheaf.modulePullback R S f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(Sheaf.modulePullback R S f').Additive]
    [Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback R S f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (a : Sheaf.RingedToposMorphism.Iso f f')
    (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    (Sheaf.totalPullbackTwoMorphismComparison a).hom.app (DerivedCategory.Q.obj X) ≫
        (Sheaf.ringedToposPullbackCochainComparison R S f').app X =
      (Sheaf.ringedToposPullbackCochainComparison R S f).app X ≫
        DerivedCategory.Q.map
          ((NatIso.mapHomologicalComplex (Sheaf.modulePullbackTwoIso a)
            (ComplexShape.up ℤ)).hom.app X) := by
  exact totalPullbackTwoMorphismComparison_cochain_app a X

/-- Cochain-level factorization of the derived comparison induced by an isomorphism of
exact composite functors. -/
private theorem mapDerivedCategory_comp_iso_app_Q
    {C₁ C₂ C₃ : Type w} [SmallCategory C₁] [SmallCategory C₂] [SmallCategory C₃]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {J₃ : GrothendieckTopology C₃}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J₂ AddCommGrpCat.{w}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J₃ AddCommGrpCat.{w}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J₁ CommRingCat.{w}} {S : Sheaf J₂ CommRingCat.{w}}
    {T : Sheaf J₃ CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    (F : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
    (G : SheafOfModules.{w} (ringCatSheaf S) ⥤ SheafOfModules.{w} (ringCatSheaf T))
    (Hfun : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf T))
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [Hfun.Additive] [PreservesFiniteLimits Hfun] [PreservesFiniteColimits Hfun]
    (θ : F ⋙ G ≅ Hfun)
    (M : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    ((Functor.mapDerivedCategoryCompIso F G ≪≫ NatIso.mapDerivedCategory θ).hom).app
        (DerivedCategory.Q.obj M) ≫
        Hfun.mapDerivedCategoryFactors.hom.app M =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app M) ≫
        G.mapDerivedCategoryFactors.hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
        DerivedCategory.Q.map
          ((NatIso.mapHomologicalComplex θ (ComplexShape.up ℤ)).hom.app M) := by
  have h := CategoryTheory.Functor.mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj
    F G θ.hom M
  rw [Iso.trans_hom, NatTrans.comp_app, NatIso.mapDerivedCategory_hom]
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id_app, Functor.comp_obj]
  simp only [Category.comp_id]
  rfl

/-- Exchange law for left and right whiskering of natural isomorphisms. -/
private theorem isoWhiskerLeft_isoWhiskerRight
    {𝒜 ℬ 𝒞 : Type*} [Category 𝒜] [Category ℬ] [Category 𝒞]
    {F F' : 𝒜 ⥤ ℬ} {G G' : ℬ ⥤ 𝒞} (a : F ≅ F') (b : G ≅ G') :
    Functor.isoWhiskerLeft F b ≪≫ Functor.isoWhiskerRight a G' =
      Functor.isoWhiskerRight a G ≪≫ Functor.isoWhiskerLeft F' b := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  exact (b.hom.naturality (a.hom.app X)).symm

/-- Compatibility of `totalLeftPullback_exactIso` with composition of ringed-topos
morphisms, exact functors and with 2-isomorphisms, stated with variables only. -/
theorem totalLeftPullback_exactIso_comp
    {C D B : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {L : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [L.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify L AddCommGrpCat.{w}] [L.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {T : Sheaf L CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    (f : Sheaf.RingedToposMorphism R S) (g : Sheaf.RingedToposMorphism S T)
    (h : Sheaf.RingedToposMorphism R T)
    (e : Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp f g) h)
    (F : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
    (G : SheafOfModules.{w} (ringCatSheaf S) ⥤ SheafOfModules.{w} (ringCatSheaf T))
    (Hfun : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf T))
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [Hfun.Additive] [PreservesFiniteLimits Hfun] [PreservesFiniteColimits Hfun]
    (bF : Sheaf.modulePullback R S f ≅ F)
    (bG : Sheaf.modulePullback S T g ≅ G)
    (bH : Sheaf.modulePullback R T h ≅ Hfun)
    (θ : F ⋙ G ≅ Hfun)
    (hmod :
      (Sheaf.modulePullbackTwoIso e).hom ≫ bH.hom =
        (Sheaf.modulePullbackCompIso f g).hom ≫
          Functor.whiskerRight bF.hom (Sheaf.modulePullback S T g) ≫
          Functor.whiskerLeft F bG.hom ≫ θ.hom) :
    Functor.isoWhiskerLeft (Sheaf.ringedToposTotalLeftPullback R S f)
        (totalLeftPullback_exactIso S T g G bG) ≪≫
      Functor.isoWhiskerRight (totalLeftPullback_exactIso R S f F bF)
        G.mapDerivedCategory ≪≫
      (Functor.mapDerivedCategoryCompIso F G ≪≫ NatIso.mapDerivedCategory θ) =
    ringedToposPastedPullbackComp f g h (ringedToposIsoSymm e) ≪≫
      totalLeftPullback_exactIso R T h Hfun bH := by
  have hf := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := S) f
  have hg := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := S) (S := T) g
  have hh := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := T) h
  have hfg := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := R) (S := T) (Sheaf.RingedToposMorphism.comp f g)
  letI := hf.choose
  letI := hg.choose
  letI := hh.choose
  letI := hfg.choose
  letI := hf.choose_spec
  letI := hg.choose_spec
  letI := hh.choose_spec
  letI := hfg.choose_spec
  let af := totalLeftPullback_exactIso R S f F bF
  let ag := totalLeftPullback_exactIso S T g G bG
  let ah := totalLeftPullback_exactIso R T h Hfun bH
  rw [← Iso.trans_assoc
    (Functor.isoWhiskerLeft (Sheaf.ringedToposTotalLeftPullback R S f)
      (totalLeftPullback_exactIso S T g G bG))
    (Functor.isoWhiskerRight (totalLeftPullback_exactIso R S f F bF) G.mapDerivedCategory)
    (F.mapDerivedCategoryCompIso G ≪≫ NatIso.mapDerivedCategory θ)]
  rw [isoWhiskerLeft_isoWhiskerRight
    (totalLeftPullback_exactIso R S f F bF)
    (totalLeftPullback_exactIso S T g G bG)]
  apply Iso.ext
  apply Localization.natTrans_ext
    (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R)))
    (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
  intro X
  let QX := (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).obj X
  let p := ringedToposPastedPullbackComp f g h (ringedToposIsoSymm e)
  apply (cancel_epi
    ((Sheaf.totalPullbackCompositionComparison f g).hom.app QX)).mp
  have hp_comp :
      (Sheaf.totalPullbackCompositionComparison f g).hom.app QX ≫ p.hom.app QX =
      (Sheaf.totalPullbackTwoMorphismComparison e).hom.app QX := by
    have hsymm : Sheaf.totalPullbackTwoMorphismComparison (ringedToposIsoSymm e) =
        (Sheaf.totalPullbackTwoMorphismComparison e).symm := by
      have ht := Sheaf.totalPullbackTwoMorphismComparison_trans e (ringedToposIsoSymm e)
      have hid : e.trans (ringedToposIsoSymm e) =
          Sheaf.RingedToposMorphism.Iso.refl (Sheaf.RingedToposMorphism.comp f g) := by
        apply Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq
        calc (e.trans (ringedToposIsoSymm e)).toGeometricIso.alpha
            = e.toGeometricIso.alpha ≪≫ e.toGeometricIso.alpha.symm := by
              simp only [Sheaf.RingedToposMorphism.Iso.trans_alpha, ringedToposIsoSymm_alpha]
          _ = Iso.refl _ := by apply Iso.ext; simp
          _ = (Sheaf.RingedToposMorphism.Iso.refl
                (Sheaf.RingedToposMorphism.comp f g)).toGeometricIso.alpha :=
              ((Sheaf.RingedToposMorphism.twoMorphismIdentity_projections _).1).symm
      have hrefl : Sheaf.totalPullbackTwoMorphismComparison
          (Sheaf.RingedToposMorphism.Iso.refl (Sheaf.RingedToposMorphism.comp f g)) =
          Iso.refl _ := by
        have h2 := Sheaf.totalPullbackTwoMorphismComparison_trans
          (Sheaf.RingedToposMorphism.Iso.refl (Sheaf.RingedToposMorphism.comp f g))
          (Sheaf.RingedToposMorphism.Iso.refl (Sheaf.RingedToposMorphism.comp f g))
        have hrr : (Sheaf.RingedToposMorphism.Iso.refl
              (Sheaf.RingedToposMorphism.comp f g)).trans
            (Sheaf.RingedToposMorphism.Iso.refl
              (Sheaf.RingedToposMorphism.comp f g)) =
            Sheaf.RingedToposMorphism.Iso.refl (Sheaf.RingedToposMorphism.comp f g) := by
          apply Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq
          rw [Sheaf.RingedToposMorphism.Iso.trans_alpha,
            Sheaf.RingedToposMorphism.Iso.refl_alpha,
            CategoryTheory.Iso.refl_trans]
        rw [hrr] at h2
        apply Iso.ext
        have h3 := congrArg Iso.hom h2
        exact (cancel_epi (Sheaf.totalPullbackTwoMorphismComparison
          (Sheaf.RingedToposMorphism.Iso.refl
            (Sheaf.RingedToposMorphism.comp f g))).hom).mp
          (by simpa [Category.comp_id] using h3.symm)
      rw [hid, hrefl] at ht
      apply Iso.ext
      exact (cancel_epi (Sheaf.totalPullbackTwoMorphismComparison e).hom).mp
        (by simpa using (congrArg Iso.hom ht).symm)
    have hp_inv : p.inv = (Sheaf.totalPullbackTwoMorphismComparison e).inv ≫
        (Sheaf.totalPullbackCompositionComparison f g).hom := by
      have h := ringedToposPastedPullbackComp_inv.{w} f g h (ringedToposIsoSymm e)
      rw [hsymm] at h
      simpa only [p, Iso.symm_hom] using h
    have hhom : (Sheaf.totalPullbackTwoMorphismComparison e).hom ≫ p.inv =
        (Sheaf.totalPullbackCompositionComparison f g).hom := by
      rw [hp_inv, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    calc
      (Sheaf.totalPullbackCompositionComparison f g).hom.app QX ≫ p.hom.app QX
          = ((Sheaf.totalPullbackTwoMorphismComparison e).hom ≫ p.inv).app QX ≫
              p.hom.app QX := by rw [hhom]
      _ = (Sheaf.totalPullbackTwoMorphismComparison e).hom.app QX ≫
            (p.inv.app QX ≫ p.hom.app QX) := by
              simp only [NatTrans.comp_app, Category.assoc]
      _ = (Sheaf.totalPullbackTwoMorphismComparison e).hom.app QX := by
              unfold CategoryTheory.Sheaf.ringedToposTotalLeftPullback
              rw [Iso.inv_hom_id_app, Category.comp_id]
  apply (cancel_mono (Hfun.mapDerivedCategoryFactors.hom.app X)).mp
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Category.assoc]
  rw [reassoc_of% hp_comp]
  rw [totalLeftPullback_exactIso_app_Q R T h Hfun bH X]
  rw [reassoc_of% (totalPullbackTwoMorphismComparison_cochain e X)]
  rw [← Category.assoc ((F.mapDerivedCategoryCompIso G).hom.app (DerivedCategory.Q.obj X)),
    ← NatTrans.comp_app, ← Iso.trans_hom]
  rw [mapDerivedCategory_comp_iso_app_Q F G Hfun θ X]
  have hnat_ag := (totalLeftPullback_exactIso S T g G bG).hom.naturality
    (F.mapDerivedCategoryFactors.hom.app X)
  simp only [CategoryTheory.Sheaf.ringedToposTotalLeftPullback, Functor.comp_obj] at hnat_ag
  rw [← Category.assoc ((totalLeftPullback_exactIso S T g G bG).hom.app _),
    ← hnat_ag, Category.assoc]
  rw [reassoc_of% (totalLeftPullback_exactIso_app_Q S T g G bG
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj X))]
  simp only [CategoryTheory.Sheaf.ringedToposTotalLeftPullback, Functor.comp_obj]
  rw [← Functor.map_comp_assoc,
    totalLeftPullback_exactIso_app_Q R S f F bF X,
    Functor.map_comp_assoc]
  have hnat_cg := (Sheaf.ringedToposPullbackCochainComparison S T g).naturality
    ((NatIso.mapHomologicalComplex bF (ComplexShape.up ℤ)).hom.app X)
  simp only [CategoryTheory.Sheaf.ringedToposTotalLeftPullback, Functor.comp_obj] at hnat_cg
  rw [reassoc_of% hnat_cg]
  have hcoch := totalPullbackCompositionComparison_cochain f g X
  simp only [CategoryTheory.Sheaf.ringedToposTotalLeftPullback, Functor.comp_obj] at hcoch
  rw [reassoc_of% hcoch]
  congr 1
  simp only [← DerivedCategory.Q.map_comp]
  congr 1
  ext n Y y
  have htri := congrArg (fun η => η.app (X.X n)) hmod
  have hpt := congrArg (fun k => (k.val.app Y).hom y) htri.symm
  simpa [Functor.mapHomologicalComplexCompIso, NatIso.mapHomologicalComplex,
    Category.assoc] using hpt

end HodgeAtoms.Stack
