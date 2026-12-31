module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.flasque_ulift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.native_zariski_module_lift_injective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseShortExact
public import StacksFrontier.Algebra.Homology.DerivedCategory.AcyclicObjects
public import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowExactEquivalence
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SiteEquivalenceTransport
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SectionsComponents
public import StacksFrontier.Topology.Sheaves.Cohomology.CechVanishingCriteria.FromCechVanishing
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftFiniteColimits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_k_injective_replacement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open HodgeAtoms.Flasque

namespace HodgeAtoms.Flasque

universe u w

private lemma sectionwise_surjective_of_toSheaf_map {T : Type u} [TopologicalSpace T]
    (R : Sheaf (Opens.grothendieckTopology T) RingCat.{u+1})
    {M N : SheafOfModules.{u+1} R} (q : M ⟶ N)
    (h : ∀ U : (Opens T)ᵒᵖ,
      Function.Surjective (((SheafOfModules.toSheaf R).map q).hom.app U)) :
    ∀ U : (Opens T)ᵒᵖ, Function.Surjective (q.val.app U).hom := by
  intro U x
  obtain ⟨y, hy⟩ := h U x
  refine ⟨y, ?_⟩
  exact hy

private lemma surjective_val_app_of_iso_square {C : Type*} [Category* C]
    {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{w}) {M M' N N' : SheafOfModules.{w} R}
    (q : M ⟶ N) (q' : M' ⟶ N') (eM : M ≅ M') (eN : N ≅ N')
    (hcomm : eM.hom ≫ q' = q ≫ eN.hom)
    (hq' : ∀ U : Cᵒᵖ, Function.Surjective (q'.val.app U).hom) :
    ∀ U : Cᵒᵖ, Function.Surjective (q.val.app U).hom := by
  intro U y
  have hMiso : IsIso (eM.hom.val.app U) := by
    have h := (SheafOfModules.evaluation.{w} R U).map_isIso eM.hom
    change IsIso ((SheafOfModules.evaluation.{w} R U).map eM.hom) at h
    exact h
  have hNiso : IsIso (eN.hom.val.app U) := by
    have h := (SheafOfModules.evaluation.{w} R U).map_isIso eN.hom
    change IsIso ((SheafOfModules.evaluation.{w} R U).map eN.hom) at h
    exact h
  let eMv := eM.hom.val.app U
  let eNv := eN.hom.val.app U
  have hNbij : Function.Bijective eNv.hom :=
    (ConcreteCategory.isIso_iff_bijective eNv).1 hNiso
  have hMbij : Function.Bijective eMv.hom :=
    (ConcreteCategory.isIso_iff_bijective eMv).1 hMiso
  let y' := eNv.hom y
  obtain ⟨x', hx'⟩ := hq' U y'
  obtain ⟨x, hx⟩ := hMbij.2 x'
  refine ⟨x, ?_⟩
  have hcommU := congrArg (fun f => f.val.app U) hcomm
  have hfun : eNv.hom ((q.val.app U).hom x) = eNv.hom y := by
    have := congrArg (fun (f : M.val.obj U ⟶ N'.val.obj U) => f.hom x) hcommU
    simpa [eMv, eNv, hx, hx', y'] using this.symm
  exact hNbij.1 hfun


private lemma sectionwise_surjective_of_reindexEquiv_functor (X : Scheme.{u})
    {M N : SheafOfModules.{u+1} (liftedRing X)} (q : M ⟶ N)
    (h : ∀ U : (X.Opens)ᵒᵖ,
      Function.Surjective (((SheafOfModules.toSheaf (liftedRingSmall X)).map
        ((liftedRing_reindexEquiv X).functor.map q)).hom.app U)) :
    ∀ U : (AsSmall.{u+1} X.Opens)ᵒᵖ, Function.Surjective (q.val.app U).hom := by
  have hsmall : ∀ U : (X.Opens)ᵒᵖ,
      Function.Surjective ((((liftedRing_reindexEquiv X).functor.map q).val.app U).hom) :=
    sectionwise_surjective_of_toSheaf_map (liftedRingSmall X)
      ((liftedRing_reindexEquiv X).functor.map q) h
  have hq' : ∀ V : (AsSmall.{u+1} X.Opens)ᵒᵖ,
      Function.Surjective
        ((((liftedRing_reindexEquiv X).inverse.map
          ((liftedRing_reindexEquiv X).functor.map q)).val.app V).hom) := by
    intro V x
    obtain ⟨y, hy⟩ := hsmall
      (op ((AsSmall.equiv.{u, u, u+1} (C := X.Opens)).inverse.obj V.unop)) x
    refine ⟨y, ?_⟩
    have hcommElem :
        (((liftedRing_reindexEquiv X).inverse.map
          ((liftedRing_reindexEquiv X).functor.map q)).val.app V y) =
        (((liftedRing_reindexEquiv X).functor.map q).val.app
          (op ((AsSmall.equiv.{u, u, u+1} (C := X.Opens)).inverse.obj V.unop))) y := rfl
    exact hcommElem.trans hy
  let eM : M ≅ (liftedRing_reindexEquiv X).inverse.obj
      ((liftedRing_reindexEquiv X).functor.obj M) :=
    (liftedRing_reindexEquiv X).unitIso.app M
  let eN : N ≅ (liftedRing_reindexEquiv X).inverse.obj
      ((liftedRing_reindexEquiv X).functor.obj N) :=
    (liftedRing_reindexEquiv X).unitIso.app N
  have hcomm : eM.hom ≫ (liftedRing_reindexEquiv X).inverse.map
        ((liftedRing_reindexEquiv X).functor.map q) = q ≫ eN.hom :=
    (liftedRing_reindexEquiv X).unit_naturality q
  exact surjective_val_app_of_iso_square (R := liftedRing X) q
    ((liftedRing_reindexEquiv X).inverse.map ((liftedRing_reindexEquiv X).functor.map q))
    eM eN hcomm hq'


private lemma epi_moduleDirectImage_map_of_sectionwise_surjective {X S : Scheme.{u}}
    (f : X ⟶ S)
    {M N : SheafOfModules.{u+1} (liftedRing X)} (q : M ⟶ N)
    (hq : ∀ U : (AsSmall.{u+1} X.Opens)ᵒᵖ,
      Function.Surjective (q.val.app U).hom) :
    Epi ((Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).map q) := by
  let φ := zariskiLiftedRingedToposMorphism.{u,u+1} f
  let RX := liftedRing X
  let eS : S.Opens ≌ AsSmall.{u+1} S.Opens := AsSmall.equiv
  let eX : X.Opens ≌ AsSmall.{u+1} X.Opens := AsSmall.equiv
  let JS0 := Opens.grothendieckTopology S
  let JX0 := Opens.grothendieckTopology X
  let J := eS.inverse.inducedTopology JS0
  let K := eX.inverse.inducedTopology JX0
  have hDenseX : eX.functor.IsDenseSubsite JX0 K := by
    change (AsSmall.up : X.Opens ⥤ AsSmall.{u+1} X.Opens).IsDenseSubsite JX0 K
    simpa only [K, eX, CategoryTheory.AsSmall.equiv_inverse] using
      (Stacks.CategoryTheory.AsSmall.isDenseSubsite_up_inducedTopology (C := X.Opens) JX0)
  letI : eX.functor.IsDenseSubsite JX0 K := hDenseX
  let Gsite := Opens.map f.base ⋙ eX.functor
  letI : Gsite.IsContinuous JS0 K :=
    Functor.isContinuous_comp (Opens.map f.base) eX.functor JS0 JX0 K
  let Fsite := eS.inverse ⋙ Gsite
  letI : Fsite.IsContinuous J K :=
    Functor.isContinuous_comp eS.inverse Gsite J JS0 K
  have hR : φ.geometric.R = Fsite.sheafPushforwardContinuous (Type (u+1)) J K := by
    dsimp only [φ, Fsite, J, K, eS, eX, JS0, JX0, Gsite, AsSmall.equiv,
      zariskiLiftedRingedToposMorphism]
  have hunder : ∀ U : (AsSmall.{u+1} X.Opens)ᵒᵖ,
      Function.Surjective
        (((((SheafOfModules.toSheaf RX) ⋙
          sheafCompose K (forget AddCommGrpCat.{u+1})).map q).hom.app U)) := by
    intro U x
    obtain ⟨y, hy⟩ := hq U x
    refine ⟨y, ?_⟩
    change (q.val.app U).hom y = x
    exact hy
  refine Stacks.SheafOfModules.epi_of_sectionwise_surjective _ ?_
  intro V x
  have hpush : Function.Surjective
      (((φ.geometric.R.map
        (((SheafOfModules.toSheaf RX) ⋙
          sheafCompose K (forget AddCommGrpCat.{u+1})).map q)).hom.app V)) := by
    rw [hR]
    rw [CategoryTheory.Functor.sheafPushforwardContinuous_map_hom_app]
    exact hunder (op (Fsite.obj V.unop))
  obtain ⟨t, ht⟩ := hpush x
  refine ⟨t, ?_⟩
  rw [CategoryTheory.Sheaf.moduleDirectImage_map_app φ q V t]
  exact ht


private lemma isFlasqueSheaf_reindexEquiv_functor (X : Scheme.{u})
    (N : SheafOfModules.{u+1} (liftedRing X))
    (hN : IsFlasqueSheaf ((SheafOfModules.toSheaf (liftedRing X)).obj N)) :
    IsFlasqueSheaf ((SheafOfModules.toSheaf (liftedRingSmall X)).obj
      ((liftedRing_reindexEquiv X).functor.obj N)) := by
  refine (isFlasqueSheaf_iff _).2 ?_
  intro U V i
  have hmap := liftedRing_reindexEquiv_functor_toSheaf_map X N i
  rw [hmap]
  exact hN.epi ((AsSmall.up.map i.unop).op)

theorem moduleDirectImage_lifted_additive {X S : Scheme.{u}} (f : X ⟶ S) :
    (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).Additive := by
  let RX := liftedRing X
  letI : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} RX) := zariskiHasDerivedCategory X
  letI : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (liftedRing S)) :=
    zariskiHasDerivedCategory S
  exact (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.hasRightDerived_of_kInjectiveReplacement
    (zariskiLiftedRingedToposMorphism.{u,u+1} f)
    (fun K => unbounded_k_injective_replacement _ _ RX K)).choose

theorem moduleDirectImage_lifted_preservesFiniteLimits {X S : Scheme.{u}} (f : X ⟶ S) :
    Limits.PreservesFiniteLimits
      (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)) := by
  let RS := (zariskiLiftedCommRingSheaf.{u,u+1} S).1
  let RX := (zariskiLiftedCommRingSheaf.{u,u+1} X).1
  let φ := zariskiLiftedRingedToposMorphism.{u,u+1} f
  let adj := Sheaf.modulePullbackDirectImageAdjunction RS RX φ
  exact @Limits.PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _ _ _ _ _
    adj.rightAdjoint_preservesLimits


theorem flasqueSheaf_moduleDirectImage_rightAcyclic {X S : Scheme.{u}} (f : X ⟶ S)
    (N : SheafOfModules.{u+1} (liftedRing X))
    (hN : IsFlasqueSheaf ((SheafOfModules.toSheaf (liftedRing X)).obj N)) :
    letI : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (liftedRing X)) :=
      zariskiHasDerivedCategory X
    letI : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (liftedRing S)) :=
      zariskiHasDerivedCategory S
    letI : (Sheaf.moduleDirectImage
        (zariskiLiftedRingedToposMorphism.{u,u+1} f)).Additive :=
      moduleDirectImage_lifted_additive f
    Stacks.CategoryTheory.Functor.rightAcyclic
      (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)) N := by
  letI : (Sheaf.moduleDirectImage
      (zariskiLiftedRingedToposMorphism.{u,u+1} f)).Additive :=
    moduleDirectImage_lifted_additive f
  letI : Limits.PreservesFiniteLimits
      (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)) :=
    moduleDirectImage_lifted_preservesFiniteLimits f
  letI : ((Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).mapHomotopyCategoryPlus ⋙
        DerivedCategory.Plus.Qh).HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso (SheafOfModules.{u+1} (liftedRing X))) :=
    Stacks.CategoryTheory.Functor.hasRightDerivedFunctor_mapHomotopyCategoryPlus_of_enoughInjectives
      (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f))
  let I : ObjectProperty (SheafOfModules.{u+1} (liftedRing X)) := fun M =>
    IsFlasqueSheaf ((SheafOfModules.toSheaf (liftedRingSmall X)).obj
      ((liftedRing_reindexEquiv X).functor.obj M))
  refine Stacks.CategoryTheory.Functor.le_rightAcyclic
    (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)) I ?_ ?_ N
    (isFlasqueSheaf_reindexEquiv_functor X N hN)
  · intro M
    let : IsGrothendieckAbelian.{u+1}
        (SheafOfModules.{u+1} (liftedRing X)) := inferInstance
    obtain ⟨p⟩ := EnoughInjectives.presentation M
    refine ⟨p.J, ?_, p.f, p.mono⟩
    letI : Injective p.J := p.injective
    haveI : Injective ((liftedRing_reindexEquiv X).functor.obj p.J) := inferInstance
    exact (flasqueSheaf_iff_topCat _).2
      (Stacks.Cohomology.isFlasque_of_injective_module (liftedRingSmall X) _)
  · intro Sseq hS h1 h2
    let Fsmall : SheafOfModules.{u+1} (liftedRing X) ⥤
        Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u+1} :=
      (liftedRing_reindexEquiv X).functor ⋙ SheafOfModules.toSheaf (liftedRingSmall X)
    letI : HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u+1} :=
      Stacks.Topology.hasSheafify_opens.{u+1, u} (TopCat.of X)
    letI : (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u+1} :=
      Stacks.Cohomology.CechVanishing.wEqualsLocallyBijectiveOpensUnivLE.{u+1, u}
    letI : Abelian (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u+1}) :=
      CategoryTheory.sheafIsAbelian
    let hEex := Stacks.AlgebraicGeometry.Space.exact_functor_of_equivalence
      (liftedRing_reindexEquiv X)
    letI : (liftedRing_reindexEquiv X).functor.Additive := hEex.1
    letI : Limits.PreservesFiniteLimits (liftedRing_reindexEquiv X).functor := hEex.2.1
    letI : Limits.PreservesFiniteColimits (liftedRing_reindexEquiv X).functor := hEex.2.2
    letI : (SheafOfModules.toSheaf (liftedRingSmall X)).PreservesZeroMorphisms :=
      ⟨fun _ _ => rfl⟩
    letI : Limits.PreservesFiniteLimits (SheafOfModules.toSheaf (liftedRingSmall X)) :=
      inferInstance
    letI : Limits.PreservesFiniteColimits (SheafOfModules.toSheaf (liftedRingSmall X)) :=
      Stacks.SheafOfModules.toSheaf_preservesFiniteColimits (R := liftedRingSmall X)
    let S0 : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u+1}) :=
      Sseq.map Fsmall
    have hS0 : S0.ShortExact := hS.map_of_exact Fsmall
    have h1' : IsFlasqueSheaf S0.X₁ := h1
    have h2' : IsFlasqueSheaf S0.X₂ := h2
    obtain ⟨hsurjSmall, h3Small⟩ :=
      flasqueSheaf_shortExact_sections_and_cokernel S0 hS0 h1' h2'
    refine ⟨h3Small, ?_⟩
    have hsec : ∀ U : (AsSmall.{u+1} X.Opens)ᵒᵖ,
        Function.Surjective (Sseq.g.val.app U).hom :=
      sectionwise_surjective_of_reindexEquiv_functor X Sseq.g hsurjSmall
    have hEpi : Epi ((Sheaf.moduleDirectImage
        (zariskiLiftedRingedToposMorphism.{u,u+1} f)).map Sseq.g) :=
      epi_moduleDirectImage_map_of_sectionwise_surjective f Sseq.g hsec
    letI : Epi ((Sheaf.moduleDirectImage
        (zariskiLiftedRingedToposMorphism.{u,u+1} f)).map Sseq.g) := hEpi
    exact hS.map_of_epi (Sheaf.moduleDirectImage
      (zariskiLiftedRingedToposMorphism.{u,u+1} f))

end HodgeAtoms.Flasque