module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.DegreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.flat_k_resolution_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.module_inverse_image_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.cochainComparison_isIso_of_flat_kflat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion.slice_top_cohomology_general

/-!
# Top cohomology of the derived pullback on single modules

For a morphism of ringed topoi `φ`, the total left derived module pullback `Lφ*`
computes `H⁰(Lφ*(M[0]))` as the ordinary module pullback `φ* M`. The key input is
right exactness of `φ*`: on a flat K-flat resolution `P` of `M[0]`, the cochain
comparison is invertible, and on complexes vanishing in positive degrees the degree-zero
cohomology of the degreewise pullback is a cokernel, which `φ*` preserves.
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The module pullback along a ringed-topos morphism preserves finite colimits: module
inverse image is exact, and scalar extension preserves colimits. -/
theorem modulePullback_preservesFiniteColimits
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    PreservesFiniteColimits (modulePullback R S φ) := by
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
  letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
  letI : (SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
  dsimp only [modulePullback]
  have hInv := (moduleInverseImage_exact φ.geometric R).2
  infer_instance

/-- On a single module `M` placed in degree zero, the cochain comparison of the total left
derived pullback is invertible on `H⁰`. -/
theorem modulePullback_singleCochainComparison_isIso
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    IsIso ((DerivedCategory.homologyFunctor
        (SheafOfModules.{w} (ringCatSheaf S)) 0).map
      ((ringedToposPullbackCochainComparison R S φ).app
        ((CochainComplex.singleFunctor
          (SheafOfModules.{w} (ringCatSheaf R)) 0).obj M))) := by
  let ModR := SheafOfModules.{w} (ringCatSheaf R)
  let ModS := SheafOfModules.{w} (ringCatSheaf S)
  let F := modulePullback R S φ
  let LF := ringedToposTotalLeftPullback R S φ
  let H0 := DerivedCategory.homologyFunctor ModS 0
  let Q := DerivedCategory.Q (C := ModR)
  let X := (CochainComplex.singleFunctor ModR 0).obj M
  let hAdd : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  letI : F.Additive := hAdd
  have hColim : PreservesFiniteColimits F :=
    modulePullback_preservesFiniteColimits R S φ
  letI : PreservesFiniteColimits F := hColim
  have hXzero : ∀ i, 0 < i → IsZero (X.X i) := fun i hi =>
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i (by omega)
  have hXstrict : X.IsStrictlyLE 0 := (CochainComplex.isStrictlyLE_iff X 0).2 hXzero
  obtain ⟨r, hrzero⟩ := (FlatKResolution.exists R).2 X 0 hXzero
  have hPstrict : r.P.IsStrictlyLE 0 := (CochainComplex.isStrictlyLE_iff r.P 0).2 hrzero
  have hcompP : IsIso ((ringedToposPullbackCochainComparison R S φ).app r.P) :=
    cochainComparison_isIso_of_flat_kflat R S φ r.P r.flat_terms r.kFlat
  haveI hcompPH0 : IsIso (H0.map
      ((ringedToposPullbackCochainComparison R S φ).app r.P)) := by
    infer_instance
  have hQtoK : IsIso (Q.map r.toK) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso ModR r.toK).2 r.quasi_iso
  haveI hLFtoK : IsIso (H0.map (LF.map (Q.map r.toK))) := by
    infer_instance
  have hhom : IsIso ((HomologicalComplex.homologyFunctor ModS (ComplexShape.up ℤ) 0).map
      (((F.mapHomologicalComplex (ComplexShape.up ℤ)).map r.toK))) := by
    haveI : QuasiIso r.toK := r.quasi_iso
    exact Stacks.HomologicalComplex.isIso_homologyMap_mapHomologicalComplex_zero F r.toK
  haveI hFtoK : IsIso (H0.map (DerivedCategory.Q.map
      (((F.mapHomologicalComplex (ComplexShape.up ℤ)).map r.toK)))) := by
    let e := DerivedCategory.homologyFunctorFactors ModS 0
    have hnat := e.hom.naturality
      (((F.mapHomologicalComplex (ComplexShape.up ℤ)).map r.toK))
    simp only [Functor.comp_map] at hnat
    have hcomp : IsIso (H0.map (DerivedCategory.Q.map
          (((F.mapHomologicalComplex (ComplexShape.up ℤ)).map r.toK))) ≫
        e.hom.app (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj X))) := by
      rw [hnat]
      exact IsIso.comp_isIso' inferInstance hhom
    haveI : IsIso (H0.map (DerivedCategory.Q.map
        (((F.mapHomologicalComplex (ComplexShape.up ℤ)).map r.toK))) ≫
        e.hom.app (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj X))) := hcomp
    exact IsIso.of_isIso_comp_right _
      (e.hom.app (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj X)))
  have hnatH : H0.map (LF.map (Q.map r.toK)) ≫
      H0.map ((ringedToposPullbackCochainComparison R S φ).app X) =
      H0.map ((ringedToposPullbackCochainComparison R S φ).app r.P) ≫
        H0.map (DerivedCategory.Q.map
          (((F.mapHomologicalComplex (ComplexShape.up ℤ)).map r.toK))) := by
    have hnat := (ringedToposPullbackCochainComparison R S φ).naturality r.toK
    have h := congrArg H0.map hnat
    simpa only [Functor.comp_map, Functor.map_comp] using h
  haveI hprod : IsIso (H0.map (LF.map (Q.map r.toK)) ≫
      H0.map ((ringedToposPullbackCochainComparison R S φ).app X)) := by
    rw [hnatH]
    exact IsIso.comp_isIso' inferInstance inferInstance
  exact IsIso.of_isIso_comp_left (H0.map (LF.map (Q.map r.toK)))
    (H0.map ((ringedToposPullbackCochainComparison R S φ).app X))

/-- On a single module, the total left derived module pullback followed by `H⁰` is naturally
isomorphic to the ordinary module pullback. -/
noncomputable def modulePullback_singleDerivedIso
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] :
    (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) 0) ⋙
        (ringedToposTotalLeftPullback R S φ) ⋙
        DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0 ≅
      modulePullback R S φ := by
  let ModR := SheafOfModules.{w} (ringCatSheaf R)
  let ModS := SheafOfModules.{w} (ringCatSheaf S)
  let F := modulePullback R S φ
  let LF := ringedToposTotalLeftPullback R S φ
  let H0 := DerivedCategory.homologyFunctor ModS 0
  let Q := DerivedCategory.Q (C := ModR)
  let QS := DerivedCategory.Q (C := ModS)
  let S0R := HomologicalComplex.single ModR (ComplexShape.up ℤ) 0
  let S0S := HomologicalComplex.single ModS (ComplexShape.up ℤ) 0
  let hAdd : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  letI : F.Additive := hAdd
  let C := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let targetIso : S0R ⋙ C ⋙ QS ⋙ H0 ≅ F := by
    let eMap : S0R ⋙ C ≅ F ⋙ S0S :=
      HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0
    let eSingle : (S0S ⋙ QS) ⋙ H0 ≅
        (DerivedCategory.singleFunctor ModS 0) ⋙ H0 :=
      Functor.isoWhiskerRight
        (DerivedCategory.singleFunctorIsoCompQ ModS 0).symm H0
    let step1 : S0R ⋙ C ⋙ QS ⋙ H0 ≅ (F ⋙ S0S) ⋙ (QS ⋙ H0) :=
      (Functor.associator S0R C (QS ⋙ H0)).symm ≪≫
        Functor.isoWhiskerRight eMap (QS ⋙ H0)
    let step2 : (F ⋙ S0S) ⋙ (QS ⋙ H0) ≅ F ⋙ S0S ⋙ QS ⋙ H0 :=
      Functor.associator F S0S (QS ⋙ H0)
    let step3 : F ⋙ S0S ⋙ QS ⋙ H0 ≅
        F ⋙ (DerivedCategory.singleFunctor ModS 0 ⋙ H0) :=
      Functor.isoWhiskerLeft F
        ((Functor.associator S0S QS H0).symm ≪≫ eSingle)
    let step4 : F ⋙ (DerivedCategory.singleFunctor ModS 0 ⋙ H0) ≅ F :=
      Functor.isoWhiskerLeft F
          (DerivedCategory.singleFunctorCompHomologyFunctorIso ModS 0) ≪≫
        Functor.rightUnitor F
    exact step1 ≪≫ step2 ≪≫ step3 ≪≫ step4
  let alpha :
      (DerivedCategory.singleFunctor ModR 0) ⋙ LF ⋙ H0 ⟶ F :=
    { app := fun M => by
        change H0.obj (LF.obj (Q.obj (S0R.obj M))) ⟶ F.obj M
        exact H0.map ((ringedToposPullbackCochainComparison R S φ).app (S0R.obj M)) ≫
          targetIso.hom.app M
      naturality := by
        intro M N f
        let XM := S0R.obj M
        let XN := S0R.obj N
        have hcompNat := (ringedToposPullbackCochainComparison R S φ).naturality
          (S0R.map f)
        have hcompNatH := congrArg H0.map hcompNat
        simp only [Functor.comp_map, Functor.map_comp] at hcompNatH
        have ht := targetIso.hom.naturality f
        simp only [Functor.comp_map] at ht
        have hsingleMap : (DerivedCategory.singleFunctor ModR 0).map f =
            Q.map (S0R.map f) :=
          (DerivedCategory.Q_map_single_map (C := ModR) 0 f).symm
        calc
          ((DerivedCategory.singleFunctor ModR 0) ⋙ LF ⋙ H0).map f ≫
              (H0.map ((ringedToposPullbackCochainComparison R S φ).app XN) ≫
                targetIso.hom.app N) =
            (H0.map (LF.map (Q.map (S0R.map f))) ≫
              H0.map ((ringedToposPullbackCochainComparison R S φ).app XN)) ≫
                targetIso.hom.app N := by
              simp only [Functor.comp_map]
              rw [hsingleMap]
              simp only [Category.assoc]
          _ = (H0.map ((ringedToposPullbackCochainComparison R S φ).app XM) ≫
                H0.map (QS.map (C.map (S0R.map f)))) ≫ targetIso.hom.app N := by
              rw [hcompNatH]
          _ = H0.map ((ringedToposPullbackCochainComparison R S φ).app XM) ≫
                (H0.map (QS.map (C.map (S0R.map f))) ≫ targetIso.hom.app N) :=
              Category.assoc _ _ _
          _ = H0.map ((ringedToposPullbackCochainComparison R S φ).app XM) ≫
                (targetIso.hom.app M ≫ F.map f) := by
              rw [ht]
          _ = (H0.map ((ringedToposPullbackCochainComparison R S φ).app XM) ≫
                targetIso.hom.app M) ≫ F.map f :=
              (Category.assoc _ _ _).symm }
  haveI hiso : ∀ M, IsIso (alpha.app M) := fun M => by
    dsimp only [alpha]
    haveI := modulePullback_singleCochainComparison_isIso R S φ M
    exact IsIso.comp_isIso' inferInstance inferInstance
  refine NatIso.ofComponents (fun M => asIso (alpha.app M)) (fun {M N} f => ?_)
  simpa using alpha.naturality f

/-- For a complex `C` bounded above in degree `n`, the `n`-th cohomology of its total left
derived module pullback is the ordinary module pullback of `Hⁿ(C)`. -/
noncomputable def ringedToposTotalLeftPullback_homologyIso
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (n : ℤ) (C : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R)))
    [C.IsLE n] :
    (DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) n).obj
        ((ringedToposTotalLeftPullback R S φ).obj C) ≅
      (modulePullback R S φ).obj
        ((DerivedCategory.homologyFunctor
          (SheafOfModules.{w} (ringCatSheaf R)) n).obj C) := by
  let ModR := SheafOfModules.{w} (ringCatSheaf R)
  let ModS := SheafOfModules.{w} (ringCatSheaf S)
  let L := ringedToposTotalLeftPullback R S φ
  let F := modulePullback R S φ
  let hAdd : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  letI : F.Additive := hAdd
  let hStr := ringedToposTotalLeftPullback_structures R S φ
  letI : L.CommShift ℤ := Classical.choose hStr.1
  haveI : L.IsTriangulated := Classical.choose_spec hStr.1
  exact HodgeAtoms.homologyTopLeftDerivedIso L F hStr.2.1
    (modulePullback_singleDerivedIso R S φ) n C

/-- The isomorphism `ringedToposTotalLeftPullback_homologyIso` is natural in `C` on objects
bounded above in degree `n`. -/
theorem ringedToposTotalLeftPullback_homologyIso_hom_naturality
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (n : ℤ) {C C' : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))}
    [C.IsLE n] [C'.IsLE n]
    (f : C ⟶ C') :
    (DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) n).map
        ((ringedToposTotalLeftPullback R S φ).map f) ≫
        (ringedToposTotalLeftPullback_homologyIso R S φ n C').hom =
      (ringedToposTotalLeftPullback_homologyIso R S φ n C).hom ≫
        (modulePullback R S φ).map
          ((DerivedCategory.homologyFunctor
            (SheafOfModules.{w} (ringCatSheaf R)) n).map f) := by
  let ModR := SheafOfModules.{w} (ringCatSheaf R)
  let ModS := SheafOfModules.{w} (ringCatSheaf S)
  let L := ringedToposTotalLeftPullback R S φ
  let F := modulePullback R S φ
  let hAdd : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  letI : F.Additive := hAdd
  let hStr := ringedToposTotalLeftPullback_structures R S φ
  letI : L.CommShift ℤ := Classical.choose hStr.1
  haveI : L.IsTriangulated := Classical.choose_spec hStr.1
  exact HodgeAtoms.homologyTopLeftDerivedIso_hom_naturality L F hStr.2.1
    (modulePullback_singleDerivedIso R S φ) n f

end CategoryTheory.Sheaf

