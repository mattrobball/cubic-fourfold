module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.complexified_tangent_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.integral_rational_model_comparison
import HodgeConjecture.Lemmas.Topology.Dimension.Basic
import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory MonoidalClosed
open scoped Simplicial

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- Pullback along a compatible isomorphism of smooth connected projective complex varieties
sends the complexified first Chern class of the tangent bundle of `Y'` to that of `Y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.tangent_chern_class_invariance"]
theorem complexifiedTangentChernClass_iso_invariance
    (Y Y' : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) :
    let eTop : TopCat.of Y.analyticPoint ⟶ TopCat.of Y'.analyticPoint :=
      complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)
    Singular.cohomologyMap ℂ 2 eTop (complexifiedTangentChernClass Y') =
      complexifiedTangentChernClass Y := by
  classical
  intro eTop
  -- Equal dimensions via homeomorphism
  have hOrderIso : Y.over.left ≃o Y'.over.left :=
    { toEquiv := e.hom.homeomorph.toEquiv
      map_rel_iff' := fun {a b} => by
        simp only [Scheme.le_iff_specializes]
        exact ⟨fun h => by
          have h' : e.hom.homeomorph b ⤳ e.hom.homeomorph a := h
          have h'' := h'.map e.hom.homeomorph.symm.continuous
          rwa [e.hom.homeomorph.symm_apply_apply, e.hom.homeomorph.symm_apply_apply] at h'',
          fun h => h.map e.hom.homeomorph.continuous⟩ }
  have hdim : TopologicalSpace.dim Y.over.left = TopologicalSpace.dim Y'.over.left := by
    rw [TopologicalSpace.dim_eq_krullDim, TopologicalSpace.dim_eq_krullDim,
      Order.krullDim_eq_of_orderIso hOrderIso]
  -- Helper: isomorphism on ihom from isomorphism in the first argument
  have ihomPreIso : ∀ {X : Scheme} {M N P : X.Modules} (iso : M ≅ N),
      (ihom M).obj P ≅ (ihom N).obj P := fun {X M N P} iso =>
    { hom := (MonoidalClosed.pre iso.inv).app P
      inv := (MonoidalClosed.pre iso.hom).app P
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, iso.hom_inv_id, MonoidalClosed.pre_id]
        rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, iso.inv_hom_id, MonoidalClosed.pre_id]
        rfl }
  -- Step 1: Integral tangent first Chern class invariance at common dimension d
  have hIntGen : ∀ (d d' : ℕ) (hdd' : d = d')
      [SmoothOfRelativeDimension d Y.over.hom] [SmoothOfRelativeDimension d' Y'.over.hom],
      Singular.cohomologyMap ℤ 2 eTop (tangentFirstChernClass Y'.over d').1 =
        (tangentFirstChernClass Y.over d).1 := by
    intro d d' hdd' _ _
    subst hdd'
    let : Y.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨Y.structureMap⟩
    let : Y'.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨Y'.structureMap⟩
    let : e.hom.IsOver (Spec (CommRingCat.of ℂ)) := ⟨he⟩
    have hSmoothY' : Smooth (Y'.scheme ↘ Spec (CommRingCat.of ℂ)) :=
      SmoothOfRelativeDimension.smooth d Y'.over.hom
    -- 1a. Pullback of relative differentials is isomorphic to relative differentials
    have hCotIso : IsIso (TauCeti.AlgebraicGeometry.cotangentMap ℂ e.hom) := by
      rw [TauCeti.AlgebraicGeometry.cotangentMap_of_isOpenImmersion]
      infer_instance
    let cotIso : (Scheme.Modules.pullback e.hom).obj (Y'.scheme.relativeDifferentials ℂ) ≅
        Y.scheme.relativeDifferentials ℂ :=
      asIso (TauCeti.AlgebraicGeometry.cotangentMap ℂ e.hom)
    -- 1b. Pullback of canonicalSheaf Y' d is isomorphic to canonicalSheaf Y d
    have hQcoh : (Y'.scheme.relativeDifferentials ℂ).IsQuasicoherent :=
      TauCeti.AlgebraicGeometry.isQuasicoherent_relativeDifferentials ℂ Y'.scheme
    haveI : (Y'.scheme.relativeDifferentials ℂ).IsQuasicoherent := hQcoh
    have hExtPullIso : IsIso ((Scheme.Modules.pullbackExteriorPowerComparison e.hom d).app
        (Y'.scheme.relativeDifferentials ℂ)) :=
      inferInstance
    let extPullIso : (Scheme.Modules.pullback e.hom).obj (canonicalSheaf Y'.over d) ≅
        (SheafOfModules.exteriorPower Y.scheme.sheaf d).obj
          ((Scheme.Modules.pullback e.hom).obj (Y'.scheme.relativeDifferentials ℂ)) :=
      @asIso _ _ _ _ ((Scheme.Modules.pullbackExteriorPowerComparison e.hom d).app
        (Y'.scheme.relativeDifferentials ℂ)) hExtPullIso
    let canIso : (Scheme.Modules.pullback e.hom).obj (canonicalSheaf Y'.over d) ≅
        canonicalSheaf Y.over d :=
      extPullIso ≪≫ (SheafOfModules.exteriorPower Y.scheme.sheaf d).mapIso cotIso
    -- 1c. Pullback of dual canonical sheaf is isomorphic to dual canonical sheaf
    let FLFCan : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Y'.scheme :=
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower Y'.scheme d).obj
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials ℂ Y'.scheme)
    have hFLFObj : FLFCan.obj = canonicalSheaf Y'.over d := by
      change ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower Y'.scheme d).obj
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials ℂ Y'.scheme)).obj = _
      rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower_obj_obj,
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials_obj]
      rfl
    let pullIhom := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackIhomIso
      FLFCan e.hom).app (SheafOfModules.unit Y'.scheme.ringCatSheaf)
    let dualIso : (Scheme.Modules.pullback e.hom).obj
          ((ihom (canonicalSheaf Y'.over d)).obj (SheafOfModules.unit Y'.scheme.ringCatSheaf)) ≅
        (ihom (canonicalSheaf Y.over d)).obj (SheafOfModules.unit Y.scheme.ringCatSheaf) :=
      (Scheme.Modules.pullback e.hom).mapIso (ihomPreIso (eqToIso hFLFObj.symm)) ≪≫
        pullIhom ≪≫
        ihomPreIso ((Scheme.Modules.pullback e.hom).mapIso (eqToIso hFLFObj) ≪≫ canIso) ≪≫
        (ihom (canonicalSheaf Y.over d)).mapIso (Scheme.Modules.pullbackObjUnitIso e.hom)
    let LY : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme :=
      ⟨(ihom (canonicalSheaf Y.over d)).obj (SheafOfModules.unit Y.scheme.ringCatSheaf),
        (determinant_tangent_iso_dual_canonical Y.over d).2⟩
    let LY' : TauCeti.AlgebraicGeometry.InvertibleSheaf Y'.scheme :=
      ⟨(ihom (canonicalSheaf Y'.over d)).obj (SheafOfModules.unit Y'.scheme.ringCatSheaf),
        (determinant_tangent_iso_dual_canonical Y'.over d).2⟩
    let : T2Space (ComplexPoint Y.over) :=
      ComplexPoint.t2Space_of_pair_mem_affineOpen Y.over (fun z w =>
        ProjectiveSpace.Presentation.pair_mem_affineOpen
          (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := Y.over.hom))) z w)
    let : T2Space (ComplexPoint Y'.over) :=
      ComplexPoint.t2Space_of_pair_mem_affineOpen Y'.over (fun z w =>
        ProjectiveSpace.Presentation.pair_mem_affineOpen
          (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := Y'.over.hom))) z w)
    let : SecondCountableTopology (ComplexPoint Y.over) :=
      ComplexPoint.secondCountableTopology Y.over
    let : SecondCountableTopology (ComplexPoint Y'.over) :=
      ComplexPoint.secondCountableTopology Y'.over
    have hpb := algebraicLineBundleFirstChernClass_pullback Y.over Y'.over d d
      (Over.homMk e.hom he : Y.over ⟶ Y'.over) LY'
    have hiso := algebraicLineBundleFirstChernClass_of_iso Y.over d
      (L := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj LY')
      (M := LY) ⟨dualIso⟩
    exact hpb.trans hiso
  -- Step 2: Naturality of singularCochainULiftIso, singularCoefficientChange, and integralToRationalCohomology
  have hULiftCochainNat : ∀ (k : Type) [CommRing k] {X Z : TopCat.{0}} (f : X ⟶ Z),
      TopCat.singularCochainComplexMap (R := ModuleCat.of k (ULift.{0} k)) (k := k)
          (M := ModuleCat.of k (ULift.{0} k)) f ≫ (singularCochainULiftIso k X).1.hom =
        (singularCochainULiftIso k Z).1.hom ≫
          TopCat.singularCochainComplexMap (R := ModuleCat.of k k) (k := k)
            (M := ModuleCat.of k k) f := by
    intro k _ X Z f
    ext m g
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    let BU := ModuleCat.of k (ULift.{0} k)
    let B := ModuleCat.of k k
    have hL := (singularCochainULiftIso k X).2 m
      (((TopCat.singularCochainComplexMap (R := BU) (k := k) (M := BU) f).f m).hom g) σ
    have hR := (singularCochainULiftIso k Z).2 m g ((TopCat.toSSet.map f).app _ σ)
    have hChainU : SSet.ιChainComplex (R := BU) (TopCat.toSSet.obj X) σ ≫
        ((TopCat.singularCochainComplexMap (R := BU) (k := k) (M := BU) f).f m).hom g =
        SSet.ιChainComplex (R := BU) (TopCat.toSSet.obj Z) ((TopCat.toSSet.map f).app _ σ) ≫ g := by
      have h1 : SSet.ιChainComplex (R := BU) (TopCat.toSSet.obj X) σ ≫
          (((SSet.chainComplexFunctor (ModuleCat.{0} k)).obj BU).map (TopCat.toSSet.map f)).f m =
          SSet.ιChainComplex (R := BU) (TopCat.toSSet.obj Z) ((TopCat.toSSet.map f).app _ σ) :=
        SSet.ι_chainComplexMap_f (TopCat.toSSet.obj X) (TopCat.toSSet.obj Z) (TopCat.toSSet.map f) BU σ
      calc
        SSet.ιChainComplex (R := BU) (TopCat.toSSet.obj X) σ ≫
            (((SSet.chainComplexFunctor (ModuleCat.{0} k)).obj BU).map (TopCat.toSSet.map f)).f m ≫ g
            = (SSet.ιChainComplex (R := BU) (TopCat.toSSet.obj X) σ ≫
                (((SSet.chainComplexFunctor (ModuleCat.{0} k)).obj BU).map (TopCat.toSSet.map f)).f m) ≫ g :=
          (Category.assoc _ _ _).symm
        _ = _ := congrArg (· ≫ g) h1
    have hChain : SSet.ιChainComplex (R := B) (TopCat.toSSet.obj X) σ ≫
        ((TopCat.singularCochainComplexMap (R := B) (k := k) (M := B) f).f m).hom
          (((singularCochainULiftIso k Z).1.hom.f m).hom g) =
        SSet.ιChainComplex (R := B) (TopCat.toSSet.obj Z) ((TopCat.toSSet.map f).app _ σ) ≫
          (((singularCochainULiftIso k Z).1.hom.f m).hom g) := by
      have h1 : SSet.ιChainComplex (R := B) (TopCat.toSSet.obj X) σ ≫
          (((SSet.chainComplexFunctor (ModuleCat.{0} k)).obj B).map (TopCat.toSSet.map f)).f m =
          SSet.ιChainComplex (R := B) (TopCat.toSSet.obj Z) ((TopCat.toSSet.map f).app _ σ) :=
        SSet.ι_chainComplexMap_f (TopCat.toSSet.obj X) (TopCat.toSSet.obj Z) (TopCat.toSSet.map f) B σ
      calc
        SSet.ιChainComplex (R := B) (TopCat.toSSet.obj X) σ ≫
            (((SSet.chainComplexFunctor (ModuleCat.{0} k)).obj B).map (TopCat.toSSet.map f)).f m ≫
              (((singularCochainULiftIso k Z).1.hom.f m).hom g)
            = (SSet.ιChainComplex (R := B) (TopCat.toSSet.obj X) σ ≫
                (((SSet.chainComplexFunctor (ModuleCat.{0} k)).obj B).map (TopCat.toSSet.map f)).f m) ≫
              (((singularCochainULiftIso k Z).1.hom.f m).hom g) :=
          (Category.assoc _ _ _).symm
        _ = _ := congrArg (· ≫ _) h1
    change (SSet.ιChainComplex (R := B) (TopCat.toSSet.obj X) σ ≫
        ((singularCochainULiftIso k X).1.hom.f m).hom
          (((TopCat.singularCochainComplexMap (R := BU) (k := k) (M := BU) f).f m).hom g)).hom 1 =
      (SSet.ιChainComplex (R := B) (TopCat.toSSet.obj X) σ ≫
        ((TopCat.singularCochainComplexMap (R := B) (k := k) (M := B) f).f m).hom
          (((singularCochainULiftIso k Z).1.hom.f m).hom g)).hom 1
    rw [hL, hChainU, hChain, hR]
  have hULiftCochainInvNat : ∀ (k : Type) [CommRing k] {X Z : TopCat.{0}} (f : X ⟶ Z),
      TopCat.singularCochainComplexMap (R := ModuleCat.of k k) (k := k)
          (M := ModuleCat.of k k) f ≫ (singularCochainULiftIso k X).1.inv =
        (singularCochainULiftIso k Z).1.inv ≫
          TopCat.singularCochainComplexMap (R := ModuleCat.of k (ULift.{0} k)) (k := k)
            (M := ModuleCat.of k (ULift.{0} k)) f := by
    intro k _ X Z f
    rw [Iso.comp_inv_eq, Category.assoc, hULiftCochainNat k f, Iso.inv_hom_id_assoc]
  have hCoeffChangeCochainNat : ∀ {k k' : Type} [CommRing k] [CommRing k'] (φ : k →+* k')
      {X Z : TopCat.{0}} (f : X ⟶ Z),
      TopCat.singularCochainComplexMap (R := ModuleCat.of k (ULift.{0} k)) (k := k)
          (M := ModuleCat.of k (ULift.{0} k)) f ≫ (singularCoefficientChange φ X).1.1 =
        (singularCoefficientChange φ Z).1.1 ≫
          ((ModuleCat.restrictScalars.{0} φ).mapHomologicalComplex (ComplexShape.up ℕ)).map
            (TopCat.singularCochainComplexMap (R := ModuleCat.of k' (ULift.{0} k')) (k := k')
              (M := ModuleCat.of k' (ULift.{0} k')) f) := by
    intro k k' _ _ φ X Z f
    ext m g
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro u
    have hu : u = u.down • (ULift.up 1 : ULift.{0} k') := by
      apply ULift.ext; exact (mul_one u.down).symm
    rw [hu, map_smul, map_smul]
    congr 1
    apply ULift.ext
    let B := ModuleCat.of k (ULift.{0} k)
    let B' := ModuleCat.of k' (ULift.{0} k')
    have hL := (singularCoefficientChange φ X).2.1 m
      (((TopCat.singularCochainComplexMap (R := B) (k := k) (M := B) f).f m).hom g) σ
    have hR := (singularCoefficientChange φ Z).2.1 m g ((TopCat.toSSet.map f).app _ σ)
    have hChain1 : SSet.ιChainComplex (R := B) (TopCat.toSSet.obj X) σ ≫
        ((TopCat.singularCochainComplexMap (R := B) (k := k) (M := B) f).f m).hom g =
        SSet.ιChainComplex (R := B) (TopCat.toSSet.obj Z) ((TopCat.toSSet.map f).app _ σ) ≫ g := by
      have h1 := SSet.ι_chainComplexMap_f (TopCat.toSSet.obj X) (TopCat.toSSet.obj Z) (TopCat.toSSet.map f) B σ
      calc
        SSet.ιChainComplex (R := B) (TopCat.toSSet.obj X) σ ≫
            (((SSet.chainComplexFunctor (ModuleCat.{0} k)).obj B).map (TopCat.toSSet.map f)).f m ≫ g
            = (SSet.ιChainComplex (R := B) (TopCat.toSSet.obj X) σ ≫
                (((SSet.chainComplexFunctor (ModuleCat.{0} k)).obj B).map (TopCat.toSSet.map f)).f m) ≫ g :=
          (Category.assoc _ _ _).symm
        _ = _ := congrArg (· ≫ g) h1
    have hChain2 : SSet.ιChainComplex (R := B') (TopCat.toSSet.obj X) σ ≫
        ((TopCat.singularCochainComplexMap (R := B') (k := k') (M := B') f).f m).hom
          (((singularCoefficientChange φ Z).1.1.f m).hom g) =
        SSet.ιChainComplex (R := B') (TopCat.toSSet.obj Z) ((TopCat.toSSet.map f).app _ σ) ≫
          (((singularCoefficientChange φ Z).1.1.f m).hom g) := by
      have h1 := SSet.ι_chainComplexMap_f (TopCat.toSSet.obj X) (TopCat.toSSet.obj Z) (TopCat.toSSet.map f) B' σ
      calc
        SSet.ιChainComplex (R := B') (TopCat.toSSet.obj X) σ ≫
            (((SSet.chainComplexFunctor (ModuleCat.{0} k')).obj B').map (TopCat.toSSet.map f)).f m ≫
              (((singularCoefficientChange φ Z).1.1.f m).hom g)
            = (SSet.ιChainComplex (R := B') (TopCat.toSSet.obj X) σ ≫
                (((SSet.chainComplexFunctor (ModuleCat.{0} k')).obj B').map (TopCat.toSSet.map f)).f m) ≫
              (((singularCoefficientChange φ Z).1.1.f m).hom g) :=
          (Category.assoc _ _ _).symm
        _ = _ := congrArg (· ≫ _) h1
    change ((SSet.ιChainComplex (R := B') _ σ ≫
        ((singularCoefficientChange φ X).1.1.f m).hom
          (((TopCat.singularCochainComplexMap (R := B) (k := k) (M := B) f).f m).hom g)).hom
            (ULift.up 1)).down =
      ((SSet.ιChainComplex (R := B') _ σ ≫
        ((TopCat.singularCochainComplexMap (R := B') (k := k') (M := B') f).f m).hom
          (((singularCoefficientChange φ Z).1.1.f m).hom g)).hom (ULift.up 1)).down
    rw [hL, hChain1, hChain2, hR]
  have hModelCmpNat : ∀ (K : Type) [CommRing K] (c : Singular.Cohomology K (TopCat.of (ComplexPoint Y'.over)) 2),
      (cochainModelComparison K (TopCat.of (ComplexPoint Y.over)) 2).hom
          (Singular.cohomologyMap K 2 eTop c) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) eTop 2).hom
          ((cochainModelComparison K (TopCat.of (ComplexPoint Y'.over)) 2).hom c) := by
    intro K _ c
    have hco : Singular.singularCochainComplexMap K eTop ≫
        (bettiHcCochainIso K (TopCat.of (ComplexPoint Y.over))).inv =
      (bettiHcCochainIso K (TopCat.of (ComplexPoint Y'.over))).inv ≫
        TopCat.singularCochainComplexMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) eTop := by
      rw [Iso.comp_inv_eq, Category.assoc]
      have h1 : TopCat.singularCochainComplexMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) eTop ≫
          (bettiHcCochainIso K (TopCat.of (ComplexPoint Y.over))).hom =
        (bettiHcCochainIso K (TopCat.of (ComplexPoint Y'.over))).hom ≫
          Singular.singularCochainComplexMap K eTop := by
        ext m φ; rfl
      rw [h1, Iso.inv_hom_id_assoc]
    have hH := congrArg (fun φ => HomologicalComplex.homologyMap φ 2) hco
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hH
    exact ConcreteCategory.congr_hom hH c
  have hIntToRatNat : ∀ (c : Singular.Cohomology ℤ (TopCat.of (ComplexPoint Y'.over)) 2),
      Singular.cohomologyMap ℚ 2 eTop
          (integralToRationalCohomology (TopCat.of (ComplexPoint Y'.over)) 2 c) =
        integralToRationalCohomology (TopCat.of (ComplexPoint Y.over)) 2
          (Singular.cohomologyMap ℤ 2 eTop c) := by
    intro c
    apply (cochainModelComparison ℚ (TopCat.of (ComplexPoint Y.over)) 2).toLinearEquiv.injective
    change (cochainModelComparison ℚ (TopCat.of (ComplexPoint Y.over)) 2).hom _ =
      (cochainModelComparison ℚ (TopCat.of (ComplexPoint Y.over)) 2).hom _
    rw [hModelCmpNat ℚ, integralRationalModelComparison, integralRationalModelComparison,
      hModelCmpNat ℤ]
    let R := ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)
    let TY := TopCat.of (ComplexPoint Y.over)
    let TY' := TopCat.of (ComplexPoint Y'.over)
    let ΨY := (singularCochainULiftIso ℤ TY).1.inv ≫
      (singularCoefficientChange.{0} (Int.castRingHom ℚ) TY).1.1 ≫
      (R.mapHomologicalComplex (ComplexShape.up ℕ)).map (singularCochainULiftIso ℚ TY).1.hom
    let ΨY' := (singularCochainULiftIso ℤ TY').1.inv ≫
      (singularCoefficientChange.{0} (Int.castRingHom ℚ) TY').1.1 ≫
      (R.mapHomologicalComplex (ComplexShape.up ℕ)).map (singularCochainULiftIso ℚ TY').1.hom
    have hΨNat : TopCat.singularCochainComplexMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
        (M := ModuleCat.of ℤ ℤ) eTop ≫ ΨY =
      ΨY' ≫ (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
        (TopCat.singularCochainComplexMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) eTop) := by
      dsimp only [ΨY, ΨY', R]
      rw [← Category.assoc, hULiftCochainInvNat ℤ eTop, Category.assoc,
        ← Category.assoc (TopCat.singularCochainComplexMap _), hCoeffChangeCochainNat (Int.castRingHom ℚ) eTop,
        Category.assoc, Category.assoc, Category.assoc,
        ← Functor.map_comp, ← Functor.map_comp, hULiftCochainNat ℚ eTop]
    have hH := congrArg (fun φ => HomologicalComplex.homologyMap φ 2) hΨNat
    rw [HomologicalComplex.homologyMap_comp (φ := TopCat.singularCochainComplexMap _) (ψ := ΨY),
      HomologicalComplex.homologyMap_comp (φ := ΨY')] at hH
    have hICM : TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
        (M := ModuleCat.of ℤ ℤ) eTop 2 ≫ integralCoefficientMap TY 2 =
      integralCoefficientMap TY' 2 ≫ R.map (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ)
        (k := ℚ) (M := ModuleCat.of ℚ ℚ) eTop 2) := by
      unfold integralCoefficientMap
      change HomologicalComplex.homologyMap (TopCat.singularCochainComplexMap eTop) 2 ≫
          (HomologicalComplex.homologyMap ΨY 2 ≫ _) =
        (HomologicalComplex.homologyMap ΨY' 2 ≫ _) ≫ _
      rw [← Category.assoc, hH, Category.assoc, Category.assoc]
      exact congrArg (HomologicalComplex.homologyMap ΨY' 2 ≫ ·)
        (ShortComplex.mapHomologyIso_hom_naturality
          ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).map
            (TopCat.singularCochainComplexMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ) eTop)) R)
    exact (ConcreteCategory.congr_hom hICM ((cochainModelComparison ℤ TY' 2).hom c)).symm
  -- Step 3: Assemble all naturality squares in complexifiedTangentChernClass
  let : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let : SmoothOfRelativeDimension (TopologicalSpace.dim Y'.over.left) Y'.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y'.over.left) Y'.over.hom)
  have hInt := hIntGen (TopologicalSpace.dim Y.over.left) (TopologicalSpace.dim Y'.over.left) hdim
  have hRat : Singular.cohomologyMap ℚ 2 eTop
      (tangentFirstChernClass Y'.over (TopologicalSpace.dim Y'.over.left)).2.1 =
      (tangentFirstChernClass Y.over (TopologicalSpace.dim Y.over.left)).2.1 := by
    change Singular.cohomologyMap ℚ 2 eTop
        (integralToRationalCohomology (TopCat.of (ComplexPoint Y'.over)) 2
          (tangentFirstChernClass Y'.over (TopologicalSpace.dim Y'.over.left)).1) =
      integralToRationalCohomology (TopCat.of (ComplexPoint Y.over)) 2
        (tangentFirstChernClass Y.over (TopologicalSpace.dim Y.over.left)).1
    rw [hIntToRatNat, hInt]
  let compareQ (W : SmoothProjectiveComplexVariety) :=
    ((Iso.refl _).trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℚ) (TopCat.of (ComplexPoint W.over))))).toLinearEquiv
  let compareC (W : SmoothProjectiveComplexVariety) :=
    ((Iso.refl _).trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℂ) (TopCat.of (ComplexPoint W.over))))).toLinearEquiv
  have hBettiNatQ : ∀ (α : _),
      Singular.cohomologyMap ℚ 2 eTop (compareQ Y' α) =
      compareQ Y
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) eTop 2).hom α) := by
    intro α
    exact LinearMap.congr_fun (((Classical.choose_spec (betti_hc_cochain_comparison ℚ)).2.2.2.2 2).1 eTop) α
  have hBettiNatC : ∀ (α : _),
      Singular.cohomologyMap ℂ 2 eTop (compareC Y' α) =
      compareC Y
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) eTop 2).hom α) := by
    intro α
    exact LinearMap.congr_fun (((Classical.choose_spec (betti_hc_cochain_comparison ℂ)).2.2.2.2 2).1 eTop) α
  have hActualEqULift : ∀ (W : SmoothProjectiveComplexVariety) (k : Type) [Field k],
      (actualComplexPointSingularCohomologyULiftIso W.over k 2).hom =
        ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso k (TopCat.of (ComplexPoint W.over))).1).hom := by
    intro W k _
    unfold actualComplexPointSingularCohomologyULiftIso singularCochainULiftIso
    dsimp only [Functor.mapIso_hom]
    congr 1
  have hActualULiftNat : ∀ (k : Type) [Field k] (α : _),
      (actualComplexPointSingularCohomologyULiftIso Y.over k 2).hom.hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of k (ULift.{0} k)) (k := k)
          (M := ModuleCat.of k (ULift.{0} k)) eTop 2).hom α) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) eTop 2).hom
        ((actualComplexPointSingularCohomologyULiftIso Y'.over k 2).hom.hom α) := by
    intro k _ α
    rw [hActualEqULift Y k, hActualEqULift Y' k]
    have hH := congrArg (fun φ => HomologicalComplex.homologyMap φ 2) (hULiftCochainNat k eTop)
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hH
    exact ConcreteCategory.congr_hom hH α
  have hCoeffNat : ∀ (α : _),
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
        (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop 2).hom
          ((complexCoefficients (ComplexPoint Y'.over) 2).1.1 α) =
      (complexCoefficients (ComplexPoint Y.over) 2).1.1
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
          (M := ModuleCat.of ℚ (ULift.{0} ℚ)) eTop 2).hom α) := by
    intro α
    let R := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
    let GY := singularCoefficientChange (algebraMap ℚ ℂ) (TopCat.of (ComplexPoint Y.over))
    let GY' := singularCoefficientChange (algebraMap ℚ ℂ) (TopCat.of (ComplexPoint Y'.over))
    have hH := congrArg (fun φ => HomologicalComplex.homologyMap φ 2)
      (hCoeffChangeCochainNat (algebraMap ℚ ℂ) eTop)
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hH
    have hHom : TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
        (M := ModuleCat.of ℚ (ULift.{0} ℚ)) eTop 2 ≫ GY.1.2 2 =
      GY'.1.2 2 ≫ R.map (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ))
        (k := ℂ) (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop 2) := by
      rw [GY.2.2 2, GY'.2.2 2]
      change HomologicalComplex.homologyMap (TopCat.singularCochainComplexMap eTop) 2 ≫
          (HomologicalComplex.homologyMap GY.1.1 2 ≫ _) =
        (HomologicalComplex.homologyMap GY'.1.1 2 ≫ _) ≫ _
      rw [← Category.assoc, hH, Category.assoc, Category.assoc]
      exact congrArg (HomologicalComplex.homologyMap GY'.1.1 2 ≫ ·)
        (ShortComplex.mapHomologyIso_hom_naturality
          ((HomologicalComplex.shortComplexFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).map
            (TopCat.singularCochainComplexMap (R := ModuleCat.of ℂ (ULift.{0} ℂ))
              (k := ℂ) (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop)) R)
    exact (ConcreteCategory.congr_hom hHom α).symm
  change Singular.cohomologyMap ℂ 2 eTop
      (compareC Y' ((actualComplexPointSingularCohomologyULiftIso Y'.over ℂ 2).hom.hom
        ((complexCoefficients (ComplexPoint Y'.over) 2).1.1
          ((actualComplexPointSingularCohomologyULiftIso Y'.over ℚ 2).toLinearEquiv.symm
            ((compareQ Y').symm (tangentFirstChernClass Y'.over (TopologicalSpace.dim Y'.over.left)).2.1))))) =
    compareC Y ((actualComplexPointSingularCohomologyULiftIso Y.over ℂ 2).hom.hom
      ((complexCoefficients (ComplexPoint Y.over) 2).1.1
        ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 2).toLinearEquiv.symm
          ((compareQ Y).symm (tangentFirstChernClass Y.over (TopologicalSpace.dim Y.over.left)).2.1))))
  refine (hBettiNatC _).trans ?_
  congr 1
  refine (hActualULiftNat ℂ _).symm.trans ?_
  congr 1
  refine (hCoeffNat _).trans ?_
  congr 1
  apply (actualComplexPointSingularCohomologyULiftIso Y.over ℚ 2).toLinearEquiv.injective
  apply (compareQ Y).injective
  have hL : compareQ Y ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 2).toLinearEquiv
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ (ULift.{0} ℚ)) (k := ℚ)
        (M := ModuleCat.of ℚ (ULift.{0} ℚ)) eTop 2).hom
        ((actualComplexPointSingularCohomologyULiftIso Y'.over ℚ 2).toLinearEquiv.symm
          ((compareQ Y').symm (tangentFirstChernClass Y'.over (TopologicalSpace.dim Y'.over.left)).2.1)))) =
      Singular.cohomologyMap ℚ 2 eTop
        (tangentFirstChernClass Y'.over (TopologicalSpace.dim Y'.over.left)).2.1 := by
    refine (congrArg (compareQ Y) (hActualULiftNat ℚ _)).trans ?_
    refine (hBettiNatQ _).symm.trans ?_
    congr 1
    change compareQ Y' ((actualComplexPointSingularCohomologyULiftIso Y'.over ℚ 2).toLinearEquiv
      ((actualComplexPointSingularCohomologyULiftIso Y'.over ℚ 2).toLinearEquiv.symm _)) = _
    exact (congrArg (compareQ Y')
      ((actualComplexPointSingularCohomologyULiftIso Y'.over ℚ 2).toLinearEquiv.apply_symm_apply _)).trans
      ((compareQ Y').apply_symm_apply _)
  have hR : compareQ Y ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 2).toLinearEquiv
      ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 2).toLinearEquiv.symm
        ((compareQ Y).symm (tangentFirstChernClass Y.over (TopologicalSpace.dim Y.over.left)).2.1))) =
      (tangentFirstChernClass Y.over (TopologicalSpace.dim Y.over.left)).2.1 :=
    (congrArg (compareQ Y)
      ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 2).toLinearEquiv.apply_symm_apply _)).trans
      ((compareQ Y).apply_symm_apply _)
  exact hL.trans (hRat.trans hR.symm)

end HodgeAtoms
