module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.integral_rational_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map.api
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import Other.AlgebraicTopology.Singular.CochainCohomologyEquiv
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api

public section

open CategoryTheory MonoidalCategory AlgebraicTopology AlgebraicTopology.Singular

attribute [local instance high] ModuleCat.instLinear

namespace HodgeAtoms

/-- Any degree-`p` comparison `cochainScIso` of the rational dual short complex with
integral-chain rational cochains whose inverse satisfies the simplex law sends, through
the usual `Aiso` composite, `integralToRationalCohomology` of an integral class to the
postcomposition-by-cast class on integral chains. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.cap_characterization.coefficient_cohomology"]
theorem coefficientCohomologyAiso_apply (X : TopCat.{0}) (p : ℕ) (a : Cohomology ℤ X p)
    (cochainScIso :
      (ModuleCat.restrictScalars (Int.castRingHom ℚ)).mapShortComplex.obj
          (((SingularChainComplex ℚ X).sc p).linearDual) ≅
        (X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ ℚ)).sc p)
    (hsc : ∀ (g : (X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ ℚ)).X p)
        (σ : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk p))),
      (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫
          ModuleCat.ofHom (cochainScIso.inv.τ₂.hom g)).hom 1) =
        g.hom (((TopCat.toSSet.obj X).ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ).hom 1)) :
    let Aiso :
        (ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj (CochainCohomology ℚ X p) ≅
          X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ ℚ) p :=
      ((((SingularChainComplex ℚ X).sc p).linearDual).mapHomologyIso
          (ModuleCat.restrictScalars (Int.castRingHom ℚ))).symm ≪≫
        ShortComplex.homologyMapIso cochainScIso
    Aiso.hom.hom ((cochainCohomologyEquiv ℚ X p).symm
        (integralToRationalCohomology X p a)) =
      (HomologicalComplex.homologyMap
        (((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{0} ℤ))).linearYonedaObjMap ℤ
          (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℚ (1 : ℚ)))) p).hom
        ((cochainModelComparison ℤ X p).hom a) := by
  intro Aiso
  let F : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℤ := ModuleCat.restrictScalars (Int.castRingHom ℚ)
  let S : SSet.{0} := TopCat.toSSet.obj X
  let bτ := (cochainModelComparison ℤ X p).hom a
  let TUℤ := (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).sc p
  obtain ⟨ψ, hψ⟩ := TUℤ.moduleCatHomologyClass_surjective bτ
  let ψcyc : TUℤ.cycles := TUℤ.moduleCatCyclesIso.inv.hom ψ
  have hψpi : TUℤ.homologyπ.hom ψcyc = bτ := by
    have h1 := TUℤ.moduleCatLeftHomologyData.homologyπ_comp_homologyIso_hom
    have h2 : TUℤ.moduleCatCyclesIso.inv ≫ TUℤ.homologyπ =
        TUℤ.moduleCatLeftHomologyData.π ≫ TUℤ.moduleCatHomologyIso.inv := by
      rw [Iso.inv_comp_eq, ← CategoryTheory.Category.assoc, Iso.eq_comp_inv]
      exact h1
    have h3 := ConcreteCategory.congr_hom h2 ψ
    change TUℤ.homologyπ.hom ψcyc = TUℤ.moduleCatHomologyClass ψ at h3
    exact h3.trans hψ
  have hψi : TUℤ.iCycles.hom ψcyc = ψ.1 :=
    ConcreteCategory.congr_hom TUℤ.moduleCatLeftHomologyData.cyclesIso_inv_comp_iCycles ψ
  let castMor : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℚ :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℚ (1 : ℚ))
  let postMap : X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ ℤ) ⟶
      X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ ℚ) :=
    (S.chainComplex (𝟙_ (ModuleCat.{0} ℤ))).linearYonedaObjMap ℤ castMor
  let gcast : (X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ ℚ)).X p :=
    postMap.f p ψ.1
  have hgcast_apply : ∀ (σ : S.obj (Opposite.op (SimplexCategory.mk p))),
      (S.ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ ≫ gcast).hom 1 =
        ((S.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫ ψ.1).hom 1 : ℚ) := by
    intro σ
    have hpost : postMap.f p ψ.1 = ψ.1 ≫ castMor :=
      (S.chainComplex (𝟙_ (ModuleCat.{0} ℤ))).linearYonedaObjMap_f_hom_apply ℤ castMor p ψ.1
    change (S.ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ ≫ postMap.f p ψ.1).hom 1 = _
    rw [hpost]
    change ((S.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫ ψ.1).hom 1) • (1 : ℚ) = _
    simp [zsmul_eq_mul]
  let gcastcyc : ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (ModuleCat.of ℤ ℚ)).sc p).cycles :=
    (HomologicalComplex.cyclesMap postMap p).hom ψcyc
  have hgcastcyc_pi :
      ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ ℚ)).homologyπ p).hom
          gcastcyc =
        (HomologicalComplex.homologyMap postMap p).hom bτ := by
    have h := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality postMap p) ψcyc
    change (HomologicalComplex.homologyMap postMap p).hom (TUℤ.homologyπ.hom ψcyc) =
      ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ ℚ)).homologyπ p).hom
        gcastcyc at h
    rw [hψpi] at h
    exact h.symm
  have hgcastcyc_i :
      ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ ℚ)).sc p).iCycles.hom
          gcastcyc = gcast := by
    have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i postMap p) ψcyc
    change ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (ModuleCat.of ℤ ℚ)).sc p).iCycles.hom gcastcyc =
      postMap.f p (TUℤ.iCycles.hom ψcyc) at h
    rw [hψi] at h
    exact h
  let Tℚ := ((SingularChainComplex ℚ X).sc p).linearDual
  let φTFcyc : (F.mapShortComplex.obj Tℚ).cycles :=
    (ShortComplex.cyclesMap cochainScIso.inv).hom gcastcyc
  let φcyc : Tℚ.cycles := (Tℚ.mapCyclesIso F).hom.hom φTFcyc
  have hφTF_i : (F.mapShortComplex.obj Tℚ).iCycles.hom φTFcyc =
      cochainScIso.inv.τ₂.hom gcast := by
    have h := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i cochainScIso.inv) gcastcyc
    change (F.mapShortComplex.obj Tℚ).iCycles.hom φTFcyc =
      (cochainScIso.inv.τ₂).hom
        (((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
          (ModuleCat.of ℤ ℚ)).sc p).iCycles.hom gcastcyc) at h
    rw [hgcastcyc_i] at h
    exact h
  have hφcyc_TF : (Tℚ.mapCyclesIso F).inv.hom φcyc = φTFcyc :=
    ConcreteCategory.congr_hom (Tℚ.mapCyclesIso F).hom_inv_id φTFcyc
  have hφ_i_map : (F.map Tℚ.iCycles).hom φcyc =
      cochainScIso.inv.τ₂.hom gcast := by
    have h2 : (Tℚ.mapCyclesIso F).inv ≫ (Tℚ.map F).iCycles = F.map Tℚ.iCycles := by
      rw [Iso.inv_comp_eq]
      exact (Tℚ.mapCyclesIso_hom_iCycles F).symm
    have h3 := ConcreteCategory.congr_hom h2 φcyc
    change (Tℚ.map F).iCycles.hom ((Tℚ.mapCyclesIso F).inv.hom φcyc) =
      (F.map Tℚ.iCycles).hom φcyc at h3
    rw [hφcyc_TF] at h3
    exact h3.symm.trans hφTF_i
  have hφ_i : Tℚ.iCycles.hom φcyc = cochainScIso.inv.τ₂.hom gcast := hφ_i_map
  have hcyc_ext_int : ∀ {c₁ c₂ : ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (ModuleCat.of ℤ ℚ)).sc p).cycles},
      ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ ℚ)).sc p).iCycles.hom
          c₁ =
        ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ ℚ)).sc p).iCycles.hom
          c₂ → c₁ = c₂ := by
    intro c₁ c₂ h
    exact (ModuleCat.mono_iff_injective
      ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ ℚ)).sc p).iCycles).1
      inferInstance h
  have hAisoφ : Aiso.hom.hom (Tℚ.homologyπ.hom φcyc) =
      ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ ℚ)).homologyπ p).hom
        gcastcyc := by
    have hpi_map : (Tℚ.map F).homologyπ ≫ (Tℚ.mapHomologyIso F).hom =
        (Tℚ.mapCyclesIso F).hom ≫ F.map Tℚ.homologyπ := by
      let h := Tℚ.leftHomologyData
      exact (congrArg ((Tℚ.map F).homologyπ ≫ ·)
          (congrArg Iso.hom (ShortComplex.LeftHomologyData.mapHomologyIso_eq h F))).trans <|
        (CategoryTheory.Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ F.map h.homologyIso.inv) (h.map F).homologyπ_comp_homologyIso_hom).trans <|
          (CategoryTheory.Category.assoc _ _ _).trans <|
          (congrArg ((h.map F).cyclesIso.hom ≫ ·) ((F.map_comp _ _).symm.trans
            ((congrArg F.map h.π_comp_homologyIso_inv).trans (F.map_comp _ _)))).trans <|
        (CategoryTheory.Category.assoc _ _ _).symm.trans <|
          congrArg (· ≫ F.map Tℚ.homologyπ)
            (congrArg Iso.hom (ShortComplex.LeftHomologyData.mapCyclesIso_eq h F)).symm
    have hcomp :
        (Tℚ.mapCyclesIso F).inv ≫ ShortComplex.cyclesMap cochainScIso.hom ≫
            ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
              (ModuleCat.of ℤ ℚ)).sc p).homologyπ =
          F.map Tℚ.homologyπ ≫ Aiso.hom := by
      rw [← ShortComplex.homologyπ_naturality cochainScIso.hom, ← CategoryTheory.Category.assoc]
      have h2 : (Tℚ.mapCyclesIso F).inv ≫ (Tℚ.map F).homologyπ =
          F.map Tℚ.homologyπ ≫ (Tℚ.mapHomologyIso F).inv := by
        rw [Iso.inv_comp_eq, ← CategoryTheory.Category.assoc, Iso.eq_comp_inv]
        exact hpi_map
      change ((Tℚ.mapCyclesIso F).inv ≫ (Tℚ.map F).homologyπ) ≫
          ShortComplex.homologyMap cochainScIso.hom = F.map Tℚ.homologyπ ≫ Aiso.hom
      rw [h2, CategoryTheory.Category.assoc]
      rfl
    have h3 := ConcreteCategory.congr_hom hcomp φcyc
    change ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (ModuleCat.of ℤ ℚ)).sc p).homologyπ.hom
        ((ShortComplex.cyclesMap cochainScIso.hom).hom
          ((Tℚ.mapCyclesIso F).inv.hom φcyc)) =
      Aiso.hom.hom (Tℚ.homologyπ.hom φcyc) at h3
    rw [hφcyc_TF] at h3
    have hcc : (ShortComplex.cyclesMap cochainScIso.hom).hom φTFcyc = gcastcyc := by
      apply hcyc_ext_int
      have hi1 := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i cochainScIso.hom) φTFcyc
      change ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
          (ModuleCat.of ℤ ℚ)).sc p).iCycles.hom
          ((ShortComplex.cyclesMap cochainScIso.hom).hom φTFcyc) =
        (cochainScIso.hom.τ₂).hom ((F.mapShortComplex.obj Tℚ).iCycles.hom φTFcyc) at hi1
      rw [hφTF_i] at hi1
      have hi2 : (cochainScIso.hom.τ₂).hom (cochainScIso.inv.τ₂.hom gcast) = gcast := by
        have hcc := ConcreteCategory.congr_hom (congrArg (fun f => f.τ₂)
          cochainScIso.inv_hom_id) gcast
        change (cochainScIso.hom.τ₂).hom (cochainScIso.inv.τ₂.hom gcast) = gcast at hcc
        exact hcc
      rw [hi2] at hi1
      rw [hi1, hgcastcyc_i]
    rw [hcc] at h3
    exact h3.symm
  have hφval : ∀ (σ : S.obj (Opposite.op (SimplexCategory.mk p))),
      ((S.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫ ModuleCat.ofHom (cochainScIso.inv.τ₂.hom gcast)).hom 1) =
        ((S.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫ ψ.1).hom 1 : ℚ) := by
    intro σ
    exact (hsc gcast σ).trans (hgcast_apply σ)
  have hD : (cochainCohomologyEquiv ℚ X p) (Tℚ.homologyπ.hom φcyc) =
      integralToRationalCohomology X p a := by
    have hinj : Function.Injective (cochainModelComparison ℚ X p).hom.hom := by
      intro x y hxy
      exact (cochainModelComparison ℚ X p).toLinearEquiv.injective hxy
    apply hinj
    rw [integralRationalModelComparison]
    change (cochainModelComparison ℚ X p).hom ((cochainCohomologyEquiv ℚ X p)
        (Tℚ.homologyπ.hom φcyc)) = (integralCoefficientMap X p).hom bτ
    let cyc1 : ((SingularChainComplex ℚ X).linearDualCochainComplex.sc p).cycles :=
      (ShortComplex.cyclesMap
        (HomologicalComplex.linearDualCochainComplexScIso (SingularChainComplex ℚ X) p).inv).hom
        φcyc
    let cL : ((X.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ)).sc p).cycles :=
      (HomologicalComplex.cyclesMap (bettiHcCochainIso ℚ X).symm.hom p).hom cyc1
    have hL : (cochainModelComparison ℚ X p).hom ((cochainCohomologyEquiv ℚ X p)
          (Tℚ.homologyπ.hom φcyc)) =
        ((X.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).homologyπ p).hom
          cL := by
      have he1 : (cochainCohomologyEquiv ℚ X p) (Tℚ.homologyπ.hom φcyc) =
          ((SingularChainComplex ℚ X).linearDualCochainComplex.homologyπ p).hom cyc1 := by
        have h := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality
          (HomologicalComplex.linearDualCochainComplexScIso (SingularChainComplex ℚ X) p).inv)
          φcyc
        change (ShortComplex.homologyMap
            (HomologicalComplex.linearDualCochainComplexScIso (SingularChainComplex ℚ X) p).inv).hom
            (Tℚ.homologyπ.hom φcyc) =
          ((SingularChainComplex ℚ X).linearDualCochainComplex.homologyπ p).hom cyc1 at h
        rw [← h]
        change (ShortComplex.homologyMapIso
            (HomologicalComplex.linearDualCochainComplexScIso (SingularChainComplex ℚ X) p)).inv.hom
            (Tℚ.homologyπ.hom φcyc) =
          (ShortComplex.homologyMap
            (HomologicalComplex.linearDualCochainComplexScIso (SingularChainComplex ℚ X) p).inv).hom
            (Tℚ.homologyπ.hom φcyc)
        rw [ShortComplex.homologyMapIso_inv]
      rw [he1, cochainModelComparison_eq_homologyMapIso, HomologicalComplex.homologyMapIso_hom]
      have h := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
        (bettiHcCochainIso ℚ X).symm.hom p) cyc1
      change (HomologicalComplex.homologyMap (bettiHcCochainIso ℚ X).symm.hom p).hom
          (((SingularChainComplex ℚ X).linearDualCochainComplex.homologyπ p).hom cyc1) =
        ((X.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).homologyπ p).hom
          cL at h
      exact h
    let coeffChain : X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) ⟶
        ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj
          (X.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)) :=
      (singularCochainULiftIso ℤ X).1.inv ≫ (singularCoefficientChange (Int.castRingHom ℚ) X).1.1 ≫
        ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).mapHomologicalComplex
          (ComplexShape.up ℕ)).map (singularCochainULiftIso ℚ X).1.hom
    let cycF : (((ModuleCat.restrictScalars (Int.castRingHom ℚ)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (X.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ))).cycles p :=
      (HomologicalComplex.cyclesMap coeffChain p).hom ψcyc
    let TDUℚ := (X.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).sc p
    let cR : TDUℚ.cycles := (TDUℚ.mapCyclesIso F).hom.hom cycF
    have hR : (integralCoefficientMap X p).hom bτ =
        ((X.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).homologyπ p).hom
          cR := by
      have h1 : (HomologicalComplex.homologyMap coeffChain p).hom bτ =
          (TDUℚ.map F).homologyπ.hom cycF := by
        have h := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
          coeffChain p) ψcyc
        change (HomologicalComplex.homologyMap coeffChain p).hom (TUℤ.homologyπ.hom ψcyc) =
          (TDUℚ.map F).homologyπ.hom cycF at h
        rw [hψpi] at h
        exact h
      have hpi_map : (TDUℚ.map F).homologyπ ≫ (TDUℚ.mapHomologyIso F).hom =
          (TDUℚ.mapCyclesIso F).hom ≫ F.map TDUℚ.homologyπ := by
        let h := TDUℚ.leftHomologyData
        exact (congrArg ((TDUℚ.map F).homologyπ ≫ ·)
            (congrArg Iso.hom (ShortComplex.LeftHomologyData.mapHomologyIso_eq h F))).trans <|
          (CategoryTheory.Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ F.map h.homologyIso.inv) (h.map F).homologyπ_comp_homologyIso_hom).trans <|
            (CategoryTheory.Category.assoc _ _ _).trans <|
            (congrArg ((h.map F).cyclesIso.hom ≫ ·) ((F.map_comp _ _).symm.trans
              ((congrArg F.map h.π_comp_homologyIso_inv).trans (F.map_comp _ _)))).trans <|
          (CategoryTheory.Category.assoc _ _ _).symm.trans <|
            congrArg (· ≫ F.map TDUℚ.homologyπ)
              (congrArg Iso.hom (ShortComplex.LeftHomologyData.mapCyclesIso_eq h F)).symm
      have h2 := ConcreteCategory.congr_hom hpi_map cycF
      change (TDUℚ.mapHomologyIso F).hom.hom ((TDUℚ.map F).homologyπ.hom cycF) =
        (F.map TDUℚ.homologyπ).hom cR at h2
      rw [integralCoefficientMap_eq]
      change (TDUℚ.mapHomologyIso F).hom.hom
          ((HomologicalComplex.homologyMap coeffChain p).hom bτ) =
        ((X.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).homologyπ p).hom
          cR
      rw [h1, h2]
      rfl
    rw [hL, hR]
    congr 1
    have hcyc_ext_DUℚ : ∀ {c₁ c₂ : TDUℚ.cycles},
        TDUℚ.iCycles.hom c₁ = TDUℚ.iCycles.hom c₂ → c₁ = c₂ := by
      intro c₁ c₂ h
      exact (ModuleCat.mono_iff_injective TDUℚ.iCycles).1 inferInstance h
    apply hcyc_ext_DUℚ
    have hiL : TDUℚ.iCycles.hom cL =
        (bettiHcCochainIso ℚ X).symm.hom.f p
          ((HomologicalComplex.linearDualCochainComplexScIso (SingularChainComplex ℚ X) p).inv.τ₂.hom
            (Tℚ.iCycles.hom φcyc)) := by
      have h1 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
        (bettiHcCochainIso ℚ X).symm.hom p) cyc1
      change TDUℚ.iCycles.hom cL = (bettiHcCochainIso ℚ X).symm.hom.f p
        (((SingularChainComplex ℚ X).linearDualCochainComplex.sc p).iCycles.hom cyc1) at h1
      have h2 := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i
        (HomologicalComplex.linearDualCochainComplexScIso (SingularChainComplex ℚ X) p).inv) φcyc
      change ((SingularChainComplex ℚ X).linearDualCochainComplex.sc p).iCycles.hom cyc1 =
        (HomologicalComplex.linearDualCochainComplexScIso (SingularChainComplex ℚ X) p).inv.τ₂.hom
          (Tℚ.iCycles.hom φcyc) at h2
      rw [h1, h2]
    have hiR : TDUℚ.iCycles.hom cR = coeffChain.f p ψ.1 := by
      have h2 : (TDUℚ.mapCyclesIso F).hom ≫ F.map TDUℚ.iCycles = (TDUℚ.map F).iCycles :=
        TDUℚ.mapCyclesIso_hom_iCycles F
      have h := ConcreteCategory.congr_hom h2 cycF
      change (F.map TDUℚ.iCycles).hom cR = (TDUℚ.map F).iCycles.hom cycF at h
      have h3 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i coeffChain p) ψcyc
      change (TDUℚ.map F).iCycles.hom cycF =
        coeffChain.f p (TUℤ.iCycles.hom ψcyc) at h3
      rw [hψi] at h3
      exact h.trans h3
    rw [hiL, hiR, hφ_i]
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    have hr : r = r • (1 : ℚ) := by simp [smul_eq_mul]
    rw [hr, map_smul, map_smul]
    have hvalL : ((S.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫
          (bettiHcCochainIso ℚ X).symm.hom.f p
            ((HomologicalComplex.linearDualCochainComplexScIso (SingularChainComplex ℚ X) p).inv.τ₂.hom
              (cochainScIso.inv.τ₂.hom gcast))).hom 1) =
        ((S.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫ ModuleCat.ofHom (cochainScIso.inv.τ₂.hom gcast)).hom 1) := rfl
    have hvalR : ((S.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫ coeffChain.f p ψ.1).hom 1) =
        ((S.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫ ψ.1).hom 1 : ℚ) := by
      have h1 : ((S.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫ coeffChain.f p ψ.1).hom 1) =
          ((S.ιChainComplex (R := ModuleCat.of ℚ (ULift.{0} ℚ)) σ ≫
            (singularCoefficientChange (Int.castRingHom ℚ) X).1.1.f p
              ((singularCochainULiftIso ℤ X).1.inv.f p ψ.1)).hom (ULift.up 1)).down := by
        change ((S.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫
            (singularCochainULiftIso ℚ X).1.hom.f p
              ((singularCoefficientChange (Int.castRingHom ℚ) X).1.1.f p
                ((singularCochainULiftIso ℤ X).1.inv.f p ψ.1))).hom 1) = _
        exact (singularCochainULiftIso ℚ X).2 p _ σ
      have h2 : ((S.ιChainComplex (R := ModuleCat.of ℚ (ULift.{0} ℚ)) σ ≫
            (singularCoefficientChange (Int.castRingHom ℚ) X).1.1.f p
              ((singularCochainULiftIso ℤ X).1.inv.f p ψ.1)).hom (ULift.up 1)).down =
          ((Int.castRingHom ℚ)
            (((S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σ ≫
              (singularCochainULiftIso ℤ X).1.inv.f p ψ.1).hom (ULift.up 1)).down) : ℚ) := by
        have h := (singularCoefficientChange (Int.castRingHom ℚ) X).2.1 p
          ((singularCochainULiftIso ℤ X).1.inv.f p ψ.1) σ
        change ((S.ιChainComplex (R := ModuleCat.of ℚ (ULift.{0} ℚ)) σ ≫
            (singularCoefficientChange (Int.castRingHom ℚ) X).1.1.f p
              ((singularCochainULiftIso ℤ X).1.inv.f p ψ.1)).hom (ULift.up 1)).down =
          ((Int.castRingHom ℚ)
            (((S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σ ≫
              (singularCochainULiftIso ℤ X).1.inv.f p ψ.1).hom (ULift.up 1)).down) : ℚ) at h
        exact h
      have h3 : ((S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σ ≫
            (singularCochainULiftIso ℤ X).1.inv.f p ψ.1).hom (ULift.up 1)).down =
          ((S.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫ ψ.1).hom 1) := by
        have h := (singularCochainULiftIso ℤ X).2 p
          ((singularCochainULiftIso ℤ X).1.inv.f p ψ.1) σ
        have hid : (singularCochainULiftIso ℤ X).1.hom.f p
            ((singularCochainULiftIso ℤ X).1.inv.f p ψ.1) = ψ.1 := by
          have hcc := ConcreteCategory.congr_hom (congrArg (fun φ => φ.f p)
            (singularCochainULiftIso ℤ X).1.inv_hom_id) ψ.1
          change (singularCochainULiftIso ℤ X).1.hom.f p
            ((singularCochainULiftIso ℤ X).1.inv.f p ψ.1) = ψ.1 at hcc
          exact hcc
        rw [hid] at h
        exact h.symm
      rw [h1, h2, h3]
      exact Eq.refl _
    rw [hvalL, hvalR]
    exact congrArg (r • ·) (hφval σ)
  have hφcyc_eq : Tℚ.homologyπ.hom φcyc =
      (cochainCohomologyEquiv ℚ X p).symm (integralToRationalCohomology X p a) := by
    rw [← hD]
    simp
  rw [← hφcyc_eq, hAisoφ, hgcastcyc_pi]

end HodgeAtoms
