module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.SmallShiftedHom
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Topology.Sheaves.Functors
public import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.FlasqueExtendNat
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainResolution
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Topology.Compactness.Paracompact
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import Other.AlgebraicGeometry.Cohomology.HypercohomologyNaturality
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.singular_to_sheaf
import Oka.Topology.Sheaves.Cohomology.Basic

/-!
# The integral constant-sheaf/singular-cochain comparison on complex manifolds

Let `Y` be a Hausdorff, second-countable complex manifold modelled on `ℂⁿ` and `C^•` the
sheafified singular-cochain complex of `Y` with integer coefficients. The map
`σ_Y : H^k_sing(Y; ℤ) → H^k(Y, ℤ_Y)` is the composite of
* the map from ordinary singular cochains to global sections of `C^•`;
* the identification of global sections with morphisms `ℤ_Y[0] → C^•` in the derived category;
* the inverse of the augmentation `ℤ_Y[0] → C^•`, a quasi-isomorphism because chart balls give
  `Y` a basis of contractible open sets.

The map `σ_Y` is bijective, and the comparison `H^k(Y, ℤ_Y) ≃+ H^k_sing(Y; ℤ)` is its inverse.
Pullback along a holomorphic map `f : Y → Z` on constant-sheaf cohomology is `Ext`-functoriality
of the exact inverse-image functor of sheaves, together with `f^* ℤ_Z ≅ ℤ_Y`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold ContDiff


open HodgeAtoms.SheafSingular

/-- On a Hausdorff, second-countable complex manifold `Y` modelled on `ℂⁿ`, the canonical map
`σ_Y : H^k_sing(Y; ℤ) → H^k(Y, ℤ_Y)` is bijective. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.singular_to_sheaf_bijective"]
theorem HodgeAtoms.SheafSingular.singularToConstantSheafCohomology_bijective (n : ℕ) (Y : Type)
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] (k : ℕ) :
    Function.Bijective (singularToConstantSheafCohomology n Y k) := by
  unfold singularToConstantSheafCohomology
  dsimp only
  simp only [AddMonoidHom.coe_comp]
  apply Function.Bijective.comp
  · rw [AddEquiv.coe_toAddMonoidHom]
    exact AddEquiv.bijective _
  · apply Function.Bijective.comp
    · refine ⟨fun a b hab => ?_, fun g => ?_⟩
      · dsimp [Preadditive.leftComp, AddMonoidHom.mk', AddMonoidHom.instFunLike] at hab
        exact (cancel_epi _).mp hab
      · let X : TopCat.{0} := TopCat.of Y
        letI : HasDerivedCategory (TopCat.Sheaf AddCommGrpCat.{0} X) :=
          HasDerivedCategory.standard _
        let eUL : ↑(AddCommGrpCat.of (ULift.{0} ℤ)) ≃+ ↑(AddCommGrpCat.of ℤ) :=
          AddEquiv.ulift (α := ℤ)
        let φ :=
          (DerivedCategory.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} X) 0).map
              ((TopCat.Sheaf.constantFunctor X).map eUL.toAddCommGrpIso.hom) ≫
            (DerivedCategory.singleFunctorIsoCompQ (TopCat.Sheaf AddCommGrpCat.{0} X) 0).hom.app
              (TopCat.Sheaf.const X (AddCommGrpCat.of ℤ))
        haveI : IsIso φ := by infer_instance
        refine ⟨CategoryTheory.inv φ ≫ g, ?_⟩
        dsimp [Preadditive.leftComp, AddMonoidHom.mk', AddMonoidHom.instFunLike]
        change φ ≫ CategoryTheory.inv φ ≫ g = g
        simp [IsIso.hom_inv_id_assoc]
    · apply Function.Bijective.comp
      · let X : TopCat.{0} := TopCat.of Y
        letI : HasDerivedCategory (TopCat.Sheaf AddCommGrpCat.{0} X) :=
          HasDerivedCategory.standard _
        let DC := DerivedCategory (TopCat.Sheaf AddCommGrpCat.{0} X)
        suffices ∀ {P Q R : DC} (g : Q ⟶ R) [IsIso g],
            Function.Bijective (Preadditive.rightComp P g) by
          apply this
        intro P Q R g hg
        refine ⟨fun a b hab => ?_, fun h => ?_⟩
        · dsimp [Preadditive.rightComp, AddMonoidHom.mk', AddMonoidHom.instFunLike] at hab
          exact (cancel_mono g).mp hab
        · refine ⟨h ≫ CategoryTheory.inv g, ?_⟩
          dsimp [Preadditive.rightComp, AddMonoidHom.mk', AddMonoidHom.instFunLike]
          simp
      · apply Function.Bijective.comp
        · -- `toSmallShiftedHom` into the singular cochain complex, via a flasque injective replacement.
          let X : TopCat.{0} := TopCat.of Y
          have hLoc : LocallyCompactSpace Y := by
            haveI : ProperSpace (Fin n → ℂ) := FiniteDimensional.proper_rclike ℂ (Fin n → ℂ)
            exact ChartedSpace.locallyCompactSpace (Fin n → ℂ) Y
          haveI : ∀ V : Opens X, ParacompactSpace V := by
            intro V
            have hLV : LocallyCompactSpace V :=
              @IsOpen.locallyCompactSpace Y _ hLoc (V : Set Y) V.2
            have hSV : SecondCountableTopology V := inferInstance
            have hSig : SigmaCompactSpace V :=
              @sigmaCompactSpace_of_locallyCompact_secondCountable V _ hLV hSV
            have hW : WeaklyLocallyCompactSpace V := inferInstance
            have hT : T2Space V := inferInstance
            exact @paracompact_of_locallyCompact_sigmaCompact V _ hW hSig hT
          let C := TopCat.Sheaf AddCommGrpCat.{0} X
          let A := (CochainComplex.singleFunctor C 0).obj
            (TopCat.Sheaf.const X (AddCommGrpCat.of ℤ))
          let SI := (AlgebraicTopology.Singular.singularCochainSheafComplex ℤ X).extend
            ComplexShape.embeddingUpNat
          letI : HasDerivedCategory C := HasDerivedCategory.standard _
          letI : ∀ P Q : CochainComplex C ℤ,
              Localization.HasSmallLocalizedShiftedHom.{1}
                (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) ℤ P Q :=
            fun _ _ _ _ =>
              Localization.hasSmallLocalizedHom_of_isLocalization _ DerivedCategory.Q
          haveI : CochainComplex.IsStrictlyGE SI 0 := inferInstance
          have hSflasque : ∀ q, (SI.X q).IsFlasque := by
            intro q
            refine TopCat.Sheaf.extendNat_term_isFlasque
              (AlgebraicTopology.Singular.singularCochainSheafComplex ℤ X) ?_ q
            intro m
            exact AlgebraicTopology.Singular.singularCochainSheaf_isFlasque_of_opens_paracompact
              (R := ℤ) (X := X) m
          let hres :=
            CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective SI 0
          let I := hres.choose
          let iSI : SI ⟶ I := hres.choose_spec.choose
          haveI : QuasiIso iSI := hres.choose_spec.choose_spec.choose
          haveI : ∀ q, Injective (I.X q) := hres.choose_spec.choose_spec.choose_spec.choose
          haveI : I.IsStrictlyGE 0 := hres.choose_spec.choose_spec.choose_spec.choose_spec
          haveI : I.IsKInjective := CochainComplex.isKInjective_of_injective I 0
          have hIflasque : ∀ q, (I.X q).IsFlasque := fun _ => inferInstance
          let Γ := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
          letI : Γ.Additive :=
            (fun (W : TopCat.{0}) => (inferInstance :
              (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor W).Additive)) X
          letI : Γ.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive Γ
          haveI : QuasiIso ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map iSI) :=
            TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsComplex_map_quasiIso
              iSI 0 0 hSflasque hIflasque
          haveI : QuasiIso (CochainComplex.HomComplex.postcompMap A iSI) := by
            have hnat :=
              TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections_naturality X iSI
            exact (quasiIso_iff_of_arrow_mk_iso
              (CochainComplex.HomComplex.postcompMap A iSI)
              ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map iSI)
              (Arrow.isoMk'
                (CochainComplex.HomComplex.postcompMap A iSI)
                ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map iSI)
                (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections X SI)
                (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections X I)
                hnat.symm)).mpr inferInstance
          have hWf : HomologicalComplex.quasiIso C (ComplexShape.up ℤ) iSI :=
            (HomologicalComplex.mem_quasiIso_iff iSI).2 inferInstance
          let clsMap := CochainComplex.HomComplex.postcompClass A iSI (k : ℤ)
          let smallSI : CochainComplex.HomComplex.CohomologyClass A SI (k : ℤ) →
              Localization.SmallShiftedHom (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
                A SI (k : ℤ) :=
            CochainComplex.HomComplex.CohomologyClass.toSmallShiftedHom
          let smallI : CochainComplex.HomComplex.CohomologyClass A I (k : ℤ) →
              Localization.SmallShiftedHom (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
                A I (k : ℤ) :=
            CochainComplex.HomComplex.CohomologyClass.toSmallShiftedHom
          let postEq := Localization.SmallShiftedHom.postcompEquiv
            (W := HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
            (M := ℤ) (X := A) (Y := SI) (Z := I) (f := iSI) (hf := hWf) (a := (k : ℤ))
          have hSmallI : Function.Bijective smallI :=
            CochainComplex.HomComplex.CohomologyClass.bijective_toSmallShiftedHom_of_isKInjective
              A I (k : ℤ)
          have hClassMap : Function.Bijective clsMap := by
            let homologyMap := HomologicalComplex.homologyMap
              (CochainComplex.HomComplex.postcompMap A iSI) (k : ℤ)
            have hpost : QuasiIso (CochainComplex.HomComplex.postcompMap A iSI) := inferInstance
            have hIso : IsIso homologyMap :=
              (quasiIsoAt_iff_isIso_homologyMap
                (CochainComplex.HomComplex.postcompMap A iSI) (k : ℤ)).1
                (hpost.quasiIsoAt (k : ℤ))
            have hHomologyMap : Function.Bijective homologyMap :=
              (ConcreteCategory.isIso_iff_bijective (C := AddCommGrpCat) homologyMap).1 hIso
            let eSI := CochainComplex.HomComplex.homologyAddEquiv A SI (k : ℤ)
            let eI := CochainComplex.HomComplex.homologyAddEquiv A I (k : ℤ)
            have hfactor : Function.Bijective
                (fun x : CochainComplex.HomComplex.CohomologyClass A SI (k : ℤ) =>
                  eI (HomologicalComplex.homologyMap
                    (CochainComplex.HomComplex.postcompMap A iSI) (k : ℤ) (eSI.symm x))) :=
              eI.bijective.comp (hHomologyMap.comp eSI.symm.bijective)
            have hEq (x : CochainComplex.HomComplex.CohomologyClass A SI (k : ℤ)) :
                clsMap x = eI (HomologicalComplex.homologyMap
                  (CochainComplex.HomComplex.postcompMap A iSI) (k : ℤ) (eSI.symm x)) := by
              have h :=
                (CochainComplex.HomComplex.homologyAddEquiv_postcompMap A iSI (k : ℤ)
                  (eSI.symm x)).symm
              change clsMap (eSI (eSI.symm x)) = eI
                (HomologicalComplex.homologyMap
                  (CochainComplex.HomComplex.postcompMap A iSI) (k : ℤ) (eSI.symm x)) at h
              rw [eSI.apply_symm_apply] at h
              exact h
            change Function.Bijective (fun x => clsMap x)
            rw [show clsMap = fun x => eI
              (HomologicalComplex.homologyMap
                (CochainComplex.HomComplex.postcompMap A iSI) (k : ℤ) (eSI.symm x)) from
              funext hEq]
            exact hfactor
          have hSmallNat (x : CochainComplex.HomComplex.CohomologyClass A SI (k : ℤ)) :
              smallI (clsMap x) = postEq (smallSI x) := by
            obtain ⟨z, rfl⟩ := x.mk_surjective
            apply (Localization.SmallShiftedHom.equiv
              (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
              (DerivedCategory.Q (C := C))).injective
            change Localization.SmallShiftedHom.equiv
                (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
                (DerivedCategory.Q (C := C))
                (Localization.SmallShiftedHom.mk
                  (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
                  (CochainComplex.HomComplex.Cocycle.equivHomShift.symm (z.postcomp iSI))) =
              Localization.SmallShiftedHom.equiv
                (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
                (DerivedCategory.Q (C := C))
                ((Localization.SmallShiftedHom.mk
                  (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
                  (CochainComplex.HomComplex.Cocycle.equivHomShift.symm z)).comp
                  (Localization.SmallShiftedHom.mk₀
                    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) 0 rfl iSI)
                  (zero_add (k : ℤ)))
            rw [Localization.SmallShiftedHom.equiv_comp]
            rw [Localization.SmallShiftedHom.equiv_mk, Localization.SmallShiftedHom.equiv_mk₀]
            rw [CochainComplex.HomComplex.Cocycle.equivHomShift_symm_postcomp]
            rw [CategoryTheory.ShiftedHom.comp_mk₀]
            rw [Localization.SmallShiftedHom.equiv_mk]
            simp only [CategoryTheory.ShiftedHom.map, Functor.map_comp, Category.assoc,
              Functor.commShiftIso_hom_naturality]
          have hSmallSI : Function.Bijective smallSI := by
            constructor
            · intro x y hxy
              apply hClassMap.injective
              apply hSmallI.injective
              rw [hSmallNat x, hSmallNat y, hxy]
            · intro y
              obtain ⟨z, hz⟩ := hSmallI.surjective (postEq y)
              obtain ⟨x, hx⟩ := hClassMap.surjective z
              refine ⟨x, ?_⟩
              apply postEq.injective
              rw [← hSmallNat x, hx, hz]
          change Function.Bijective (fun x =>
            (Localization.SmallShiftedHom.equiv
              (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
              DerivedCategory.Q) (CochainComplex.HomComplex.CohomologyClass.toSmallShiftedHom x))
          exact (Localization.SmallShiftedHom.equiv
            (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
            DerivedCategory.Q).bijective.comp hSmallSI
        · rw (config := { transparency := .default }) [AddMonoidHom.coe_comp]
          apply Function.Bijective.comp
          · rw [AddEquiv.coe_toAddMonoidHom]
            exact AddEquiv.bijective _
          · rw (config := { transparency := .default }) [AddMonoidHom.coe_comp]
            apply Function.Bijective.comp
            · rw [AddEquiv.coe_toAddMonoidHom]
              exact AddEquiv.bijective _
            · rw (config := { transparency := .default }) [AddMonoidHom.coe_comp]
              apply Function.Bijective.comp
              · rw [AddEquiv.coe_toAddMonoidHom]
                exact AddEquiv.bijective _
              · rw (config := { transparency := .default }) [AddMonoidHom.coe_comp]
                apply Function.Bijective.comp
                · rw [AddEquiv.coe_toAddMonoidHom]
                  exact AddEquiv.bijective _
                · rw (config := { transparency := .default }) [AddMonoidHom.coe_comp]
                  apply Function.Bijective.comp
                  · have hLoc : LocallyCompactSpace Y := by
                      haveI : ProperSpace (Fin n → ℂ) :=
                        FiniteDimensional.proper_rclike ℂ (Fin n → ℂ)
                      exact ChartedSpace.locallyCompactSpace (Fin n → ℂ) Y
                    haveI : LocallyCompactSpace Y := hLoc
                    haveI : ParacompactSpace Y := inferInstance
                    haveI : ParacompactSpace (TopCat.of Y) := inferInstance
                    haveI : T2Space (TopCat.of Y) := inferInstance
                    haveI hq : QuasiIso
                        (AlgebraicTopology.Singular.topOpenToGlobalSingularCochainSheafComplex
                          ℤ (TopCat.of Y)) :=
                      AlgebraicTopology.Singular.topOpenToGlobalSingularCochainSheafComplex_quasiIso_univ
                        ℤ (TopCat.of Y)
                    have hIso : IsIso (HomologicalComplex.homologyMap
                        (AlgebraicTopology.Singular.topOpenToGlobalSingularCochainSheafComplex
                          ℤ (TopCat.of Y)) k) :=
                      (quasiIsoAt_iff_isIso_homologyMap _ k).1 (hq.quasiIsoAt k)
                    exact (ConcreteCategory.isIso_iff_bijective _).mp hIso
                  · rw [AddEquiv.coe_toAddMonoidHom]
                    exact AddEquiv.bijective _



end
