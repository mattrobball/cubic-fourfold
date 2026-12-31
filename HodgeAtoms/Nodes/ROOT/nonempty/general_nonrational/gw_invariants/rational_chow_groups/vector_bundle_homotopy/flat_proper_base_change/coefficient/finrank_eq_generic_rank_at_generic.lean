module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.finrank_eq_generic_rank_at_generic.api
import StacksFrontier.AlgebraicGeometry.PullbackSections.Qcqs
import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison
import StacksFrontier.AlgebraicGeometry.Descent.FpqcLocalAtTarget
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.AffineLocalization
import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.AffinePointwiseCriterion
import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizingComplexRestrictDiagonal
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

public section

open CategoryTheory Limits Opposite AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The rank of a morphism of schemes at the generic point of an integral
target is its generic rank, for quasi-compact quasi-separated `f`: both
are the dimension over the function field of the target of the
localisation of the direct image at the generic point, identified with
the global functions of the generic fibre. Quasi-compactness and
quasi-separatedness are needed for this identification (it fails for
arbitrary `f`); infinite-dimensional is read as `0` in both readings.
Step of `atlasChartDegreeRank`. -/
@[blueprint "finrank_eq_generic_rank_at_generic"]
theorem finrank_eq_generic_rank_at_generic {U V : Scheme.{u}} [AlgebraicGeometry.IsIntegral V]
    (f : U ⟶ V) [QuasiCompact f] [QuasiSeparated f] :
    f.finrank (genericPoint V) =
      (letI : Algebra V.functionField
          ((Limits.pullback f (V.fromSpecStalk (genericPoint V))).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso V.functionField).inv ≫
            (Limits.pullback.snd f (V.fromSpecStalk (genericPoint V))).appTop).hom.toAlgebra;
        Module.finrank V.functionField
          ((Limits.pullback f (V.fromSpecStalk (genericPoint V))).presheaf.obj (op ⊤))) := by
  classical
  set η : V := genericPoint V with hηdef
  set i := V.affineOpenCover.idx η with hidef
  set R : CommRingCat.{u} := V.affineOpenCover.X i with hRdef
  set j : Spec R ⟶ V := V.affineOpenCover.f i with hjdef
  set t0 : Spec R := (V.affineOpenCover.covers η).choose with ht0def
  have ht0eq : j t0 = η := (V.affineOpenCover.covers η).choose_spec
  set W : V.Opens := j.opensRange with hWdef
  have hW : IsAffineOpen W := isAffineOpen_opensRange j
  have hηW : η ∈ W := by
    rw [hWdef]
    exact ⟨t0, ht0eq⟩
  haveI : Nonempty W := ⟨⟨η, hηW⟩⟩
  set P := Limits.pullback f j with hPdef
  set φ : Spec V.functionField ⟶ V := V.fromSpecStalk η with hφdef
  set Y := Limits.pullback f φ with hYdef
  set Ψ : Spec R ≅ Spec Γ(V, W) :=
    (Scheme.Hom.isoOpensRange j) ≪≫ hW.isoSpec with hΨdef
  have hjΨ : Ψ.hom ≫ hW.fromSpec = j := by
    show ((Scheme.Hom.isoOpensRange j).hom ≫ hW.isoSpec.hom) ≫ hW.fromSpec = j
    rw [Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec]
    exact Scheme.Hom.isoOpensRange_hom_ι j
  set q : Spec V.functionField ⟶ Spec R :=
    Spec.map (V.presheaf.germ W η hηW) ≫ Ψ.inv with hqdef
  have hφeq : φ = Spec.map (V.presheaf.germ W η hηW) ≫ hW.fromSpec := by
    rw [hφdef, ← hW.fromSpecStalk_eq_fromSpecStalk hηW]
    rfl
  have hqj : q ≫ j = φ := by
    rw [hqdef, ← hjΨ]
    simp only [Category.assoc, Ψ.inv_hom_id_assoc, Category.id_comp]
    exact hφeq.symm
  have hpcond : Limits.pullback.fst f φ ≫ f =
      (Limits.pullback.snd f φ ≫ q) ≫ j := by
    rw [Category.assoc, hqj]
    exact Limits.pullback.condition
  set p : Y ⟶ P := Limits.pullback.lift (Limits.pullback.fst f φ)
    (Limits.pullback.snd f φ ≫ q) hpcond with hpdef
  have hp_fst : p ≫ Limits.pullback.fst f j = Limits.pullback.fst f φ :=
    Limits.pullback.lift_fst _ _ _
  have hp_snd : p ≫ Limits.pullback.snd f j =
      Limits.pullback.snd f φ ≫ q := Limits.pullback.lift_snd _ _ _
  have hPB : CategoryTheory.IsPullback p (Limits.pullback.snd f φ)
      (Limits.pullback.snd f j) q := by
    have hright : CategoryTheory.IsPullback (Limits.pullback.fst f j)
        (Limits.pullback.snd f j) f j :=
      CategoryTheory.IsPullback.of_hasPullback f j
    have houter : CategoryTheory.IsPullback (p ≫ Limits.pullback.fst f j)
        (Limits.pullback.snd f φ) f (q ≫ j) := by
      rw [hp_fst, hqj]
      exact CategoryTheory.IsPullback.of_hasPullback f φ
    exact (CategoryTheory.IsPullback.paste_horiz_iff hright
      (Limits.pullback.lift_snd _ _ _)).mp houter
  haveI : QuasiCompact (Limits.pullback.snd f j) := inferInstance
  haveI : QuasiSeparated (Limits.pullback.snd f j) := inferInstance
  haveI : IsFractionRing Γ(V, W) V.functionField :=
    functionField_isFractionRing_of_isAffineOpen V W hW
  haveI : Flat q := by
    haveI : Flat (Spec.map (V.presheaf.germ W η hηW)) := by
      rw [Flat.SpecMap_iff]
      have hflat : Module.Flat Γ(V, W) V.functionField :=
        IsLocalization.flat V.functionField (nonZeroDivisors Γ(V, W))
      exact RingHom.flat_algebraMap_iff.mpr hflat
    rw [hqdef]
    infer_instance
  haveI : QuasiSeparatedSpace P :=
    quasiSeparatedSpace_of_quasiSeparated (Limits.pullback.snd f j)
  haveI : CompactSpace P :=
    (quasiCompact_iff_compactSpace (Limits.pullback.snd f j)).mp inferInstance
  letI : Algebra Γ(Spec R, ⊤) V.functionField :=
    (((Scheme.ΓSpecIso V.functionField).hom).hom.comp q.appTop.hom).toAlgebra
  letI : Algebra Γ(Spec R, ⊤) Γ(P, ⊤) :=
    (Limits.pullback.snd f j).appTop.hom.toAlgebra
  -- Step 0: unfold finrank at the generic point through the chart.
  have h0 : f.finrank η =
      Module.finrank V.functionField
        (TensorProduct Γ(Spec R, ⊤) V.functionField Γ(P, ⊤)) := by
    set p0 : PrimeSpectrum Γ(Spec R, ⊤) := (Spec R).isoSpec.hom t0 with hp0def
    have hchart : f.finrank η =
        Module.finrank (Localization.AtPrime p0.asIdeal)
          (TensorProduct Γ(Spec R, ⊤) (Localization.AtPrime p0.asIdeal) Γ(P, ⊤)) := by
      rw [finrank_eq_ringHomFinrank_affineOpenCover]
      simp only [RingHom.finrank]
      exact Module.rankAtStalk_eq_finrank_tensorProduct p0
    haveI : Nonempty (Spec R) := ⟨t0⟩
    haveI : AlgebraicGeometry.IsIntegral (Spec R) := isIntegral_of_isOpenImmersion j
    haveI : IsDomain Γ(Spec R, ⊤) := IsIntegral.component_integral ⊤
    haveI : IsDomain R :=
      MulEquiv.isDomain Γ(Spec R, ⊤)
        (RingEquiv.ofBijective (Scheme.ΓSpecIso R).hom.hom
          (ConcreteCategory.bijective_of_isIso _)).symm.toMulEquiv
    have ht0gen : IsGenericPoint t0 Set.univ := by
      rw [isGenericPoint_iff_specializes]
      intro y
      constructor
      · intro _
        trivial
      · intro _
        rw [specializes_iff_forall_open]
        intro U hUopen hyU
        have hmem : η ∈ ((j ''ᵁ ⟨U, hUopen⟩) : Set V) :=
          (specializes_iff_forall_open.mp (genericPoint_specializes (j y)))
            ((j ''ᵁ ⟨U, hUopen⟩) : Set V) (j ''ᵁ ⟨U, hUopen⟩).is_open' ⟨y, hyU, rfl⟩
        obtain ⟨z, hzU, hz⟩ := hmem
        have hzt : z = t0 := j.isOpenEmbedding.injective (hz.trans ht0eq.symm)
        exact hzt ▸ hzU
    have ht0bot : t0 = (⊥ : PrimeSpectrum R) := by
      rw [ht0gen.eq (genericPoint_spec _)]
      exact genericPoint_eq_bot_of_affine R
    have hp0 : p0.asIdeal = ⊥ := by
      rw [hp0def, Scheme.isoSpec_Spec_hom, Spec.map_apply, ht0bot]
      ext a
      simp only [Ideal.mem_comap, Ideal.mem_bot]
      constructor
      · intro ha
        exact (ConcreteCategory.bijective_of_isIso
          (Scheme.ΓSpecIso R).hom).injective (by rw [ha]; simp)
      · intro ha; rw [ha]; simp
    have hsub : p0.asIdeal.primeCompl =
        (⊥ : Ideal Γ(Spec R, ⊤)).primeCompl := by
      ext x
      show x ∉ p0.asIdeal ↔ x ∉ (⊥ : Ideal Γ(Spec R, ⊤))
      rw [hp0]
    -- Transport the fraction-field localization along the chart isomorphism.
    have hle : (⊤ : (Spec R).Opens) ≤ j ⁻¹ᵁ W := by
      intro x _
      exact ⟨x, rfl⟩
    haveI : IsIso (j.appLE W ⊤ hle) :=
      Stacks.AlgebraicGeometry.Scheme.Hom.DiagonalOpen.isIso_appLE_of_image_eq j (by ext x; simp [hWdef]) hle
    set eA : Γ(V, W) ⟶ Γ(Spec R, ⊤) := j.appLE W ⊤ hle with heAdef
    have heAeq : eA = (Scheme.ΓSpecIso Γ(V, W)).inv ≫ Ψ.hom.appTop := by
      calc eA = (Ψ.hom ≫ hW.fromSpec).appLE W ⊤ (by rw [hjΨ]; exact hle) := by
            rw [heAdef]; congr 1; exact hjΨ.symm
        _ = hW.fromSpec.appLE W ⊤ (le_of_eq hW.fromSpec_preimage_self.symm) ≫
            Ψ.hom.appLE ⊤ ⊤ le_top :=
          (Scheme.Hom.appLE_comp_appLE Ψ.hom hW.fromSpec W ⊤ ⊤
            (le_of_eq hW.fromSpec_preimage_self.symm) le_top).symm
        _ = (Scheme.ΓSpecIso Γ(V, W)).inv ≫ Ψ.hom.appTop := by
          rw [Stacks.AlgebraicGeometry.fromSpec_appLE_top]
          exact congrArg _ (Stacks.Descent.appLE_top_top Ψ.hom le_top)
    have hΨapp : ∀ y : Γ(Spec Γ(V, W), ⊤),
        Ψ.inv.appTop.hom (Ψ.hom.appTop.hom y) = y := by
      intro y
      rw [← RingHom.comp_apply, ← CommRingCat.hom_comp,
        ← Scheme.Hom.comp_appTop, CategoryTheory.Iso.inv_hom_id]
      simp
    have hαe' : (algebraMap Γ(Spec R, ⊤) V.functionField).comp eA.hom =
        (V.germToFunctionField W).hom := by
      ext a
      simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra]
      show (Scheme.ΓSpecIso V.functionField).hom.hom
          (q.appTop.hom (eA.hom a)) = (V.germToFunctionField W).hom a
      have hqapp : q.appTop =
          Ψ.inv.appTop ≫ (Spec.map (V.presheaf.germ W η hηW)).appTop := by
        rw [hqdef]
        exact Scheme.Hom.comp_appTop _ _
      rw [hqapp]
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, Spec.map_appTop,
        CommRingCat.hom_comp, RingHom.comp_apply]
      have heAa : Ψ.inv.appTop.hom (eA.hom a) =
          (Scheme.ΓSpecIso Γ(V, W)).inv.hom a := by
        rw [heAeq]
        simp only [CommRingCat.hom_comp, RingHom.comp_apply]
        rw [hΨapp]
      rw [heAa]
      simp only [← RingHom.comp_apply, ← CommRingCat.hom_comp,
        CategoryTheory.Iso.inv_hom_id]
      show (CommRingCat.Hom.hom
          (V.presheaf.germ W (genericPoint V) hηW ≫
            (Scheme.ΓSpecIso (V.presheaf.stalk (genericPoint V))).inv ≫
            (Scheme.ΓSpecIso (V.presheaf.stalk (genericPoint V))).hom)) a =
        (V.germToFunctionField W).hom a
      simp only [Scheme.germToFunctionField, CategoryTheory.Category.assoc,
        CategoryTheory.Iso.inv_hom_id, CategoryTheory.Category.comp_id]
    haveI : IsFractionRing Γ(V, W) V.functionField :=
      functionField_isFractionRing_of_isAffineOpen V W hW
    letI : Algebra Γ(V, W) Γ(Spec R, ⊤) := eA.hom.toAlgebra
    haveI : IsScalarTower Γ(V, W) Γ(Spec R, ⊤) V.functionField := by
      apply IsScalarTower.of_algebraMap_eq'
      ext a
      simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra]
      exact (DFunLike.congr_fun hαe' a).symm
    haveI : IsDomain Γ(V, W) := IsIntegral.component_integral W
    set eAequiv : Γ(V, W) ≃+* Γ(Spec R, ⊤) :=
      RingEquiv.ofBijective eA.hom (ConcreteCategory.bijective_of_isIso eA)
      with heAequivdef
    have hloc0 : IsLocalization
        (Submonoid.comap eAequiv.symm.toRingHom (nonZeroDivisors Γ(V, W)))
        V.functionField := by
      have hα0eq : ∀ x : Γ(Spec R, ⊤),
          (algebraMap Γ(Spec R, ⊤) V.functionField) x =
            (algebraMap Γ(V, W) V.functionField) (eAequiv.symm x) := by
        intro x
        have h := DFunLike.congr_fun hαe' (eAequiv.symm x)
        simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra] at h
        rw [show eA.hom (eAequiv.symm x) = x from
          RingEquiv.apply_symm_apply eAequiv x] at h
        exact h
      have hinst : ((algebraMap Γ(V, W) V.functionField).comp
            eAequiv.symm.toRingHom).toAlgebra =
          (inferInstance : Algebra Γ(Spec R, ⊤) V.functionField) :=
        congrArg RingHom.toAlgebra (RingHom.ext fun x => (hα0eq x).symm)
      have hraw := Stacks.RingTheory.TorIndependence.isLocalization_comap_of_bijective
        (B := V.functionField) eAequiv.symm.toRingHom (RingEquiv.bijective _)
        (nonZeroDivisors Γ(V, W))
      rwa [hinst] at hraw
    have hsub2 : Submonoid.comap eAequiv.symm.toRingHom (nonZeroDivisors Γ(V, W)) =
        nonZeroDivisors Γ(Spec R, ⊤) := by
      ext x
      simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      constructor
      · intro hx hx0
        apply hx
        rw [hx0]; simp
      · intro hx hzero
        apply hx
        exact eAequiv.symm.injective (by
          show eAequiv.symm.toRingHom x = eAequiv.symm.toRingHom 0
          rw [hzero]; simp)
    haveI : IsLocalization ((⊥ : Ideal Γ(Spec R, ⊤)).primeCompl) V.functionField := by
      rw [Ideal.primeCompl_bot]
      exact hsub2 ▸ hloc0
    haveI : IsLocalization p0.asIdeal.primeCompl V.functionField :=
      hsub.symm ▸ inferInstance
    haveI : SMulCommClass Γ(Spec R, ⊤) (Localization.AtPrime p0.asIdeal)
        (Localization.AtPrime p0.asIdeal) :=
      ⟨fun r s x => by
        rw [Algebra.smul_def, smul_eq_mul, smul_eq_mul, Algebra.smul_def,
          mul_left_comm]⟩
    have eAt : Localization.AtPrime p0.asIdeal ≃ₐ[Γ(Spec R, ⊤)] V.functionField :=
      IsLocalization.algEquiv p0.asIdeal.primeCompl
        (Localization.AtPrime p0.asIdeal) V.functionField
    refine hchart.trans (Algebra.finrank_eq_of_equiv_equiv eAt.toRingEquiv
      (Algebra.TensorProduct.congr eAt (AlgEquiv.refl)).toRingEquiv ?_)
    ext x
    simp [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.congr,
      TensorProduct.congr_tmul]
  -- Step 1: identify the tensor product with global functions of the generic fibre.
  have h1 :
      Module.finrank V.functionField
        (TensorProduct Γ(Spec R, ⊤) V.functionField Γ(P, ⊤)) =
      (letI : Algebra V.functionField
          ((Limits.pullback f (V.fromSpecStalk (genericPoint V))).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso V.functionField).inv ≫
            (Limits.pullback.snd f (V.fromSpecStalk (genericPoint V))).appTop).hom.toAlgebra
       Module.finrank V.functionField
         ((Limits.pullback f (V.fromSpecStalk (genericPoint V))).presheaf.obj (op ⊤))) := by
    letI := Stacks.AlgebraicGeometry.SectionsBaseChange.baseAlgebra q
    letI := Stacks.AlgebraicGeometry.SectionsBaseChange.baseModule
      (Limits.pullback.snd f j) (Stacks.AlgebraicGeometry.Scheme.unitModule P) ⊤
    letI := Stacks.AlgebraicGeometry.SectionsBaseChange.baseModule
      (p ≫ Limits.pullback.snd f j)
      ((Scheme.Modules.pullback p).obj (Stacks.AlgebraicGeometry.Scheme.unitModule P)) ⊤
    letI := Stacks.AlgebraicGeometry.SectionsBaseChange.baseModule
      (Limits.pullback.snd f φ)
      ((Scheme.Modules.pullback p).obj (Stacks.AlgebraicGeometry.Scheme.unitModule P)) ⊤
    letI := Stacks.AlgebraicGeometry.SectionsBaseChange.baseTower hPB
      ((Scheme.Modules.pullback p).obj (Stacks.AlgebraicGeometry.Scheme.unitModule P)) ⊤
    obtain ⟨e, he⟩ :=
      Stacks.AlgebraicGeometry.SectionsBaseChange.exists_linearEquiv_sections_baseChange
        hPB (Stacks.AlgebraicGeometry.Scheme.unitModule P)
    have hefin := e.finrank_eq
    -- T3a: transport along the pullback-unit isomorphism, over `Γ(Spec K, ⊤)`.
    letI := Stacks.AlgebraicGeometry.SectionsBaseChange.baseModule
      (Limits.pullback.snd f φ) (Stacks.AlgebraicGeometry.Scheme.unitModule Y) ⊤
    letI : Algebra Γ(Spec V.functionField, ⊤) Γ(Y, ⊤) :=
      (Limits.pullback.snd f φ).appTop.hom.toAlgebra
    set l3 : Γ((Scheme.Modules.pullback p).obj (Stacks.AlgebraicGeometry.Scheme.unitModule P), ⊤)
        →ₗ[Γ(Spec V.functionField, ⊤)] Γ(Stacks.AlgebraicGeometry.Scheme.unitModule Y, ⊤) :=
      { toFun := fun x => (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso p).hom.app ⊤ x
        map_add' := fun x y => map_add _ x y
        map_smul' := fun r x => by
          show (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso p).hom.app ⊤
              (((Limits.pullback.snd f φ).appLE ⊤ ⊤
                (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top _ ⊤)).hom r • x)
            = ((Limits.pullback.snd f φ).appLE ⊤ ⊤
                (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top _ ⊤)).hom r •
              (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso p).hom.app ⊤ x
          exact Scheme.Modules.Hom.app_smul _ _ _ }
      with hl3def
    set l3inv : Γ(Stacks.AlgebraicGeometry.Scheme.unitModule Y, ⊤)
        →ₗ[Γ(Spec V.functionField, ⊤)]
          Γ((Scheme.Modules.pullback p).obj (Stacks.AlgebraicGeometry.Scheme.unitModule P), ⊤) :=
      { toFun := fun x => (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso p).inv.app ⊤ x
        map_add' := fun x y => map_add _ x y
        map_smul' := fun r x => by
          show (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso p).inv.app ⊤
              (((Limits.pullback.snd f φ).appLE ⊤ ⊤
                (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top _ ⊤)).hom r • x)
            = ((Limits.pullback.snd f φ).appLE ⊤ ⊤
                (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top _ ⊤)).hom r •
              (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso p).inv.app ⊤ x
          exact Scheme.Modules.Hom.app_smul _ _ _ }
      with hl3invdef
    have hcomp1 : l3inv.comp l3 = LinearMap.id := by
      ext x
      show (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso p).inv.app ⊤
          ((Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso p).hom.app ⊤ x) = x
      simp only [← CategoryTheory.ConcreteCategory.comp_apply,
        ← AlgebraicGeometry.Scheme.Modules.Hom.comp_app,
        CategoryTheory.Iso.hom_inv_id,
        AlgebraicGeometry.Scheme.Modules.Hom.id_app,
        CategoryTheory.ConcreteCategory.id_apply]
    have hcomp2 : l3.comp l3inv = LinearMap.id := by
      ext x
      show (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso p).hom.app ⊤
          ((Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso p).inv.app ⊤ x) = x
      simp only [← CategoryTheory.ConcreteCategory.comp_apply,
        ← AlgebraicGeometry.Scheme.Modules.Hom.comp_app,
        CategoryTheory.Iso.inv_hom_id,
        AlgebraicGeometry.Scheme.Modules.Hom.id_app,
        CategoryTheory.ConcreteCategory.id_apply]
    set e3 : Γ((Scheme.Modules.pullback p).obj (Stacks.AlgebraicGeometry.Scheme.unitModule P), ⊤)
        ≃ₗ[Γ(Spec V.functionField, ⊤)] Γ(Stacks.AlgebraicGeometry.Scheme.unitModule Y, ⊤) :=
      LinearEquiv.ofLinearMap l3 l3inv hcomp2 hcomp1 with he3def
    have hT3a : Module.finrank Γ(Spec V.functionField, ⊤)
        Γ((Scheme.Modules.pullback p).obj (Stacks.AlgebraicGeometry.Scheme.unitModule P), ⊤) =
      Module.finrank Γ(Spec V.functionField, ⊤) Γ(Stacks.AlgebraicGeometry.Scheme.unitModule Y, ⊤) :=
      e3.finrank_eq
    -- T3b: transport scalars from `Γ(Spec K, ⊤)` to `K`.
    letI : Algebra V.functionField Γ(Y, ⊤) :=
      ((Scheme.ΓSpecIso V.functionField).inv ≫
        (Limits.pullback.snd f φ).appTop).hom.toAlgebra
    have hsmulY : ∀ (s : Γ(Y, ⊤)) (x : Γ(Stacks.AlgebraicGeometry.Scheme.unitModule Y, ⊤)),
        s • x = s * (show Γ(Y, ⊤) from x) := by
      intro s x
      rw [← Scheme.Modules.smul_apply]
      rfl
    have hT3b1 : Module.finrank Γ(Spec V.functionField, ⊤) Γ(Stacks.AlgebraicGeometry.Scheme.unitModule Y, ⊤) =
        Module.finrank Γ(Spec V.functionField, ⊤) Γ(Y, ⊤) := by
      apply LinearEquiv.finrank_eq
      exact LinearEquiv.ofLinearMap
        { toFun := fun x => x
          map_add' := fun x y => rfl
          map_smul' := fun r x => by
            exact (hsmulY (((Limits.pullback.snd f φ).appLE ⊤ ⊤
                (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top _ ⊤)).hom r) x).trans
              (congrArg (· * (show Γ(Y, ⊤) from x))
                (show ((Limits.pullback.snd f φ).appLE ⊤ ⊤
                    (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top _ ⊤)).hom r =
                  ((Limits.pullback.snd f φ).appTop.hom r) from by rw [Stacks.Descent.appLE_top_top])) }
        { toFun := fun x => x
          map_add' := fun x y => rfl
          map_smul' := fun r x => by
            exact (congrArg (· * (show Γ(Y, ⊤) from x))
                (show ((Limits.pullback.snd f φ).appTop.hom r) =
                  ((Limits.pullback.snd f φ).appLE ⊤ ⊤
                    (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top _ ⊤)).hom r
                  from by rw [Stacks.Descent.appLE_top_top])).trans
              (hsmulY (((Limits.pullback.snd f φ).appLE ⊤ ⊤
                (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top _ ⊤)).hom r) x).symm }
        (by ext x; rfl) (by ext x; rfl)
    have hT3b2 : Module.finrank Γ(Spec V.functionField, ⊤) Γ(Y, ⊤) =
        (letI : Algebra V.functionField Γ(Y, ⊤) :=
            ((Scheme.ΓSpecIso V.functionField).inv ≫
              (Limits.pullback.snd f φ).appTop).hom.toAlgebra
         Module.finrank V.functionField Γ(Y, ⊤)) := by
      have hc : (algebraMap V.functionField Γ(Y, ⊤)).comp
          (RingEquiv.ofBijective (Scheme.ΓSpecIso V.functionField).hom.hom
            (ConcreteCategory.bijective_of_isIso _)).toRingHom =
        (algebraMap Γ(Spec V.functionField, ⊤) Γ(Y, ⊤)) := by
        ext x
        simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
          RingEquiv.coe_ofBijective]
        show (Limits.pullback.snd f φ).appTop.hom
            ((Scheme.ΓSpecIso V.functionField).inv.hom
              ((Scheme.ΓSpecIso V.functionField).hom.hom x)) =
          (Limits.pullback.snd f φ).appTop.hom x
        congr 1
        rw [← RingHom.comp_apply, ← CommRingCat.hom_comp,
          CategoryTheory.Iso.hom_inv_id]
        simp
      exact Algebra.finrank_eq_of_equiv_equiv
        (RingEquiv.ofBijective (Scheme.ΓSpecIso V.functionField).hom.hom
          (ConcreteCategory.bijective_of_isIso _)) (RingEquiv.refl _) hc
    have hT3b : Module.finrank Γ(Spec V.functionField, ⊤) Γ(Stacks.AlgebraicGeometry.Scheme.unitModule Y, ⊤) =
        (letI : Algebra V.functionField Γ(Y, ⊤) :=
            ((Scheme.ΓSpecIso V.functionField).inv ≫
              (Limits.pullback.snd f φ).appTop).hom.toAlgebra
         Module.finrank V.functionField Γ(Y, ⊤)) :=
      hT3b1.trans hT3b2
    -- T1: transport scalars on the tensor product.
    haveI : SMulCommClass Γ(Spec R, ⊤) Γ(Spec V.functionField, ⊤)
        Γ(Spec V.functionField, ⊤) :=
      ⟨fun r s x => by
        show (algebraMap Γ(Spec R, ⊤) Γ(Spec V.functionField, ⊤) r) * (s * x) =
          s * ((algebraMap Γ(Spec R, ⊤) Γ(Spec V.functionField, ⊤) r) * x)
        rw [mul_left_comm]⟩
    haveI : SMulCommClass Γ(Spec R, ⊤) V.functionField V.functionField :=
      ⟨fun r s x => by
        show (algebraMap Γ(Spec R, ⊤) V.functionField r) * (s * x) =
          s * ((algebraMap Γ(Spec R, ⊤) V.functionField r) * x)
        rw [mul_left_comm]⟩
    have hT1a : Module.finrank Γ(Spec V.functionField, ⊤)
        (TensorProduct Γ(Spec R, ⊤) Γ(Spec V.functionField, ⊤)
          Γ(Stacks.AlgebraicGeometry.Scheme.unitModule P, ⊤)) =
      Module.finrank Γ(Spec V.functionField, ⊤)
        (TensorProduct Γ(Spec R, ⊤) Γ(Spec V.functionField, ⊤) Γ(P, ⊤)) := by
      have hsmulP : ∀ (s : Γ(P, ⊤)) (x : Γ(Stacks.AlgebraicGeometry.Scheme.unitModule P, ⊤)),
          s • x = s * (show Γ(P, ⊤) from x) := by
        intro s x
        rw [← Scheme.Modules.smul_apply]
        rfl
      have e2' : Γ(Stacks.AlgebraicGeometry.Scheme.unitModule P, ⊤) ≃ₗ[Γ(Spec R, ⊤)] Γ(P, ⊤) :=
        LinearEquiv.ofLinearMap
          { toFun := fun x => x
            map_add' := fun x y => rfl
            map_smul' := fun r x => by
              exact (hsmulP (((Limits.pullback.snd f j).appLE ⊤ ⊤
                  (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top _ ⊤)).hom r) x).trans
                (congrArg (· * (show Γ(P, ⊤) from x))
                  (show ((Limits.pullback.snd f j).appLE ⊤ ⊤
                      (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top _ ⊤)).hom r =
                    ((Limits.pullback.snd f j).appTop.hom r) from by rw [Stacks.Descent.appLE_top_top])) }
          { toFun := fun x => x
            map_add' := fun x y => rfl
            map_smul' := fun r x => by
              exact (congrArg (· * (show Γ(P, ⊤) from x))
                  (show ((Limits.pullback.snd f j).appTop.hom r) =
                    ((Limits.pullback.snd f j).appLE ⊤ ⊤
                      (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top _ ⊤)).hom r
                    from by rw [Stacks.Descent.appLE_top_top])).trans
                (hsmulP (((Limits.pullback.snd f j).appLE ⊤ ⊤
                  (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top _ ⊤)).hom r) x).symm }
          (by ext x; rfl) (by ext x; rfl)
      have eT1 : (TensorProduct Γ(Spec R, ⊤) Γ(Spec V.functionField, ⊤)
            Γ(Stacks.AlgebraicGeometry.Scheme.unitModule P, ⊤)) ≃ₗ[Γ(Spec V.functionField, ⊤)]
          (TensorProduct Γ(Spec R, ⊤) Γ(Spec V.functionField, ⊤) Γ(P, ⊤)) :=
        LinearEquiv.ofLinearMap
          { toFun := TensorProduct.congr (LinearEquiv.refl Γ(Spec R, ⊤) _) e2'
            map_add' := map_add _
            map_smul' := fun s z => by
              induction z using TensorProduct.induction_on with
              | zero => simp
              | tmul x y => simp [TensorProduct.smul_tmul', TensorProduct.congr_tmul]
              | add x y hx hy => simp [map_add, smul_add, hx, hy] }
          { toFun := TensorProduct.congr (LinearEquiv.refl Γ(Spec R, ⊤) _) e2'.symm
            map_add' := map_add _
            map_smul' := fun s z => by
              induction z using TensorProduct.induction_on with
              | zero => simp
              | tmul x y => simp [TensorProduct.smul_tmul', TensorProduct.congr_tmul]
              | add x y hx hy => simp [map_add, smul_add, hx, hy] }
          (by
            apply LinearMap.ext
            intro z
            induction z using TensorProduct.induction_on with
            | zero => simp
            | tmul x y => simp [TensorProduct.congr_tmul]
            | add x y hx hy => simp [map_add, hx, hy])
          (by
            apply LinearMap.ext
            intro z
            induction z using TensorProduct.induction_on with
            | zero => simp
            | tmul x y => simp [TensorProduct.congr_tmul]
            | add x y hx hy => simp [map_add, hx, hy])
      exact eT1.finrank_eq
    have hT1b : Module.finrank Γ(Spec V.functionField, ⊤)
        (TensorProduct Γ(Spec R, ⊤) Γ(Spec V.functionField, ⊤) Γ(P, ⊤)) =
      Module.finrank V.functionField
        (TensorProduct Γ(Spec R, ⊤) V.functionField Γ(P, ⊤)) := by
      set e1 : Γ(Spec V.functionField, ⊤) ≃ₐ[Γ(Spec R, ⊤)] V.functionField :=
        AlgEquiv.ofRingEquiv
          (RingEquiv.ofBijective (Scheme.ΓSpecIso V.functionField).hom.hom
            (ConcreteCategory.bijective_of_isIso _)) (fun a => rfl) with he1def
      have hc : (algebraMap V.functionField
            (TensorProduct Γ(Spec R, ⊤) V.functionField Γ(P, ⊤))).comp
          (RingEquiv.ofBijective (Scheme.ΓSpecIso V.functionField).hom.hom
            (ConcreteCategory.bijective_of_isIso _)).toRingHom =
        (Algebra.TensorProduct.congr e1 (AlgEquiv.refl)).toRingEquiv.toRingHom.comp
          (algebraMap Γ(Spec V.functionField, ⊤)
            (TensorProduct Γ(Spec R, ⊤) Γ(Spec V.functionField, ⊤) Γ(P, ⊤))) := by
        ext x
        simp [he1def, Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.congr, TensorProduct.congr_tmul]
      exact Algebra.finrank_eq_of_equiv_equiv
        (RingEquiv.ofBijective (Scheme.ΓSpecIso V.functionField).hom.hom
          (ConcreteCategory.bijective_of_isIso _))
        (Algebra.TensorProduct.congr e1 (AlgEquiv.refl)).toRingEquiv hc
    have hT1 : Module.finrank Γ(Spec V.functionField, ⊤)
        (TensorProduct Γ(Spec R, ⊤) Γ(Spec V.functionField, ⊤)
          Γ(Stacks.AlgebraicGeometry.Scheme.unitModule P, ⊤)) =
      Module.finrank V.functionField
        (TensorProduct Γ(Spec R, ⊤) V.functionField Γ(P, ⊤)) :=
      hT1a.trans hT1b
    exact hT1.symm.trans (hefin.trans (hT3a.trans hT3b))
  exact h0.trans h1

end HodgeAtoms.Stack
