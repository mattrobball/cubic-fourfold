module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier.zero_scheme_definition
public import Hironaka.Scheme.Modules.IdealSheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.ideal_dual_is_invertible
public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Dual
public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.CategoryTheory.Monoidal.Closed.Unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.section_zero_scheme_ideal_public.section_zero_scheme_ideal


public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open scoped AlgebraicGeometry

/-- For a regular section, the categorical image of its dual section map is the
actual ideal sheaf defining its zero scheme. The isomorphism to that ideal
commutes with the embeddings into the structure sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier.regular_section_zero_ideal_comparison"]
theorem «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier.regular_section_zero_ideal_comparison»
    (X : Scheme.{0}) (L : SheafOfModules.{0} X.ringCatSheaf)
    (hInv : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.1.ι).obj L ≅
        SheafOfModules.unit U.1.toScheme.ringCatSheaf))
    (s : L.sections) :
    let M : X.Modules := L
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M :=
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover
        (X := X) (M := M)).mpr
        ⟨X, fun x => (hInv x).choose.1,
          eq_top_iff.mpr fun x _ =>
            TopologicalSpace.Opens.mem_iSup.mpr ⟨x, (hInv x).choose_spec.1⟩,
          fun x => ⟨(hInv x).choose_spec.2.some.symm⟩⟩
    let sectionMap : 𝟙_ X.Modules ⟶ M := L.unitHomEquiv.symm s
    let sigma : (ihom M).obj (𝟙_ X.Modules) ⟶ 𝟙_ X.Modules :=
      (Scheme.Modules.dualHomUnitEquiv M).symm sectionMap
    Mono sectionMap →
      Mono sigma ∧ IsIso (Abelian.factorThruImage sigma) ∧
      ∃ I : X.IdealSheafData,
        (∀ U : X.affineOpens, I.ideal U =
          Scheme.Modules.Hom.imageIdeal sigma U.1) ∧
        (∃ e : Abelian.image sigma ≅ I.toModules,
          (Scheme.Modules.toPresheafOfModules X).map e.hom ≫ I.toSubmodule.ι =
            (Scheme.Modules.toPresheafOfModules X).map (Abelian.image.ι sigma) ∧
          IsIso (Abelian.factorThruImage sigma ≫ e.hom)) ∧
        I.subscheme =
          «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier.zero_scheme_definition»
            X M hInv (s.val (.op ⊤)) ∧
        I.IsEffectiveCartierIdeal := by
  intro M sectionMap sigma hRegular
  have hInvM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover
      (X := X) (M := M)).mpr
      ⟨X, fun x => (hInv x).choose.1,
        eq_top_iff.mpr fun x _ =>
          TopologicalSpace.Opens.mem_iSup.mpr ⟨x, (hInv x).choose_spec.1⟩,
        fun x => ⟨(hInv x).choose_spec.2.some.symm⟩⟩
  let L_inv : TauCeti.AlgebraicGeometry.InvertibleSheaf X := ⟨M, hInvM⟩
  let L_triv : TauCeti.AlgebraicGeometry.InvertibleSheaf X :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X
  let L_dual : TauCeti.AlgebraicGeometry.InvertibleSheaf X :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.dual L_inv
  have hSigma : Mono sigma := by
    let φ : L_triv.obj ⟶ L_inv.obj :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit X).hom ≫ sectionMap
    have : Mono sectionMap := hRegular
    have hMonoφ : Mono φ := mono_comp _ _
    have hMonoTwist : Mono (L_triv.twistedToUnit L_inv φ) :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.mono_twistedToUnit_iff L_triv L_inv φ).mpr hMonoφ
    let eDual : L_dual.obj ≅ (ihom M).obj (𝟙_ X.Modules) :=
      eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj L_inv)
    let eDom : (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L_triv L_dual).obj ≅
        (ihom M).obj (𝟙_ X.Modules) :=
      TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductObjIso L_triv L_dual ≪≫
        MonoidalCategory.whiskerRightIso
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit X) L_dual.obj ≪≫
        MonoidalCategory.leftUnitor L_dual.obj ≪≫ eDual
    have hTwistEq : L_triv.twistedToUnit L_inv φ = eDom.hom ≫ sigma := by
      rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.twistedToUnit_def,
        TauCeti.AlgebraicGeometry.InvertibleSheaf.evaluationDualIso_hom,
        TauCeti.AlgebraicGeometry.InvertibleSheaf.evaluationDualIsoSheaf_hom]
      dsimp [sigma, φ, eDom, eDual, L_inv]
      rw [Scheme.Modules.dualHomUnitEquiv_symm_apply]
      have hwhisk :
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit X).hom ≫ sectionMap) ▷
            L_dual.obj =
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit X).hom ▷ L_dual.obj ≫
            sectionMap ▷ L_dual.obj := by
        rw [MonoidalCategory.comp_whiskerRight]
      rw [hwhisk]
      simp only [Category.assoc]
      congr 1
      congr 1
      have h1 : (λ_ L_dual.obj).hom ≫ eDual.hom ≫ (λ_ ((ihom M).obj (𝟙_ X.Modules))).inv =
          (𝟙_ X.Modules) ◁ eDual.hom := by
        rw [MonoidalCategory.leftUnitor_inv_naturality, Iso.hom_inv_id_assoc]
      have h2 :
          (𝟙_ X.Modules) ◁ eDual.hom ≫ sectionMap ▷ ((ihom M).obj (𝟙_ X.Modules)) =
          sectionMap ▷ L_dual.obj ≫ M ◁ eDual.hom := by
        rw [MonoidalCategory.whisker_exchange]
      have h3 : (eqToIso (congrArg (M ⊗ ·)
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj L_inv))).hom =
          M ◁ eDual.hom := by
        have hgen : ∀ (A B : X.Modules) (h : A = B),
            (eqToIso (congrArg (M ⊗ ·) h)).hom = M ◁ (eqToIso h).hom := by
          rintro A _ rfl
          simp
        exact hgen L_dual.obj ((ihom M).obj (𝟙_ X.Modules))
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj L_inv)
      calc
        sectionMap ▷ L_dual.obj ≫
            (eqToIso (congrArg (M ⊗ ·)
              (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj L_inv))).hom ≫
            (ihom.ev M).app (𝟙_ X.Modules)
          = (sectionMap ▷ L_dual.obj ≫ M ◁ eDual.hom) ≫ (ihom.ev M).app (𝟙_ X.Modules) := by
              rw [h3, Category.assoc]
              rfl
        _ = ((𝟙_ X.Modules) ◁ eDual.hom ≫ sectionMap ▷ ((ihom M).obj (𝟙_ X.Modules))) ≫
              (ihom.ev M).app (𝟙_ X.Modules) := by
              rw [h2]
        _ = ((λ_ L_dual.obj).hom ≫ eDual.hom ≫ (λ_ ((ihom M).obj (𝟙_ X.Modules))).inv) ≫
              sectionMap ▷ ((ihom M).obj (𝟙_ X.Modules)) ≫ (ihom.ev M).app (𝟙_ X.Modules) := by
              rw [h1, Category.assoc]
        _ = (λ_ L_dual.obj).hom ≫ eDual.hom ≫ (λ_ ((ihom M).obj (𝟙_ X.Modules))).inv ≫
              sectionMap ▷ ((ihom M).obj (𝟙_ X.Modules)) ≫ (ihom.ev M).app (𝟙_ X.Modules) := by
              simp only [Category.assoc]
    rw [hTwistEq] at hMonoTwist
    have hcomp : Mono (eDom.inv ≫ (eDom.hom ≫ sigma)) := mono_comp _ _
    simpa [Category.assoc] using hcomp
  have hImageFactor : IsIso (Abelian.factorThruImage sigma) := by
    have : Mono sigma := hSigma
    exact Abelian.isIso_factorThruImage sigma
  have : Mono sigma := hSigma
  let eDual : L_dual.obj ≅ (ihom M).obj (𝟙_ X.Modules) :=
    eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj L_inv)
  have : ((ihom M).obj (𝟙_ X.Modules)).IsQuasicoherent := by
    have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X ((ihom M).obj (𝟙_ X.Modules)) :=
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso eDual L_dual.property
    infer_instance
  let I : X.IdealSheafData := sigma.imageIdealSheaf
  have hLocalIdeal : ∀ U : X.affineOpens, I.ideal U = Scheme.Modules.Hom.imageIdeal sigma U.1 :=
    fun U => sigma.imageIdealSheaf_ideal U
  have hEmbeddingData :
      ∃ e : Abelian.image sigma ≅ I.toModules,
        (Scheme.Modules.toPresheafOfModules X).map e.hom ≫ I.toSubmodule.ι =
          (Scheme.Modules.toPresheafOfModules X).map (Abelian.image.ι sigma) ∧
        IsIso (Abelian.factorThruImage sigma ≫ e.hom) := by
    let e : Abelian.image sigma ≅ I.toModules :=
      (asIso (Abelian.factorThruImage sigma)).symm ≪≫
        sigma.imageIdealSheafIso ≪≫ HodgeAtoms.sheafToModulesIso I
    refine ⟨e, ?_, by dsimp [e]; infer_instance⟩
    let ιM : I.toModules ⟶ 𝟙_ X.Modules :=
      (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage I.toSubmodule.ι
    have hιM : (Scheme.Modules.toPresheafOfModules X).map ιM = I.toSubmodule.ι :=
      Functor.FullyFaithful.map_preimage _ _
    have hSheafι : (HodgeAtoms.sheafToModulesIso I).hom ≫ ιM = I.sheafι := by
      apply (Scheme.Modules.toPresheafOfModules X).map_injective
      rw [Functor.map_comp, hιM]
      ext U x
      rfl
    have hEmbed : e.hom ≫ ιM = Abelian.image.ι sigma := by
      apply (cancel_epi (Abelian.factorThruImage sigma)).mp
      rw [← Category.assoc]
      have hcomp : Abelian.factorThruImage sigma ≫ e.hom =
          sigma.imageIdealSheafIso.hom ≫ (HodgeAtoms.sheafToModulesIso I).hom := by
        simp [e]
      rw [hcomp, Category.assoc, hSheafι, sigma.imageIdealSheafIso_hom_ι, Abelian.image.fac]
    ext U x
    have h1 := congrArg (fun α : Abelian.image sigma ⟶ 𝟙_ X.Modules => α.val.app U x) hEmbed
    have h2 := congrArg (fun α : (Scheme.Modules.toPresheafOfModules X).obj I.toModules ⟶
      (Scheme.Modules.toPresheafOfModules X).obj (𝟙_ X.Modules) => α.app U (e.hom.val.app U x)) hιM
    exact h2.symm.trans h1
  have hSameZeroScheme :
      I.subscheme =
        «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier.zero_scheme_definition»
          X M hInv (s.val (.op ⊤)) := by
    let OX : X.Modules := 𝟙_ X.Modules
    have hSigmaOld : sigma =
        (MonoidalClosed.pre sectionMap).app OX ≫ (MonoidalClosed.unitIsoSelf (X := OX)).hom := by
      have hSymm := Scheme.Modules.dualHomUnitEquiv_symm_apply M sectionMap
      have hUnitEval :
          (MonoidalClosed.unitIsoSelf (X := OX)).hom =
            (λ_ ((ihom OX).obj OX)).inv ≫ (ihom.ev OX).app OX :=
        MonoidalClosed.unitIsoSelf_hom OX
      have hPre :
          OX ◁ ((MonoidalClosed.pre sectionMap).app OX) ≫ (ihom.ev OX).app OX =
            sectionMap ▷ ((ihom M).obj OX) ≫ (ihom.ev M).app OX :=
        MonoidalClosed.id_tensor_pre_app_comp_ev (C := X.Modules) sectionMap OX
      have hNat :
          (MonoidalClosed.pre sectionMap).app OX ≫ (λ_ ((ihom OX).obj OX)).inv =
            (λ_ ((ihom M).obj OX)).inv ≫ OX ◁ ((MonoidalClosed.pre sectionMap).app OX) :=
        MonoidalCategory.leftUnitor_inv_naturality _
      calc
        sigma
          = (λ_ ((ihom M).obj OX)).inv ≫
              (sectionMap ▷ ((ihom M).obj OX) ≫ (ihom.ev M).app OX) := hSymm
        _ = (λ_ ((ihom M).obj OX)).inv ≫
              (OX ◁ ((MonoidalClosed.pre sectionMap).app OX) ≫ (ihom.ev OX).app OX) := by
              rw [hPre]
        _ = ((λ_ ((ihom M).obj OX)).inv ≫ OX ◁ ((MonoidalClosed.pre sectionMap).app OX)) ≫
              (ihom.ev OX).app OX := by
              rw [Category.assoc]
        _ = ((MonoidalClosed.pre sectionMap).app OX ≫ (λ_ ((ihom OX).obj OX)).inv) ≫
              (ihom.ev OX).app OX := by
              rw [← hNat]
        _ = (MonoidalClosed.pre sectionMap).app OX ≫
              ((λ_ ((ihom OX).obj OX)).inv ≫ (ihom.ev OX).app OX) := by
              rw [Category.assoc]
        _ = (MonoidalClosed.pre sectionMap).app OX ≫
              (MonoidalClosed.unitIsoSelf (X := OX)).hom := by
              rw [← hUnitEval]
    have hUnitScale : ∀ (U : X.Opens),
        ∃ c r₀ : Γ(X, U), r₀ * c = 1 ∧
          ∀ (u : Γ((ihom OX).obj OX, U)),
            (show Γ(X, U) from
              ((OX.ihomObjEquiv OX U u).val.app (.op (Over.mk (𝟙 U)))) (1 : Γ(X, U))) =
              (show Γ(X, U) from
                ((MonoidalClosed.unitIsoSelf (X := OX)).hom).val.app (.op U) u) * c := by
      intro U
      let e₁ : Γ((ihom OX).obj OX, U) :=
        ((MonoidalClosed.unitIsoSelf (X := OX)).inv).val.app (.op U) (1 : Γ(X, U))
      let c : Γ(X, U) :=
        ((OX.ihomObjEquiv OX U e₁).val.app (.op (Over.mk (𝟙 U)))) (1 : Γ(X, U))
      have hMul : ∀ (u : Γ((ihom OX).obj OX, U)),
          (show Γ(X, U) from
            ((OX.ihomObjEquiv OX U u).val.app (.op (Over.mk (𝟙 U)))) (1 : Γ(X, U))) =
            (show Γ(X, U) from
              ((MonoidalClosed.unitIsoSelf (X := OX)).hom).val.app (.op U) u) * c := by
        intro u
        let r : Γ(X, U) := ((MonoidalClosed.unitIsoSelf (X := OX)).hom).val.app (.op U) u
        have hu : u = r • e₁ := by
          have hhi : ((MonoidalClosed.unitIsoSelf (X := OX)).inv).val.app (.op U) r = u :=
            congrArg (fun α : (ihom OX).obj OX ⟶ (ihom OX).obj OX => α.val.app (.op U) u)
              (MonoidalClosed.unitIsoSelf (X := OX)).hom_inv_id
          have h1 : (r : Γ(X, U)) = r • (1 : Γ(X, U)) := by rw [smul_eq_mul, mul_one]
          have h2 : ((MonoidalClosed.unitIsoSelf (X := OX)).inv).val.app (.op U) (r • (1 : Γ(X, U))) =
              r • e₁ :=
            map_smul (((MonoidalClosed.unitIsoSelf (X := OX)).inv).val.app (.op U)).hom r
              (1 : Γ(X, U))
          exact hhi.symm.trans ((congrArg (((MonoidalClosed.unitIsoSelf (X := OX)).inv).val.app (.op U)) h1).trans h2)
        have hsmul := SheafOfModules.ihomObjEquiv_smul_app (R := X.sheaf) OX OX U r e₁ (𝟙 U) (1 : Γ(X, U))
        have hid : X.sheaf.obj.map (𝟙 U).op r = r := by
          rw [op_id, CategoryTheory.Functor.map_id]
          rfl
        conv_lhs => rw [hu]
        refine hsmul.trans ?_
        rw [hid]
        exact smul_eq_mul r c
      let u₀ : Γ((ihom OX).obj OX, U) := (OX.ihomObjEquiv OX U).symm (𝟙 (OX.over U))
      let r₀ : Γ(X, U) := ((MonoidalClosed.unitIsoSelf (X := OX)).hom).val.app (.op U) u₀
      refine ⟨c, r₀, ?_, hMul⟩
      have h0 : (show Γ(X, U) from
          ((OX.ihomObjEquiv OX U u₀).val.app (.op (Over.mk (𝟙 U)))) (1 : Γ(X, U))) =
          r₀ * c := hMul u₀
      have h1 : (show Γ(X, U) from
          ((OX.ihomObjEquiv OX U u₀).val.app (.op (Over.mk (𝟙 U)))) (1 : Γ(X, U))) =
          (1 : Γ(X, U)) := by
        dsimp [u₀]
        rw [Equiv.apply_symm_apply]
        rfl
      exact h0.symm.trans h1
    have hSigmaApp : ∀ (U : X.Opens),
        ∃ c r₀ : Γ(X, U), r₀ * c = 1 ∧
          ∀ (t : Γ((ihom M).obj OX, U)),
            (show Γ(X, U) from
              ((M.ihomObjEquiv OX U t).val.app (.op (Over.mk (𝟙 U))))
                (M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (s.val (.op ⊤)))) =
              (show Γ(X, U) from sigma.app U t) * c := by
      intro U
      obtain ⟨c, r₀, hrc, hMul⟩ := hUnitScale U
      refine ⟨c, r₀, hrc, fun t => ?_⟩
      have h1 : (show Γ(X, U) from sigma.app U t) =
          (show Γ(X, U) from
            ((MonoidalClosed.unitIsoSelf (X := OX)).hom).val.app (.op U)
              (((MonoidalClosed.pre sectionMap).app OX).val.app (.op U) t)) := by
        rw [hSigmaOld]
        rfl
      have h2 := hMul (((MonoidalClosed.pre sectionMap).app OX).val.app (.op U) t)
      have h3 : (OX.ihomObjEquiv OX U (((MonoidalClosed.pre sectionMap).app OX).val.app (.op U) t)) =
          sectionMap.over U ≫ M.ihomObjEquiv OX U t :=
        SheafOfModules.ihomObjEquiv_pre_app_app (R := X.sheaf) M OX sectionMap U t
      rw [h1, ← h2, h3]
      change ((M.ihomObjEquiv OX U t).val.app (.op (Over.mk (𝟙 U))))
        (M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (s.val (.op ⊤))) =
        ((M.ihomObjEquiv OX U t).val.app (.op (Over.mk (𝟙 U))))
          ((sectionMap.val.app (.op U)) (1 : Γ(X, U)))
      congr 1
      have hsec : (sectionMap.val.app (.op U)) (1 : Γ(X, U)) = s.val (.op U) := by
        dsimp [sectionMap]
        rw [TauCeti.SheafOfModules.unitHomEquiv_symm_val_app]
        exact one_smul _ _
      rw [hsec]
      exact s.property (homOfLE (show U ≤ ⊤ from le_top)).op
    obtain ⟨J, _, hJAffine, hJSubscheme, _⟩ :=
      «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.section_zero_scheme_ideal»
        X L_inv (s.val (.op ⊤))
    have hIJ : I = J := by
      apply Scheme.IdealSheafData.ext_of_iSup_eq_top
        (fun x : X => (hInv x).choose)
        (eq_top_iff.mpr fun x _ =>
          TopologicalSpace.Opens.mem_iSup.mpr ⟨x, (hInv x).choose_spec.1⟩)
      intro x
      let U : X.affineOpens := (hInv x).choose
      let eRestrict : (Scheme.Modules.restrictFunctor U.1.ι).obj M ≅
          SheafOfModules.unit U.1.toScheme.ringCatSheaf :=
        (hInv x).choose_spec.2.some
      let eOver : M.over U.1 ≅ OX.over U.1 :=
        (Scheme.Modules.overEquiv U.1).fullyFaithfulFunctor.preimageIso
          ((Scheme.Modules.overFunctorEquiv U.1).app M ≪≫
            eRestrict ≪≫
            (Scheme.Modules.restrictUnitIso U.1.ι).symm ≪≫
            ((Scheme.Modules.overFunctorEquiv U.1).app OX).symm)
      obtain ⟨c, r₀, hrc, hApp⟩ := hSigmaApp U.1
      rw [hLocalIdeal U, hJAffine U]
      apply le_antisymm
      · intro r hr
        obtain ⟨t, rfl⟩ := (Scheme.Modules.Hom.mem_imageIdeal sigma).mp hr
        let φ : Module.Dual Γ(X, U) Γ(M, U) :=
          ((M.ihomObjEquiv OX U.1 t).val.app (.op (Over.mk (𝟙 U.1)))).hom
        let val : Γ(X, U) := sigma.app U.1 t
        have hEq : val = r₀ * φ
            (M.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op (s.val (.op ⊤))) := by
          have ht : φ (M.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op (s.val (.op ⊤))) =
              val * c := hApp t
          calc
            val = val * 1 := (mul_one val).symm
            _ = val * (r₀ * c) := by rw [hrc]
            _ = r₀ * (val * c) := by ring
            _ = r₀ * φ (M.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op (s.val (.op ⊤))) := by
                rw [ht]
        change val ∈ _
        rw [hEq]
        exact Ideal.mul_mem_left _ r₀ (Ideal.subset_span ⟨φ, rfl⟩)
      · rw [Ideal.span_le]
        rintro r ⟨φ, rfl⟩
        let t₀ : Γ((ihom M).obj OX, U.1) := (M.ihomObjEquiv OX U.1).symm eOver.hom
        let e₀ : Γ(M, U) →ₗ[Γ(X, U)] Γ(X, U) :=
          (eOver.hom.val.app (.op (Over.mk (𝟙 U.1)))).hom
        let e₀_inv : Γ(X, U) →ₗ[Γ(X, U)] Γ(M, U) :=
          (eOver.inv.val.app (.op (Over.mk (𝟙 U.1)))).hom
        let m : Γ(M, U) := M.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op (s.val (.op ⊤))
        have hInvHom : e₀_inv (e₀ m) = m := by
          have h := congrArg (fun α : M.over U.1 ⟶ M.over U.1 =>
            α.val.app (.op (Over.mk (𝟙 U.1))) m) eOver.hom_inv_id
          exact h
        have hm : m = (e₀ m) • e₀_inv 1 := by
          calc
            m = e₀_inv (e₀ m) := hInvHom.symm
            _ = e₀_inv ((e₀ m) • (1 : Γ(X, U))) := by rw [smul_eq_mul, mul_one]
            _ = (e₀ m) • e₀_inv 1 := map_smul e₀_inv (e₀ m) 1
        have hφm : φ m = φ (e₀_inv 1) * e₀ m := by
          conv_lhs => rw [hm]
          rw [map_smul, smul_eq_mul, mul_comm]
        have ht₀ : e₀ m = c * (show Γ(X, U) from sigma.app U.1 t₀) := by
          have h := hApp t₀
          rw [mul_comm] at h
          refine Eq.trans ?_ h
          change e₀ m = ((M.ihomObjEquiv OX U.1 ((M.ihomObjEquiv OX U.1).symm eOver.hom)).val.app
            (.op (Over.mk (𝟙 U.1)))) m
          rw [Equiv.apply_symm_apply]
          rfl
        change φ m ∈ Scheme.Modules.Hom.imageIdeal sigma U.1
        rw [hφm, ht₀, ← mul_assoc]
        exact Ideal.mul_mem_left _ (φ (e₀_inv 1) * c)
          ((Scheme.Modules.Hom.mem_imageIdeal sigma).mpr ⟨t₀, rfl⟩)
    rw [hIJ, hJSubscheme hInv]
  have hCartier : I.IsEffectiveCartierIdeal := by
    let φ : L_dual.obj ⟶ 𝟙_ X.Modules := eDual.hom ≫ sigma
    have : Mono φ := mono_comp eDual.hom sigma
    have hEff : φ.imageIdealSheaf.IsEffectiveCartier :=
      L_dual.isEffectiveCartier_imageIdealSheaf φ
    have hEq : φ.imageIdealSheaf = I :=
      Scheme.Modules.Hom.imageIdealSheaf_comp_iso sigma eDual
    rw [hEq] at hEff
    intro x
    obtain ⟨U, hxU, a, ha, hIa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp hEff x
    refine ⟨U, hxU, a, ?_, hIa⟩
    rw [mem_nonZeroDivisors_iff_right]
    intro r hr
    exact ha (by simpa [smul_eq_mul, mul_comm] using hr)
  exact ⟨hSigma, hImageFactor, I, hLocalIdeal, hEmbeddingData, hSameZeroScheme, hCartier⟩

/-- A regular section of an invertible module has injective dual; its
factorization through the image and then the actual zero-scheme ideal is an
isomorphism. That same ideal module is invertible, and its closed subscheme is
the existing zero scheme as an effective Cartier divisor. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier"]
theorem «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier»
    (X : Scheme.{0}) (L : SheafOfModules.{0} X.ringCatSheaf)
    (hInv : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.1.ι).obj L ≅
        SheafOfModules.unit U.1.toScheme.ringCatSheaf))
    (s : L.sections) :
    letI := TauCeti.SheafOfModules.monoidalCategory X.sheaf
    letI := TauCeti.SheafOfModules.monoidalClosed X.sheaf
    let OX : SheafOfModules.{0} X.ringCatSheaf := SheafOfModules.unit X.ringCatSheaf
    let sectionMap : OX ⟶ L := L.unitHomEquiv.symm s
    let sigma : (ihom L).obj OX ⟶ OX :=
      (MonoidalClosed.pre sectionMap).app OX ≫
        (MonoidalClosed.unitIsoSelf (X := OX)).hom
    let M : X.Modules := L
    Mono sectionMap →
      Mono sigma ∧ IsIso (Abelian.factorThruImage sigma) ∧
      ∃ I : X.IdealSheafData,
        (∀ U : X.affineOpens, I.ideal U =
          Ideal.span (Set.range fun t =>
            (show Γ(X, U.1) from sigma.val.app (.op U.1) t))) ∧
        (∃ e : Abelian.image sigma ≅ I.toModules,
          (Scheme.Modules.toPresheafOfModules X).map e.hom ≫ I.toSubmodule.ι =
            (Scheme.Modules.toPresheafOfModules X).map (Abelian.image.ι sigma) ∧
          IsIso (Abelian.factorThruImage sigma ≫ e.hom)) ∧
        TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X I.toModules ∧
        I.subscheme =
          «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier.zero_scheme_definition»
            X M hInv (s.val (.op ⊤)) ∧
    I.IsEffectiveCartierIdeal := by
  intro OX sectionMap sigma M hRegular
  have hInvM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover
      (X := X) (M := M)).mpr <| by
      classical
      choose U hxU hTriv using hInv
      exact ⟨X, fun x => (U x).1,
        TopologicalSpace.IsOpenCover.mk
          (top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxU x⟩),
        fun x => ⟨(hTriv x).some.symm⟩⟩
  have hComparison :=
    «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier.regular_section_zero_ideal_comparison»
      (X := X) (L := L) (hInv := hInv) (s := s) hRegular
  have hSigmaEq :
      (Scheme.Modules.dualHomUnitEquiv (X := X) (M := M)).symm sectionMap = sigma := by
    rw [Scheme.Modules.dualHomUnitEquiv_symm_apply (M := M) (s := sectionMap)]
    dsimp only [sigma]
    rw [MonoidalClosed.unitIsoSelf_hom]
    change (λ_ _).inv ≫ sectionMap ▷ _ ≫ (ihom.ev L).app OX =
      (pre sectionMap).app OX ≫ (λ_ _).inv ≫ (ihom.ev OX).app OX
    rw [← MonoidalClosed.id_tensor_pre_app_comp_ev (f := sectionMap) (X := OX)]
    exact (MonoidalCategory.leftUnitor_inv_naturality_assoc
      ((pre sectionMap).app OX) ((ihom.ev OX).app OX)).symm
  rw [hSigmaEq] at hComparison
  rcases hComparison with ⟨hSigma, hImageFactor, I, hLocalIdeal,
    hEmbeddingData, hSameZeroScheme, hCartier⟩
  refine ⟨hSigma, hImageFactor, I, ?_, hEmbeddingData, ?_, hSameZeroScheme, hCartier⟩
  · intro U
    rw [hLocalIdeal U]
    have hRange : (Scheme.Modules.Hom.imageIdeal sigma U.1 : Set Γ(X, U.1)) =
        Set.range fun t => (show Γ(X, U.1) from sigma.val.app (.op U.1) t) := by
      ext r
      exact Scheme.Modules.Hom.mem_imageIdeal sigma
    rw [← hRange, Ideal.span_eq]
    rfl
  · exact
      HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.ideal_dual_is_invertible.effective_cartier_ideal_module_is_invertible»
        I hCartier

end
