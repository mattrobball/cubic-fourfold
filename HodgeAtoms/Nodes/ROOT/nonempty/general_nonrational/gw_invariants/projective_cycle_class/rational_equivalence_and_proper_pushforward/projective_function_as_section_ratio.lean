module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
import Hironaka.Algebra.Proj.BaseChange
import Oka.AlgebraicGeometry.ProjectiveSpace.TheoremA
import Oka.AlgebraicGeometry.Modules.CocycleTwistPushforward
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.projective_function_section_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.projective_function_ratio_from_chart_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.cocycle_twist_unit_invertible

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- On an integral, locally Noetherian scheme with an explicit projective presentation over an
arbitrary commutative ring, a rational function can be represented as the quotient of two
nonzero global sections of one invertible sheaf. -/
@[blueprint "projective_function_as_section_ratio"]
theorem projectiveFunctionAsSectionRatio
    {R : Type*} [CommRing R] (X : Over (Spec (CommRingCat.of R)))
    [AlgebraicGeometry.IsIntegral X.left]
    [AlgebraicGeometry.IsLocallyNoetherian X.left]
    (P : ProjectiveSpace.Presentation X.hom)
    (g : X.left.functionFieldˣ) :
    ∃ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left)
      (s t : Γ(L.obj, ⊤)) (hs : s ≠ 0) (ht : t ≠ 0)
      (U : X.left.Opens) (hU : Dense (U : Set X.left))
      (e : SheafOfModules.free (R := X.left.ringCatSheaf.over U) PUnit ≅ L.obj.over U),
      Scheme.Modules.rationalFunction L.obj e hU ⊤ s =
        (g : X.left.functionField) *
          Scheme.Modules.rationalFunction L.obj e hU ⊤ t := by
  let n := P.ambientDimension
  let S₀ : Type _ := ULift ℤ
  let a : S₀ →+* R :=
    (Int.castRingHom R).comp ULift.ringEquiv.toRingHom
  let t₀ : Spec (.of S₀) ≅ ⊤_ Scheme :=
    specULiftZIsTerminal.uniqueUpToIso terminalIsTerminal
  let h := @Proj.isPullback_projMap (Fin (n + 1)) S₀ _ R _ a.toAlgebra
  let e : AlgebraicGeometry.ProjectiveSpace n R ≅
      _root_.ProjectiveSpace (Fin (n + 1)) (Spec (CommRingCat.of R)) :=
    (h.of_iso
      (P' := Proj (homogeneousSubmodule (Fin (n + 1)) R))
      (X' := Spec (.of R))
      (Y' := Proj (homogeneousSubmodule (Fin (n + 1)) S₀))
      (Z' := ⊤_ Scheme)
      (fst' := Proj.projToSpec (Fin (n + 1)) R)
      (snd' := @Proj.projMap (Fin (n + 1)) S₀ _ R _ a.toAlgebra)
      (f' := terminal.from (Spec (.of R)))
      (g' := terminal.from (Proj (homogeneousSubmodule (Fin (n + 1)) S₀)))
      (Iso.refl _) (Iso.refl _) (Iso.refl _) t₀
      (by simp) (by simp) (by exact Subsingleton.elim _ _) (by exact Subsingleton.elim _ _)
      ).isoPullback
  letI : IsClosedImmersion P.immersion := P.isClosedImmersion
  letI : IsIso e.inv := by infer_instance
  have hImm : IsClosedImmersion (P.immersion ≫ e.inv) := by infer_instance
  let i : X.left ⟶ AlgebraicGeometry.ProjectiveSpace n R := P.immersion ≫ e.inv
  letI : IsClosedImmersion i := hImm
  letI : QuasiCompact i := inferInstance
  letI : QuasiSeparated i := inferInstance
  have hcover : i (genericPoint X.left) ∈ ⨆ j : Fin (n + 1),
      AlgebraicGeometry.ProjectiveSpace.U n R j :=
    (AlgebraicGeometry.ProjectiveSpace.iSup_U n R).ge (Set.mem_univ _)
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hcover
  let U : X.left.Opens := i ⁻¹ᵁ AlgebraicGeometry.ProjectiveSpace.U n R j
  have hη : genericPoint X.left ∈ U := by simpa [U] using hj
  have hUaff : IsAffineOpen U :=
    (AlgebraicGeometry.ProjectiveSpace.isAffineOpen_U j).preimage i
  letI : Nonempty U := ⟨genericPoint X.left, hη⟩
  letI : IsFractionRing Γ(X.left, U) X.left.functionField :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen X.left U hUaff
  obtain ⟨num, den, hden, hfrac⟩ :=
    IsFractionRing.div_surjective (Γ(X.left, U)) (g : X.left.functionField)
  let F : (AlgebraicGeometry.ProjectiveSpace n R).Modules :=
    (Scheme.Modules.pushforward i).obj (SheafOfModules.unit X.left.ringCatSheaf)
  letI : (SheafOfModules.unit X.left.ringCatSheaf).IsQuasicoherent :=
    TauCeti.AlgebraicGeometry.isQuasicoherent_structureSheaf X.left
  let V' : Fin (n + 1) → (AlgebraicGeometry.ProjectiveSpace n R).Opens :=
    AlgebraicGeometry.ProjectiveSpace.U n R
  let chartPre : Fin (n + 1) → X.left.Opens := fun k => i ⁻¹ᵁ V' k
  have hchartPreEq (k : Fin (n + 1)) : chartPre k = i ⁻¹ᵁ V' k := rfl
  have hchartPre (k : Fin (n + 1)) : chartPre k ≤ i ⁻¹ᵁ V' k := le_rfl
  have hpair (k l : Fin (n + 1)) :
      chartPre k ⊓ chartPre l ≤ i ⁻¹ᵁ (V' k ⊓ V' l) := by
    change i ⁻¹ᵁ V' k ⊓ i ⁻¹ᵁ V' l ≤ i ⁻¹ᵁ (V' k ⊓ V' l)
    rw [← Scheme.Hom.preimage_inf]
  let c : Scheme.Modules.Cocycle V' := AlgebraicGeometry.ProjectiveSpace.cocycle n R
  let d : Scheme.Modules.Cocycle chartPre :=
    { g := fun k l => i.appLE (V' k ⊓ V' l) (chartPre k ⊓ chartPre l)
        (hpair k l) (c.g k l)
      self := by
        intro k
        simp [c.self]
      mul := by
        intro k l m
        have hpre : chartPre k ⊓ chartPre l ⊓ chartPre m ≤
            i ⁻¹ᵁ (V' k ⊓ V' l ⊓ V' m) := by
          change i ⁻¹ᵁ V' k ⊓ i ⁻¹ᵁ V' l ⊓ i ⁻¹ᵁ V' m ≤
            i ⁻¹ᵁ (V' k ⊓ V' l ⊓ V' m)
          rw [← Scheme.Hom.preimage_inf, ← Scheme.Hom.preimage_inf]
        change (TopCat.Presheaf.restrictOpen
              (i.appLE (V' k ⊓ V' l) (chartPre k ⊓ chartPre l) (hpair k l)
                (c.g k l)) _ (by order)) *
            (TopCat.Presheaf.restrictOpen
              (i.appLE (V' l ⊓ V' m) (chartPre l ⊓ chartPre m) (hpair l m)
                (c.g l m)) _ (by order)) =
              TopCat.Presheaf.restrictOpen
                (i.appLE (V' k ⊓ V' m) (chartPre k ⊓ chartPre m) (hpair k m)
                  (c.g k m)) _ (by order)
        rw [AlgebraicGeometry.Scheme.Modules.res_appLE,
          AlgebraicGeometry.Scheme.Modules.res_appLE,
          AlgebraicGeometry.Scheme.Modules.res_appLE]
        have hkl : i.appLE (V' k ⊓ V' l) _
            ((show chartPre k ⊓ chartPre l ⊓ chartPre m ≤ chartPre k ⊓ chartPre l
              from by order).trans (hpair k l)) (c.g k l) =
            i.appLE (V' k ⊓ V' l ⊓ V' m) _ hpre
              (TopCat.Presheaf.restrictOpen (c.g k l)
                (V' k ⊓ V' l ⊓ V' m) (by order)) := by
          symm
          exact AlgebraicGeometry.Scheme.Modules.appLE_res i (by order) hpre (c.g k l)
        have hlm : i.appLE (V' l ⊓ V' m) _
            ((show chartPre k ⊓ chartPre l ⊓ chartPre m ≤ chartPre l ⊓ chartPre m
              from by order).trans (hpair l m)) (c.g l m) =
            i.appLE (V' k ⊓ V' l ⊓ V' m) _ hpre
              (TopCat.Presheaf.restrictOpen (c.g l m)
                (V' k ⊓ V' l ⊓ V' m) (by order)) := by
          symm
          exact AlgebraicGeometry.Scheme.Modules.appLE_res i (by order) hpre (c.g l m)
        have hkm : i.appLE (V' k ⊓ V' m) _
            ((show chartPre k ⊓ chartPre l ⊓ chartPre m ≤ chartPre k ⊓ chartPre m
              from by order).trans (hpair k m)) (c.g k m) =
            i.appLE (V' k ⊓ V' l ⊓ V' m) _ hpre
              (TopCat.Presheaf.restrictOpen (c.g k m)
                (V' k ⊓ V' l ⊓ V' m) (by order)) := by
          symm
          exact AlgebraicGeometry.Scheme.Modules.appLE_res i (by order) hpre (c.g k m)
        rw [hkl, hlm, hkm]
        have hc := c.mul_res k l m (V' k ⊓ V' l ⊓ V' m) le_rfl
        have hm := congrArg
          (i.appLE (V' k ⊓ V' l ⊓ V' m)
            (chartPre k ⊓ chartPre l ⊓ chartPre m) hpre) hc
        simpa only [map_mul] using hm }
  have hpull : Scheme.Modules.Cocycle.IsPullback i (fun k : Fin (n + 1) => k)
      hchartPre c d := by
    intro k l W hW
    dsimp [d]
    rw [AlgebraicGeometry.Scheme.Modules.res_appLE]
  have hpushSection (k : Fin (n + 1)) :
      Γ(F, V' k) = Γ(SheafOfModules.unit X.left.ringCatSheaf, i ⁻¹ᵁ V' k) := by
    dsimp [F]
    exact Scheme.Modules.pushforward_obj_obj (f := i)
      (M := SheafOfModules.unit X.left.ringCatSheaf) (U := V' k)
  have hsectionOpen (k : Fin (n + 1)) :
      Γ(F, ⊤ ⊓ V' k) =
        Γ(SheafOfModules.unit X.left.ringCatSheaf, i ⁻¹ᵁ V' k) :=
    (congrArg (fun W : (AlgebraicGeometry.ProjectiveSpace n R).Opens => Γ(F, W))
      (top_inf_eq (V' k))).trans (hpushSection k)
  let numSection : Γ(F, AlgebraicGeometry.ProjectiveSpace.U n R j) :=
    (hpushSection j).symm ▸ (Scheme.Modules.unitSectionsEquiv X.left U).symm num
  let denSection : Γ(F, AlgebraicGeometry.ProjectiveSpace.U n R j) :=
    (hpushSection j).symm ▸ (Scheme.Modules.unitSectionsEquiv X.left U).symm den
  letI : F.IsQuasicoherent := by
    exact Scheme.Modules.isQuasicoherent_pushforward
      (SheafOfModules.unit X.left.ringCatSheaf) i
  obtain ⟨mNum, hmNum⟩ :=
    AlgebraicGeometry.ProjectiveSpace.exists_twist_section_eq F j numSection
  obtain ⟨mDen, hmDen⟩ :=
    AlgebraicGeometry.ProjectiveSpace.exists_twist_section_eq F j denSection
  let m := max mNum mDen
  obtain ⟨σNum, hσNum⟩ := hmNum m (Nat.le_max_left _ _)
  obtain ⟨σDen, hσDen⟩ := hmDen m (Nat.le_max_right _ _)
  let cM : Scheme.Modules.Cocycle V' := c ^ (m : ℤ)
  let dM : Scheme.Modules.Cocycle chartPre := d ^ (m : ℤ)
  let numComp : ∀ k : Fin (n + 1),
      Γ(SheafOfModules.unit X.left.ringCatSheaf, ⊤ ⊓ chartPre k) := fun k => by
    simpa [hchartPreEq k] using
      (Scheme.Modules.pushforward_obj_obj (f := i)
        (M := SheafOfModules.unit X.left.ringCatSheaf) (U := V' k) ▸
        (top_inf_eq (V' k) ▸ Scheme.Modules.twistComp (c := cM) σNum k))
  let denComp : ∀ k : Fin (n + 1),
      Γ(SheafOfModules.unit X.left.ringCatSheaf, ⊤ ⊓ chartPre k) := fun k => by
    simpa [hchartPreEq k] using
      (Scheme.Modules.pushforward_obj_obj (f := i)
        (M := SheafOfModules.unit X.left.ringCatSheaf) (U := V' k) ▸
        (top_inf_eq (V' k) ▸ Scheme.Modules.twistComp (c := cM) σDen k))
  have hpullM : Scheme.Modules.Cocycle.IsPullback i (fun k : Fin (n + 1) => k)
      hchartPre cM dM := hpull.zpow m
  have hnumCompat := projectiveFunctionSectionCompat i V' chartPre (by intro k; rfl)
    cM dM hpullM σNum
  have hdenCompat := projectiveFunctionSectionCompat i V' chartPre (by intro k; rfl)
    cM dM hpullM σDen
  have numComp_compat_mul (k l : Fin (n + 1)) :
      TopCat.Presheaf.restrictOpen (numComp k) (⊤ ⊓ (chartPre k ⊓ chartPre l)) (by order) =
        (show Γ(X.left, ⊤ ⊓ (chartPre k ⊓ chartPre l)) from
          TopCat.Presheaf.restrictOpen (dM.g k l)
            (⊤ ⊓ (chartPre k ⊓ chartPre l)) (by order)) *
          (show Γ(X.left, ⊤ ⊓ (chartPre k ⊓ chartPre l)) from
            TopCat.Presheaf.restrictOpen (numComp l)
              (⊤ ⊓ (chartPre k ⊓ chartPre l)) (by order)) := by
    have h := hnumCompat k l
    rw [← AlgebraicGeometry.Scheme.Modules.unit_smul]
    exact h
  have denComp_compat_mul (k l : Fin (n + 1)) :
      TopCat.Presheaf.restrictOpen (denComp k) (⊤ ⊓ (chartPre k ⊓ chartPre l)) (by order) =
        (show Γ(X.left, ⊤ ⊓ (chartPre k ⊓ chartPre l)) from
          TopCat.Presheaf.restrictOpen (dM.g k l)
            (⊤ ⊓ (chartPre k ⊓ chartPre l)) (by order)) *
          (show Γ(X.left, ⊤ ⊓ (chartPre k ⊓ chartPre l)) from
            TopCat.Presheaf.restrictOpen (denComp l)
              (⊤ ⊓ (chartPre k ⊓ chartPre l)) (by order)) := by
    have h := hdenCompat k l
    rw [← AlgebraicGeometry.Scheme.Modules.unit_smul]
    exact h
  have hcoverX : ⨆ k : Fin (n + 1), chartPre k = ⊤ := by
    dsimp [chartPre, V']
    exact i.iSup_preimage_eq_top (AlgebraicGeometry.ProjectiveSpace.iSup_U n R)
  let M : X.left.Modules := Scheme.Modules.twist (SheafOfModules.unit X.left.ringCatSheaf) dM
  let hInv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.left M :=
    cocycleTwistUnitInvertible chartPre dM (TopologicalSpace.IsOpenCover.mk hcoverX)
  let L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left := ⟨M, hInv⟩
  let sM : Γ(M, ⊤) := Scheme.Modules.twistMk numComp (fun k l => hnumCompat k l)
  let tM : Γ(M, ⊤) := Scheme.Modules.twistMk denComp (fun k l => hdenCompat k l)
  have hsa : Scheme.Modules.unitSectionsEquiv X.left (chartPre j)
      (top_inf_eq (chartPre j) ▸ Scheme.Modules.twistComp sM j) = num := by
    change Scheme.Modules.unitSectionsEquiv X.left (chartPre j)
      (top_inf_eq (chartPre j) ▸ numComp j) = num
    exact projectiveFunctionPushforwardComponent
      i V' chartPre hchartPreEq j num (hpushSection j) numSection rfl
      cM σNum hσNum (numComp j) rfl
  have htb : Scheme.Modules.unitSectionsEquiv X.left (chartPre j)
      (top_inf_eq (chartPre j) ▸ Scheme.Modules.twistComp tM j) = den := by
    change Scheme.Modules.unitSectionsEquiv X.left (chartPre j)
      (top_inf_eq (chartPre j) ▸ denComp j) = den
    exact projectiveFunctionPushforwardComponent
      i V' chartPre hchartPreEq j den (hpushSection j) denSection rfl
      cM σDen hσDen (denComp j) rfl
  have hU : Dense (U : Set X.left) :=
    (dense_iff_closure_eq.mpr (genericPoint_closure X.left)).mono
      (Set.singleton_subset_iff.mpr hη)
  have hUchart : chartPre j = U := rfl
  have hU' : Dense (chartPre j : Set X.left) := by simpa [hUchart] using hU
  have hfracCanonical : X.left.germToFunctionField (chartPre j) num /
      X.left.germToFunctionField (chartPre j) den = (g : X.left.functionField) := by
    exact hfrac
  obtain ⟨e, hs, ht, hRatio⟩ :=
    @projectiveFunctionRatioFromChartData X.left inferInstance (Fin (n + 1))
      chartPre dM j hU' inferInstance inferInstance sM tM num den
      (mem_nonZeroDivisors_iff_ne_zero.mp hden) hsa htb
      (g : X.left.functionField) g.ne_zero hfracCanonical
  exact ⟨L, sM, tM, hs, ht, U, hU, e, hRatio⟩

end HodgeAtoms
