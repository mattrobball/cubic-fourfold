module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_square_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.mate_on_complexes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.total_right_derived_unit_single_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_pullback_single_comparison_iso
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective

/-!
# The derived base change map at a module placed in one degree
-/

public section

open CategoryTheory Limits CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe w

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local instance] _root_.Child1

variable {C D B E : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D] [SmallCategory.{w} B]
  [SmallCategory.{w} E]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
  {L : GrothendieckTopology E}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {T : Sheaf H CommRingCat.{w}} {U : Sheaf L CommRingCat.{w}}

/-- The variant of `isIso_mateEquiv_app_of_additive` asking the mate of modules to be invertible
at one object `M`, for a complex whose terms are zero or isomorphic to `M`. -/
theorem isIso_mateEquiv_app_of_additive_at
    {A B A' B' DA DB DA' DB' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
    [Category* DA] [Category* DB] [Category* DA'] [Category* DB']
    [Preadditive A] [Preadditive B] [Preadditive A'] [Preadditive B']
    {ι : Type*} (c : ComplexShape ι)
    {QA : HomologicalComplex A c ⥤ DA} {QB : HomologicalComplex B c ⥤ DB}
    {QA' : HomologicalComplex A' c ⥤ DA'} {QB' : HomologicalComplex B' c ⥤ DB'}
    {P : B ⥤ A} {F : A ⥤ B} [P.Additive] [F.Additive] {L : DB ⥤ DA} {R : DA ⥤ DB}
    (a : P ⊣ F) (adj : L ⊣ R)
    (lam : QB ⋙ L ⟶ P.mapHomologicalComplex c ⋙ QA)
    (rho : F.mapHomologicalComplex c ⋙ QB ⟶ QA ⋙ R)
    (h : ∀ I, L.map (rho.app I) ≫ adj.counit.app (QA.obj I) =
      lam.app ((F.mapHomologicalComplex c).obj I) ≫
        QA.map ((a.mapHomologicalComplex c).counit.app I))
    {P' : B' ⥤ A'} {F' : A' ⥤ B'} [P'.Additive] [F'.Additive] {L' : DB' ⥤ DA'} {R' : DA' ⥤ DB'}
    (a' : P' ⊣ F') (adj' : L' ⊣ R')
    (lam' : QB' ⋙ L' ⟶ P'.mapHomologicalComplex c ⋙ QA')
    (rho' : F'.mapHomologicalComplex c ⋙ QB' ⟶ QA' ⋙ R')
    (h' : ∀ I, L'.map (rho'.app I) ≫ adj'.counit.app (QA'.obj I) =
      lam'.app ((F'.mapHomologicalComplex c).obj I) ≫
        QA'.map ((a'.mapHomologicalComplex c).counit.app I))
    {E : A ⥤ A'} {E' : B ⥤ B'} [E.Additive] [E'.Additive] {DE : DA ⥤ DA'} {DE' : DB ⥤ DB'}
    (e : QA ⋙ DE ⟶ E.mapHomologicalComplex c ⋙ QA')
    (e' : QB ⋙ DE' ⟶ E'.mapHomologicalComplex c ⋙ QB')
    (s : E' ⋙ P' ⟶ P ⋙ E) (σ : DE' ⋙ L' ⟶ L ⋙ DE)
    (hσ : ∀ Y, σ.app (QB.obj Y) ≫ DE.map (lam.app Y) ≫
        e.app ((P.mapHomologicalComplex c).obj Y) =
      L'.map (e'.app Y) ≫ lam'.app ((E'.mapHomologicalComplex c).obj Y) ≫
        QA'.map ((NatTrans.mapHomologicalComplex s c).app Y))
    (I : HomologicalComplex A c) (M : A) (hs : IsIso ((mateEquiv a a' s).natTrans.app M))
    (hI : ∀ k, IsZero (I.X k) ∨ Nonempty (I.X k ≅ M))
    (hrho : IsIso (rho.app I)) (hrho' : IsIso (rho'.app ((E.mapHomologicalComplex c).obj I)))
    (he : IsIso (e.app I)) (he' : IsIso (e'.app ((F.mapHomologicalComplex c).obj I))) :
    IsIso ((mateEquiv adj adj' σ).app (QA.obj I)) := by
  refine isIso_mateEquiv_app_of_complexes (a.mapHomologicalComplex c) adj lam rho h
    (a'.mapHomologicalComplex c) adj' lam' rho' h' e e'
    (show E'.mapHomologicalComplex c ⋙ P'.mapHomologicalComplex c ⟶
        P.mapHomologicalComplex c ⋙ E.mapHomologicalComplex c from
      NatTrans.mapHomologicalComplex s c) σ hσ I hrho hrho' he he' ?_
  have hf : ∀ k, ((mateEquiv (a.mapHomologicalComplex c) (a'.mapHomologicalComplex c)
      (show E'.mapHomologicalComplex c ⋙ P'.mapHomologicalComplex c ⟶
          P.mapHomologicalComplex c ⋙ E.mapHomologicalComplex c from
        NatTrans.mapHomologicalComplex s c)).app I).f k =
      (mateEquiv a a' s).natTrans.app (I.X k) := by
    intro k
    simp [mateEquiv_apply]
  have : ∀ k, IsIso (((mateEquiv (a.mapHomologicalComplex c) (a'.mapHomologicalComplex c)
      (show E'.mapHomologicalComplex c ⋙ P'.mapHomologicalComplex c ⟶
          P.mapHomologicalComplex c ⋙ E.mapHomologicalComplex c from
        NatTrans.mapHomologicalComplex s c)).app I).f k) := fun k => by
    rw [hf k]
    rcases hI k with h0 | ⟨⟨φ⟩⟩
    · have h1 : IsZero ((F ⋙ E').obj (I.X k)) := E'.map_isZero (F.map_isZero h0)
      have h2 : IsZero ((E ⋙ F').obj (I.X k)) := F'.map_isZero (E.map_isZero h0)
      exact ⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩
    · exact (NatTrans.isIso_app_iff_of_iso _ φ).mpr hs
  exact HomologicalComplex.Hom.isIso_of_components _

/-- If the derived direct image of a module placed in degree zero has cohomology only in degree
zero, then the comparison from the termwise direct image of the module placed in any degree to its
derived direct image is invertible. -/
theorem isIso_directImageCochainUnit_single (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [(moduleDirectImage φ).Additive]
    (rho : (moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ unboundedTotalDirectImage φ)
    (hrho : ∀ I : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ, I.IsKInjective →
      IsIso (rho.app I))
    (M : SheafOfModules.{w} (ringCatSheaf S))
    (hv : ∀ q : ℤ, q ≠ 0 → IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) q).obj
        ((unboundedTotalDirectImage φ).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj M))))
    (n : ℤ) :
    IsIso (rho.app ((HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj M)) := by
  let Gc := (moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)
  let QS := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))
  let QR := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))
  let WS := HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)
  have _ : (Gc ⋙ QR).HasRightDerivedFunctor WS :=
    (hasRightDerived_of_kInjectiveReplacement φ
      (fun X => _root_.unbounded_k_injective_replacement _ _ _ X)).choose_spec
  let β : Gc ⋙ QR ⟶ QS ⋙ unboundedTotalDirectImage φ := (Gc ⋙ QR).totalRightDerivedUnit QS WS
  have hβ : ∀ I : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ, I.IsKInjective →
      IsIso (β.app I) := by
    intro I hI
    haveI := hI
    obtain ⟨-, h2, -⟩ := (derivedPullbackDirectImageAdjunction R S φ).derivedFromOrdinary
    obtain ⟨hRu, -⟩ := h2 I I (𝟙 I) inferInstance hI
    exact hRu
  -- `rho` differs from the right derived unit by an automorphism of the derived functor
  have : (unboundedTotalDirectImage φ).IsRightDerivedFunctor β WS :=
    inferInstanceAs (((Gc ⋙ QR).totalRightDerived QS WS).IsRightDerivedFunctor β WS)
  let τ : unboundedTotalDirectImage φ ⟶ unboundedTotalDirectImage φ :=
    (unboundedTotalDirectImage φ).rightDerivedDesc β WS (unboundedTotalDirectImage φ) rho
  have hτ : ∀ X, β.app X ≫ τ.app (QS.obj X) = rho.app X := fun X =>
    (unboundedTotalDirectImage φ).rightDerived_fac_app β WS (unboundedTotalDirectImage φ) rho X
  have hτiso : ∀ Y, IsIso (τ.app Y) := by
    intro Y
    have : QS.EssSurj := Localization.essSurj QS WS
    obtain ⟨I, r, hr, hI⟩ :=
      _root_.unbounded_k_injective_replacement _ _ _ (QS.objPreimage Y)
    haveI := hr
    have : IsIso (QS.map r) := Localization.inverts QS WS r ((HomologicalComplex.mem_quasiIso_iff r).mpr hr)
    refine (NatTrans.isIso_app_iff_of_iso τ
      ((QS.objObjPreimageIso Y).symm ≪≫ asIso (QS.map r))).mpr ?_
    have := hβ I hI
    have := hrho I hI
    have h : IsIso (β.app I ≫ τ.app (QS.obj I)) := by
      rw [hτ I]
      infer_instance
    exact IsIso.of_isIso_comp_left (β.app I) _
  have hiff : ∀ X, IsIso (β.app X) → IsIso (rho.app X) := by
    intro X hX
    have := hτiso (QS.obj X)
    rw [← hτ X]
    exact IsIso.comp_isIso' hX this
  -- resolve `M` placed in degree zero
  let X0 : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ :=
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M
  have h0 : IsIso (rho.app X0) :=
    hiff X0 (isIso_totalRightDerivedUnit_single_zero φ M hv)
  obtain ⟨I, i, hi, hI⟩ := _root_.unbounded_k_injective_replacement _ _ _ X0
  haveI := hi
  have : IsIso (QS.map i) := Localization.inverts QS WS i ((HomologicalComplex.mem_quasiIso_iff i).mpr hi)
  have hGi : QuasiIso (Gc.map i) := by
    have := hrho I hI
    have h := rho.naturality i
    have : IsIso (QR.map (Gc.map i) ≫ rho.app I) := by
      change IsIso ((Gc ⋙ QR).map i ≫ rho.app I)
      rw [h]
      change IsIso (rho.app X0 ≫ (unboundedTotalDirectImage φ).map (QS.map i))
      infer_instance
    have : IsIso (QR.map (Gc.map i)) := IsIso.of_isIso_comp_right _ (rho.app I)
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp this
  -- the same resolution, shifted to degree `n`
  let e : X0⟦(-n)⟧ ≅ (HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj M :=
    ((CochainComplex.singleFunctors (SheafOfModules.{w} (ringCatSheaf S))).shiftIso
      (-n) n 0 (by omega)).app M
  let j : (HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj M ⟶ I⟦(-n)⟧ :=
    e.inv ≫ i⟦(-n)⟧'
  have hIn : (I⟦(-n)⟧).IsKInjective := (CochainComplex.isKInjective_shift_iff I (-n)).mpr hI
  have : QuasiIso (i⟦(-n)⟧') := (CochainComplex.quasiIso_shift_iff i (-n)).mpr hi
  have hj : QuasiIso j := quasiIso_comp _ _
  have hGj : QuasiIso (Gc.map j) := by
    have hs : QuasiIso ((Gc.map i)⟦(-n)⟧') :=
      (CochainComplex.quasiIso_shift_iff (Gc.map i) (-n)).mpr hGi
    have hsh : QuasiIso (Gc.map (i⟦(-n)⟧')) := by
      let σ := (moduleDirectImage φ).mapCochainComplexShiftIso (-n)
      have hn : Gc.map (i⟦(-n)⟧') = σ.hom.app X0 ≫ (Gc.map i)⟦(-n)⟧' ≫ σ.inv.app I := by
        have := σ.hom.naturality i
        simp only [Functor.comp_map] at this
        rw [← Category.assoc, ← this, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
      rw [hn]
      infer_instance
    have : Gc.map j = Gc.map e.inv ≫ Gc.map (i⟦(-n)⟧') := Gc.map_comp _ _
    rw [this]
    infer_instance
  have : IsIso (QS.map j) := Localization.inverts QS WS j ((HomologicalComplex.mem_quasiIso_iff j).mpr hj)
  have : IsIso (QR.map (Gc.map j)) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hGj
  have := hrho _ hIn
  have h := rho.naturality j
  have : IsIso (rho.app ((HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj M) ≫
      (unboundedTotalDirectImage φ).map (QS.map j)) := by
    change IsIso (rho.app _ ≫ (QS ⋙ unboundedTotalDirectImage φ).map j)
    rw [← h]
    change IsIso (QR.map (Gc.map j) ≫ rho.app (I⟦(-n)⟧))
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((unboundedTotalDirectImage φ).map (QS.map j))

/-- The derived base change map of a square of ringed topoi is invertible at a module placed in any
degree when the base change map of modules is invertible there, the two horizontal pullbacks are
exact and the module and its pullback have no higher direct images. -/
theorem isIso_derivedSquareMate_single
    (f : RingedToposMorphism R S) (p : RingedToposMorphism S U)
    (a : RingedToposMorphism R T) (q : RingedToposMorphism T U)
    {aq fp : RingedToposMorphism R U}
    (c₁ : RingedToposMorphism.Iso aq (RingedToposMorphism.comp a q))
    (c₂ : RingedToposMorphism.Iso fp (RingedToposMorphism.comp f p))
    (d : RingedToposMorphism.Iso fp aq)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf U))]
    [PreservesFiniteLimits (modulePullback S U p)]
    [PreservesFiniteColimits (modulePullback S U p)]
    [PreservesFiniteLimits (modulePullback R T a)]
    [PreservesFiniteColimits (modulePullback R T a)]
    [(moduleDirectImage f).Additive] [(moduleDirectImage q).Additive]
    [(modulePullback S U p).Additive] [(modulePullback R T a).Additive]
    (M : SheafOfModules.{w} (ringCatSheaf S))
    (hm : IsIso ((modulePullbackSquareMate f p a q c₁ c₂ d).app M))
    (hv : ∀ j : ℤ, j ≠ 0 → IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) j).obj
        ((unboundedTotalDirectImage f).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj M))))
    (hv' : ∀ j : ℤ, j ≠ 0 → IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (SheafOfModules.{w} (ringCatSheaf T)) (ComplexShape.up ℤ) j).obj
        ((unboundedTotalDirectImage q).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf U)) 0).obj
            ((modulePullback S U p).obj M)))))
    (n : ℤ) :
    IsIso ((mateEquiv (derivedPullbackDirectImageAdjunction R S f).derivedAdj
      (derivedPullbackDirectImageAdjunction T U q).derivedAdj
      (totalPullbackSquareIso f p a q c₁ c₂ d).hom).app
        ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) n).obj M)) := by
  letI : (modulePullback R S f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  letI : (modulePullback T U q).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso T U q).choose
  obtain ⟨rho, hrho, hrhoK⟩ := exists_directImageCochainUnit f
  obtain ⟨rho', hrho', hrhoK'⟩ := exists_directImageCochainUnit q
  let I : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ :=
    (HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj M
  have h1 : IsIso (rho.app I) := isIso_directImageCochainUnit_single f rho hrhoK M hv n
  have h2 : IsIso (rho'.app
      (((modulePullback S U p).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) :=
    (NatTrans.isIso_app_iff_of_iso rho'
      ((HomologicalComplex.singleMapHomologicalComplex (modulePullback S U p)
        (ComplexShape.up ℤ) n).app M)).mpr
      (isIso_directImageCochainUnit_single q rho' hrhoK' _ hv' n)
  have h3 : ∀ Y, IsIso ((ringedToposPullbackCochainComparison S U p).app Y) := fun Y =>
    HodgeAtoms.Stack.relativeCechPullbackSingleComparisonIso S U p inferInstance inferInstance Y
  have h4 : ∀ Y, IsIso ((ringedToposPullbackCochainComparison R T a).app Y) := fun Y =>
    HodgeAtoms.Stack.relativeCechPullbackSingleComparisonIso R T a inferInstance inferInstance Y
  have h5 : ∀ k, IsZero (I.X k) ∨ Nonempty (I.X k ≅ M) := by
    intro k
    by_cases hk : k = n
    · subst hk
      exact Or.inr ⟨HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) k M⟩
    · exact Or.inl (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n M k hk)
  rw [modulePullbackSquareMate_eq] at hm
  refine (NatTrans.isIso_app_iff_of_iso _
    ((DerivedCategory.singleFunctorIsoCompQ _ n).app M)).mpr ?_
  exact isIso_mateEquiv_app_of_additive_at (ComplexShape.up ℤ)
    (modulePullbackDirectImageAdjunction R S f)
    (derivedPullbackDirectImageAdjunction R S f).derivedAdj
    (ringedToposPullbackCochainComparison R S f) rho hrho
    (modulePullbackDirectImageAdjunction T U q)
    (derivedPullbackDirectImageAdjunction T U q).derivedAdj
    (ringedToposPullbackCochainComparison T U q) rho' hrho'
    (ringedToposPullbackCochainComparison S U p)
    (ringedToposPullbackCochainComparison R T a)
    (modulePullbackSquareIso f p a q c₁ c₂ d).hom
    (totalPullbackSquareIso f p a q c₁ c₂ d).hom
    (totalPullbackSquareIso_cochain f p a q c₁ c₂ d) I M hm h5 h1 h2 (h3 _) (h4 _)

end HodgeAtoms
