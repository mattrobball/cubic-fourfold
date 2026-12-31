module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_adjunction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_adjunction
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.absolute_right_derived_of_k_injective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_k_injective_replacement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.kinjective_right_derived_unit_iso

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.SchemeEtaleZariski

attribute [local instance] HasDerivedCategory.standard

/-- The derived pullback is induced by the exact functor on modules. -/
theorem etaleZariskiDerivedAdjunction_fst (X : Scheme)
    [(etaleZariskiModuleAdjunction X).1.Additive]
    [PreservesFiniteLimits (etaleZariskiModuleAdjunction X).1]
    [PreservesFiniteColimits (etaleZariskiModuleAdjunction X).1] :
    (etaleZariskiDerivedAdjunction X).1 = (etaleZariskiModuleAdjunction X).1.mapDerivedCategory := by
  rfl

universe u

/-- The derived direct image is computed degreewise on any K-injective replacement:
for a quasi-isomorphism `i : Y ⟶ I` with `I` K-injective, the derived direct image
of `Y` is isomorphic to the localization of the degreewise direct image of `I`. -/
theorem etaleZariskiDerivedAdjunction_snd_kinjective_computation (X : Scheme.{u})
    [((etaleZariskiModuleAdjunction X).2.1).Additive]
    (Y I : CochainComplex
      (SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor)) ℤ)
    (i : Y ⟶ I) [QuasiIso i] [I.IsKInjective] :
    Nonempty (((etaleZariskiDerivedAdjunction X).2.1).obj (DerivedCategory.Q.obj Y) ≅
      DerivedCategory.Q.obj (((etaleZariskiModuleAdjunction X).2.1.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I)) := by
  let Sd := (schemeStack X).toSchPseudofunctor
  let A := etaleZariskiModuleAdjunction X
  let L0 := A.1
  let R0 := A.2.1
  let adj0 := A.2.2
  have : PreservesFiniteLimits L0 := etaleZariskiExactPullback X
  have : PreservesColimitsOfSize.{0, 0} L0 := adj0.leftAdjoint_preservesColimits
  have : L0.Additive := preservesFiniteLimits_le_additiveFunctor _ _ L0 inferInstance
  have : R0.Additive := adj0.right_adjoint_additive
  let c := ComplexShape.up ℤ
  let T := R0.mapHomologicalComplex c ⋙ DerivedCategory.Q
  let h := absoluteRightDerivedOfKInjective
    (B := DerivedCategory (SheafOfModules.{u + 1} (structureSheaf Sd))) R0
    (fun K => unbounded_k_injective_replacement (AlgebraicSpaceEtaleObject Sd)
      (etaleTopology Sd) (structureSheaf Sd) K)
  have : T.HasRightDerivedFunctor
      (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (structureSheaf Sd)) c) := h.choose
  obtain ⟨h', hunit⟩ := rightDerived_of_kInjective_replacement
    (fun K => unbounded_k_injective_replacement (AlgebraicSpaceEtaleObject Sd)
      (etaleTopology Sd) (structureSheaf Sd) K)
    T (R0.mapHomotopyCategory c ⋙ DerivedCategory.Qh)
    (NatIso.ofComponents
      (fun K => (DerivedCategory.quotientCompQhIso _).symm.app ((R0.mapHomologicalComplex c).obj K))
      (fun {K L} f => by
        dsimp [Functor.mapHomotopyCategory]
        exact (DerivedCategory.quotientCompQhIso _).inv.naturality
          ((R0.mapHomologicalComplex c).map f))).symm
  have : IsIso ((T.totalRightDerivedUnit DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (structureSheaf Sd)) c)).app I) := hunit I
  have : IsIso (DerivedCategory.Q.map i) :=
    Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) i
      (inferInstanceAs (QuasiIso i))
  exact ⟨((etaleZariskiDerivedAdjunction X).2.1.mapIso (asIso (DerivedCategory.Q.map i))) ≪≫
    (asIso ((T.totalRightDerivedUnit DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (structureSheaf Sd)) c)).app I)).symm⟩

/-- The derived direct image of `etaleZariskiDerivedAdjunction` is the total right
derived direct image of the module direct image, computed with K-injective replacements. -/
theorem etaleZariskiDerivedAdjunction_snd (X : Scheme.{u}) :
    let A₀ := etaleZariskiModuleAdjunction X
    letI : PreservesFiniteLimits A₀.1 := etaleZariskiExactPullback X
    letI : PreservesColimitsOfSize.{0, 0} A₀.1 := A₀.2.2.leftAdjoint_preservesColimits
    letI : A₀.1.Additive := preservesFiniteLimits_le_additiveFunctor _ _ A₀.1 inferInstance
    letI : A₀.2.1.Additive := A₀.2.2.right_adjoint_additive
    let c := ComplexShape.up ℤ
    let MZ := SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X)
    let ME := SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor)
    let QZ := DerivedCategory.Q (C := MZ)
    let QE := DerivedCategory.Q (C := ME)
    let WE := HomologicalComplex.quasiIso ME c
    let T := (A₀.2.1.mapHomologicalComplex c) ⋙ QZ
    letI : T.HasRightDerivedFunctor WE :=
      (absoluteRightDerivedOfKInjective (B := DerivedCategory ME) A₀.2.1
        (fun K => unbounded_k_injective_replacement (AlgebraicSpaceEtaleObject
          (schemeStack X).toSchPseudofunctor) (etaleTopology (schemeStack X).toSchPseudofunctor)
          (structureSheaf (schemeStack X).toSchPseudofunctor) K)).choose
    (etaleZariskiDerivedAdjunction X).2.1 = T.totalRightDerived QE WE := by
  rfl

/-- At a K-injective complex, the derived counit factors through the localized ordinary
counit, with the canonical right-derived comparison invertible at that complex. -/
@[blueprint "HodgeAtoms.SchemeEtaleZariski.etaleZariskiDerivedAdjunction_counitFactorization"]
theorem etaleZariskiDerivedAdjunction_counitFactorization (X : Scheme.{u})
    (I : CochainComplex
      (SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor)) ℤ)
    [I.IsKInjective] :
    let A₀ := etaleZariskiModuleAdjunction X
    letI : PreservesFiniteLimits A₀.1 := etaleZariskiExactPullback X
    letI : PreservesColimitsOfSize.{0, 0} A₀.1 := A₀.2.2.leftAdjoint_preservesColimits
    letI : A₀.1.Additive := preservesFiniteLimits_le_additiveFunctor _ _ A₀.1 inferInstance
    letI : A₀.2.1.Additive := A₀.2.2.right_adjoint_additive
    let A := etaleZariskiDerivedAdjunction X
    let c := ComplexShape.up ℤ
    let MZ := SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X)
    let ME := SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor)
    let QZ := DerivedCategory.Q (C := MZ)
    let QE := DerivedCategory.Q (C := ME)
    let WE := HomologicalComplex.quasiIso ME c
    let T := (A₀.2.1.mapHomologicalComplex c) ⋙ QZ
    letI : T.HasRightDerivedFunctor WE :=
      (absoluteRightDerivedOfKInjective (B := DerivedCategory ME) A₀.2.1
        (fun K => unbounded_k_injective_replacement (AlgebraicSpaceEtaleObject
          (schemeStack X).toSchPseudofunctor) (etaleTopology (schemeStack X).toSchPseudofunctor)
          (structureSheaf (schemeStack X).toSchPseudofunctor) K)).choose
    let αc := A₀.1.mapDerivedCategoryFactors
    let βc := T.totalRightDerivedUnit QE WE
    let α : QZ ⋙ A.1 ≅ (A₀.1.mapHomologicalComplex c) ⋙ QE :=
      Functor.isoWhiskerLeft QZ (eqToIso (etaleZariskiDerivedAdjunction_fst X)) ≪≫ αc
    let β : T ⟶ QE ⋙ A.2.1 :=
      βc ≫ Functor.whiskerLeft QE (eqToIso (etaleZariskiDerivedAdjunction_snd X)).inv
    IsIso (β.app I) ∧
      A.1.map (β.app I) ≫ A.2.2.counit.app (QE.obj I) =
        α.hom.app ((A₀.2.1.mapHomologicalComplex c).obj I) ≫
          QE.map ((A₀.2.2.mapHomologicalComplex c).counit.app I) := by
  let A₀ := etaleZariskiModuleAdjunction X
  let L₀ := A₀.1
  let R₀ := A₀.2.1
  let adj₀ := A₀.2.2
  let c := ComplexShape.up ℤ
  let MZ := SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X)
  let ME := SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor)
  let QZ := DerivedCategory.Q (C := MZ)
  let QE := DerivedCategory.Q (C := ME)
  let WZ := HomologicalComplex.quasiIso MZ c
  let WE := HomologicalComplex.quasiIso ME c
  have : PreservesFiniteLimits L₀ := etaleZariskiExactPullback X
  have : PreservesColimitsOfSize.{0, 0} L₀ := adj₀.leftAdjoint_preservesColimits
  have : L₀.Additive := preservesFiniteLimits_le_additiveFunctor _ _ L₀ inferInstance
  have : R₀.Additive := adj₀.right_adjoint_additive
  let Ld := L₀.mapDerivedCategory
  let T := R₀.mapHomologicalComplex c ⋙ QZ
  let h := absoluteRightDerivedOfKInjective
    (B := DerivedCategory ME) R₀
    (fun K => unbounded_k_injective_replacement (AlgebraicSpaceEtaleObject
      (schemeStack X).toSchPseudofunctor) (etaleTopology (schemeStack X).toSchPseudofunctor)
      (structureSheaf (schemeStack X).toSchPseudofunctor) K)
  letI : T.HasRightDerivedFunctor WE := h.choose
  let Rd := T.totalRightDerived QE WE
  let β := T.totalRightDerivedUnit QE WE
  let α := L₀.mapDerivedCategoryFactors
  letI : Ld.IsLeftDerivedFunctor α.hom WZ :=
    Functor.isLeftDerivedFunctor_of_inverts WZ Ld α
  letI : (Ld ⋙ Rd).IsLeftDerivedFunctor
      ((Functor.associator QZ Ld Rd).inv ≫ Functor.whiskerRight α.hom Rd) WZ :=
    Functor.isLeftDerivedFunctor_of_inverts WZ (Ld ⋙ Rd)
      ((Functor.associator QZ Ld Rd).symm ≪≫ Functor.isoWhiskerRight α Rd)
  let A := etaleZariskiDerivedAdjunction X
  obtain ⟨h', hunit⟩ := rightDerived_of_kInjective_replacement
    (fun K => unbounded_k_injective_replacement (AlgebraicSpaceEtaleObject
      (schemeStack X).toSchPseudofunctor) (etaleTopology (schemeStack X).toSchPseudofunctor)
      (structureSheaf (schemeStack X).toSchPseudofunctor) K)
    T (R₀.mapHomotopyCategory c ⋙ DerivedCategory.Qh)
    (NatIso.ofComponents
      (fun K => (DerivedCategory.quotientCompQhIso _).symm.app
        ((R₀.mapHomologicalComplex c).obj K))
      (fun {K L} f => by
        dsimp [Functor.mapHomotopyCategory]
        exact (DerivedCategory.quotientCompQhIso _).inv.naturality
          ((R₀.mapHomologicalComplex c).map f))).symm
  have : IsIso (β.app I) := hunit I
  letI : (Rd ⋙ Ld).IsRightDerivedFunctor
      (Functor.whiskerRight β Ld ≫ (Functor.associator QE Rd Ld).hom) WE := h.choose_spec Ld
  have h1 : (etaleZariskiDerivedAdjunction X).1 = L₀.mapDerivedCategory := rfl
  have h2 : (etaleZariskiDerivedAdjunction X).2.1 = T.totalRightDerived QE WE := rfl
  refine ⟨?_, ?_⟩
  · haveI : IsIso (β.app I) := hunit I
    haveI : IsIso ((eqToIso (etaleZariskiDerivedAdjunction_snd X)).inv.app (QE.obj I)) :=
      NatIso.inv_app_isIso _ _
    exact inferInstanceAs (IsIso (β.app I ≫
      (eqToIso (etaleZariskiDerivedAdjunction_snd X)).inv.app (QE.obj I)))
  · have key := CategoryTheory.Adjunction.derivedε_fac_app
      (adj := adj₀.mapHomologicalComplex c) (W₂ := WE) (α := α.hom) (β := β) I
    show (etaleZariskiDerivedAdjunction X).1.map (β.app I ≫
          (eqToIso (show (etaleZariskiDerivedAdjunction X).2.1 =
            T.totalRightDerived QE WE from rfl)).inv.app (QE.obj I)) ≫
          (etaleZariskiDerivedAdjunction X).2.2.counit.app (QE.obj I) =
        (Functor.isoWhiskerLeft QZ
          (eqToIso (show (etaleZariskiDerivedAdjunction X).1 =
            L₀.mapDerivedCategory from rfl)) ≪≫ α).hom.app
          ((R₀.mapHomologicalComplex c).obj I) ≫
          QE.map ((adj₀.mapHomologicalComplex c).counit.app I)
    cases h1
    cases h2
    simp only [eqToIso_refl, Functor.isoWhiskerLeft_refl, Functor.map_comp, Iso.trans_hom,
      NatTrans.comp_app, Functor.whiskerLeft_app]
    simp
    rw [Functor.congr_hom (show (etaleZariskiDerivedAdjunction X).1 = Ld from rfl) (β.app I),
      eqToHom_map]
    simp only [CategoryTheory.Category.assoc, eqToHom_trans_assoc]
    change eqToHom (Functor.congr_obj (show (etaleZariskiDerivedAdjunction X).1 = Ld from rfl)
        (T.obj I)) ≫
        Ld.map (β.app I) ≫ eqToHom (Eq.refl (Ld.obj (Rd.obj (QE.obj I)))) ≫
          ((adj₀.mapHomologicalComplex c).derived WZ WE α.hom β).counit.app (QE.obj I) =
      eqToHom (Functor.congr_obj (show (etaleZariskiDerivedAdjunction X).1 = Ld from rfl)
        (QZ.obj ((R₀.mapHomologicalComplex c).obj I))) ≫
        α.hom.app ((R₀.mapHomologicalComplex c).obj I) ≫
          QE.map ((adj₀.mapHomologicalComplex c).counit.app I)
    rw [eqToHom_refl, CategoryTheory.Category.id_comp]
    exact congrArg (fun f => eqToHom (Functor.congr_obj
      (show (etaleZariskiDerivedAdjunction X).1 = Ld from rfl) (T.obj I)) ≫ f) key

end HodgeAtoms.SchemeEtaleZariski
