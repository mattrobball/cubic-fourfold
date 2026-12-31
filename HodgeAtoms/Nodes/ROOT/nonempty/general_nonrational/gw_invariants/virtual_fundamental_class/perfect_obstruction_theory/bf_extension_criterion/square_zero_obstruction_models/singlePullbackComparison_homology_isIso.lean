module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.module_inverse_image_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.kflat_flat_terms_left_derivability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_quasi_iso
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists

@[expose] public noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {J' : GrothendieckTopology D}
  {A : Sheaf J CommRingCat.{w}} {B : Sheaf J' CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf A))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]

set_option linter.style.haveILetI false in
/-- For a module sheaf `M` placed in degree `n`, the comparison from its total derived
pullback to the ordinary pullback placed in degree `n` is an isomorphism on degree-`n`
cohomology: the top cohomology of the derived pullback of a module is its ordinary pullback. -/
@[blueprint "single_pullback_comparison_homology_iso"]
theorem singlePullbackComparison_homology_isIso
    (f : Sheaf.RingedToposMorphism A B) (n : ℤ) (M : SheafOfModules.{w} (ringCatSheaf A)) :
    IsIso ((DerivedCategory.homologyFunctor _ n).map (ringedToposSinglePullbackComparison f n M)) := by
  let ModA := SheafOfModules.{w} (ringCatSheaf A)
  let ModB := SheafOfModules.{w} (ringCatSheaf B)
  let F := Sheaf.modulePullback A B f
  let L := Sheaf.ringedToposTotalLeftPullback A B f
  let X := (CochainComplex.singleFunctor ModA n).obj M
  have hFadd : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso A B f).choose
  letI : F.Additive := hFadd
  -- Unfold the comparison and the derived single-cochain comparison.
  have hcmp : ringedToposSinglePullbackComparison f n M =
      L.map ((DerivedCategory.singleFunctorIsoCompQ ModA n).hom.app M) ≫
      (CategoryTheory.Sheaf.ringedToposPullbackCochainComparison A B f).app X ≫
      (DerivedCategory.Q (C := ModB)).map ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app M) ≫
      (DerivedCategory.singleFunctorIsoCompQ ModB n).inv.app (F.obj M) := by
    rfl
  rw [hcmp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  -- The last factor is an isomorphism: `singleFunctorIsoCompQ` is a reflexive isomorphism.
  -- The `Q.map singleMap` factor is an isomorphism on homology.
  have hsingleMap : IsIso ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app M) :=
    inferInstance
  have hsingleMapH : IsIso (HomologicalComplex.homologyMap
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app M) n) := inferInstance
  have hFactors := DerivedCategory.homologyFunctorFactors_hom_naturality
    (C := ModB)
    ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app M) n
  have hQm : IsIso ((DerivedCategory.homologyFunctor ModB n).map ((DerivedCategory.Q (C := ModB)).map
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app M))) := by
    have e : (DerivedCategory.homologyFunctor ModB n).map ((DerivedCategory.Q (C := ModB)).map
        ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app M)) ≫
          (DerivedCategory.homologyFunctorFactors ModB n).hom.app _ =
        (DerivedCategory.homologyFunctorFactors ModB n).hom.app _ ≫
          HomologicalComplex.homologyMap
            ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app M) n := hFactors
    exact (isIso_comp_right_iff _ _).mp (by rw [e]; infer_instance)
  rw [DerivedCategory.singleFunctorIsoCompQ_hom_app, DerivedCategory.singleFunctorIsoCompQ_inv_app,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]
  -- Goal is `IsIso ((DerivedCategory.homologyFunctor ModB n).map (α.app X) ≫ Rest)` with `Rest` an isomorphism; peel it.
  have hstep : IsIso ((DerivedCategory.homologyFunctor ModB n).map ((CategoryTheory.Sheaf.ringedToposPullbackCochainComparison A B f).app X)) := by
    let cochain := ComplexShape.up ℤ
    let FHC := F.mapHomologicalComplex cochain
    let FH := F.mapHomotopyCategory cochain
    let queA := HomotopyCategory.quotient ModA cochain
    let queB := HomotopyCategory.quotient ModB cochain
    let QhR := DerivedCategory.Qh (C := ModA)
    let QhS := DerivedCategory.Qh (C := ModB)
    letI : (FH ⋙ QhS).HasLeftDerivedFunctor (HomotopyCategory.quasiIso ModA cochain) :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso A B f).choose_spec.2
    let ε := (FH ⋙ QhS).totalLeftDerivedCounit QhR (HomotopyCategory.quasiIso ModA cochain)
    -- `X` vanishes above degree `n`; take a flat K-flat resolution `P → X` of `X`
    -- that vanishes above degree `n`.
    have hXtop : ∀ i, n < i → IsZero (X.X i) :=
      (CochainComplex.isStrictlyLE_iff (K := X) n).mp inferInstance
    obtain ⟨S, hPS⟩ := (FlatKResolution.exists A).2 X n hXtop
    let P := S.P
    let t := S.toK
    haveI ht : QuasiIso t := S.quasi_iso
    have hPtop : ∀ i, n < i → IsZero (P.X i) := fun i hi => hPS i hi
    -- The shape `.up ℤ`: the index shift is by one.
    have hnext : cochain.next n = n + 1 :=
      cochain.next_eq' (ComplexShape.up_mk n (n + 1) rfl)
    -- The functor `F` preserves finite colimits (it is a composite of
    -- finite-colimit-preserving functors).
    haveI hFColim : PreservesFiniteColimits F := by
      let α := (sheafCompose J' (forget₂ CommRingCat RingCat.{w})).map f.structureMap ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} J').inv.app (ringCatSheaf B)
      haveI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
        Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
          (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
      haveI : (SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := J') (K := J') α).IsRightAdjoint :=
        (SheafOfModules.PullbackConstruction.adjunction.{w}
          (F := 𝟭 D) (J := J') (K := J') α).isRightAdjoint
      haveI hInv : PreservesFiniteColimits (Sheaf.moduleInverseImage f.geometric A) :=
        (Sheaf.moduleInverseImage_exact f.geometric A).2
      change PreservesFiniteColimits (Sheaf.moduleInverseImage f.geometric A ⋙
        SheafOfModules.pullback.{w} (F := 𝟭 D) (J := J') (K := J') α)
      infer_instance
    let SC := HomologicalComplex.shortComplexFunctor ModA cochain n
    let S₁ := SC.obj P
    let S₂ := SC.obj X
    have hS₁g : S₁.g = 0 :=
      IsZero.eq_of_tgt (hPtop _ (by rw [hnext]; omega)) _ _
    have hS₂g : S₂.g = 0 := CochainComplex.singleFunctor_obj_d M n n (cochain.next n)
    haveI hFLeft : F.PreservesRightHomologyOf S₁ :=
      F.preservesRightHomology_of_zero_g S₁ hS₁g
    haveI hFRight : F.PreservesRightHomologyOf S₂ :=
      F.preservesRightHomology_of_zero_g S₂ hS₂g
    haveI hFLeftL : F.PreservesLeftHomologyOf S₁ :=
      F.preservesLeftHomology_of_zero_g S₁ hS₁g
    haveI hFRightL : F.PreservesLeftHomologyOf S₂ :=
      F.preservesLeftHomology_of_zero_g S₂ hS₂g
    -- `IsIso (homologyMap (FHC.map t) n)` by exactness of `F` on the top degree.
    haveI hStep5 : IsIso (HomologicalComplex.homologyMap (FHC.map t) n) := by
      let φ : S₁ ⟶ S₂ := SC.map t
      haveI hQφ : ShortComplex.QuasiIso φ := (S.quasi_iso.quasiIsoAt n).quasiIso
      haveI hIφ : IsIso (ShortComplex.homologyMap φ) := inferInstance
      have e := ShortComplex.mapHomologyIso'_hom_naturality (F := F) φ
      haveI hHφ : IsIso (F.map (ShortComplex.homologyMap φ)) := inferInstance
      have h1 : IsIso ((S₁.mapHomologyIso' F).hom ≫ F.map (ShortComplex.homologyMap φ)) :=
        inferInstance
      haveI h2 : IsIso (ShortComplex.homologyMap (F.mapShortComplex.map φ) ≫
          (S₂.mapHomologyIso' F).hom) := by
        rw [e]
        exact h1
      have hΨ : IsIso (ShortComplex.homologyMap (F.mapShortComplex.map φ)) :=
        (isIso_comp_right_iff _ _).mp h2
      exact hΨ
    -- The derivability structure of `modulePullback_preserves_kflat_and_quasi_iso`,
    -- reproduced to show the counit is invertible on `K-flat resolutions`.
    let Ho := HomotopyCategory (SheafOfModules.{w} (ringCatSheaf A)) (ComplexShape.up ℤ)
    let Pf : ObjectProperty Ho := fun X => CochainComplex.IsKFlat X.as ∧ ∀ k, _root_.Flat.{w} A (X.as.X k)
    let W₂ : MorphismProperty Ho := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf A))
      (ComplexShape.up ℤ)
    let W₁ : MorphismProperty Pf.FullSubcategory := W₂.inverseImage Pf.ι
    let Φ : LocalizerMorphism W₁ W₂ := LocalizerMorphism.ofEq (W₁ := W₁) (W₂ := W₂) (F := Pf.ι) rfl
    let Fder := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh (C := SheafOfModules.{w} (ringCatSheaf B))
    haveI : Φ.IsLeftDerivabilityStructure :=
      Sheaf.kflatFlatTerms_isLeftDerivabilityStructure A
    have hDer : Φ.Derives Fder := by
      intro u v g hg
      have hQ : QuasiIso g.hom.out :=
        (HomotopyCategory.quotient_map_mem_quasiIso_iff _).1 <| by
          rw [HomotopyCategory.quotient_map_out]
          exact hg
      have hPull : QuasiIso (((Sheaf.modulePullback A B f).mapHomologicalComplex
          (ComplexShape.up ℤ)).map g.hom.out) :=
        Sheaf.modulePullback_preserves_quasiIso A B f _ _ u.property.2 v.property.2
          u.property.1 v.property.1 _ hQ
      have hIso : IsIso (DerivedCategory.Qh.map
          ((HomotopyCategory.quotient _ _).map
            (((Sheaf.modulePullback A B f).mapHomologicalComplex (ComplexShape.up ℤ)).map
              g.hom.out))) :=
        Localization.inverts DerivedCategory.Qh
          (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf B)) (ComplexShape.up ℤ)) _
          ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hPull)
      dsimp only [Φ, Fder]
      rw [LocalizerMorphism.ofEq_functor, Functor.comp_map, Functor.comp_map,
        ObjectProperty.ι_map, ← HomotopyCategory.quotient_map_out g.hom]
      exact hIso
    -- The flat K-flat resolution makes `ε` an isomorphism at `P`, hence at `X`.
    have hP : Pf (queA.obj P) := ⟨S.kFlat, S.flat_terms⟩
    haveI hεP : IsIso (ε.app (queA.obj P)) := hDer.isIso' ε ⟨queA.obj P, hP⟩
    have hW : HomotopyCategory.quasiIso ModA cochain (queA.map t) :=
      (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 S.quasi_iso
    haveI hQg : IsIso (QhR.map (queA.map t)) :=
      Localization.inverts QhR (HomotopyCategory.quasiIso ModA cochain) _ hW
    have hnat := ε.naturality (queA.map t)
    rw [Functor.comp_map, Functor.comp_map] at hnat
    let LF := (FH ⋙ QhS).totalLeftDerived QhR (HomotopyCategory.quasiIso ModA cochain)
    have key : ε.app (queA.obj P) ≫ QhS.map (FH.map (queA.map t)) =
        LF.map (QhR.map (queA.map t)) ≫ ε.app (queA.obj X) := hnat.symm
    have hεX_eq : ε.app (queA.obj X) =
        inv (LF.map (QhR.map (queA.map t))) ≫ ε.app (queA.obj P) ≫
          QhS.map (FH.map (queA.map t)) := by
      rw [key, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
    have hStep6 : IsIso ((DerivedCategory.homologyFunctor ModB n).map
        ((DerivedCategory.Q (C := ModB)).map (FHC.map t))) := by
      have h := DerivedCategory.homologyFunctorFactors_hom_naturality (C := ModB) (FHC.map t) n
      haveI := hStep5
      exact (isIso_comp_right_iff _ _).mp (by rw [h]; infer_instance)
    -- Iso components for the comparison's value at `X`.
    have happ : (CategoryTheory.Sheaf.ringedToposPullbackCochainComparison A B f).app X =
        L.map ((DerivedCategory.quotientCompQhIso ModA).inv.app X) ≫
          ε.app (queA.obj X) ≫
            QhS.map ((F.mapHomotopyCategoryFactors cochain).hom.app X) ≫
              (DerivedCategory.quotientCompQhIso ModB).hom.app (FHC.obj X) := by
      have h7 : (CategoryTheory.Sheaf.ringedToposPullbackCochainComparison A B f).app X =
          L.map ((DerivedCategory.quotientCompQhIso ModA).inv.app X) ≫
            (𝟙 _) ≫ ε.app (queA.obj X) ≫
              (𝟙 _) ≫ QhS.map ((F.mapHomotopyCategoryFactors cochain).hom.app X) ≫
                (𝟙 _) ≫
                  (DerivedCategory.quotientCompQhIso ModB).hom.app (FHC.obj X) := by
        rfl
      rw [h7]
      simp only [Category.id_comp]
    -- The map `QhS.map (FH.map (queA.map t))` is an isomorphism on homology.
    have hQhSH : IsIso ((DerivedCategory.homologyFunctor ModB n).map (QhS.map (FH.map (queA.map t)))) := by
      have hh : FH.map (queA.map t) = queB.map (FHC.map t) :=
        Functor.mapHomotopyCategory_map F t
      rw [hh]
      have h := DerivedCategory.quotientCompQhIso_hom_naturality (C := ModB) (FHC.map t)
      have e : QhS.map (queB.map (FHC.map t)) =
          (DerivedCategory.quotientCompQhIso ModB).hom.app (FHC.obj P) ≫
            (DerivedCategory.Q (C := ModB)).map (FHC.map t) ≫
              inv ((DerivedCategory.quotientCompQhIso ModB).hom.app (FHC.obj X)) := by
        calc QhS.map (queB.map (FHC.map t))
            = QhS.map (queB.map (FHC.map t)) ≫ 𝟙 _ := (Category.comp_id _).symm
          _ = QhS.map (queB.map (FHC.map t)) ≫
                ((DerivedCategory.quotientCompQhIso ModB).hom.app (FHC.obj X) ≫
                  inv ((DerivedCategory.quotientCompQhIso ModB).hom.app (FHC.obj X))) := by
              rw [IsIso.hom_inv_id]
          _ = (QhS.map (queB.map (FHC.map t)) ≫
                (DerivedCategory.quotientCompQhIso ModB).hom.app (FHC.obj X)) ≫
                inv ((DerivedCategory.quotientCompQhIso ModB).hom.app (FHC.obj X)) := by
              rw [Category.assoc]
          _ = ((DerivedCategory.quotientCompQhIso ModB).hom.app (FHC.obj P) ≫
                (DerivedCategory.Q (C := ModB)).map (FHC.map t)) ≫
                inv ((DerivedCategory.quotientCompQhIso ModB).hom.app (FHC.obj X)) := by rw [h]
          _ = (DerivedCategory.quotientCompQhIso ModB).hom.app (FHC.obj P) ≫
                (DerivedCategory.Q (C := ModB)).map (FHC.map t) ≫
                  inv ((DerivedCategory.quotientCompQhIso ModB).hom.app (FHC.obj X)) := by
              rw [Category.assoc]
      rw [e]
      simp only [Functor.map_comp]
      haveI : IsIso ((DerivedCategory.homologyFunctor ModB n).map ((DerivedCategory.quotientCompQhIso ModB).hom.app (FHC.obj P))) :=
        inferInstance
      haveI : IsIso ((DerivedCategory.homologyFunctor ModB n).map (inv ((DerivedCategory.quotientCompQhIso ModB).hom.app
        (FHC.obj X)))) := inferInstance
      haveI : IsIso ((DerivedCategory.homologyFunctor ModB n).map ((DerivedCategory.Q (C := ModB)).map (FHC.map t))) := hStep6
      infer_instance
    -- Assemble: every factor on homology is an isomorphism.
    set ν := inv (LF.map (QhR.map (queA.map t))) with hνdef
    rw [happ, Functor.mapHomotopyCategoryFactors_hom_app, hεX_eq]
    rw (config := { transparency := .default }) [CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    have hA : IsIso ((DerivedCategory.homologyFunctor ModB n).map (L.map ((DerivedCategory.quotientCompQhIso ModA).inv.app X))) :=
      inferInstance
    have hB : IsIso ((DerivedCategory.homologyFunctor ModB n).map ν) := inferInstance
    have hC : IsIso ((DerivedCategory.homologyFunctor ModB n).map (ε.app (queA.obj P))) :=
      inferInstance
    have hD := hQhSH
    have hE : IsIso ((DerivedCategory.homologyFunctor ModB n).map
        (QhS.map (𝟙 ((HomotopyCategory.quotient (SheafOfModules (ringCatSheaf A)) cochain ⋙
          F.mapHomotopyCategory cochain).obj X)))) := inferInstance
    have hF : IsIso ((DerivedCategory.homologyFunctor ModB n).map ((DerivedCategory.quotientCompQhIso ModB).hom.app (FHC.obj X))) :=
      inferInstance
    have hCD := IsIso.comp_isIso' hC hD
    have hX := IsIso.comp_isIso' hB hCD
    have hEF := IsIso.comp_isIso' hE hF
    have hRest := IsIso.comp_isIso' hX hEF
    exact IsIso.comp_isIso' hA hRest
  haveI hQid : IsIso ((DerivedCategory.homologyFunctor ModB n).map (𝟙 ((DerivedCategory.singleFunctor ModB n).obj (F.obj M)))) :=
    inferInstance
  haveI hrest : IsIso ((DerivedCategory.homologyFunctor ModB n).map ((DerivedCategory.Q (C := ModB)).map
        ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app M)) ≫
      (DerivedCategory.homologyFunctor ModB n).map (𝟙 ((DerivedCategory.singleFunctor ModB n).obj (F.obj M)))) :=
    (isIso_comp_right_iff _ _).mpr hQm
  exact (isIso_comp_right_iff _ _).mpr hstep

end HodgeAtoms.Stack
