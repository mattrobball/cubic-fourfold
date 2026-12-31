module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.square

/-! # The realization of the derived dual restricts to slices

The restriction isomorphism of derived duals along the ringed-topos square of a chart takes the
realization of the derived dual of the pullback of a complex to the realization for its
restriction. -/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe w

/-- Rearrangement for `pullbackDualRealization_slice`. -/
private theorem slice_glue {A : Type*} [Category* A] [MonoidalCategory A] [MonoidalClosed A]
    {M M₁ M₂ M₂' M₃ D D₁ X X' X'' Y : A} {κ : M ⟶ D} {εD : D ⟶ D₁} {ε : M ⟶ M₁} {κ₁ : M₁ ⟶ D₁}
    (h₁ : κ ≫ εD = ε ≫ κ₁) {m : D₁ ⟶ (ihom X).obj (𝟙_ A)} {c : M₁ ⟶ M₂} {χ : M₂ ⟶ M₃}
    {k : M₃ ⟶ (ihom Y).obj (𝟙_ A)} {b : X ⟶ Y} (h₂ : κ₁ ≫ m = c ≫ χ ≫ k ≫ (pre b).app (𝟙_ A))
    {b' : X' ⟶ X} {u : X'' ⟶ X'} {f : X'' ⟶ Y} (h₃ : u ≫ b' ≫ b = f) {p : M ⟶ M₂'} {q : M₂' ⟶ M₂}
    (h₄ : ε ≫ c = p ≫ q) :
    κ ≫ εD ≫ (m ≫ (pre b').app (𝟙_ A)) ≫ (pre u).app (𝟙_ A) =
      p ≫ (q ≫ χ) ≫ k ≫ (pre f).app (𝟙_ A) := by
  have h₅ : (pre b).app (𝟙_ A) ≫ (pre b').app (𝟙_ A) ≫ (pre u).app (𝟙_ A) = (pre f).app (𝟙_ A) := by
    rw [← h₃, pre_map, pre_map, NatTrans.comp_app, NatTrans.comp_app, Category.assoc]
  rw [reassoc_of% h₁]
  simp only [Category.assoc]
  rw [reassoc_of% h₂, h₅, reassoc_of% h₄]

/-- Moving isomorphisms to the other side of a commutative square. -/
private theorem inv_comp_eq_of_square {A : Type*} [Category* A] {X Y Z W : A} (a : X ≅ Y) {f : Y ⟶ W}
    {c : X ⟶ Z} (d : Z ≅ W) (h : a.hom ≫ f = c ≫ d.hom) : a.inv ≫ c = f ≫ d.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Let the restriction isomorphism of derived duals along the square of a chart be the canonical one.
For a complex `P`, it takes the restriction of the realization of the derived dual of `Lv^* P` to the
realization of the derived dual of the pullback of the restriction of `P`. -/
theorem pullbackDualRealization_slice
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
    (v : Sheaf.RingedToposMorphism R T)
    (rEt : Sheaf.RingedToposMorphism R (R.over U))
    (rFl : Sheaf.RingedToposMorphism T (T.over V))
    (vSlice : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    (square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt vSlice) (Sheaf.RingedToposMorphism.comp v rFl))
    (restrictionEt : Sheaf.modulePullback R (R.over U) rEt ≅
      SheafOfModules.overFunctor (ringCatSheaf R) U)
    (restrictionFl : Sheaf.modulePullback T (T.over V) rFl ≅
      SheafOfModules.overFunctor (ringCatSheaf T) V)
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)]
    [(SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)]
    [(SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).Additive]
    [(Sheaf.modulePullback R T v).Additive]
    [(Sheaf.modulePullback (R.over U) (T.over V) vSlice).Additive]
    [(Sheaf.modulePullback R (R.over U) rEt).Additive]
    [(Sheaf.modulePullback T (T.over V) rFl).Additive]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    letI := derived_monoidal_structure T
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed T).some
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let overEt := SheafOfModules.overFunctor.{w} (ringCatSheaf R) U
    let overFl := SheafOfModules.overFunctor.{w} (ringCatSheaf T) V
    let QFl := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf (T.over V)))
    let Dglobal : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U))))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vSlice).op ⋙
        (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let restrictEt := overEt.mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R))
      (C₂ := SheafOfModules.{w} (ringCatSheaf (R.over U)))
    let restrictFl := overFl.mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf T))
      (C₂ := SheafOfModules.{w} (ringCatSheaf (T.over V)))
    let cochainEt := NatIso.mapHomologicalComplex restrictionEt (ComplexShape.up ℤ)
    let cochainFl := NatIso.mapHomologicalComplex restrictionFl (ComplexShape.up ℤ)
    let σ := (Sheaf.modulePullbackCompIso v rFl).symm ≪≫
      (Sheaf.modulePullbackTwoIso.{w} (R := R) (S := T.over V) (f := rEt.comp vSlice)
        (f' := v.comp rFl) square).symm ≪≫ Sheaf.modulePullbackCompIso rEt vSlice
    let Fv := (Sheaf.modulePullback R T v).mapHomologicalComplex (ComplexShape.up ℤ)
    let Fs := (Sheaf.modulePullback (R.over U) (T.over V) vSlice).mapHomologicalComplex
      (ComplexShape.up ℤ)
    let PU := (overEt.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
    ∀ (restriction : Dslice.obj (op (restrictEt.obj (DerivedCategory.Q.obj P))) ≅
        restrictFl.obj (Dglobal.obj (op (DerivedCategory.Q.obj P))))
      (_ : isDerivedDualBaseChangeIso U V R T v rEt rFl vSlice square restrictionEt restrictionFl
        (DerivedCategory.Q.obj P) restriction),
      restrictFl.map (pullbackDualRealization R T v P) ≫ restriction.inv =
        (overFl.mapDerivedCategoryFactors
            (C₂ := SheafOfModules.{w} (ringCatSheaf (T.over V)))).hom.app
              (Fv.obj ((sheafCochainDual R).obj (op P))) ≫
          (QFl.map (cochainFl.inv.app (Fv.obj ((sheafCochainDual R).obj (op P)))) ≫
            QFl.map ((mapCochainSquare σ.hom).app ((sheafCochainDual R).obj (op P)) ≫
              Fs.map (pullbackCochainDualComparison R (R.over U) rEt P) ≫
                Fs.map ((sheafCochainDual (R.over U)).map (cochainEt.app P).inv.op))) ≫
          pullbackDualRealization (R.over U) (T.over V) vSlice PU ≫
            Dslice.map ((overEt.mapDerivedCategoryFactors
              (C₂ := SheafOfModules.{w} (ringCatSheaf (R.over U)))).hom.app P).op := by
  intro overEt overFl QFl Dglobal Dslice restrictEt restrictFl cochainEt cochainFl σ Fv Fs PU
    restriction hres
  let _ := derived_monoidal_structure T
  let _ := derived_monoidal_structure (T.over V)
  let _ := (derivedSheafMonoidalClosed T).some
  let _ := (derivedSheafMonoidalClosed (T.over V)).some
  let _ : (Sheaf.ringedToposTotalLeftPullback T (T.over V) rFl).Monoidal :=
    (Sheaf.pullback_symmetric_monoidal T (T.over V) rFl).toMonoidal
  delta isDerivedDualBaseChangeIso at hres
  obtain ⟨eFl, hStructFl, eResEt, eResFl, hEt, hFl, hr⟩ := hres
  have hbase := (derivedDual_sliceComparison U V R T v rEt rFl vSlice square
    ⟨restrictionEt⟩ ⟨restrictionFl⟩ eFl hStructFl).choose_spec (DerivedCategory.Q.obj P)
  let B := Fv.obj ((sheafCochainDual R).obj (op P))
  let bSq := ringedToposDerivedPullbackSquareIso rEt rFl v vSlice square
  let Ls := Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vSlice
  rw [hr, hbase]
  have h₃ : Ls.map (eResEt.inv.app (DerivedCategory.Q.obj P)) ≫ bSq.inv.app (DerivedCategory.Q.obj P) ≫
        bSq.hom.app (DerivedCategory.Q.obj P) ≫
          Ls.map ((Sheaf.ringedToposPullbackCochainComparison R (R.over U) rEt).app P ≫
            DerivedCategory.Q.map (cochainEt.app P).hom) =
      Ls.map ((overEt.mapDerivedCategoryFactors
        (C₂ := SheafOfModules.{w} (ringCatSheaf (R.over U)))).hom.app P) := by
    rw [Iso.inv_hom_id_app_assoc, ← Functor.map_comp]
    refine congrArg Ls.map ?_
    exact (Iso.inv_comp_eq (eResEt.app (DerivedCategory.Q.obj P))).mpr (hEt P).symm
  exact slice_glue (eResFl.inv.naturality (pullbackDualRealization R T v P))
    (pullbackDualRealization_square rEt rFl v vSlice square P PU (cochainEt.app P)) h₃
    (inv_comp_eq_of_square (eResFl.app (DerivedCategory.Q.obj B)) (DerivedCategory.Q.mapIso (cochainFl.app B))
      (hFl B))

end HodgeAtoms.Stack
