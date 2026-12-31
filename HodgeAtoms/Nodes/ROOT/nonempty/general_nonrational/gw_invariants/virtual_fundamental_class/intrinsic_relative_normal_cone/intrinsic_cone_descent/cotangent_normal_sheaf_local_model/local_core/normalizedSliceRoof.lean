module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.derivedRoof
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.scalarRoof
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.signedHomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.twoTermPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso.roofIff.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedSliceSpan
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedSliceRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence.components.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedPushInverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedSliceInverse.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.doubleRoofQuotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedRestrictedInverse
public noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

universe w

section
variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (U : C) (V : D)
  [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
  (vU : Sheaf.RingedToposMorphism (R.over U) (T.over V))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
set_option backward.isDefEq.respectTransparency false in
/-- The signed dual map of a pulled back chart differential is invertible on homology in degrees zero and one. -/
theorem chartSliceSignedHomology {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (d : M ⟶ G)
    (hM : IsIso ((Sheaf.modulePullbackDirectImageCounit (R.over U) (T.over V) vU).app M))
    (hG : IsIso ((Sheaf.modulePullbackDirectImageCounit (R.over U) (T.over V) vU).app G))
    (hflat : PreservesFiniteLimits (tensorLeft ((Sheaf.moduleDirectImage vU).obj G)))
    (heval : IsIso ((DerivedCategory.TStructure.t.truncLE 1).map
      (derivedDualEvaluation (T.over V) ((cochainDoubleFunctor
        (SheafOfModules.{w} (ringCatSheaf (T.over V))) (-1)).obj (Arrow.mk d))))) :
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let RHom : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U))))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vU).op ⋙ RHom
    let Pet := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (R.over U))) (-1)).obj
      (Arrow.mk ((Sheaf.moduleDirectImage vU).map d))
    let Pfl := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) (-1)).obj (Arrow.mk d)
    ∀ (θ : DerivedCategory.Q.obj ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) 0).obj
          (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
            (𝟙_ (SheafOfModules.{w} (ringCatSheaf (T.over V))))).map d.op))) ⟶
        Dslice.obj (op (DerivedCategory.Q.obj Pet))),
      isSignedTwoTermDualMap U V R T vU d θ →
      IsIso ((DerivedCategory.homologyFunctor _ 0).map θ) ∧
      IsIso ((DerivedCategory.homologyFunctor _ 1).map θ) := by
  intro RHom Dslice Pet _Pfl θ hθ
  let := hflat
  let := modulePullback_additive (R.over U) (T.over V) vU
  have hp := isIso_truncGE_twoTermPullback (R.over U) (T.over V) vU
    ((Sheaf.moduleDirectImage vU).map d)
  have h := isSignedTwoTermDualMap_homology U V R T vU d θ hθ hM hG hp heval
  exact ⟨h 0 (by decide), h 1 le_rfl⟩
end


/-- Factoring a roof after an isomorphism also gives the equation with the identity transport. -/
theorem chartSliceRoofFactor {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {W A B : C} {T : D} (l : W ⟶ A) (r : W ⟶ B) (t : F.obj B ≅ T) {f : F.obj A ⟶ T}
    (h : F.map l ≫ f = F.map r ≫ t.hom) :
    ∃ φ : F.obj A ⟶ F.obj B, φ ≫ t.hom = f ∧ F.map l ≫ φ = F.map r ∧
      F.map (l ≫ eqToHom (rfl : A = A)) ≫ f = F.map r ≫ t.hom := by
  refine ⟨f ≫ t.inv, t.eq_comp_inv.mp rfl,
    (Category.assoc _ _ _).symm.trans (t.comp_inv_eq.mpr h), ?_⟩
  simpa only [eqToHom_refl, Category.comp_id] using h

set_option backward.isDefEq.respectTransparency false in
/-- The chart-abstract Picard roof data at universe one: from transitivity data
and its truncation factorization, the derived roof, scalar quotient roof and
restricted linear Picard structure assemble into the normal chart Picard roof
condition with scalar factorizations and the restricted comparison inverse
data. -/
structure chartSliceRoofData

        {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{1}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasSheafify (K.over V) AddCommGrpCat.{1}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ W : Over V, HasWeakSheafify ((K.over V).over W) (Type 1)]
    [∀ W : Over V, ((K.over V).over W).WEqualsLocallyBijective (Type 1)]
    (R : Sheaf J CommRingCat.{1}) (T : Sheaf K CommRingCat.{1})
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf T))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (T.over V)))]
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
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U)]
    [(SheafOfModules.overFunctor.{1} (ringCatSheaf R) U).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf T) V)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf T) V)]
    [(SheafOfModules.overFunctor.{1} (ringCatSheaf T) V).Additive]
    (L : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)))
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf T)) ℤ)
    {M G : SheafOfModules.{1} (ringCatSheaf (T.over V))} (dFl : M ⟶ G)
    (eFl : rFl.geometric.L ≅ K.overPullback (Type 1) V)
    (hStruct :
      (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification rFl.geometric).hom.app T ≫
        (sheafCompose (K.over V) (forget CommRingCat.{1})).map rFl.structureMap =
      eFl.hom.app ((sheafCompose K (forget CommRingCat.{1})).obj T)) : Prop where
  witness :
    let OU := T.over V
    let FlU := SheafOfModules.{1} (ringCatSheaf OU)
    let dualArrow := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map dFl.op)
    let EtU := SheafOfModules.{1} (ringCatSheaf (R.over U))
    let restrictEt := (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U).mapDerivedCategory
      (C₁ := SheafOfModules.{1} (ringCatSheaf R)) (C₂ := EtU)
    let dEt := (Sheaf.moduleDirectImage vSlice).map dFl
    let LU := restrictEt.obj L
    let conormal := DerivedCategory.Q.obj ((cochainDoubleFunctor EtU (-1)).obj (Arrow.mk dEt))
    let mOU := derived_monoidal_structure (T.over V)
    let mcOU := (derivedSheafMonoidalClosed (T.over V)).some
    letI := derived_monoidal_structure T
    letI := mOU
    letI := (derivedSheafMonoidalClosed T).some
    letI := mcOU
    let restrictFl := (SheafOfModules.overFunctor.{1} (ringCatSheaf T) V).mapDerivedCategory
      (C₁ := SheafOfModules.{1} (ringCatSheaf T))
      (C₂ := FlU)
    let Dglobal : (DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf T)) :=
      (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let RHomSlice : (DerivedCategory.{1} FlU)ᵒᵖ ⥤ DerivedCategory.{1} FlU :=
      (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{1} EtU)ᵒᵖ ⥤ DerivedCategory.{1} FlU :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vSlice).op ⋙ RHomSlice
    let KU := restrictFl.obj (Dglobal.obj (op L))
    let pulledL := (Sheaf.ringedToposTotalLeftPullback R T v).obj L
    let chosenDual : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf T)) :=
      (@ihom _ _ _ pulledL ((derivedSheafMonoidalClosedData T).closed pulledL)).obj (𝟙_ _)
    let sliceModules := SheafOfModules.overFunctor.{1} (ringCatSheaf T) V
    let globalTrunc := (goodTruncationArrow _).obj Krep
    let truncKU : Arrow FlU := sliceModules.mapArrow.obj globalTrunc
    let dual := DerivedCategory.Q.obj ((cochainDoubleFunctor FlU 0).obj dualArrow)
    let F := cochainDoubleFunctor FlU 0 ⋙ DerivedCategory.Q
    let tFl := DerivedCategory.TStructure.t (C := FlU)
    let truncDual := tFl.truncGE 0 ⋙ tFl.truncLE 1
    let forgetGlobal := SheafOfModules.toSheaf (ringCatSheaf T)
    let additiveComplex := (forgetGlobal.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
    let globalPicardTrunc := (goodTruncationArrow _).obj additiveComplex
    let truncComparison := goodTruncationArrowMapIso forgetGlobal Krep
    let sliceAb := K.overPullback AddCommGrpCat.{1} V
    let additive := (SheafOfModules.toSheaf (ringCatSheaf (T.over V))).mapArrow
    let leg (A B : Arrow FlU) := (PicardStackDiagram.ofArrow (K.over V) (additive.obj A)).Hom
      (PicardStackDiagram.ofArrow (K.over V) (additive.obj B))
      (quotientPicardRestriction (K.over V) _) (quotientPicardRestriction (K.over V) _)
    let Q (a : Arrow FlU) := abelianQuotientStack (K.over V)
      (additive.obj a).left (additive.obj a).right (additive.obj a).hom
    let restrictedTruncComparison : additive.obj truncKU ≅ sliceAb.mapArrow.obj globalPicardTrunc :=
      sliceAb.mapArrow.mapIso truncComparison
    let sliceR : (Over.forget V).op.toPseudofunctor.comp
        (picardStackOfComplex K additiveComplex) ⟶
        abelianQuotientStack (K.over V) (sliceAb.mapArrow.obj globalPicardTrunc).left
          (sliceAb.mapArrow.obj globalPicardTrunc).right
          (sliceAb.mapArrow.obj globalPicardTrunc).hom :=
      abelianQuotientStackSliceRestriction K globalPicardTrunc.left
        globalPicardTrunc.right globalPicardTrunc.hom V
    let pushTransInv : abelianQuotientStack (K.over V)
          (sliceAb.mapArrow.obj globalPicardTrunc).left
          (sliceAb.mapArrow.obj globalPicardTrunc).right
          (sliceAb.mapArrow.obj globalPicardTrunc).hom ⟶
        abelianQuotientStack (K.over V) (additive.obj truncKU).left
          (additive.obj truncKU).right (additive.obj truncKU).hom :=
      selectedPushforwardStackCoherence K V
        (sliceAb.mapArrow.obj globalPicardTrunc).hom (additive.obj truncKU).hom
        restrictedTruncComparison.inv.left restrictedTruncComparison.inv.right
        restrictedTruncComparison.inv.w.symm
    let dualLinear := (moduleQuotient_linearPicard (T.over V) dualArrow.hom).choose
    let truncLinear := (moduleQuotient_linearPicard (T.over V) truncKU.hom).choose
    ∀ (chart : NormalChartTransitivityData dEt LU)
      (hRep : Krep = (DerivedCategory.Q (C := SheafOfModules.{1} (ringCatSheaf T))).objPreimage
        chosenDual)
      (hM : IsIso ((Sheaf.modulePullbackDirectImageCounit (R.over U) (T.over V) vSlice).app M))
      (hG : IsIso ((Sheaf.modulePullbackDirectImageCounit (R.over U) (T.over V) vSlice).app G))
      (hflat : PreservesFiniteLimits (tensorLeft ((Sheaf.moduleDirectImage vSlice).obj G)))
      (heval : IsIso ((DerivedCategory.TStructure.t.truncLE 1).map
        (derivedDualEvaluation (T.over V) ((cochainDoubleFunctor FlU (-1)).obj (Arrow.mk dFl)))))
      (e : ((DerivedCategory.TStructure.t (C := EtU)).truncGE (-1)).obj LU ≅ conormal)
      (hfact : chart.conormalMap =
        ((DerivedCategory.TStructure.t (C := EtU)).truncGEπ (-1)).app LU ≫ e.hom),
    let dualComparison : chosenDual ≅ Dglobal.obj (op L) := by
          exact ((@ihom.adjunction _ _ _ pulledL
            ((derivedSheafMonoidalClosedData T).closed pulledL)).rightAdjointUniq
              (@ihom.adjunction _ _ _ pulledL
                ((derivedSheafMonoidalClosed T).some.closed pulledL))).app (𝟙_ _)
    let KrepIso : DerivedCategory.Q.obj Krep ≅ Dglobal.obj (op L) :=
      eqToIso (congrArg (DerivedCategory.Q (C := SheafOfModules.{1} (ringCatSheaf T))).obj hRep) ≪≫
        DerivedCategory.Q.objObjPreimageIso chosenDual ≪≫ dualComparison
    let KUrep : CochainComplex FlU ℤ :=
      (sliceModules.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
    let sliceTruncIso : truncKU ≅ (goodTruncationArrow FlU).obj KUrep :=
      goodTruncationArrowMapIso sliceModules Krep
    let KUrepIso : DerivedCategory.Q.obj KUrep ≅ KU :=
      (sliceModules.mapDerivedCategoryFactors (C₂ := FlU)).symm.app Krep ≪≫
        restrictFl.mapIso KrepIso
    ∃ (restrictedLinear : StructureSheafLinearPicardStack (K.over V) (T.over V)
        ((Over.forget V).op.toPseudofunctor.comp (picardStackOfComplex K additiveComplex)))
      (cmp : abelianQuotientStack (K.over V)
          (additive.obj dualArrow).left (additive.obj dualArrow).right (additive.obj dualArrow).hom ⟶
        (Over.forget V).op.toPseudofunctor.comp (picardStackOfComplex K additiveComplex))
      (Fd : PicardStackMorphism
        (abelianQuotientStack (K.over V)
          (additive.obj dualArrow).left (additive.obj dualArrow).right (additive.obj dualArrow).hom)
        (abelianQuotientStack (K.over V)
          (additive.obj truncKU).left (additive.obj truncKU).right (additive.obj truncKU).hom)
        (fun W => dualLinear.monoidal W.as.unop) (fun W => truncLinear.monoidal W.as.unop)
        (fun W => dualLinear.symmetric W.as.unop) (fun W => truncLinear.symmetric W.as.unop)
        (fun f => dualLinear.restrictionMonoidal f) (fun f => truncLinear.restrictionMonoidal f))
      (Fr : PicardStackMorphism
        (abelianQuotientStack (K.over V)
          (additive.obj truncKU).left (additive.obj truncKU).right (additive.obj truncKU).hom)
        ((Over.forget V).op.toPseudofunctor.comp (picardStackOfComplex K additiveComplex))
        (fun W => truncLinear.monoidal W.as.unop) (fun W => restrictedLinear.monoidal W.as.unop)
        (fun W => truncLinear.symmetric W.as.unop) (fun W => restrictedLinear.symmetric W.as.unop)
        (fun f => truncLinear.restrictionMonoidal f) (fun f => restrictedLinear.restrictionMonoidal f))
      (φ : F.obj dualArrow ⟶ F.obj truncKU)
      (restriction : Dslice.obj (op LU) ≅ KU)
      (signedDual : dual ≅ truncDual.obj (Dslice.obj (op conormal)))
      (truncation : F.obj truncKU ≅ truncDual.obj KU)
      (W : Arrow FlU) (toDual : W ⟶ dualArrow) (toRestriction : W ⟶ truncKU)
      (gl : leg W dualArrow) (gr : leg W truncKU)
      (Fr0 : PicardStackMorphism
        ((Over.forget V).op.toPseudofunctor.comp (picardStackOfComplex K additiveComplex))
        (abelianQuotientStack (K.over V)
          (additive.obj truncKU).left (additive.obj truncKU).right (additive.obj truncKU).hom)
        (fun W => restrictedLinear.monoidal W.as.unop) (fun W => truncLinear.monoidal W.as.unop)
        (fun W => restrictedLinear.symmetric W.as.unop) (fun W => truncLinear.symmetric W.as.unop)
        (fun f => restrictedLinear.restrictionMonoidal f) (fun f => truncLinear.restrictionMonoidal f)),
    normalChartPicardRoof U V R T v rEt rFl vSlice square restrictionEt restrictionFl
        L Krep dFl dualArrow restrictedLinear cmp chart ∧
      (Fd.comp Fr).toStrongTrans = cmp ∧
      Nonempty (PicardStackScalarCompatibility dualLinear truncLinear Fd) ∧
      Nonempty (PicardStackScalarCompatibility truncLinear restrictedLinear Fr) ∧
      Nonempty (PicardStackScalarCompatibility restrictedLinear truncLinear Fr0) ∧
      (Fr.comp Fr0).IsIsomorphic PicardStackMorphism.id ∧
      (Fr0.comp Fr).IsIsomorphic PicardStackMorphism.id ∧
      Fr0.toStrongTrans = Pseudofunctor.StrongTrans.vcomp sliceR pushTransInv ∧
      (∀ Z : Over V, ((Fr0.toStrongTrans.app ⟨op Z⟩).toFunctor).IsEquivalence) ∧
      (∀ Z : Over V, ((Fr.toStrongTrans.app ⟨op Z⟩).toFunctor).IsEquivalence) ∧
      (∀ Z : Over V, ((Fd.toStrongTrans.app ⟨op Z⟩).toFunctor).IsEquivalence) ∧
      isDerivedDualBaseChangeIso U V R T v rEt rFl vSlice square restrictionEt restrictionFl
        L restriction ∧
      isSignedTwoTermDualComparison U V R T vSlice dFl signedDual ∧
      isGoodTruncationComparison KUrep KU KUrepIso truncKU sliceTruncIso truncation ∧
      φ ≫ truncation.hom = signedDual.hom ≫
        truncDual.map (Dslice.map chart.conormalMap.op) ≫ (truncDual.mapIso restriction).hom ∧
      IsIso (F.map toDual) ∧ F.map toDual ≫ φ = F.map toRestriction ∧
      IsAdditiveQuotientPushforward (K.over V) (additive.map toDual) gl ∧
      IsAdditiveQuotientPushforward (K.over V) (additive.map toRestriction) gr ∧
      let left : Q W ⟶ Q dualArrow := gl.toStrongTrans
      let right : Q W ⟶ Q truncKU := gr.toStrongTrans
      let mid : Q dualArrow ⟶ Q truncKU := Fd.toStrongTrans
      Nonempty (left ≫ mid ≅ right)

/-- The chart-abstract Picard roof data at universe one: from transitivity data
and its truncation factorization, the derived roof, scalar quotient roof and
restricted linear Picard structure assemble into the normal chart Picard roof
condition with scalar factorizations and the restricted comparison inverse
data. -/
theorem exists_normalChartPicardRoof_data

        {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{1}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasSheafify (K.over V) AddCommGrpCat.{1}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ W : Over V, HasWeakSheafify ((K.over V).over W) (Type 1)]
    [∀ W : Over V, ((K.over V).over W).WEqualsLocallyBijective (Type 1)]
    (R : Sheaf J CommRingCat.{1}) (T : Sheaf K CommRingCat.{1})
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf T))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (T.over V)))]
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
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U)]
    [(SheafOfModules.overFunctor.{1} (ringCatSheaf R) U).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf T) V)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf T) V)]
    [(SheafOfModules.overFunctor.{1} (ringCatSheaf T) V).Additive]
    (L : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)))
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf T)) ℤ)
    {M G : SheafOfModules.{1} (ringCatSheaf (T.over V))} (dFl : M ⟶ G)
    (eFl : rFl.geometric.L ≅ K.overPullback (Type 1) V)
    (hStruct :
      (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification rFl.geometric).hom.app T ≫
        (sheafCompose (K.over V) (forget CommRingCat.{1})).map rFl.structureMap =
      eFl.hom.app ((sheafCompose K (forget CommRingCat.{1})).obj T)) :
    chartSliceRoofData U V R T v rEt rFl vSlice square restrictionEt restrictionFl
      L Krep dFl eFl hStruct := by
  constructor
  refine fun chart hRep hM hG hflat heval e hfact => ?_
  refine Classical.byContradiction fun goal => ?_
  refine (exists_normalChartDerivedRoof U V R T v rEt rFl vSlice square restrictionEt restrictionFl
      L Krep dFl eFl hStruct chart hRep
      (chartSliceSignedHomology U V R T vSlice dFl hM hG hflat heval)).elim fun restriction h => h.elim fun signedDual h =>
      h.2.2.2.elim fun truncation ht => ht.elim fun W hw => hw.elim fun toDual hl =>
        hl.elim fun toRestriction hr => ?_
  have hBase := h.1
  have hSigned := h.2.1
  have hIndIso := h.2.2.1
  have hTruncCmp := hr.1
  have hlIso := hr.2.1
  have hrIso := hr.2.2.1
  have hEq := hr.2.2.2
  refine (chartSliceRoofFactor (cochainDoubleFunctor _ 0 ⋙ DerivedCategory.Q) toDual toRestriction truncation hEq).elim
    fun φ hφ => ?_
  refine (chartSliceRoofSpan (T.over V) toDual toRestriction hlIso hrIso).elim fun Fd h =>
    h.elim fun gdual h => h.elim fun gtrunc h => ?_
  have hFdCompat := h.1
  have hFdFib := h.2.1
  have hgdual := h.2.2.1
  have hgtrunc := h.2.2.2.1
  have hSpanIso := h.2.2.2.2
  refine (exists_restrictedLinearPicardInverse T V Krep).elim fun restrictedLinear h =>
    h.elim fun Fr0 h => h.elim fun Fr h => ?_
  have hFr0eq := h.1
  have hFr0Compat := h.2.1
  have hFrCompat := h.2.2.1
  have hFrFr0 := h.2.2.2.1
  have hFr0Fr := h.2.2.2.2.1
  have hFr0Fib := h.2.2.2.2.2.1
  have hFrFib := h.2.2.2.2.2.2.1
  have hSliceCmp := h.2.2.2.2.2.2.2
  apply goal
  refine ⟨restrictedLinear, (Fd.comp Fr).toStrongTrans, Fd, Fr, φ, restriction, signedDual,
    truncation, W, toDual, toRestriction, ?_⟩
  with_reducible refine ⟨gdual, gtrunc, ?_⟩
  refine ⟨Fr0, ?_⟩
  refine ⟨?_, Eq.refl _, ?_⟩
  rotate_left
  ·
    exact ⟨hFdCompat,
      hFrCompat, hFr0Compat, hFrFr0, hFr0Fr, hFr0eq, hFr0Fib, hFrFib, hFdFib, hBase, hSigned,
      hTruncCmp, hφ.1, hlIso, hφ.2.1, hgdual, hgtrunc, hSpanIso⟩
  refine (normalChartPicardRoof_iff U V R T v rEt rFl vSlice square restrictionEt restrictionFl
    L Krep dFl (Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ _)).map dFl.op)) restrictedLinear (Fd.comp Fr).toStrongTrans chart).mpr ?_
  refine ⟨rfl, hRep, e, restriction, signedDual, hfact, chart.transitivityComparison,
    hBase, hSigned, hIndIso, ?_⟩
  refine ⟨truncation, W, ?_⟩
  refine ⟨toDual, toRestriction, hTruncCmp, hlIso, hrIso, ?_, ?_⟩
  · exact hφ.2.2
  refine ⟨gdual.toStrongTrans, gtrunc.toStrongTrans, Fd.toStrongTrans, Fr.toStrongTrans,
    hSpanIso, hSliceCmp, ?_, Fd, Fr, rfl, rfl, rfl, hFdCompat, hFrCompat⟩
  · intro Wd
    refine ⟨IsAdditiveQuotientPushforward.app_eq hgdual Wd,
      IsAdditiveQuotientPushforward.app_eq hgtrunc Wd, ?_, ?_, hFdFib Wd, hFrFib Wd⟩
    · rw [IsAdditiveQuotientPushforward.app_eq hgdual Wd]
      exact double_pushforward_isEquivalence (T.over V) toDual hlIso Wd
    · rw [IsAdditiveQuotientPushforward.app_eq hgtrunc Wd]
      exact double_pushforward_isEquivalence (T.over V) toRestriction hrIso Wd

end HodgeAtoms.Stack.CotangentLocal
