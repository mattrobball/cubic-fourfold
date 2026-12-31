module


public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_quotient_linear_picard
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_dual_slice_comparison
public import HodgeAtoms.Nodes.«def».picard_stack_scalar_compatible_morphism
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.NormalChartTransitivityData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isGoodTruncationComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isPicardQuotientSliceComparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Topology.Sheaves.Flasque

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w


/-- The cokernel and kernel comparisons identify good truncation before and after
applying a functor preserving finite limits and colimits. -/
def goodTruncationArrowMapIso {A B : Type*} [Category* A] [Category* B]
    [HasZeroMorphisms A] [HasZeroMorphisms B] [HasKernels A] [HasCokernels A]
    [HasKernels B] [HasCokernels B] (G : A ⥤ B)
    [G.PreservesZeroMorphisms] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (K : CochainComplex A ℤ) :
    G.mapArrow.obj ((goodTruncationArrow A).obj K) ≅
      (goodTruncationArrow B).obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  let trunc := (goodTruncationArrow A).obj K
  let mappedComplex := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let mappedTrunc := (goodTruncationArrow B).obj mappedComplex
  let f := K.d (-1) 0
  let g := K.d 1 2
  let a := PreservesCokernel.iso G f
  let b := PreservesKernel.iso G g
  refine Arrow.isoMk a b ?_
  let d : cokernel f ⟶ kernel g := trunc.hom
  let d' : cokernel (G.map f) ⟶ kernel (G.map g) := mappedTrunc.hom
  have hπ : G.map (cokernel.π f) ≫ a.hom = cokernel.π (G.map f) :=
    PreservesCokernel.π_iso_hom G f
  have hι : b.hom ≫ kernel.ι (G.map g) =
      G.map (kernel.ι g) := by
    simp [b, kernelComparison_comp_ι]
  have : Epi (G.map (cokernel.π f)) := by
    rw [a.eq_comp_inv.mpr hπ]
    infer_instance
  apply (cancel_epi (G.map (cokernel.π f))).mp
  apply (cancel_mono (kernel.ι (G.map g))).mp
  change (G.map (cokernel.π f) ≫ a.hom ≫ d') ≫
      kernel.ι (G.map g) =
    (G.map (cokernel.π f) ≫ G.map d ≫ b.hom) ≫
      kernel.ι (G.map g)
  have hd : cokernel.π f ≫ d ≫ kernel.ι g = K.d 0 1 := by
    simp [d, f, g, trunc, goodTruncationArrow]
  have hd' : cokernel.π (G.map f) ≫ d' ≫ kernel.ι (G.map g) =
      G.map (K.d 0 1) := by
    simp [d', f, g, mappedTrunc, mappedComplex, goodTruncationArrow]
  simp only [Category.assoc, reassoc_of% hπ, hι, ← G.map_comp, hd, hd']





set_option backward.isDefEq.respectTransparency false in
/-- The restriction isomorphism `D(LU) ≅ KU` agrees with the derived-dual slice
base-change comparison `HodgeAtoms.derivedDual_sliceComparison` along the ringed-topos
square of the chart. -/
@[no_expose] def isDerivedDualBaseChangeIso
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
    (L : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))) :
    letI := derived_monoidal_structure T
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed T).some
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let Dglobal : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U))))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vSlice).op ⋙
        (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let restrictEt := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R))
      (C₂ := SheafOfModules.{w} (ringCatSheaf (R.over U)))
    let restrictFl := (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf T))
      (C₂ := SheafOfModules.{w} (ringCatSheaf (T.over V)))
    ∀ (_restriction : Dslice.obj (op (restrictEt.obj L)) ≅ restrictFl.obj (Dglobal.obj (op L))), Prop :=
  fun restriction =>
  letI := derived_monoidal_structure T
  letI := derived_monoidal_structure (T.over V)
  letI := derived_symmetric_monoidal_tensor T
  letI := derived_symmetric_monoidal_tensor (T.over V)
  letI := (derivedSheafMonoidalClosed T).some
  letI := (derivedSheafMonoidalClosed (T.over V)).some
  let resEt := Sheaf.ringedToposTotalLeftPullback R (R.over U) rEt
  let resFl := Sheaf.ringedToposTotalLeftPullback T (T.over V) rFl
  let restrictEt := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
    (C₁ := SheafOfModules.{w} (ringCatSheaf R))
    (C₂ := SheafOfModules.{w} (ringCatSheaf (R.over U)))
  let restrictFl := (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).mapDerivedCategory
    (C₁ := SheafOfModules.{w} (ringCatSheaf T))
    (C₂ := SheafOfModules.{w} (ringCatSheaf (T.over V)))
  let Dglobal : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
      DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
    (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
  let Dslice : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U))))ᵒᵖ ⥤
      DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
    (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vSlice).op ⋙
      (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
  ∃ (eFl : rFl.geometric.L ≅ K.overPullback (Type w) V)
    (hStructFl :
      (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification rFl.geometric).hom.app T ≫
        (sheafCompose (K.over V) (forget CommRingCat.{w})).map rFl.structureMap =
      eFl.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T)),
  let baseChange := (derivedDual_sliceComparison U V R T v rEt rFl vSlice square
    ⟨restrictionEt⟩ ⟨restrictionFl⟩ eFl hStructFl).choose
  let pullEt := Sheaf.modulePullback R (R.over U) rEt
  let pullFl := Sheaf.modulePullback T (T.over V) rFl
  let overEt := SheafOfModules.overFunctor.{w} (ringCatSheaf R) U
  let overFl := SheafOfModules.overFunctor.{w} (ringCatSheaf T) V
  letI : pullEt.Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R (R.over U) rEt).choose
  letI : pullFl.Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso T (T.over V) rFl).choose
  let cochainEt := NatIso.mapHomologicalComplex restrictionEt (ComplexShape.up ℤ)
  let cochainFl := NatIso.mapHomologicalComplex restrictionFl (ComplexShape.up ℤ)
  ∃ (eResEt : resEt ≅ restrictEt) (eResFl : resFl ≅ restrictFl),
    (∀ A : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
      eResEt.hom.app (DerivedCategory.Q.obj A) ≫ (overEt.mapDerivedCategoryFactors (C₂ := (SheafOfModules.{w} (ringCatSheaf (R.over U))))).hom.app A =
        (Sheaf.ringedToposPullbackCochainComparison R (R.over U) rEt).app A ≫
          (DerivedCategory.Q (C := (SheafOfModules.{w} (ringCatSheaf (R.over U))))).map (cochainEt.hom.app A)) ∧
    (∀ A : CochainComplex (SheafOfModules.{w} (ringCatSheaf T)) ℤ,
      eResFl.hom.app (DerivedCategory.Q.obj A) ≫ (overFl.mapDerivedCategoryFactors (C₂ := (SheafOfModules.{w} (ringCatSheaf (T.over V))))).hom.app A =
        (Sheaf.ringedToposPullbackCochainComparison T (T.over V) rFl).app A ≫
          (DerivedCategory.Q (C := (SheafOfModules.{w} (ringCatSheaf (T.over V))))).map (cochainFl.hom.app A)) ∧
    restriction.inv =
      eResFl.inv.app (Dglobal.obj (op L)) ≫ baseChange.hom.app (op L) ≫
        Dslice.map (eResEt.inv.app L).op

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism `signedDual : dual ≅ truncDual(D(conormal))` is induced by the
pullback–direct-image counit on `dEt = vU_* dFl`, the canonical signed sheaf cochain
dual identification (sign `+1` in degree `0`, sign `-1` in degree `1`), and derived
evaluation into the derived internal Hom, followed by truncation to degrees `[0, 1]`.
Evaluation is normalized by `isDerivedCochainDualEvaluation`. -/
@[blueprint "HodgeAtoms.Stack.isSignedTwoTermDualComparison", no_expose]
def isSignedTwoTermDualComparison
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (vU : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (dFl : M ⟶ G) :
    let EtU := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let FlU := SheafOfModules.{w} (ringCatSheaf (T.over V))
    let tFl := DerivedCategory.TStructure.t (C := FlU)
    let truncDual := tFl.truncGE 0 ⋙ tFl.truncLE 1
    let dEt := (Sheaf.moduleDirectImage vU).map dFl
    let conormal := DerivedCategory.Q.obj ((cochainDoubleFunctor EtU (-1)).obj (Arrow.mk dEt))
    let dualArrow := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map dFl.op)
    let dual := DerivedCategory.Q.obj ((cochainDoubleFunctor FlU 0).obj dualArrow)
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let RHom : (DerivedCategory.{w} FlU)ᵒᵖ ⥤ DerivedCategory.{w} FlU :=
      (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} EtU)ᵒᵖ ⥤ DerivedCategory.{w} FlU :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vU).op ⋙ RHom
    ∀ (_signedDual : dual ≅ truncDual.obj (Dslice.obj (op conormal))), Prop := by
  intro EtU FlU tFl truncDual dEt conormal dualArrow dual RHom Dslice signedDual
  letI := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (R.over U) (T.over V) vU).choose
  let Pet := (cochainDoubleFunctor EtU (-1)).obj (Arrow.mk dEt)
  let Pfl := (cochainDoubleFunctor FlU (-1)).obj (Arrow.mk dFl)
  let dualFun : FlUᵒᵖ ⥤ FlU := (MonoidalClosed.internalHom.flip).obj (𝟙_ FlU)
  let dualComplex := (cochainDoubleFunctor FlU 0).obj dualArrow
  let counit := Sheaf.modulePullbackDirectImageCounit (R.over U) (T.over V) vU
  let pull := Sheaf.modulePullback (R.over U) (T.over V) vU
  let hrel : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
  let hrel0 : (ComplexShape.up ℤ).Rel 0 1 := rfl
  let i0 := HomologicalComplex.doubleXIso₀ dFl hrel
  let i1 := HomologicalComplex.doubleXIso₁ dFl hrel (by decide)
  exact ∃ (dualIso : (sheafCochainDual (T.over V)).obj (op Pfl) ≅ dualComplex)
    (counitChain : (pull.mapHomologicalComplex (ComplexShape.up ℤ)).obj Pet ⟶ Pfl)
    (evalToRHom : DerivedCategory.Q.obj ((sheafCochainDual (T.over V)).obj (op Pfl)) ⟶
      RHom.obj (op (DerivedCategory.Q.obj Pfl)))
    (dualTruncIso : dual ≅ truncDual.obj dual),
    (dualIso.hom.f 0 =
        (CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 0).hom ≫
          dualFun.map i1.inv.op ≫
          (HomologicalComplex.doubleXIso₀ dualArrow.hom hrel0).inv) ∧
    (dualIso.hom.f 1 =
        -((CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1).hom ≫
          dualFun.map i0.inv.op ≫
          (HomologicalComplex.doubleXIso₁ dualArrow.hom hrel0 (by decide)).inv)) ∧
    pull.map (HomologicalComplex.doubleXIso₀ dEt hrel).inv ≫ counitChain.f (-1) ≫
      (HomologicalComplex.doubleXIso₀ dFl hrel).hom = counit.app M ∧
    pull.map (HomologicalComplex.doubleXIso₁ dEt hrel (by decide)).inv ≫ counitChain.f 0 ≫
      (HomologicalComplex.doubleXIso₁ dFl hrel (by decide)).hom = counit.app G ∧
    isDerivedCochainDualEvaluation (T.over V) Pfl evalToRHom ∧
    dualTruncIso.hom ≫ (tFl.truncLEι 1).app ((tFl.truncGE 0).obj dual) =
      (tFl.truncGEπ 0).app dual ∧
    let counitDerived : (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vU).obj conormal ⟶
        DerivedCategory.Q.obj Pfl :=
      (Sheaf.ringedToposPullbackCochainComparison (R.over U) (T.over V) vU).app Pet ≫
        DerivedCategory.Q.map counitChain
    signedDual.hom =
      dualTruncIso.hom ≫
        truncDual.map (DerivedCategory.Q.map dualIso.inv ≫ evalToRHom ≫ RHom.map counitDerived.op)






set_option backward.isDefEq.respectTransparency false in
/-- The specified Picard comparison is realized by a roof between the dual arrow
and the restricted good truncation arrow, with the characterized chart, signed dual,
and derived base-change comparisons and compatible scalar Picard factorizations. -/
@[no_expose] def normalChartPicardRoof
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
    [∀ W : Over V, HasWeakSheafify ((K.over V).over W) (Type w)]
    [∀ W : Over V, ((K.over V).over W).WEqualsLocallyBijective (Type w)]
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
    (L : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))
    (Krep : CochainComplex (SheafOfModules.{w} (ringCatSheaf T)) ℤ)
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (dFl : M ⟶ G)
    (dualArrow : Arrow (SheafOfModules.{w} (ringCatSheaf (T.over V)))) :
    let OU := T.over V
    let forget := SheafOfModules.toSheaf (ringCatSheaf OU)
    let ad := forget.mapArrow.obj dualArrow
    let Qdual := abelianQuotientStack (K.over V) ad.left ad.right ad.hom
    let forgetGlobal := SheafOfModules.toSheaf (ringCatSheaf T)
    let additiveComplex := (forgetGlobal.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
    let PicRestriction := (Over.forget V).op.toPseudofunctor.comp (picardStackOfComplex K additiveComplex)
    StructureSheafLinearPicardStack (K.over V) OU PicRestriction →
    (Qdual ⟶ PicRestriction) →
    let EtU := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let restrictEt := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R)) (C₂ := EtU)
    let dEt := (Sheaf.moduleDirectImage vSlice).map dFl
    let LU := restrictEt.obj L
    NormalChartTransitivityData dEt LU → Prop := by
  intro OU forget ad Qdual forgetGlobal additiveComplex PicRestriction
    restrictedLinear comparison EtU restrictEt dEt LU chart
  exact
    let conormal := DerivedCategory.Q.obj ((cochainDoubleFunctor EtU (-1)).obj (Arrow.mk dEt))
    let conormalMap := chart.conormalMap
    let FlU := SheafOfModules.{w} (ringCatSheaf (T.over V))
    let mOU := derived_monoidal_structure (T.over V)
    let mcOU := (derivedSheafMonoidalClosed (T.over V)).some
    letI := derived_monoidal_structure T
    letI := mOU
    letI := (derivedSheafMonoidalClosed T).some
    letI := mcOU
    let restrictFl := (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf T))
      (C₂ := FlU)
    let Dglobal : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let RHomSlice : (DerivedCategory.{w} FlU)ᵒᵖ ⥤ DerivedCategory.{w} FlU :=
      (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} EtU)ᵒᵖ ⥤ DerivedCategory.{w} FlU :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vSlice).op ⋙ RHomSlice
    let KU := restrictFl.obj (Dglobal.obj (op L))
    let pulledL := (Sheaf.ringedToposTotalLeftPullback R T v).obj L
    let chosenDual : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (@ihom _ _ _ pulledL ((derivedSheafMonoidalClosedData T).closed pulledL)).obj (𝟙_ _)
    let dualComparison : chosenDual ≅ Dglobal.obj (op L) := by
      exact ((@ihom.adjunction _ _ _ pulledL
        ((derivedSheafMonoidalClosedData T).closed pulledL)).rightAdjointUniq
          (@ihom.adjunction _ _ _ pulledL
            ((derivedSheafMonoidalClosed T).some.closed pulledL))).app (𝟙_ _)
    let dualArrowCanonical := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map dFl.op)
    ∃ hDual : dualArrow = dualArrowCanonical,
    let tEt := DerivedCategory.TStructure.t (C := EtU)
    let tFl := DerivedCategory.TStructure.t (C := FlU)
    let truncDual := tFl.truncGE 0 ⋙ tFl.truncLE 1
    let twoTerm := cochainDoubleFunctor FlU 0 ⋙ (DerivedCategory.Q (C := FlU))
    let dual := DerivedCategory.Q.obj ((cochainDoubleFunctor FlU 0).obj dualArrowCanonical)
    let sliceModules := SheafOfModules.overFunctor.{w} (ringCatSheaf T) V
    let globalTrunc := (goodTruncationArrow _).obj Krep
    let truncKU : Arrow FlU := sliceModules.mapArrow.obj globalTrunc
    let KUrep : CochainComplex FlU ℤ :=
      (sliceModules.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
    let sliceTruncIso : truncKU ≅ (goodTruncationArrow FlU).obj KUrep :=
      goodTruncationArrowMapIso sliceModules Krep
    let globalPicardTrunc := (goodTruncationArrow _).obj additiveComplex
    let truncComparison := goodTruncationArrowMapIso forgetGlobal Krep
    let sliceAb := K.overPullback AddCommGrpCat.{w} V
    ∃ hRep : Krep = (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))).objPreimage
        chosenDual,
    let KrepIso : DerivedCategory.Q.obj Krep ≅ Dglobal.obj (op L) :=
      eqToIso (congrArg (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))).obj hRep) ≪≫
        DerivedCategory.Q.objObjPreimageIso chosenDual ≪≫ dualComparison
    let KUrepIso : DerivedCategory.Q.obj KUrep ≅ KU :=
      (sliceModules.mapDerivedCategoryFactors (C₂ := FlU)).symm.app Krep ≪≫
        restrictFl.mapIso KrepIso
    ∃ (e : (tEt.truncGE (-1)).obj LU ≅ conormal)
      (restriction : Dslice.obj (op LU) ≅ KU)
      (signedDual : dual ≅ truncDual.obj (Dslice.obj (op conormal))),
      conormalMap = (tEt.truncGEπ (-1)).app LU ≫ e.hom ∧
      isConormalTransitivityComparison dEt chart.etaleIso chart.ambientMap chart.immersionMap
        chart.smoothIso chart.conormalTruncIso conormalMap ∧
      isDerivedDualBaseChangeIso U V R T v rEt rFl vSlice square restrictionEt restrictionFl L restriction ∧
      isSignedTwoTermDualComparison U V R T vSlice dFl signedDual ∧
      let induced := signedDual.hom ≫ truncDual.map (Dslice.map conormalMap.op) ≫
        (truncDual.mapIso restriction).hom
      IsIso induced ∧
      ∃ (truncation : twoTerm.obj truncKU ≅ truncDual.obj KU)
        (roof : Arrow FlU) (toDual : roof ⟶ dualArrow) (toRestriction : roof ⟶ truncKU),
        isGoodTruncationComparison KUrep KU KUrepIso truncKU sliceTruncIso truncation ∧
        IsIso (twoTerm.map toDual) ∧ IsIso (twoTerm.map toRestriction) ∧
        twoTerm.map (toDual ≫ eqToHom hDual) ≫ induced = twoTerm.map toRestriction ≫ truncation.hom ∧
    let Jq := K.over V
    let additive := forget.mapArrow
    let quotient (arrow : Arrow FlU) :=
      let d := additive.obj arrow
      abelianQuotientStack Jq d.left d.right d.hom
    let Qrestriction := quotient truncKU
    let Qroof := quotient roof
    let restrictedTruncComparison : additive.obj truncKU ≅ sliceAb.mapArrow.obj globalPicardTrunc :=
      sliceAb.mapArrow.mapIso truncComparison
    ∃ (left : Qroof ⟶ Qdual) (right : Qroof ⟶ Qrestriction)
      (dualComparison : Qdual ⟶ Qrestriction)
      (restrictionComparison : Qrestriction ⟶ PicRestriction),
      Nonempty (left ≫ dualComparison ≅ right) ∧
      isPicardQuotientSliceComparison K V globalPicardTrunc (additive.obj truncKU)
        restrictedTruncComparison restrictionComparison ∧
      (∀ W : Over V,
        let resW := Jq.overPullback AddCommGrpCat.{w} W
        let l := additive.map toDual
        let r := additive.map toRestriction
        (left.app ⟨op W⟩).toFunctor = QuotientObject.pushforward
          (resW.map l.left) (resW.map l.right) (resW.map_commSq (CommSq.mk l.w.symm)).w ∧
        (right.app ⟨op W⟩).toFunctor = QuotientObject.pushforward
          (resW.map r.left) (resW.map r.right) (resW.map_commSq (CommSq.mk r.w.symm)).w ∧
        (left.app ⟨op W⟩).toFunctor.IsEquivalence ∧
        (right.app ⟨op W⟩).toFunctor.IsEquivalence ∧
        (dualComparison.app ⟨op W⟩).toFunctor.IsEquivalence ∧
        (restrictionComparison.app ⟨op W⟩).toFunctor.IsEquivalence) ∧
    let dualLinear := (moduleQuotient_linearPicard (T.over V) dualArrow.hom).choose
    let truncLinear := (moduleQuotient_linearPicard (T.over V) truncKU.hom).choose
    ∃ (Fd : PicardStackMorphism Qdual Qrestriction
        (fun W => dualLinear.monoidal W.as.unop) (fun W => truncLinear.monoidal W.as.unop)
        (fun W => dualLinear.symmetric W.as.unop) (fun W => truncLinear.symmetric W.as.unop)
        (fun f => dualLinear.restrictionMonoidal f) (fun f => truncLinear.restrictionMonoidal f))
      (Fr : PicardStackMorphism Qrestriction PicRestriction
        (fun W => truncLinear.monoidal W.as.unop) (fun W => restrictedLinear.monoidal W.as.unop)
        (fun W => truncLinear.symmetric W.as.unop) (fun W => restrictedLinear.symmetric W.as.unop)
        (fun f => truncLinear.restrictionMonoidal f) (fun f => restrictedLinear.restrictionMonoidal f)),
      Fd.toStrongTrans = dualComparison ∧ Fr.toStrongTrans = restrictionComparison ∧
      (Fd.comp Fr).toStrongTrans = comparison ∧
      Nonempty (PicardStackScalarCompatibility dualLinear truncLinear Fd) ∧
      Nonempty (PicardStackScalarCompatibility truncLinear restrictedLinear Fr)

end HodgeAtoms.Stack
