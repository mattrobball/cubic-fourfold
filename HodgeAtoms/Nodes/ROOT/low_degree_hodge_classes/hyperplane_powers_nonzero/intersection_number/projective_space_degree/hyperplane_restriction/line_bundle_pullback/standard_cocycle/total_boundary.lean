module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.child1.api
import HodgeAtoms.Nodes.«def».cech_resolution_augmentation_public.cechResolutionAugmentation.api
import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.child3.api
import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.restriction_augmentation_quasi_isomorphism.restriction_augmentation.api
public import TauCeti.CategoryTheory.Abelian.Injective.Resolution.Basic
import StacksFrontier.AlgebraicGeometry.DeRham.DiffOpBoxTotal
public import StacksFrontier.Topology.Sheaves.Cohomology.CechToCohomology.DegreeOneComparison

public section

noncomputable section

open CategoryTheory TopologicalSpace Limits HomologicalComplex Opposite

namespace HodgeAtoms

/-- Bidegree boundary comparison: given a Čech 1-cycle `z`, an element `t` in bidegree
`(0, 0)` whose Čech differential is the image of `z` in the first resolution term, and a
global-sections 1-cycle `y` whose restriction to the cover is `-d_I t`, the resolution
augmentation of `[z]` and the restriction augmentation of `[y]` give the same class in
the homology of the total Čech-resolution complex (after the canonical identification of
the integer-indexed and natural-number-indexed total complexes). -/
theorem cech_total_boundary_comparison
    (X : TopCat.{0}) (A : Type) (U : A → TopologicalSpace.Opens X)
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (R : CategoryTheory.InjectiveResolution F)
    (z : (((CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
        (A := AddCommGrpCat.{0}) U).obj
      ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
        AddCommGrpCat.{0}).obj F))).cycles 1)
    (t : CategoryTheory.ToType
      ((((CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
          (A := AddCommGrpCat.{0}) U).obj
        ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
          AddCommGrpCat.{0}).obj (R.cocomplex.X 0))).X 0)))
    (ht : ConcreteCategory.hom
        ((((CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
            (A := AddCommGrpCat.{0}) U).obj
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
            AddCommGrpCat.{0}).obj (R.cocomplex.X 0))).d 0 1)) t =
      ConcreteCategory.hom
        ((((CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
            (A := AddCommGrpCat.{0}) U).map
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
            AddCommGrpCat.{0}).map R.ι₀)).f 1))
        (ConcreteCategory.hom
          ((((CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
              (A := AddCommGrpCat.{0}) U).obj
            ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
              AddCommGrpCat.{0}).obj F)).iCycles 1)) z))
    (y : (((((CategoryTheory.sheafSections (Opens.grothendieckTopology X)
        AddCommGrpCat.{0}).obj (op ⊤)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj R.cocomplex)).cycles 1)
    (hy : ConcreteCategory.hom
        (Limits.Pi.lift (fun s : Fin 1 → A =>
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
            AddCommGrpCat.{0}).obj (R.cocomplex.X 1)).map
            (homOfLE (show (∏ᶜ fun j : Fin 1 => U (s j)) ≤ ⊤ from le_top)).op))
        (ConcreteCategory.hom
          (((((CategoryTheory.sheafSections (Opens.grothendieckTopology X)
              AddCommGrpCat.{0}).obj (op ⊤)).mapHomologicalComplex
              (ComplexShape.up ℕ)).obj R.cocomplex).iCycles 1) y) =
      -ConcreteCategory.hom
        ((((CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
            (A := AddCommGrpCat.{0}) U).map
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
            AddCommGrpCat.{0}).map (R.cocomplex.d 0 1))).f 0)) t) :
    ConcreteCategory.hom
        (((((CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
            (A := AddCommGrpCat.{0}) U).obj
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
            AddCommGrpCat.{0}).obj F)).extendHomologyIso
          ComplexShape.embeddingUpNat (j := 1) (j' := (1 : ℤ)) rfl).inv ≫
        HomologicalComplex.homologyMap (cechResolutionAugmentation A U F R) (1 : ℤ) ≫
          (cechToSheafCohomologyComparison_total_homology_iso X A U R 1).hom))
      (ConcreteCategory.hom
        ((((CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
            (A := AddCommGrpCat.{0}) U).obj
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
            AddCommGrpCat.{0}).obj F)).homologyπ 1)) z) =
    ConcreteCategory.hom
        (HomologicalComplex.homologyMap (restrictionAugmentation X A U R.cocomplex) 1)
      (ConcreteCategory.hom
        (((((CategoryTheory.sheafSections (Opens.grothendieckTopology X)
            AddCommGrpCat.{0}).obj (op ⊤)).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj R.cocomplex).homologyπ 1) y) := by
  letI : TotalComplexShape (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (ComplexShape.up ℕ) := {
    π := fun ⟨p, q⟩ => p + q
    ε₁ := fun _ => 1
    ε₂ := fun ⟨p, _⟩ => (-1 : ℤˣ) ^ p
    rel₁ := by
      intro p p' h q
      change p + 1 = p' at h
      change p + q + 1 = p' + q
      omega
    rel₂ := by
      intro p q q' h
      change q + 1 = q' at h
      change p + q + 1 = p + q'
      omega
    ε₂_ε₁ h₁ _ := by
      dsimp [ComplexShape.up] at h₁
      subst_vars
      simp [pow_succ] }
  letI : (CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
      CategoryTheory.cechComplexFunctor U).PreservesZeroMorphisms := {
    map_zero W Z := by
      change (CategoryTheory.cechComplexFunctor U).map
        ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
          (0 : W ⟶ Z)) = 0
      apply HomologicalComplex.hom_ext
      intro n
      apply Limits.Pi.hom_ext
      intro s
      simp only [CategoryTheory.cechComplexFunctor,
        CategoryTheory.Limits.FormalCoproduct.cochainComplexFunctor]
      change (Limits.Pi.map (fun i => (0 : _ ⟶ _)) ≫ Limits.Pi.π _ s) = _
      rw [Limits.Pi.map_π]
      simp
      exact zero_comp.symm }
  let BN : HomologicalComplex₂ AddCommGrpCat.{0} (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
    HomologicalComplex₂.flip
      (((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
          CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
            (A := AddCommGrpCat.{0}) U).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        R.cocomplex)
  let CU : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⥤
      CochainComplex AddCommGrpCat.{0} ℤ :=
    CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
      CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
        (A := AddCommGrpCat.{0}) U ⋙
      ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{0}
  letI : CU.PreservesZeroMorphisms := cechResolutionAugmentation_preservesZeroMorphisms A U
  let BZ : HomologicalComplex₂ AddCommGrpCat.{0} (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
    HomologicalComplex₂.flip
      ((CU.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (R.cocomplex.extend ComplexShape.embeddingUpNat))
  let TN : CochainComplex AddCommGrpCat.{0} ℕ := BN.total (ComplexShape.up ℕ)
  let TZ : CochainComplex AddCommGrpCat.{0} ℤ := BZ.total (ComplexShape.up ℤ)
  let CF : CochainComplex AddCommGrpCat.{0} ℕ :=
    (CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
      (A := AddCommGrpCat.{0}) U).obj
      ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
        AddCommGrpCat.{0}).obj F)
  let GI : CochainComplex AddCommGrpCat.{0} ℕ :=
    (((CategoryTheory.sheafSections (Opens.grothendieckTopology X)
        AddCommGrpCat.{0}).obj (op ⊤)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      R.cocomplex
  have ht' : ConcreteCategory.hom ((BN.d 0 1).f 0) t =
      ConcreteCategory.hom
        (((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
            CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
              (A := AddCommGrpCat.{0}) U).map R.ι₀).f 1)
        (ConcreteCategory.hom (CF.iCycles 1) z) := ht
  have hy' : ConcreteCategory.hom
        (Limits.Pi.lift (fun s : Fin 1 → A =>
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
            AddCommGrpCat.{0}).obj (R.cocomplex.X 1)).map
            (homOfLE (show (∏ᶜ fun j : Fin 1 => U (s j)) ≤ ⊤ from le_top)).op))
        (ConcreteCategory.hom (GI.iCycles 1) y) =
      -ConcreteCategory.hom ((BN.X 0).d 0 1) t := hy
  let b := cechResolutionAugmentation A U F R
  have htotcomm := cechToSheafCohomologyComparison_total_extend_hom_comm_and_isIso X A U R
  let etot : TN.extend ComplexShape.embeddingUpNat ≅ TZ :=
    HomologicalComplex.Hom.isoOfComponents
      (fun k => @asIso _ _ _ _ (cechToSheafCohomologyComparison_total_extend_hom_f X A U R k)
        (htotcomm.2 k))
      (fun i j hij => htotcomm.1 i j hij)
  let zext : CategoryTheory.ToType ((CF.extend ComplexShape.embeddingUpNat).cycles (1 : ℤ)) :=
    ConcreteCategory.hom
      ((CF.extendCyclesIso ComplexShape.embeddingUpNat (j := 1) (j' := (1 : ℤ)) rfl).inv) z
  let wZ : CategoryTheory.ToType (TZ.cycles (1 : ℤ)) :=
    ConcreteCategory.hom (HomologicalComplex.cyclesMap b (1 : ℤ)) zext
  let wExt : CategoryTheory.ToType ((TN.extend ComplexShape.embeddingUpNat).cycles (1 : ℤ)) :=
    ConcreteCategory.hom (HomologicalComplex.cyclesMap etot.inv (1 : ℤ)) wZ
  let xN : CategoryTheory.ToType (TN.cycles 1) :=
    ConcreteCategory.hom
      ((TN.extendCyclesIso ComplexShape.embeddingUpNat (j := 1) (j' := (1 : ℤ)) rfl).hom) wExt
  let yN : CategoryTheory.ToType (TN.cycles 1) :=
    ConcreteCategory.hom (HomologicalComplex.cyclesMap (restrictionAugmentation X A U R.cocomplex) 1) y
  have hzi : ConcreteCategory.hom ((CF.extend ComplexShape.embeddingUpNat).iCycles (1 : ℤ)) zext =
      ConcreteCategory.hom
        ((CF.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := (1 : ℤ)) rfl).inv)
        (ConcreteCategory.hom (CF.iCycles 1) z) := by
    have h := HomologicalComplex.extendCyclesIso_inv_iCycles CF
      ComplexShape.embeddingUpNat (j := 1) (j' := (1 : ℤ)) rfl
    calc ConcreteCategory.hom ((CF.extend ComplexShape.embeddingUpNat).iCycles (1 : ℤ)) zext
        = ConcreteCategory.hom
            ((CF.extendCyclesIso ComplexShape.embeddingUpNat (j := 1) (j' := (1 : ℤ)) rfl).inv ≫
              (CF.extend ComplexShape.embeddingUpNat).iCycles (1 : ℤ)) z := by
          rw [ConcreteCategory.comp_apply]
      _ = ConcreteCategory.hom
            (CF.iCycles 1 ≫
              (CF.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := (1 : ℤ)) rfl).inv) z := by
          rw [h]
      _ = ConcreteCategory.hom
            ((CF.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := (1 : ℤ)) rfl).inv)
            (ConcreteCategory.hom (CF.iCycles 1) z) := by
          rw [ConcreteCategory.comp_apply]
  have hzh : ConcreteCategory.hom
        ((CF.extendHomologyIso ComplexShape.embeddingUpNat (j := 1) (j' := (1 : ℤ)) rfl).inv)
        (ConcreteCategory.hom (CF.homologyπ 1) z) =
      ConcreteCategory.hom ((CF.extend ComplexShape.embeddingUpNat).homologyπ (1 : ℤ)) zext := by
    have h := HomologicalComplex.homologyπ_extendHomologyIso_inv CF
      ComplexShape.embeddingUpNat (j := 1) (j' := (1 : ℤ)) rfl
    calc ConcreteCategory.hom
          ((CF.extendHomologyIso ComplexShape.embeddingUpNat (j := 1) (j' := (1 : ℤ)) rfl).inv)
          (ConcreteCategory.hom (CF.homologyπ 1) z)
        = ConcreteCategory.hom
            (CF.homologyπ 1 ≫
              (CF.extendHomologyIso ComplexShape.embeddingUpNat (j := 1) (j' := (1 : ℤ)) rfl).inv) z := by
          rw [ConcreteCategory.comp_apply]
      _ = ConcreteCategory.hom
            ((CF.extendCyclesIso ComplexShape.embeddingUpNat (j := 1) (j' := (1 : ℤ)) rfl).inv ≫
              (CF.extend ComplexShape.embeddingUpNat).homologyπ (1 : ℤ)) z := by
          rw [h]
      _ = ConcreteCategory.hom ((CF.extend ComplexShape.embeddingUpNat).homologyπ (1 : ℤ)) zext := by
          rw [ConcreteCategory.comp_apply]
  have hwhom : ConcreteCategory.hom (TZ.homologyπ (1 : ℤ)) wZ =
      ConcreteCategory.hom (HomologicalComplex.homologyMap b (1 : ℤ))
        (ConcreteCategory.hom ((CF.extend ComplexShape.embeddingUpNat).homologyπ (1 : ℤ)) zext) := by
    have h := HomologicalComplex.homologyπ_naturality b (1 : ℤ)
    calc ConcreteCategory.hom (TZ.homologyπ (1 : ℤ)) wZ
        = ConcreteCategory.hom
            (HomologicalComplex.cyclesMap b (1 : ℤ) ≫ TZ.homologyπ (1 : ℤ)) zext := by
          rw [ConcreteCategory.comp_apply]
      _ = ConcreteCategory.hom
            ((CU.obj F).homologyπ (1 : ℤ) ≫ HomologicalComplex.homologyMap b (1 : ℤ)) zext :=
          ConcreteCategory.congr_hom h.symm zext
      _ = ConcreteCategory.hom (HomologicalComplex.homologyMap b (1 : ℤ))
            (ConcreteCategory.hom ((CF.extend ComplexShape.embeddingUpNat).homologyπ (1 : ℤ)) zext) :=
          ConcreteCategory.comp_apply _ _ _
  have hwi : ConcreteCategory.hom (TZ.iCycles (1 : ℤ)) wZ =
      ConcreteCategory.hom (b.f (1 : ℤ))
        (ConcreteCategory.hom ((CF.extend ComplexShape.embeddingUpNat).iCycles (1 : ℤ)) zext) := by
    have h := HomologicalComplex.cyclesMap_i b (1 : ℤ)
    calc ConcreteCategory.hom (TZ.iCycles (1 : ℤ)) wZ
        = ConcreteCategory.hom
            (HomologicalComplex.cyclesMap b (1 : ℤ) ≫ TZ.iCycles (1 : ℤ)) zext := by
          rw [ConcreteCategory.comp_apply]
      _ = ConcreteCategory.hom ((CU.obj F).iCycles (1 : ℤ) ≫ b.f (1 : ℤ)) zext :=
          ConcreteCategory.congr_hom h zext
      _ = ConcreteCategory.hom (b.f (1 : ℤ))
            (ConcreteCategory.hom ((CF.extend ComplexShape.embeddingUpNat).iCycles (1 : ℤ)) zext) :=
          ConcreteCategory.comp_apply _ _ _
  have htotiso : (cechToSheafCohomologyComparison_total_homology_iso X A U R 1).hom =
      HomologicalComplex.homologyMap etot.inv (1 : ℤ) ≫
        (TN.extendHomologyIso ComplexShape.embeddingUpNat (j := 1) (j' := (1 : ℤ)) rfl).hom :=
    cechToSheafCohomologyComparison_total_homology_iso_hom X A U R 1
  have hnat_etot : ConcreteCategory.hom (HomologicalComplex.homologyMap etot.inv (1 : ℤ))
        (ConcreteCategory.hom (TZ.homologyπ (1 : ℤ)) wZ) =
      ConcreteCategory.hom ((TN.extend ComplexShape.embeddingUpNat).homologyπ (1 : ℤ)) wExt := by
    have h := HomologicalComplex.homologyπ_naturality etot.inv (1 : ℤ)
    calc ConcreteCategory.hom (HomologicalComplex.homologyMap etot.inv (1 : ℤ))
          (ConcreteCategory.hom (TZ.homologyπ (1 : ℤ)) wZ)
        = ConcreteCategory.hom
            (TZ.homologyπ (1 : ℤ) ≫ HomologicalComplex.homologyMap etot.inv (1 : ℤ)) wZ := by
          rw [ConcreteCategory.comp_apply]
      _ = ConcreteCategory.hom
            (HomologicalComplex.cyclesMap etot.inv (1 : ℤ) ≫
              (TN.extend ComplexShape.embeddingUpNat).homologyπ (1 : ℤ)) wZ :=
          ConcreteCategory.congr_hom h wZ
      _ = ConcreteCategory.hom ((TN.extend ComplexShape.embeddingUpNat).homologyπ (1 : ℤ)) wExt := by
          rw [ConcreteCategory.comp_apply]
  have hxhom : ConcreteCategory.hom
        ((CF.extendHomologyIso ComplexShape.embeddingUpNat (j := 1) (j' := (1 : ℤ)) rfl).inv ≫
          HomologicalComplex.homologyMap b (1 : ℤ) ≫
            (cechToSheafCohomologyComparison_total_homology_iso X A U R 1).hom)
        (ConcreteCategory.hom (CF.homologyπ 1) z) =
      ConcreteCategory.hom (TN.homologyπ 1) xN := by
    calc ConcreteCategory.hom
          ((CF.extendHomologyIso ComplexShape.embeddingUpNat (j := 1) (j' := (1 : ℤ)) rfl).inv ≫
            HomologicalComplex.homologyMap b (1 : ℤ) ≫
              (cechToSheafCohomologyComparison_total_homology_iso X A U R 1).hom)
          (ConcreteCategory.hom (CF.homologyπ 1) z)
        = ConcreteCategory.hom
            (cechToSheafCohomologyComparison_total_homology_iso X A U R 1).hom
            (ConcreteCategory.hom (HomologicalComplex.homologyMap b (1 : ℤ))
              (ConcreteCategory.hom ((CF.extend ComplexShape.embeddingUpNat).homologyπ (1 : ℤ)) zext)) := by
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hzh]
      _ = ConcreteCategory.hom
            ((TN.extendHomologyIso ComplexShape.embeddingUpNat (j := 1) (j' := (1 : ℤ)) rfl).hom)
            (ConcreteCategory.hom ((TN.extend ComplexShape.embeddingUpNat).homologyπ (1 : ℤ)) wExt) := by
          rw [htotiso, ConcreteCategory.comp_apply, ← hwhom, hnat_etot]
      _ = ConcreteCategory.hom (TN.homologyπ 1) xN := by
          have h := HomologicalComplex.homologyπ_extendHomologyIso_hom TN
            ComplexShape.embeddingUpNat (j := 1) (j' := (1 : ℤ)) rfl
          calc ConcreteCategory.hom
                ((TN.extendHomologyIso ComplexShape.embeddingUpNat (j := 1) (j' := (1 : ℤ)) rfl).hom)
                (ConcreteCategory.hom ((TN.extend ComplexShape.embeddingUpNat).homologyπ (1 : ℤ)) wExt)
              = ConcreteCategory.hom
                  ((TN.extend ComplexShape.embeddingUpNat).homologyπ (1 : ℤ) ≫
                    (TN.extendHomologyIso ComplexShape.embeddingUpNat (j := 1) (j' := (1 : ℤ)) rfl).hom) wExt := by
                rw [ConcreteCategory.comp_apply]
            _ = ConcreteCategory.hom
                  ((TN.extendCyclesIso ComplexShape.embeddingUpNat (j := 1) (j' := (1 : ℤ)) rfl).hom ≫
                    TN.homologyπ 1) wExt :=
                ConcreteCategory.congr_hom h wExt
            _ = ConcreteCategory.hom (TN.homologyπ 1) xN := by
                rw [ConcreteCategory.comp_apply]
  have hyhom : ConcreteCategory.hom
        (HomologicalComplex.homologyMap (restrictionAugmentation X A U R.cocomplex) 1)
        (ConcreteCategory.hom (GI.homologyπ 1) y) =
      ConcreteCategory.hom (TN.homologyπ 1) yN := by
    have h := HomologicalComplex.homologyπ_naturality (restrictionAugmentation X A U R.cocomplex) 1
    calc ConcreteCategory.hom
          (HomologicalComplex.homologyMap (restrictionAugmentation X A U R.cocomplex) 1)
          (ConcreteCategory.hom (GI.homologyπ 1) y)
        = ConcreteCategory.hom
            (GI.homologyπ 1 ≫
              HomologicalComplex.homologyMap (restrictionAugmentation X A U R.cocomplex) 1) y := by
          rw [ConcreteCategory.comp_apply]
      _ = ConcreteCategory.hom
            (HomologicalComplex.cyclesMap (restrictionAugmentation X A U R.cocomplex) 1 ≫
              TN.homologyπ 1) y :=
          ConcreteCategory.congr_hom h y
      _ = ConcreteCategory.hom (TN.homologyπ 1) yN := by
          rw [ConcreteCategory.comp_apply]
  let φ10 : (BN.X 1).X 0 ⟶ (BZ.X (1 : ℤ)).X (0 : ℤ) :=
    (((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
        CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
          (A := AddCommGrpCat.{0}) U).map (R.cochainComplexXIso (0 : ℤ) 0 rfl).inv).f 1 ≫
      (((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
          CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
            (A := AddCommGrpCat.{0}) U).obj (R.cochainComplex.X (0 : ℤ))).extendXIso
        ComplexShape.embeddingUpNat (i := 1) (i' := (1 : ℤ)) rfl).inv)
  have hwi2 : ConcreteCategory.hom (TZ.iCycles (1 : ℤ)) wZ =
      ConcreteCategory.hom (BZ.ιTotal (ComplexShape.up ℤ) (1 : ℤ) (0 : ℤ) (1 : ℤ) (by simp))
        (ConcreteCategory.hom φ10 (ConcreteCategory.hom ((BN.d 0 1).f 0) t)) := by
    have hb10 : (CF.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := (1 : ℤ)) rfl).inv ≫
          b.f (1 : ℤ) =
        ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
            CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
              (A := AddCommGrpCat.{0}) U).map R.ι₀).f 1 ≫ φ10 ≫
          BZ.ιTotal (ComplexShape.up ℤ) (1 : ℤ) (0 : ℤ) (1 : ℤ) (by simp) := by
      have h1 := cechResolutionAugmentation_f_nat A U F R 1
      have h2 := congrArg (fun φ => (CF.extendXIso ComplexShape.embeddingUpNat
        (i := 1) (i' := (1 : ℤ)) rfl).inv ≫ φ) h1
      have hbdef : b = cechResolutionAugmentation A U F R := rfl
      rw [hbdef]
      refine h2.trans ?_
      simp [CU, BZ, CF, φ10, HomologicalComplex₂.ιTotal_map,
        HomologicalComplex.extendMap_f, HomologicalComplex.comp_f,
        Functor.map_comp, Category.assoc,
        CategoryTheory.InjectiveResolution.ι_f_zero,
        CategoryTheory.InjectiveResolution.cochainComplexXIso,
        CategoryTheory.InjectiveResolution.cochainComplex]
    calc ConcreteCategory.hom (TZ.iCycles (1 : ℤ)) wZ
        = ConcreteCategory.hom (b.f (1 : ℤ))
            (ConcreteCategory.hom ((CF.extend ComplexShape.embeddingUpNat).iCycles (1 : ℤ)) zext) := hwi
      _ = ConcreteCategory.hom (b.f (1 : ℤ))
            (ConcreteCategory.hom
              ((CF.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := (1 : ℤ)) rfl).inv)
              (ConcreteCategory.hom (CF.iCycles 1) z)) := by
          rw [hzi]
      _ = ConcreteCategory.hom
            ((CF.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := (1 : ℤ)) rfl).inv ≫
              b.f (1 : ℤ)) (ConcreteCategory.hom (CF.iCycles 1) z) := by
          rw [ConcreteCategory.comp_apply]
      _ = ConcreteCategory.hom
            (((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
                CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
                  (A := AddCommGrpCat.{0}) U).map R.ι₀).f 1 ≫ φ10 ≫
              BZ.ιTotal (ComplexShape.up ℤ) (1 : ℤ) (0 : ℤ) (1 : ℤ) (by simp))
            (ConcreteCategory.hom (CF.iCycles 1) z) :=
          ConcreteCategory.congr_hom hb10 _
      _ = ConcreteCategory.hom (BZ.ιTotal (ComplexShape.up ℤ) (1 : ℤ) (0 : ℤ) (1 : ℤ) (by simp))
            (ConcreteCategory.hom φ10
              (ConcreteCategory.hom
                (((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
                    CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
                      (A := AddCommGrpCat.{0}) U).map R.ι₀).f 1)
                (ConcreteCategory.hom (CF.iCycles 1) z))) := by
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      _ = ConcreteCategory.hom (BZ.ιTotal (ComplexShape.up ℤ) (1 : ℤ) (0 : ℤ) (1 : ℤ) (by simp))
            (ConcreteCategory.hom φ10 (ConcreteCategory.hom ((BN.d 0 1).f 0) t)) := by
          rw [← ht']
  have hfwd : ConcreteCategory.hom
        (cechToSheafCohomologyComparison_total_extend_hom_f X A U R (1 : ℤ))
        (ConcreteCategory.hom
          ((TN.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := (1 : ℤ)) rfl).inv)
          (ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 1 0 1 (by rfl))
            (ConcreteCategory.hom ((BN.d 0 1).f 0) t))) =
      ConcreteCategory.hom (BZ.ιTotal (ComplexShape.up ℤ) (1 : ℤ) (0 : ℤ) (1 : ℤ) (by simp))
        (ConcreteCategory.hom φ10 (ConcreteCategory.hom ((BN.d 0 1).f 0) t)) := by
    have hfm : BN.ιTotal (ComplexShape.up ℕ) 1 0 1 (by rfl) ≫
          (TN.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := (1 : ℤ)) rfl).inv ≫
            cechToSheafCohomologyComparison_total_extend_hom_f X A U R (1 : ℤ) =
        φ10 ≫ BZ.ιTotal (ComplexShape.up ℤ) (1 : ℤ) (0 : ℤ) (1 : ℤ) (by simp) :=
      cechToSheafCohomologyComparison_total_extend_hom_f_iTotal_zero X A U R 1
    calc ConcreteCategory.hom (cechToSheafCohomologyComparison_total_extend_hom_f X A U R (1 : ℤ))
          (ConcreteCategory.hom
            ((TN.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := (1 : ℤ)) rfl).inv)
            (ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 1 0 1 (by rfl))
              (ConcreteCategory.hom ((BN.d 0 1).f 0) t)))
        = ConcreteCategory.hom
            (BN.ιTotal (ComplexShape.up ℕ) 1 0 1 (by rfl) ≫
              (TN.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := (1 : ℤ)) rfl).inv ≫
                cechToSheafCohomologyComparison_total_extend_hom_f X A U R (1 : ℤ))
            (ConcreteCategory.hom ((BN.d 0 1).f 0) t) := by
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      _ = ConcreteCategory.hom
            (φ10 ≫ BZ.ιTotal (ComplexShape.up ℤ) (1 : ℤ) (0 : ℤ) (1 : ℤ) (by simp))
            (ConcreteCategory.hom ((BN.d 0 1).f 0) t) :=
          ConcreteCategory.congr_hom hfm _
      _ = ConcreteCategory.hom (BZ.ιTotal (ComplexShape.up ℤ) (1 : ℤ) (0 : ℤ) (1 : ℤ) (by simp))
            (ConcreteCategory.hom φ10 (ConcreteCategory.hom ((BN.d 0 1).f 0) t)) :=
          ConcreteCategory.comp_apply _ _ _
  have hx_i : ConcreteCategory.hom (TN.iCycles 1) xN =
      ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 1 0 1 (by rfl))
        (ConcreteCategory.hom ((BN.d 0 1).f 0) t) := by
    have h1 : ConcreteCategory.hom (TN.iCycles 1) xN =
        ConcreteCategory.hom
          ((TN.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := (1 : ℤ)) rfl).hom)
          (ConcreteCategory.hom ((TN.extend ComplexShape.embeddingUpNat).iCycles (1 : ℤ)) wExt) := by
      have h := HomologicalComplex.extendCyclesIso_hom_iCycles TN
        ComplexShape.embeddingUpNat (j := 1) (j' := (1 : ℤ)) rfl
      calc ConcreteCategory.hom (TN.iCycles 1) xN
          = ConcreteCategory.hom
              ((TN.extendCyclesIso ComplexShape.embeddingUpNat (j := 1) (j' := (1 : ℤ)) rfl).hom ≫
                TN.iCycles 1) wExt := by
            rw [ConcreteCategory.comp_apply]
        _ = ConcreteCategory.hom
              ((TN.extend ComplexShape.embeddingUpNat).iCycles (1 : ℤ) ≫
                (TN.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := (1 : ℤ)) rfl).hom) wExt :=
            ConcreteCategory.congr_hom h wExt
        _ = ConcreteCategory.hom
              ((TN.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := (1 : ℤ)) rfl).hom)
              (ConcreteCategory.hom ((TN.extend ComplexShape.embeddingUpNat).iCycles (1 : ℤ)) wExt) :=
            ConcreteCategory.comp_apply _ _ _
    have h2 : ConcreteCategory.hom ((TN.extend ComplexShape.embeddingUpNat).iCycles (1 : ℤ)) wExt =
        ConcreteCategory.hom (etot.inv.f (1 : ℤ)) (ConcreteCategory.hom (TZ.iCycles (1 : ℤ)) wZ) := by
      have h := HomologicalComplex.cyclesMap_i etot.inv (1 : ℤ)
      calc ConcreteCategory.hom ((TN.extend ComplexShape.embeddingUpNat).iCycles (1 : ℤ)) wExt
          = ConcreteCategory.hom
              (HomologicalComplex.cyclesMap etot.inv (1 : ℤ) ≫
                (TN.extend ComplexShape.embeddingUpNat).iCycles (1 : ℤ)) wZ := by
            rw [ConcreteCategory.comp_apply]
        _ = ConcreteCategory.hom (TZ.iCycles (1 : ℤ) ≫ etot.inv.f (1 : ℤ)) wZ :=
            ConcreteCategory.congr_hom h wZ
        _ = ConcreteCategory.hom (etot.inv.f (1 : ℤ))
              (ConcreteCategory.hom (TZ.iCycles (1 : ℤ)) wZ) :=
            ConcreteCategory.comp_apply _ _ _
    have h3 : ConcreteCategory.hom (etot.inv.f (1 : ℤ))
          (ConcreteCategory.hom (BZ.ιTotal (ComplexShape.up ℤ) (1 : ℤ) (0 : ℤ) (1 : ℤ) (by simp))
            (ConcreteCategory.hom φ10 (ConcreteCategory.hom ((BN.d 0 1).f 0) t))) =
        ConcreteCategory.hom
          ((TN.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := (1 : ℤ)) rfl).inv)
          (ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 1 0 1 (by rfl))
            (ConcreteCategory.hom ((BN.d 0 1).f 0) t)) := by
      have hcomps : etot.hom.f (1 : ℤ) =
          cechToSheafCohomologyComparison_total_extend_hom_f X A U R (1 : ℤ) := rfl
      calc ConcreteCategory.hom (etot.inv.f (1 : ℤ))
            (ConcreteCategory.hom (BZ.ιTotal (ComplexShape.up ℤ) (1 : ℤ) (0 : ℤ) (1 : ℤ) (by simp))
              (ConcreteCategory.hom φ10 (ConcreteCategory.hom ((BN.d 0 1).f 0) t)))
          = ConcreteCategory.hom (etot.inv.f (1 : ℤ))
              (ConcreteCategory.hom (cechToSheafCohomologyComparison_total_extend_hom_f X A U R (1 : ℤ))
                (ConcreteCategory.hom
                  ((TN.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := (1 : ℤ)) rfl).inv)
                  (ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 1 0 1 (by rfl))
                    (ConcreteCategory.hom ((BN.d 0 1).f 0) t)))) := by
            rw [hfwd]
        _ = ConcreteCategory.hom
              ((TN.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := (1 : ℤ)) rfl).inv)
              (ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 1 0 1 (by rfl))
                (ConcreteCategory.hom ((BN.d 0 1).f 0) t)) := by
            rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← hcomps]
            simp [← HomologicalComplex.comp_f]
            exact ConcreteCategory.id_apply _
    calc ConcreteCategory.hom (TN.iCycles 1) xN
        = ConcreteCategory.hom
            ((TN.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := (1 : ℤ)) rfl).hom)
            (ConcreteCategory.hom (etot.inv.f (1 : ℤ))
              (ConcreteCategory.hom (BZ.ιTotal (ComplexShape.up ℤ) (1 : ℤ) (0 : ℤ) (1 : ℤ) (by simp))
                (ConcreteCategory.hom φ10 (ConcreteCategory.hom ((BN.d 0 1).f 0) t)))) := by
          rw [h1, h2, hwi2]
      _ = ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 1 0 1 (by rfl))
            (ConcreteCategory.hom ((BN.d 0 1).f 0) t) := by
          rw [h3]
          exact CategoryTheory.Iso.inv_hom_id_apply _ _
  have hy_i : ConcreteCategory.hom (TN.iCycles 1) yN =
      -ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 0 1 1 (by rfl))
        (ConcreteCategory.hom ((BN.X 0).d 0 1) t) := by
    have h := HomologicalComplex.cyclesMap_i (restrictionAugmentation X A U R.cocomplex) 1
    have hf1 : (restrictionAugmentation X A U R.cocomplex).f 1 =
        (Limits.Pi.lift (fun s : Fin 1 → A =>
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
            AddCommGrpCat.{0}).obj (R.cocomplex.X 1)).map
            (homOfLE (show (∏ᶜ fun j : Fin 1 => U (s j)) ≤ ⊤ from le_top)).op)) ≫
          BN.ιTotal (ComplexShape.up ℕ) 0 1 1 (by rfl) :=
      restrictionAugmentation_f X A U R.cocomplex 1
    calc ConcreteCategory.hom (TN.iCycles 1) yN
        = ConcreteCategory.hom
            (HomologicalComplex.cyclesMap (restrictionAugmentation X A U R.cocomplex) 1 ≫
              TN.iCycles 1) y := by
          rw [ConcreteCategory.comp_apply]
      _ = ConcreteCategory.hom
            (GI.iCycles 1 ≫ (restrictionAugmentation X A U R.cocomplex).f 1) y :=
          ConcreteCategory.congr_hom h y
      _ = ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 0 1 1 (by rfl))
            (ConcreteCategory.hom
              (Limits.Pi.lift (fun s : Fin 1 → A =>
                ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
                  AddCommGrpCat.{0}).obj (R.cocomplex.X 1)).map
                  (homOfLE (show (∏ᶜ fun j : Fin 1 => U (s j)) ≤ ⊤ from le_top)).op))
              (ConcreteCategory.hom (GI.iCycles 1) y)) := by
          calc ConcreteCategory.hom (GI.iCycles 1 ≫ (restrictionAugmentation X A U R.cocomplex).f 1) y
              = ConcreteCategory.hom ((restrictionAugmentation X A U R.cocomplex).f 1)
                  (ConcreteCategory.hom (GI.iCycles 1) y) :=
                ConcreteCategory.comp_apply _ _ _
            _ = ConcreteCategory.hom
                  ((Limits.Pi.lift (fun s : Fin 1 → A =>
                    ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
                      AddCommGrpCat.{0}).obj (R.cocomplex.X 1)).map
                      (homOfLE (show (∏ᶜ fun j : Fin 1 => U (s j)) ≤ ⊤ from le_top)).op)) ≫
                    BN.ιTotal (ComplexShape.up ℕ) 0 1 1 (by rfl))
                  (ConcreteCategory.hom (GI.iCycles 1) y) :=
                ConcreteCategory.congr_hom hf1 _
            _ = ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 0 1 1 (by rfl))
                  (ConcreteCategory.hom
                    (Limits.Pi.lift (fun s : Fin 1 → A =>
                      ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
                        AddCommGrpCat.{0}).obj (R.cocomplex.X 1)).map
                        (homOfLE (show (∏ᶜ fun j : Fin 1 => U (s j)) ≤ ⊤ from le_top)).op))
                    (ConcreteCategory.hom (GI.iCycles 1) y)) :=
                ConcreteCategory.comp_apply _ _ _
      _ = -ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 0 1 1 (by rfl))
            (ConcreteCategory.hom ((BN.X 0).d 0 1) t) := by
          rw [hy', map_neg]
  have hd : ConcreteCategory.hom (TN.d 0 1)
        (ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 0 0 0 (by rfl)) t) =
      ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 1 0 1 (by rfl))
          (ConcreteCategory.hom ((BN.d 0 1).f 0) t) +
        ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 0 1 1 (by rfl))
          (ConcreteCategory.hom ((BN.X 0).d 0 1) t) := by
    have h := Stacks.HomologicalComplex₂.ιTotal_d_up_ℕ BN 0 0 0 rfl
    calc ConcreteCategory.hom (TN.d 0 1)
          (ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 0 0 0 (by rfl)) t)
        = ConcreteCategory.hom
            (BN.ιTotal (ComplexShape.up ℕ) 0 0 0 (by rfl) ≫ TN.d 0 1) t := by
          rw [ConcreteCategory.comp_apply]
      _ = ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 1 0 1 (by rfl))
            (ConcreteCategory.hom ((BN.d 0 1).f 0) t) +
          ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 0 1 1 (by rfl))
            (ConcreteCategory.hom ((BN.X 0).d 0 1) t) := by
          have h2 := ConcreteCategory.congr_hom h t
          simp at h2
          exact h2
  have hdiff : ConcreteCategory.hom (TN.iCycles 1) xN - ConcreteCategory.hom (TN.iCycles 1) yN =
      ConcreteCategory.hom (TN.d 0 1)
        (ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 0 0 0 (by rfl)) t) := by
    rw [hx_i, hy_i, hd, sub_neg_eq_add]
  have hEq := Stacks.Cohomology.CechOne.homologyπ_eq_of_sub_eq_d xN yN
    (ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 0 0 0 (by rfl)) t) hdiff
  exact hxhom.trans (hEq.trans hyhom.symm)

end HodgeAtoms

end
