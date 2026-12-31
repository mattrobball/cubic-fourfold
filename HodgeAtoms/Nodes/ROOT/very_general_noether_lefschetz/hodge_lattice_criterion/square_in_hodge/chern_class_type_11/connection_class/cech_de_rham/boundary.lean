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

/-- The three cochain identities in bidegrees (0,2), (1,1), (2,0) give
the same class under the two augmentations. -/
theorem cechDeRham_boundaryComparison
    (X : TopCat.{0}) (A : Type) (U : A → Opens X)
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (R : InjectiveResolution F) :
    let C := cechComplexFunctor (A := AddCommGrpCat.{0}) U
    let G := ((sheafSections (Opens.grothendieckTopology X)
      AddCommGrpCat.{0}).obj (op ⊤)).mapHomologicalComplex (ComplexShape.up ℕ)
    ∀ (z : (C.obj F.obj).cycles 2) (y : (G.obj R.cocomplex).cycles 2)
      (a : (C.obj (R.cocomplex.X 1).obj).X 0)
      (b : (C.obj (R.cocomplex.X 0).obj).X 1),
    (C.obj (R.cocomplex.X 0).obj).d 1 2 b =
      -(C.map R.ι₀.hom).f 2 ((C.obj F.obj).iCycles 2 z) →
    (C.obj (R.cocomplex.X 1).obj).d 0 1 a =
      (C.map (R.cocomplex.d 0 1).hom).f 1 b →
    Pi.lift (fun s : Fin 1 → A => (R.cocomplex.X 2).obj.map
      (homOfLE (show (∏ᶜ U ∘ s) ≤ ⊤ from le_top)).op)
        ((G.obj R.cocomplex).iCycles 2 y) =
      (C.map (R.cocomplex.d 1 2).hom).f 0 a →
    homologyMap (restrictionAugmentation X A U R.cocomplex) 2
      ((G.obj R.cocomplex).homologyπ 2 y) =
    (cechToSheafCohomologyComparison_total_homology_iso X A U R 2).hom
      (homologyMap (cechResolutionAugmentation A U F R) (2 : ℤ)
        (((C.obj F.obj).extendHomologyIso ComplexShape.embeddingUpNat
          (j := 2) (j' := (2 : ℤ)) rfl).inv ((C.obj F.obj).homologyπ 2 z))) := by
  intro C G z y a u hu hm hy
  let : TotalComplexShape (ComplexShape.up ℕ) (ComplexShape.up ℕ)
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
  let : (CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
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
  let : CU.PreservesZeroMorphisms := cechResolutionAugmentation_preservesZeroMorphisms A U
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
  let v : (BN.X 2).X 0 := (C.map R.ι₀.hom).f 2 (CF.iCycles 2 z)
  have hu' : (BN.d 1 2).f 0 u = -v := hu
  have hm' : (BN.d 0 1).f 1 a = (BN.X 1).d 0 1 u := hm
  have hy' : ConcreteCategory.hom
        (Limits.Pi.lift (fun s : Fin 1 → A =>
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
            AddCommGrpCat.{0}).obj (R.cocomplex.X 2)).map
            (homOfLE (show (∏ᶜ fun j : Fin 1 => U (s j)) ≤ ⊤ from le_top)).op))
        (ConcreteCategory.hom (GI.iCycles 2) y) =
      ConcreteCategory.hom ((BN.X 0).d 1 2) a := hy
  let b := cechResolutionAugmentation A U F R
  have htotcomm := cechToSheafCohomologyComparison_total_extend_hom_comm_and_isIso X A U R
  let etot : TN.extend ComplexShape.embeddingUpNat ≅ TZ :=
    HomologicalComplex.Hom.isoOfComponents
      (fun k => @asIso _ _ _ _ (cechToSheafCohomologyComparison_total_extend_hom_f X A U R k)
        (htotcomm.2 k))
      (fun i j hij => htotcomm.1 i j hij)
  let zext : CategoryTheory.ToType ((CF.extend ComplexShape.embeddingUpNat).cycles (2 : ℤ)) :=
    ConcreteCategory.hom
      ((CF.extendCyclesIso ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).inv) z
  let wZ : CategoryTheory.ToType (TZ.cycles (2 : ℤ)) :=
    ConcreteCategory.hom (HomologicalComplex.cyclesMap b (2 : ℤ)) zext
  let wExt : CategoryTheory.ToType ((TN.extend ComplexShape.embeddingUpNat).cycles (2 : ℤ)) :=
    ConcreteCategory.hom (HomologicalComplex.cyclesMap etot.inv (2 : ℤ)) wZ
  let xN : CategoryTheory.ToType (TN.cycles 2) :=
    ConcreteCategory.hom
      ((TN.extendCyclesIso ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).hom) wExt
  let yN : CategoryTheory.ToType (TN.cycles 2) :=
    ConcreteCategory.hom (HomologicalComplex.cyclesMap (restrictionAugmentation X A U R.cocomplex) 2) y
  have hzi : ConcreteCategory.hom ((CF.extend ComplexShape.embeddingUpNat).iCycles (2 : ℤ)) zext =
      ConcreteCategory.hom
        ((CF.extendXIso ComplexShape.embeddingUpNat (i := 2) (i' := (2 : ℤ)) rfl).inv)
        (ConcreteCategory.hom (CF.iCycles 2) z) := by
    have h := HomologicalComplex.extendCyclesIso_inv_iCycles CF
      ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl
    calc ConcreteCategory.hom ((CF.extend ComplexShape.embeddingUpNat).iCycles (2 : ℤ)) zext
        = ConcreteCategory.hom
            ((CF.extendCyclesIso ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).inv ≫
              (CF.extend ComplexShape.embeddingUpNat).iCycles (2 : ℤ)) z := by
          rw [ConcreteCategory.comp_apply]
      _ = ConcreteCategory.hom
            (CF.iCycles 2 ≫
              (CF.extendXIso ComplexShape.embeddingUpNat (i := 2) (i' := (2 : ℤ)) rfl).inv) z := by
          rw [h]
      _ = ConcreteCategory.hom
            ((CF.extendXIso ComplexShape.embeddingUpNat (i := 2) (i' := (2 : ℤ)) rfl).inv)
            (ConcreteCategory.hom (CF.iCycles 2) z) := by
          rw [ConcreteCategory.comp_apply]
  have hzh : ConcreteCategory.hom
        ((CF.extendHomologyIso ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).inv)
        (ConcreteCategory.hom (CF.homologyπ 2) z) =
      ConcreteCategory.hom ((CF.extend ComplexShape.embeddingUpNat).homologyπ (2 : ℤ)) zext := by
    have h := HomologicalComplex.homologyπ_extendHomologyIso_inv CF
      ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl
    calc ConcreteCategory.hom
          ((CF.extendHomologyIso ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).inv)
          (ConcreteCategory.hom (CF.homologyπ 2) z)
        = ConcreteCategory.hom
            (CF.homologyπ 2 ≫
              (CF.extendHomologyIso ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).inv) z := by
          rw [ConcreteCategory.comp_apply]
      _ = ConcreteCategory.hom
            ((CF.extendCyclesIso ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).inv ≫
              (CF.extend ComplexShape.embeddingUpNat).homologyπ (2 : ℤ)) z := by
          rw [h]
      _ = ConcreteCategory.hom ((CF.extend ComplexShape.embeddingUpNat).homologyπ (2 : ℤ)) zext := by
          rw [ConcreteCategory.comp_apply]
  have hwhom : ConcreteCategory.hom (TZ.homologyπ (2 : ℤ)) wZ =
      ConcreteCategory.hom (HomologicalComplex.homologyMap b (2 : ℤ))
        (ConcreteCategory.hom ((CF.extend ComplexShape.embeddingUpNat).homologyπ (2 : ℤ)) zext) := by
    have h := HomologicalComplex.homologyπ_naturality b (2 : ℤ)
    calc ConcreteCategory.hom (TZ.homologyπ (2 : ℤ)) wZ
        = ConcreteCategory.hom
            (HomologicalComplex.cyclesMap b (2 : ℤ) ≫ TZ.homologyπ (2 : ℤ)) zext := by
          rw [ConcreteCategory.comp_apply]
      _ = ConcreteCategory.hom
            ((CU.obj F).homologyπ (2 : ℤ) ≫ HomologicalComplex.homologyMap b (2 : ℤ)) zext :=
          ConcreteCategory.congr_hom h.symm zext
      _ = ConcreteCategory.hom (HomologicalComplex.homologyMap b (2 : ℤ))
            (ConcreteCategory.hom ((CF.extend ComplexShape.embeddingUpNat).homologyπ (2 : ℤ)) zext) :=
          ConcreteCategory.comp_apply _ _ _
  have hwi : ConcreteCategory.hom (TZ.iCycles (2 : ℤ)) wZ =
      ConcreteCategory.hom (b.f (2 : ℤ))
        (ConcreteCategory.hom ((CF.extend ComplexShape.embeddingUpNat).iCycles (2 : ℤ)) zext) := by
    have h := HomologicalComplex.cyclesMap_i b (2 : ℤ)
    calc ConcreteCategory.hom (TZ.iCycles (2 : ℤ)) wZ
        = ConcreteCategory.hom
            (HomologicalComplex.cyclesMap b (2 : ℤ) ≫ TZ.iCycles (2 : ℤ)) zext := by
          rw [ConcreteCategory.comp_apply]
      _ = ConcreteCategory.hom ((CU.obj F).iCycles (2 : ℤ) ≫ b.f (2 : ℤ)) zext :=
          ConcreteCategory.congr_hom h zext
      _ = ConcreteCategory.hom (b.f (2 : ℤ))
            (ConcreteCategory.hom ((CF.extend ComplexShape.embeddingUpNat).iCycles (2 : ℤ)) zext) :=
          ConcreteCategory.comp_apply _ _ _
  have htotiso : (cechToSheafCohomologyComparison_total_homology_iso X A U R 2).hom =
      HomologicalComplex.homologyMap etot.inv (2 : ℤ) ≫
        (TN.extendHomologyIso ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).hom :=
    cechToSheafCohomologyComparison_total_homology_iso_hom X A U R 2
  have hnat_etot : ConcreteCategory.hom (HomologicalComplex.homologyMap etot.inv (2 : ℤ))
        (ConcreteCategory.hom (TZ.homologyπ (2 : ℤ)) wZ) =
      ConcreteCategory.hom ((TN.extend ComplexShape.embeddingUpNat).homologyπ (2 : ℤ)) wExt := by
    have h := HomologicalComplex.homologyπ_naturality etot.inv (2 : ℤ)
    calc ConcreteCategory.hom (HomologicalComplex.homologyMap etot.inv (2 : ℤ))
          (ConcreteCategory.hom (TZ.homologyπ (2 : ℤ)) wZ)
        = ConcreteCategory.hom
            (TZ.homologyπ (2 : ℤ) ≫ HomologicalComplex.homologyMap etot.inv (2 : ℤ)) wZ := by
          rw [ConcreteCategory.comp_apply]
      _ = ConcreteCategory.hom
            (HomologicalComplex.cyclesMap etot.inv (2 : ℤ) ≫
              (TN.extend ComplexShape.embeddingUpNat).homologyπ (2 : ℤ)) wZ :=
          ConcreteCategory.congr_hom h wZ
      _ = ConcreteCategory.hom ((TN.extend ComplexShape.embeddingUpNat).homologyπ (2 : ℤ)) wExt := by
          rw [ConcreteCategory.comp_apply]
  have hxhom : ConcreteCategory.hom
        ((CF.extendHomologyIso ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).inv ≫
          HomologicalComplex.homologyMap b (2 : ℤ) ≫
            (cechToSheafCohomologyComparison_total_homology_iso X A U R 2).hom)
        (ConcreteCategory.hom (CF.homologyπ 2) z) =
      ConcreteCategory.hom (TN.homologyπ 2) xN := by
    calc ConcreteCategory.hom
          ((CF.extendHomologyIso ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).inv ≫
            HomologicalComplex.homologyMap b (2 : ℤ) ≫
              (cechToSheafCohomologyComparison_total_homology_iso X A U R 2).hom)
          (ConcreteCategory.hom (CF.homologyπ 2) z)
        = ConcreteCategory.hom
            (cechToSheafCohomologyComparison_total_homology_iso X A U R 2).hom
            (ConcreteCategory.hom (HomologicalComplex.homologyMap b (2 : ℤ))
              (ConcreteCategory.hom ((CF.extend ComplexShape.embeddingUpNat).homologyπ (2 : ℤ)) zext)) := by
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hzh]
      _ = ConcreteCategory.hom
            ((TN.extendHomologyIso ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).hom)
            (ConcreteCategory.hom ((TN.extend ComplexShape.embeddingUpNat).homologyπ (2 : ℤ)) wExt) := by
          rw [htotiso, ConcreteCategory.comp_apply, ← hwhom, hnat_etot]
      _ = ConcreteCategory.hom (TN.homologyπ 2) xN := by
          have h := HomologicalComplex.homologyπ_extendHomologyIso_hom TN
            ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl
          calc ConcreteCategory.hom
                ((TN.extendHomologyIso ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).hom)
                (ConcreteCategory.hom ((TN.extend ComplexShape.embeddingUpNat).homologyπ (2 : ℤ)) wExt)
              = ConcreteCategory.hom
                  ((TN.extend ComplexShape.embeddingUpNat).homologyπ (2 : ℤ) ≫
                    (TN.extendHomologyIso ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).hom) wExt := by
                rw [ConcreteCategory.comp_apply]
            _ = ConcreteCategory.hom
                  ((TN.extendCyclesIso ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).hom ≫
                    TN.homologyπ 2) wExt :=
                ConcreteCategory.congr_hom h wExt
            _ = ConcreteCategory.hom (TN.homologyπ 2) xN := by
                rw [ConcreteCategory.comp_apply]
  have hyhom : ConcreteCategory.hom
        (HomologicalComplex.homologyMap (restrictionAugmentation X A U R.cocomplex) 2)
        (ConcreteCategory.hom (GI.homologyπ 2) y) =
      ConcreteCategory.hom (TN.homologyπ 2) yN := by
    have h := HomologicalComplex.homologyπ_naturality (restrictionAugmentation X A U R.cocomplex) 2
    calc ConcreteCategory.hom
          (HomologicalComplex.homologyMap (restrictionAugmentation X A U R.cocomplex) 2)
          (ConcreteCategory.hom (GI.homologyπ 2) y)
        = ConcreteCategory.hom
            (GI.homologyπ 2 ≫
              HomologicalComplex.homologyMap (restrictionAugmentation X A U R.cocomplex) 2) y := by
          rw [ConcreteCategory.comp_apply]
      _ = ConcreteCategory.hom
            (HomologicalComplex.cyclesMap (restrictionAugmentation X A U R.cocomplex) 2 ≫
              TN.homologyπ 2) y :=
          ConcreteCategory.congr_hom h y
      _ = ConcreteCategory.hom (TN.homologyπ 2) yN := by
          rw [ConcreteCategory.comp_apply]
  let φ20 : (BN.X 2).X 0 ⟶ (BZ.X (2 : ℤ)).X (0 : ℤ) :=
    (((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
        CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
          (A := AddCommGrpCat.{0}) U).map (R.cochainComplexXIso (0 : ℤ) 0 rfl).inv).f 2 ≫
      (((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
          CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
            (A := AddCommGrpCat.{0}) U).obj (R.cochainComplex.X (0 : ℤ))).extendXIso
        ComplexShape.embeddingUpNat (i := 2) (i' := (2 : ℤ)) rfl).inv)
  have hwi2 : ConcreteCategory.hom (TZ.iCycles (2 : ℤ)) wZ =
      ConcreteCategory.hom (BZ.ιTotal (ComplexShape.up ℤ) (2 : ℤ) (0 : ℤ) (2 : ℤ) (by simp))
        (ConcreteCategory.hom φ20 v) := by
    have hb20 : (CF.extendXIso ComplexShape.embeddingUpNat (i := 2) (i' := (2 : ℤ)) rfl).inv ≫
          b.f (2 : ℤ) =
        ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
            CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
              (A := AddCommGrpCat.{0}) U).map R.ι₀).f 2 ≫ φ20 ≫
          BZ.ιTotal (ComplexShape.up ℤ) (2 : ℤ) (0 : ℤ) (2 : ℤ) (by simp) := by
      have h1 := cechResolutionAugmentation_f_nat A U F R 2
      have h2 := congrArg (fun φ => (CF.extendXIso ComplexShape.embeddingUpNat
        (i := 2) (i' := (2 : ℤ)) rfl).inv ≫ φ) h1
      have hbdef : b = cechResolutionAugmentation A U F R := rfl
      rw [hbdef]
      refine h2.trans ?_
      have hmap {M N : CochainComplex AddCommGrpCat.{0} ℕ} (f : M ⟶ N) :=
        HomologicalComplex.extendMap_f f ComplexShape.embeddingUpNat
          (i := 2) (i' := (2 : ℤ)) rfl
      simp [CU, BZ, CF, φ20, hmap, HomologicalComplex₂.ιTotal_map,
        HomologicalComplex.extendMap_f, HomologicalComplex.comp_f,
        Functor.map_comp, Category.assoc,
        CategoryTheory.InjectiveResolution.ι_f_zero,
        CategoryTheory.InjectiveResolution.cochainComplexXIso,
        CategoryTheory.InjectiveResolution.cochainComplex]
    calc ConcreteCategory.hom (TZ.iCycles (2 : ℤ)) wZ
        = ConcreteCategory.hom (b.f (2 : ℤ))
            (ConcreteCategory.hom ((CF.extend ComplexShape.embeddingUpNat).iCycles (2 : ℤ)) zext) := hwi
      _ = ConcreteCategory.hom (b.f (2 : ℤ))
            (ConcreteCategory.hom
              ((CF.extendXIso ComplexShape.embeddingUpNat (i := 2) (i' := (2 : ℤ)) rfl).inv)
              (ConcreteCategory.hom (CF.iCycles 2) z)) := by
          rw [hzi]
      _ = ConcreteCategory.hom
            ((CF.extendXIso ComplexShape.embeddingUpNat (i := 2) (i' := (2 : ℤ)) rfl).inv ≫
              b.f (2 : ℤ)) (ConcreteCategory.hom (CF.iCycles 2) z) := by
          rw [ConcreteCategory.comp_apply]
      _ = ConcreteCategory.hom
            (((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
                CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
                  (A := AddCommGrpCat.{0}) U).map R.ι₀).f 2 ≫ φ20 ≫
              BZ.ιTotal (ComplexShape.up ℤ) (2 : ℤ) (0 : ℤ) (2 : ℤ) (by simp))
            (ConcreteCategory.hom (CF.iCycles 2) z) :=
          ConcreteCategory.congr_hom hb20 _
      _ = ConcreteCategory.hom (BZ.ιTotal (ComplexShape.up ℤ) (2 : ℤ) (0 : ℤ) (2 : ℤ) (by simp))
            (ConcreteCategory.hom φ20
              (ConcreteCategory.hom
                (((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
                    CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
                      (A := AddCommGrpCat.{0}) U).map R.ι₀).f 2)
                (ConcreteCategory.hom (CF.iCycles 2) z))) := by
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      _ = ConcreteCategory.hom (BZ.ιTotal (ComplexShape.up ℤ) (2 : ℤ) (0 : ℤ) (2 : ℤ) (by simp))
            (ConcreteCategory.hom φ20 v) := by
          rfl
  have hfwd : ConcreteCategory.hom
        (cechToSheafCohomologyComparison_total_extend_hom_f X A U R (2 : ℤ))
        (ConcreteCategory.hom
          ((TN.extendXIso ComplexShape.embeddingUpNat (i := 2) (i' := (2 : ℤ)) rfl).inv)
          (ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 2 0 2 (by rfl))
            v)) =
      ConcreteCategory.hom (BZ.ιTotal (ComplexShape.up ℤ) (2 : ℤ) (0 : ℤ) (2 : ℤ) (by simp))
        (ConcreteCategory.hom φ20 v) := by
    have hfm : BN.ιTotal (ComplexShape.up ℕ) 2 0 2 (by rfl) ≫
          (TN.extendXIso ComplexShape.embeddingUpNat (i := 2) (i' := (2 : ℤ)) rfl).inv ≫
            cechToSheafCohomologyComparison_total_extend_hom_f X A U R (2 : ℤ) =
        φ20 ≫ BZ.ιTotal (ComplexShape.up ℤ) (2 : ℤ) (0 : ℤ) (2 : ℤ) (by simp) :=
      cechToSheafCohomologyComparison_total_extend_hom_f_iTotal_zero X A U R 2
    calc ConcreteCategory.hom (cechToSheafCohomologyComparison_total_extend_hom_f X A U R (2 : ℤ))
          (ConcreteCategory.hom
            ((TN.extendXIso ComplexShape.embeddingUpNat (i := 2) (i' := (2 : ℤ)) rfl).inv)
            (ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 2 0 2 (by rfl))
              v))
        = ConcreteCategory.hom
            (BN.ιTotal (ComplexShape.up ℕ) 2 0 2 (by rfl) ≫
              (TN.extendXIso ComplexShape.embeddingUpNat (i := 2) (i' := (2 : ℤ)) rfl).inv ≫
                cechToSheafCohomologyComparison_total_extend_hom_f X A U R (2 : ℤ))
            v := by
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      _ = ConcreteCategory.hom
            (φ20 ≫ BZ.ιTotal (ComplexShape.up ℤ) (2 : ℤ) (0 : ℤ) (2 : ℤ) (by simp))
            v :=
          ConcreteCategory.congr_hom hfm _
      _ = ConcreteCategory.hom (BZ.ιTotal (ComplexShape.up ℤ) (2 : ℤ) (0 : ℤ) (2 : ℤ) (by simp))
            (ConcreteCategory.hom φ20 v) :=
          ConcreteCategory.comp_apply _ _ _
  have hx_i : ConcreteCategory.hom (TN.iCycles 2) xN =
      ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 2 0 2 (by rfl))
        v := by
    have h1 : ConcreteCategory.hom (TN.iCycles 2) xN =
        ConcreteCategory.hom
          ((TN.extendXIso ComplexShape.embeddingUpNat (i := 2) (i' := (2 : ℤ)) rfl).hom)
          (ConcreteCategory.hom ((TN.extend ComplexShape.embeddingUpNat).iCycles (2 : ℤ)) wExt) := by
      have h := HomologicalComplex.extendCyclesIso_hom_iCycles TN
        ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl
      calc ConcreteCategory.hom (TN.iCycles 2) xN
          = ConcreteCategory.hom
              ((TN.extendCyclesIso ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).hom ≫
                TN.iCycles 2) wExt := by
            rw [ConcreteCategory.comp_apply]
        _ = ConcreteCategory.hom
              ((TN.extend ComplexShape.embeddingUpNat).iCycles (2 : ℤ) ≫
                (TN.extendXIso ComplexShape.embeddingUpNat (i := 2) (i' := (2 : ℤ)) rfl).hom) wExt :=
            ConcreteCategory.congr_hom h wExt
        _ = ConcreteCategory.hom
              ((TN.extendXIso ComplexShape.embeddingUpNat (i := 2) (i' := (2 : ℤ)) rfl).hom)
              (ConcreteCategory.hom ((TN.extend ComplexShape.embeddingUpNat).iCycles (2 : ℤ)) wExt) :=
            ConcreteCategory.comp_apply _ _ _
    have h2 : ConcreteCategory.hom ((TN.extend ComplexShape.embeddingUpNat).iCycles (2 : ℤ)) wExt =
        ConcreteCategory.hom (etot.inv.f (2 : ℤ)) (ConcreteCategory.hom (TZ.iCycles (2 : ℤ)) wZ) := by
      have h := HomologicalComplex.cyclesMap_i etot.inv (2 : ℤ)
      calc ConcreteCategory.hom ((TN.extend ComplexShape.embeddingUpNat).iCycles (2 : ℤ)) wExt
          = ConcreteCategory.hom
              (HomologicalComplex.cyclesMap etot.inv (2 : ℤ) ≫
                (TN.extend ComplexShape.embeddingUpNat).iCycles (2 : ℤ)) wZ := by
            rw [ConcreteCategory.comp_apply]
        _ = ConcreteCategory.hom (TZ.iCycles (2 : ℤ) ≫ etot.inv.f (2 : ℤ)) wZ :=
            ConcreteCategory.congr_hom h wZ
        _ = ConcreteCategory.hom (etot.inv.f (2 : ℤ))
              (ConcreteCategory.hom (TZ.iCycles (2 : ℤ)) wZ) :=
            ConcreteCategory.comp_apply _ _ _
    have h3 : ConcreteCategory.hom (etot.inv.f (2 : ℤ))
          (ConcreteCategory.hom (BZ.ιTotal (ComplexShape.up ℤ) (2 : ℤ) (0 : ℤ) (2 : ℤ) (by simp))
            (ConcreteCategory.hom φ20 v)) =
        ConcreteCategory.hom
          ((TN.extendXIso ComplexShape.embeddingUpNat (i := 2) (i' := (2 : ℤ)) rfl).inv)
          (ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 2 0 2 (by rfl))
            v) := by
      have hcomps : etot.hom.f (2 : ℤ) =
          cechToSheafCohomologyComparison_total_extend_hom_f X A U R (2 : ℤ) := rfl
      calc ConcreteCategory.hom (etot.inv.f (2 : ℤ))
            (ConcreteCategory.hom (BZ.ιTotal (ComplexShape.up ℤ) (2 : ℤ) (0 : ℤ) (2 : ℤ) (by simp))
              (ConcreteCategory.hom φ20 v))
          = ConcreteCategory.hom (etot.inv.f (2 : ℤ))
              (ConcreteCategory.hom (cechToSheafCohomologyComparison_total_extend_hom_f X A U R (2 : ℤ))
                (ConcreteCategory.hom
                  ((TN.extendXIso ComplexShape.embeddingUpNat (i := 2) (i' := (2 : ℤ)) rfl).inv)
                  (ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 2 0 2 (by rfl))
                    v))) := by
            rw [hfwd]
        _ = ConcreteCategory.hom
              ((TN.extendXIso ComplexShape.embeddingUpNat (i := 2) (i' := (2 : ℤ)) rfl).inv)
              (ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 2 0 2 (by rfl))
                v) := by
            rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← hcomps]
            simp [← HomologicalComplex.comp_f]
            exact ConcreteCategory.id_apply _
    calc ConcreteCategory.hom (TN.iCycles 2) xN
        = ConcreteCategory.hom
            ((TN.extendXIso ComplexShape.embeddingUpNat (i := 2) (i' := (2 : ℤ)) rfl).hom)
            (ConcreteCategory.hom (etot.inv.f (2 : ℤ))
              (ConcreteCategory.hom (BZ.ιTotal (ComplexShape.up ℤ) (2 : ℤ) (0 : ℤ) (2 : ℤ) (by simp))
                (ConcreteCategory.hom φ20 v))) := by
          rw [h1, h2, hwi2]
      _ = ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 2 0 2 (by rfl))
            v := by
          rw [h3]
          exact CategoryTheory.Iso.inv_hom_id_apply _ _
  have hy_i : ConcreteCategory.hom (TN.iCycles 2) yN =
      ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 0 2 2 (by rfl))
        (ConcreteCategory.hom ((BN.X 0).d 1 2) a) := by
    have h := HomologicalComplex.cyclesMap_i (restrictionAugmentation X A U R.cocomplex) 2
    have hf1 : (restrictionAugmentation X A U R.cocomplex).f 2 =
        (Limits.Pi.lift (fun s : Fin 1 → A =>
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
            AddCommGrpCat.{0}).obj (R.cocomplex.X 2)).map
            (homOfLE (show (∏ᶜ fun j : Fin 1 => U (s j)) ≤ ⊤ from le_top)).op)) ≫
          BN.ιTotal (ComplexShape.up ℕ) 0 2 2 (by rfl) :=
      restrictionAugmentation_f X A U R.cocomplex 2
    calc ConcreteCategory.hom (TN.iCycles 2) yN
        = ConcreteCategory.hom
            (HomologicalComplex.cyclesMap (restrictionAugmentation X A U R.cocomplex) 2 ≫
              TN.iCycles 2) y := by
          rw [ConcreteCategory.comp_apply]
      _ = ConcreteCategory.hom
            (GI.iCycles 2 ≫ (restrictionAugmentation X A U R.cocomplex).f 2) y :=
          ConcreteCategory.congr_hom h y
      _ = ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 0 2 2 (by rfl))
            (ConcreteCategory.hom
              (Limits.Pi.lift (fun s : Fin 1 → A =>
                ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
                  AddCommGrpCat.{0}).obj (R.cocomplex.X 2)).map
                  (homOfLE (show (∏ᶜ fun j : Fin 1 => U (s j)) ≤ ⊤ from le_top)).op))
              (ConcreteCategory.hom (GI.iCycles 2) y)) := by
          calc ConcreteCategory.hom (GI.iCycles 2 ≫ (restrictionAugmentation X A U R.cocomplex).f 2) y
              = ConcreteCategory.hom ((restrictionAugmentation X A U R.cocomplex).f 2)
                  (ConcreteCategory.hom (GI.iCycles 2) y) :=
                ConcreteCategory.comp_apply _ _ _
            _ = ConcreteCategory.hom
                  ((Limits.Pi.lift (fun s : Fin 1 → A =>
                    ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
                      AddCommGrpCat.{0}).obj (R.cocomplex.X 2)).map
                      (homOfLE (show (∏ᶜ fun j : Fin 1 => U (s j)) ≤ ⊤ from le_top)).op)) ≫
                    BN.ιTotal (ComplexShape.up ℕ) 0 2 2 (by rfl))
                  (ConcreteCategory.hom (GI.iCycles 2) y) :=
                ConcreteCategory.congr_hom hf1 _
            _ = ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 0 2 2 (by rfl))
                  (ConcreteCategory.hom
                    (Limits.Pi.lift (fun s : Fin 1 → A =>
                      ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
                        AddCommGrpCat.{0}).obj (R.cocomplex.X 2)).map
                        (homOfLE (show (∏ᶜ fun j : Fin 1 => U (s j)) ≤ ⊤ from le_top)).op))
                    (ConcreteCategory.hom (GI.iCycles 2) y)) :=
                ConcreteCategory.comp_apply _ _ _
      _ = ConcreteCategory.hom (BN.ιTotal (ComplexShape.up ℕ) 0 2 2 (by rfl))
            (ConcreteCategory.hom ((BN.X 0).d 1 2) a) := by
          rw [hy']
  let w : TN.X 1 := BN.ιTotal (ComplexShape.up ℕ) 0 1 1 rfl a +
    BN.ιTotal (ComplexShape.up ℕ) 1 0 1 rfl u
  have hd₁ : TN.d 1 2 (BN.ιTotal (ComplexShape.up ℕ) 0 1 1 rfl a) =
      BN.ιTotal (ComplexShape.up ℕ) 1 1 2 rfl ((BN.d 0 1).f 1 a) +
      BN.ιTotal (ComplexShape.up ℕ) 0 2 2 rfl ((BN.X 0).d 1 2 a) := by
    have h := ConcreteCategory.congr_hom (Stacks.HomologicalComplex₂.ιTotal_d_up_ℕ BN 0 1 1 rfl) a
    simp at h
    exact h
  have hd₂ : TN.d 1 2 (BN.ιTotal (ComplexShape.up ℕ) 1 0 1 rfl u) =
      BN.ιTotal (ComplexShape.up ℕ) 2 0 2 rfl ((BN.d 1 2).f 0 u) +
      -(BN.ιTotal (ComplexShape.up ℕ) 1 1 2 rfl ((BN.X 1).d 0 1 u)) := by
    have h := ConcreteCategory.congr_hom (Stacks.HomologicalComplex₂.ιTotal_d_up_ℕ BN 1 0 1 rfl) u
    simp at h
    exact h
  have hdiff : TN.iCycles 2 yN - TN.iCycles 2 xN = TN.d 1 2 w := by
    dsimp only [w]
    rw [hx_i, hy_i, map_add, hd₁, hd₂, hm', hu', map_neg]
    abel
  have hxy : yN - xN = TN.toCycles 1 2 w := by
    apply Stacks.Cohomology.CechOne.cycles_ext
    rw [map_sub, hdiff, ← ConcreteCategory.comp_apply, TN.toCycles_i]
  have heq : TN.homologyπ 2 yN = TN.homologyπ 2 xN := by
    rw [← sub_eq_zero, ← map_sub, hxy, ← ConcreteCategory.comp_apply,
      TN.toCycles_comp_homologyπ]
    exact Stacks.Cohomology.CechOne.hom_zero_apply w
  exact hyhom.trans (heq.trans hxhom.symm)

end HodgeAtoms

end
