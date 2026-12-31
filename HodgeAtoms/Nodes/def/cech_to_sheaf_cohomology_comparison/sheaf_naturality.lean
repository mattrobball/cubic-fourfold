module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
import HodgeConjecture.Definitions.AlgebraicGeometry.Cohomology.GlobalSections
import HodgeConjecture.Definitions.AlgebraicTopology.Sheaf.FlasqueBoundedBelow
import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.total_homology_map_naturality
import HodgeAtoms.Blueprint.Attr

@[expose] public section

open CategoryTheory TopologicalSpace Limits HomologicalComplex

namespace HodgeAtoms

noncomputable section

attribute [local instance] siteCechTotalComplexShape

/-- The Čech functor on abelian sheaves preserves zero morphisms. -/
private theorem cechSheafFunctor_preservesZero
    {X : Type} [TopologicalSpace X] (ι : Type)
    (U : ι → TopologicalSpace.Opens X) :
    (CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
      CategoryTheory.cechComplexFunctor U).PreservesZeroMorphisms := by
  refine ⟨fun F G => ?_⟩
  change (CategoryTheory.cechComplexFunctor U).map
    ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
      (0 : F ⟶ G)) = 0
  apply HomologicalComplex.hom_ext
  intro n
  apply Limits.Pi.hom_ext
  intro t
  simp only [CategoryTheory.cechComplexFunctor,
    CategoryTheory.Limits.FormalCoproduct.cochainComplexFunctor]
  change (Limits.Pi.map (fun i => (0 : _ ⟶ _)) ≫ Limits.Pi.π _ t) = _
  rw [Limits.Pi.map_π]
  simp
  exact zero_comp.symm

attribute [local instance] cechSheafFunctor_preservesZero

/-- Totalize the degreewise Čech cochains of a natural-number-indexed cochain complex of
abelian sheaves, with Čech degree first and total degree `p + q`. -/
private abbrev cechNatTotal (X : TopCat.{0}) (A : Type)
    (U : A → TopologicalSpace.Opens X)
    (I : CochainComplex
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) ℕ) :
    CochainComplex AddCommGrpCat.{0} ℕ :=
  (HomologicalComplex₂.flip
    (((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
      CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
        (A := AddCommGrpCat.{0}) U).mapHomologicalComplex (ComplexShape.up ℕ)).obj I)).total
    (ComplexShape.up ℕ)

private def cechNatTotalMap (X : TopCat.{0}) (A : Type)
    (U : A → TopologicalSpace.Opens X)
    {I J : CochainComplex
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) ℕ}
    (g : I ⟶ J) : cechNatTotal X A U I ⟶ cechNatTotal X A U J :=
  HomologicalComplex₂.total.map
    ((HomologicalComplex₂.flipFunctor AddCommGrpCat.{0} (ComplexShape.up ℕ)
      (ComplexShape.up ℕ)).map
      (((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
        CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
          (A := AddCommGrpCat.{0}) U).mapHomologicalComplex (ComplexShape.up ℕ)).map g))
    (ComplexShape.up ℕ)

private abbrev cechGammaNat (X : TopCat.{0})
    (I : CochainComplex
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) ℕ) :
    CochainComplex AddCommGrpCat.{0} ℕ :=
  ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj I

private abbrev cechGammaNatMap (X : TopCat.{0})
    {I J : CochainComplex
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) ℕ}
    (g : I ⟶ J) : cechGammaNat X I ⟶ cechGammaNat X J :=
  ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).mapHomologicalComplex
    (ComplexShape.up ℕ)).map g

private abbrev cechGammaInt (X : TopCat.{0})
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (R : CategoryTheory.InjectiveResolution F) : CochainComplex AddCommGrpCat.{0} ℤ :=
  TopCat.Sheaf.globalSectionsComplexInt X R.cochainComplex

private abbrev cechGammaIntMap (X : TopCat.{0})
    {F G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    {φ : F ⟶ G} {R : CategoryTheory.InjectiveResolution F}
    {S : CategoryTheory.InjectiveResolution G}
    (f : CategoryTheory.InjectiveResolution.Hom R S φ) :
    cechGammaInt X R ⟶ cechGammaInt X S :=
  ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).mapHomologicalComplex
    (ComplexShape.up ℤ)).map f.hom'

/-- The Čech-side map for an arbitrary indexed family `U` of opens (no covering
hypothesis): inverse extension isomorphism, then the homology map of
`cechResolutionAugmentation A U F R` in degree `(n : ℤ)`, then
`cechToSheafCohomologyComparison_total_homology_iso X A U R n`. -/
private def cechSideMap (X : TopCat.{0}) (A : Type)
    (U : A → TopologicalSpace.Opens X)
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (R : CategoryTheory.InjectiveResolution F) (n : ℕ) :
    ((CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
      (A := AddCommGrpCat.{0}) U).obj
      ((CategoryTheory.sheafToPresheaf
        (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj F)).homology n ⟶
      (cechNatTotal X A U R.cocomplex).homology n :=
  (((CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
      (A := AddCommGrpCat.{0}) U).obj
      ((CategoryTheory.sheafToPresheaf
        (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj F)).extendHomologyIso
      ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).inv ≫
    HomologicalComplex.homologyMap (cechResolutionAugmentation A U F R) (n : ℤ) ≫
    (cechToSheafCohomologyComparison_total_homology_iso X A U R n).hom

private theorem cechSideMap_naturality
    (X : TopCat.{0}) (A : Type) (U : A → TopologicalSpace.Opens X)
    {F G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    {φ : F ⟶ G} (R : CategoryTheory.InjectiveResolution F)
    (S : CategoryTheory.InjectiveResolution G)
    (f : CategoryTheory.InjectiveResolution.Hom R S φ) (n : ℕ) :
    cechSideMap X A U R n ≫
      HomologicalComplex.homologyMap (cechNatTotalMap X A U f.hom) n =
    HomologicalComplex.homologyMap ((CategoryTheory.cechComplexFunctor
      (C := TopologicalSpace.Opens X) (A := AddCommGrpCat.{0}) U).map
      ((CategoryTheory.sheafToPresheaf
        (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map φ)) n ≫
      cechSideMap X A U S n := by
  let C_U :=
    CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
      CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
        (A := AddCommGrpCat.{0}) U ⋙
      ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{0}
  let mapZ := HomologicalComplex₂.total.map
    ((HomologicalComplex₂.flipFunctor AddCommGrpCat.{0}
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)).map
      ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (HomologicalComplex.extendMap f.hom ComplexShape.embeddingUpNat)))
    (ComplexShape.up ℤ)
  have hAug : C_U.map φ ≫ cechResolutionAugmentation A U G S =
      cechResolutionAugmentation A U F R ≫ mapZ := by
    apply HomologicalComplex.hom_ext
    intro k
    cases k with
    | negSucc j =>
        haveI : CochainComplex.IsStrictlyGE (C_U.obj F) 0 := by
          dsimp [C_U]
          infer_instance
        exact (CochainComplex.isZero_of_isStrictlyGE (C_U.obj F) 0 (Int.negSucc j)).eq_of_src _ _
    | ofNat j =>
        simp [cechResolutionAugmentation, C_U, mapZ, f.ι_f_zero_comp_hom_f_zero,
          HomologicalComplex₂.ιTotal_map, HomologicalComplex.extendMap_f,
          HomologicalComplex.extendMap_comp, HomologicalComplex.comp_f,
          Functor.map_comp, Category.assoc]
        let P := CategoryTheory.sheafToPresheaf
          (Opens.grothendieckTopology X) AddCommGrpCat.{0}
        let C := CategoryTheory.cechComplexFunctor
          (C := TopologicalSpace.Opens X) (A := AddCommGrpCat.{0}) U
        have hsingle : φ ≫ S.ι.f 0 =
            ((CochainComplex.single₀
              (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})).map φ).f 0 ≫
                S.ι.f 0 := by
          simp [CochainComplex.singleFunctor, HomologicalComplex.single_map_f_self,
            HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
        have h01 : φ ≫ S.ι.f 0 = R.ι.f 0 ≫ f.hom.f 0 :=
          hsingle.trans f.ι_f_zero_comp_hom_f_zero.symm
        have h0 : (C.map (P.map φ)).f j ≫ (C.map (P.map (S.ι.f 0))).f j =
            (C.map (P.map (R.ι.f 0))).f j ≫ (C.map (P.map (f.hom.f 0))).f j := by
          simpa only [Functor.map_comp, HomologicalComplex.comp_f] using
            congrArg (fun q => (C.map (P.map q)).f j) h01
        have hφ : P.map φ = φ.hom := rfl
        have hS : P.map (S.ι.f 0) = (S.ι.f 0).hom := rfl
        have hR : P.map (R.ι.f 0) = (R.ι.f 0).hom := rfl
        have hf : P.map (f.hom.f 0) = (f.hom.f 0).hom := rfl
        rw [hφ, hS, hR, hf] at h0
        simp only [C] at h0
        rw [← Category.assoc, h0]
        simp [Category.assoc]
  have hAugH := congrArg (fun g => HomologicalComplex.homologyMap g (n : ℤ)) hAug
  simp only [HomologicalComplex.homologyMap_comp] at hAugH
  have hExtInv : (((CategoryTheory.cechComplexFunctor
        (C := TopologicalSpace.Opens X) (A := AddCommGrpCat.{0}) U).obj
        ((CategoryTheory.sheafToPresheaf
          (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj F)).extendHomologyIso
        ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).inv ≫
      HomologicalComplex.homologyMap (C_U.map φ) (n : ℤ) =
    HomologicalComplex.homologyMap ((CategoryTheory.cechComplexFunctor
        (C := TopologicalSpace.Opens X) (A := AddCommGrpCat.{0}) U).map
        ((CategoryTheory.sheafToPresheaf
          (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map φ)) n ≫
      (((CategoryTheory.cechComplexFunctor
        (C := TopologicalSpace.Opens X) (A := AddCommGrpCat.{0}) U).obj
        ((CategoryTheory.sheafToPresheaf
          (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj G)).extendHomologyIso
        ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc,
      ← HomologicalComplex.extendHomologyIso_hom_naturality
        ((CategoryTheory.cechComplexFunctor
          (C := TopologicalSpace.Opens X) (A := AddCommGrpCat.{0}) U).map
          ((CategoryTheory.sheafToPresheaf
            (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map φ))
        ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  have hTot : (cechToSheafCohomologyComparison_total_homology_iso X A U R n).hom ≫
        HomologicalComplex.homologyMap (cechNatTotalMap X A U f.hom) n =
      HomologicalComplex.homologyMap mapZ (n : ℤ) ≫
        (cechToSheafCohomologyComparison_total_homology_iso X A U S n).hom := by
    simpa [cechNatTotalMap, mapZ, C_U] using
      cechToSheafCohomologyComparison_total_homology_iso_naturality X A U R S f n
  have hFinal :
      ((((CategoryTheory.cechComplexFunctor
        (C := TopologicalSpace.Opens X) (A := AddCommGrpCat.{0}) U).obj
        ((CategoryTheory.sheafToPresheaf
          (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj F)).extendHomologyIso
        ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).inv ≫
        HomologicalComplex.homologyMap (cechResolutionAugmentation A U F R) (n : ℤ) ≫
        (cechToSheafCohomologyComparison_total_homology_iso X A U R n).hom) ≫
        HomologicalComplex.homologyMap (cechNatTotalMap X A U f.hom) n =
      HomologicalComplex.homologyMap ((CategoryTheory.cechComplexFunctor
        (C := TopologicalSpace.Opens X) (A := AddCommGrpCat.{0}) U).map
        ((CategoryTheory.sheafToPresheaf
          (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map φ)) n ≫
        ((((CategoryTheory.cechComplexFunctor
          (C := TopologicalSpace.Opens X) (A := AddCommGrpCat.{0}) U).obj
          ((CategoryTheory.sheafToPresheaf
            (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj G)).extendHomologyIso
          ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).inv ≫
          HomologicalComplex.homologyMap (cechResolutionAugmentation A U G S) (n : ℤ) ≫
          (cechToSheafCohomologyComparison_total_homology_iso X A U S n).hom) := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) hTot))).trans ?_
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
    refine (congrArg (_ ≫ ·) (congrArg (· ≫ _) hAugH.symm)).trans ?_
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) hExtInv).trans ?_
    exact Category.assoc _ _ _
  exact hFinal

private theorem restrictionAugmentation_naturality
    (X : TopCat.{0}) (A : Type) (U : A → TopologicalSpace.Opens X)
    {I J : CochainComplex
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) ℕ}
    (g : I ⟶ J) :
    restrictionAugmentation X A U I ≫ cechNatTotalMap X A U g =
      cechGammaNatMap X g ≫ restrictionAugmentation X A U J := by
  apply HomologicalComplex.hom_ext
  intro n
  let P := CategoryTheory.sheafToPresheaf
    (Opens.grothendieckTopology X) AddCommGrpCat.{0}
  let C := CategoryTheory.cechComplexFunctor
    (C := TopologicalSpace.Opens X) (A := AddCommGrpCat.{0}) U
  let K₀I : HomologicalComplex₂ AddCommGrpCat.{0}
      (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
    ((P ⋙ C).mapHomologicalComplex (ComplexShape.up ℕ)).obj I
  let K₀J : HomologicalComplex₂ AddCommGrpCat.{0}
      (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
    ((P ⋙ C).mapHomologicalComplex (ComplexShape.up ℕ)).obj J
  let K_I := (HomologicalComplex₂.flipFunctor AddCommGrpCat.{0}
    (ComplexShape.up ℕ) (ComplexShape.up ℕ)).obj K₀I
  let K_J := (HomologicalComplex₂.flipFunctor AddCommGrpCat.{0}
    (ComplexShape.up ℕ) (ComplexShape.up ℕ)).obj K₀J
  let φ := (HomologicalComplex₂.flipFunctor AddCommGrpCat.{0}
      (ComplexShape.up ℕ) (ComplexShape.up ℕ)).map
    (((P ⋙ C).mapHomologicalComplex (ComplexShape.up ℕ)).map g)
  let Γ := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
  let γ := (Γ.mapHomologicalComplex (ComplexShape.up ℕ)).map g
  let rI : ∀ q, ((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).X q ⟶
      (K_I.X 0).X q := fun q =>
    Limits.Pi.lift fun t : Fin 1 → A =>
      (P.obj (I.X q)).map
        (homOfLE (show (∏ᶜ fun j : Fin 1 => U (t j)) ≤ ⊤ from le_top)).op
  let rJ : ∀ q, ((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj J).X q ⟶
      (K_J.X 0).X q := fun q =>
    Limits.Pi.lift fun t : Fin 1 → A =>
      (P.obj (J.X q)).map
        (homOfLE (show (∏ᶜ fun j : Fin 1 => U (t j)) ≤ ⊤ from le_top)).op
  have hcomp : rI n ≫ (φ.f 0).f n = γ.f n ≫ rJ n := by
    apply Limits.Pi.hom_ext
    intro t
    change
      (Limits.Pi.lift fun t' : Fin 1 → A =>
        (P.obj (I.X n)).map
          (homOfLE (show (∏ᶜ fun j : Fin 1 => U (t' j)) ≤ ⊤ from le_top)).op) ≫
        Limits.Pi.map (fun t' : Fin 1 → A =>
          (P.map (g.f n)).app (Opposite.op (∏ᶜ fun j : Fin 1 => U (t' j)))) ≫
        Limits.Pi.π _ t =
      (P.map (g.f n)).app (Opposite.op (⊤ : TopologicalSpace.Opens X)) ≫
        (Limits.Pi.lift fun t' : Fin 1 → A =>
          (P.obj (J.X n)).map
            (homOfLE (show (∏ᶜ fun j : Fin 1 => U (t' j)) ≤ ⊤ from le_top)).op) ≫
        Limits.Pi.π _ t
    erw [Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc,
      Limits.Pi.lift_comp_π]
    exact (P.map (g.f n)).naturality _
  change rI n ≫ K_I.ιTotal (ComplexShape.up ℕ) 0 n n (Nat.zero_add n) ≫
      (HomologicalComplex₂.total.map φ (ComplexShape.up ℕ)).f n =
    γ.f n ≫ rJ n ≫ K_J.ιTotal (ComplexShape.up ℕ) 0 n n (Nat.zero_add n)
  calc
    rI n ≫ K_I.ιTotal (ComplexShape.up ℕ) 0 n n (Nat.zero_add n) ≫
        (HomologicalComplex₂.total.map φ (ComplexShape.up ℕ)).f n =
      (rI n ≫ (φ.f 0).f n) ≫
        K_J.ιTotal (ComplexShape.up ℕ) 0 n n (Nat.zero_add n) := by
      rw [HomologicalComplex₂.ιTotal_map, ← Category.assoc]
    _ = (γ.f n ≫ rJ n) ≫
        K_J.ιTotal (ComplexShape.up ℕ) 0 n n (Nat.zero_add n) := by
      rw [hcomp]
    _ = γ.f n ≫ rJ n ≫
        K_J.ιTotal (ComplexShape.up ℕ) 0 n n (Nat.zero_add n) := by
      rw [Category.assoc]

private theorem globalSections_homology_iso_naturality
    (X : TopCat.{0})
    {F G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    {φ : F ⟶ G} (R : CategoryTheory.InjectiveResolution F)
    (S : CategoryTheory.InjectiveResolution G)
    (f : CategoryTheory.InjectiveResolution.Hom R S φ) (n : ℕ) :
    (cechToSheafCohomologyComparison_globalSections_homology_iso X R n).hom ≫
      HomologicalComplex.homologyMap (cechGammaIntMap X f) (n : ℤ) =
    HomologicalComplex.homologyMap (cechGammaNatMap X f.hom) n ≫
      (cechToSheafCohomologyComparison_globalSections_homology_iso X S n).hom := by
  let Γ := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
  let ΓN := Γ.mapHomologicalComplex (ComplexShape.up ℕ)
  let ΓZ := Γ.mapHomologicalComplex (ComplexShape.up ℤ)
  let gN := ΓN.map f.hom
  let gZ_ext := ΓZ.map (HomologicalComplex.extendMap f.hom ComplexShape.embeddingUpNat)
  have hhom' : f.hom' = HomologicalComplex.extendMap f.hom ComplexShape.embeddingUpNat := by
    apply HomologicalComplex.hom_ext
    intro z
    cases z with
    | negSucc k =>
        exact (CochainComplex.isZero_of_isStrictlyGE R.cochainComplex 0 (Int.negSucc k)).eq_of_src _ _
    | ofNat k =>
        rw [f.hom'_f (Int.ofNat k) k (by simp),
          HomologicalComplex.extendMap_f f.hom ComplexShape.embeddingUpNat (i := k)
            (i' := Int.ofNat k) (by simp)]
        rfl
  have he_canon :
      (HomologicalComplex.mapExtendCanonicalIso Γ R.cocomplex ComplexShape.embeddingUpNat).inv ≫
        gZ_ext =
      HomologicalComplex.extendMap gN ComplexShape.embeddingUpNat ≫
        (HomologicalComplex.mapExtendCanonicalIso Γ S.cocomplex ComplexShape.embeddingUpNat).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact HomologicalComplex.mapExtendCanonicalIso_naturality Γ R.cocomplex
      ComplexShape.embeddingUpNat f.hom
  have hH_canon :
      HomologicalComplex.homologyMap
        (HomologicalComplex.mapExtendCanonicalIso Γ R.cocomplex ComplexShape.embeddingUpNat).inv
        (n : ℤ) ≫
        HomologicalComplex.homologyMap gZ_ext (n : ℤ) =
      HomologicalComplex.homologyMap
        (HomologicalComplex.extendMap gN ComplexShape.embeddingUpNat) (n : ℤ) ≫
        HomologicalComplex.homologyMap
          (HomologicalComplex.mapExtendCanonicalIso Γ S.cocomplex ComplexShape.embeddingUpNat).inv
          (n : ℤ) := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, he_canon]
  have hExtInv :
      ((ΓN.obj R.cocomplex).extendHomologyIso ComplexShape.embeddingUpNat
          (j := n) (j' := (n : ℤ)) rfl).inv ≫
        HomologicalComplex.homologyMap
          (HomologicalComplex.extendMap gN ComplexShape.embeddingUpNat) (n : ℤ) =
      HomologicalComplex.homologyMap gN n ≫
        ((ΓN.obj S.cocomplex).extendHomologyIso ComplexShape.embeddingUpNat
          (j := n) (j' := (n : ℤ)) rfl).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc,
      ← HomologicalComplex.extendHomologyIso_hom_naturality gN ComplexShape.embeddingUpNat
        (j := n) (j' := (n : ℤ)) rfl,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hFinal_ext :
      (((ΓN.obj R.cocomplex).extendHomologyIso ComplexShape.embeddingUpNat
          (j := n) (j' := (n : ℤ)) rfl).inv ≫
        HomologicalComplex.homologyMap
          (HomologicalComplex.mapExtendCanonicalIso Γ R.cocomplex ComplexShape.embeddingUpNat).inv
          (n : ℤ)) ≫
        HomologicalComplex.homologyMap gZ_ext (n : ℤ) =
      HomologicalComplex.homologyMap gN n ≫
        (((ΓN.obj S.cocomplex).extendHomologyIso ComplexShape.embeddingUpNat
          (j := n) (j' := (n : ℤ)) rfl).inv ≫
          HomologicalComplex.homologyMap
            (HomologicalComplex.mapExtendCanonicalIso Γ S.cocomplex ComplexShape.embeddingUpNat).inv
            (n : ℤ)) := by
    rw [Category.assoc, hH_canon, ← Category.assoc, hExtInv, Category.assoc]
  have hgZ : cechGammaIntMap X f = gZ_ext := congrArg ΓZ.map hhom'
  exact (congrArg (fun m =>
    (cechToSheafCohomologyComparison_globalSections_homology_iso X R n).hom ≫
      HomologicalComplex.homologyMap m (n : ℤ)) hgZ).trans hFinal_ext

end

/-- For every topological space `X`, every family `U` of opens covering `X`, every morphism
`φ : F ⟶ G` of sheaves of abelian groups on `X`, and every `n`, the Čech-to-sheaf cohomology
comparison commutes with the maps induced by `φ` on degree-`n` Čech cohomology and on degree-`n`
sheaf cohomology. -/
@[blueprint "def.cech_to_sheaf_cohomology_comparison.sheaf_naturality"]
theorem cechToSheafCohomologyComparison_sheaf_naturality
    (X : TopCat.{0}) (A : Type) (U : A → TopologicalSpace.Opens X)
    (hU : TopologicalSpace.IsOpenCover U)
    {F G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (φ : F ⟶ G) (n : ℕ)
    (x : ((CategoryTheory.cechComplexFunctor
      (C := TopologicalSpace.Opens X) (A := AddCommGrpCat.{0}) U).obj
      ((CategoryTheory.sheafToPresheaf
        (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj F)).homology n) :
    CategoryTheory.Sheaf.H.map φ n (cechToSheafCohomologyComparison X A U hU F n x) =
      cechToSheafCohomologyComparison X A U hU G n
        ((HomologicalComplex.homologyMap ((CategoryTheory.cechComplexFunctor
          (C := TopologicalSpace.Opens X) (A := AddCommGrpCat.{0}) U).map
          ((CategoryTheory.sheafToPresheaf
            (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map φ)) n).hom x) := by
  let R := CategoryTheory.injectiveResolution F
  let S := CategoryTheory.injectiveResolution G
  let f : CategoryTheory.InjectiveResolution.Hom R S φ :=
    { hom := CategoryTheory.InjectiveResolution.desc φ S R
      ι_f_zero_comp_hom_f_zero := by
        simpa using congrArg (fun t => t.f 0)
          (CategoryTheory.InjectiveResolution.desc_commutes φ S R) }
  have hCechSide := HodgeAtoms.cechSideMap_naturality X A U R S f n
  let aR : cechGammaNat X R.cocomplex ⟶ cechNatTotal X A U R.cocomplex :=
    restrictionAugmentation X A U R.cocomplex
  let aS : cechGammaNat X S.cocomplex ⟶ cechNatTotal X A U S.cocomplex :=
    restrictionAugmentation X A U S.cocomplex
  have hRestriction : aR ≫ cechNatTotalMap X A U f.hom = cechGammaNatMap X f.hom ≫ aS :=
    restrictionAugmentation_naturality X A U f.hom
  have hGlobalSections := HodgeAtoms.globalSections_homology_iso_naturality X R S f n
  have spec := Classical.choose_spec (mathlib_sheaf_h_derived_sections
    (Opens.grothendieckTopology X) CategoryTheory.Limits.isTerminalTop)
  have hnat := spec.2.1 F G φ R S f n
  set κ := Classical.choose (mathlib_sheaf_h_derived_sections
    (Opens.grothendieckTopology X) CategoryTheory.Limits.isTerminalTop) with hκ
  haveI hIsoR : IsIso (HomologicalComplex.homologyMap aR n) :=
    restrictionAugmentationQuasiIsomorphism X A U hU F R n
  haveI hIsoS : IsIso (HomologicalComplex.homologyMap aS n) :=
    restrictionAugmentationQuasiIsomorphism X A U hU G S n
  have hsec := congrArg (fun t => HomologicalComplex.homologyMap t n) hRestriction
  simp only [HomologicalComplex.homologyMap_comp] at hsec
  have hinv : inv (HomologicalComplex.homologyMap aR n) ≫
        HomologicalComplex.homologyMap (HodgeAtoms.cechGammaNatMap X f.hom) n =
      HomologicalComplex.homologyMap (HodgeAtoms.cechNatTotalMap X A U f.hom) n ≫
        inv (HomologicalComplex.homologyMap aS n) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, hsec, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  have hmain :
      (HodgeAtoms.cechSideMap X A U R n ≫
          inv (HomologicalComplex.homologyMap aR n) ≫
          (cechToSheafCohomologyComparison_globalSections_homology_iso X R n).hom) ≫
          HomologicalComplex.homologyMap (HodgeAtoms.cechGammaIntMap X f) (n : ℤ) =
        HomologicalComplex.homologyMap ((CategoryTheory.cechComplexFunctor
          (C := TopologicalSpace.Opens X) (A := AddCommGrpCat.{0}) U).map
          ((CategoryTheory.sheafToPresheaf
            (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map φ)) n ≫
          HodgeAtoms.cechSideMap X A U S n ≫
          inv (HomologicalComplex.homologyMap aS n) ≫
          (cechToSheafCohomologyComparison_globalSections_homology_iso X S n).hom := by
    simp only [Category.assoc]
    rw [hGlobalSections, reassoc_of% hinv, reassoc_of% hCechSide]
  apply (κ G S n).injective
  let z := ((HodgeAtoms.cechSideMap X A U R n ≫ inv (HomologicalComplex.homologyMap aR n) ≫
    (cechToSheafCohomologyComparison_globalSections_homology_iso X R n).hom).hom x)
  have hL := hnat ((κ F R n).symm z)
  refine hL.symm.trans ?_
  have hκMap := congrArg
    (fun y => (HomologicalComplex.homologyMap (HodgeAtoms.cechGammaIntMap X f) (n : ℤ)).hom y)
    ((κ F R n).apply_symm_apply z)
  have hx := congrArg (fun t => t.hom x) hmain
  refine hκMap.trans ?_
  refine hx.trans ?_
  exact ((κ G S n).apply_symm_apply _).symm

end HodgeAtoms

end
