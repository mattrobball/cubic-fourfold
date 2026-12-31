module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_total_augmentations
import HodgeAtoms.Blueprint.Attr

public section

noncomputable section

open CategoryTheory TopologicalSpace Limits HomologicalComplex

namespace HodgeAtoms

attribute [local instance] siteCechTotalComplexShape

private theorem cechSheafFunctor_preservesZero'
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

attribute [local instance] cechSheafFunctor_preservesZero'

/-- The canonical total-complex homology comparison is natural with respect to a morphism of
injective resolutions. -/
@[blueprint "def.cech_to_sheaf_cohomology_comparison.total_homology_map_naturality"]
theorem cechToSheafCohomologyComparison_total_homology_iso_naturality
    (X : TopCat.{0}) (A : Type) (U : A → TopologicalSpace.Opens X)
    {F G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    {φ : F ⟶ G} (R : CategoryTheory.InjectiveResolution F)
    (S : CategoryTheory.InjectiveResolution G)
    (f : CategoryTheory.InjectiveResolution.Hom R S φ) (n : ℕ) :
    let C_U :=
      CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
        CategoryTheory.cechComplexFunctor
          (C := TopologicalSpace.Opens X) (A := AddCommGrpCat.{0}) U ⋙
        ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{0}
    let C_N :=
      CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
        CategoryTheory.cechComplexFunctor
          (C := TopologicalSpace.Opens X) (A := AddCommGrpCat.{0}) U
    let mapN := HomologicalComplex₂.total.map
      ((HomologicalComplex₂.flipFunctor AddCommGrpCat.{0}
        (ComplexShape.up ℕ) (ComplexShape.up ℕ)).map
        ((C_N.mapHomologicalComplex (ComplexShape.up ℕ)).map f.hom))
      (ComplexShape.up ℕ)
    let mapZ := HomologicalComplex₂.total.map
      ((HomologicalComplex₂.flipFunctor AddCommGrpCat.{0}
        (ComplexShape.up ℤ) (ComplexShape.up ℤ)).map
        ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (HomologicalComplex.extendMap f.hom ComplexShape.embeddingUpNat)))
      (ComplexShape.up ℤ)
    (cechToSheafCohomologyComparison_total_homology_iso X A U R n).hom ≫
      HomologicalComplex.homologyMap mapN n =
    HomologicalComplex.homologyMap mapZ (n : ℤ) ≫
      (cechToSheafCohomologyComparison_total_homology_iso X A U S n).hom := by
  intro C_U C_N mapN mapZ
  let : C_U.PreservesZeroMorphisms := cechResolutionAugmentation_preservesZeroMorphisms A U
  let B_NR := (HomologicalComplex₂.flipFunctor AddCommGrpCat.{0} (ComplexShape.up ℕ)
    (ComplexShape.up ℕ)).obj ((C_N.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex)
  let B_NS := (HomologicalComplex₂.flipFunctor AddCommGrpCat.{0} (ComplexShape.up ℕ)
    (ComplexShape.up ℕ)).obj ((C_N.mapHomologicalComplex (ComplexShape.up ℕ)).obj S.cocomplex)
  let B_ZR := (HomologicalComplex₂.flipFunctor AddCommGrpCat.{0} (ComplexShape.up ℤ)
    (ComplexShape.up ℤ)).obj ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (R.cocomplex.extend ComplexShape.embeddingUpNat))
  let B_ZS := (HomologicalComplex₂.flipFunctor AddCommGrpCat.{0} (ComplexShape.up ℤ)
    (ComplexShape.up ℤ)).obj ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (S.cocomplex.extend ComplexShape.embeddingUpNat))
  let T_NR := B_NR.total (ComplexShape.up ℕ)
  let T_NS := B_NS.total (ComplexShape.up ℕ)
  let T_ZR := B_ZR.total (ComplexShape.up ℤ)
  let T_ZS := B_ZS.total (ComplexShape.up ℤ)
  have hR := cechToSheafCohomologyComparison_total_extend_hom_comm_and_isIso X A U R
  have hS := cechToSheafCohomologyComparison_total_extend_hom_comm_and_isIso X A U S
  let e_R : T_NR.extend ComplexShape.embeddingUpNat ≅ T_ZR :=
    HomologicalComplex.Hom.isoOfComponents
      (fun z => @asIso _ _ _ _ (cechToSheafCohomologyComparison_total_extend_hom_f X A U R z) (hR.2 z))
      (fun i j hij => hR.1 i j hij)
  let e_S : T_NS.extend ComplexShape.embeddingUpNat ≅ T_ZS :=
    HomologicalComplex.Hom.isoOfComponents
      (fun z => @asIso _ _ _ _ (cechToSheafCohomologyComparison_total_extend_hom_f X A U S z) (hS.2 z))
      (fun i j hij => hS.1 i j hij)
  have h_comm : e_R.hom ≫ mapZ = HomologicalComplex.extendMap mapN ComplexShape.embeddingUpNat ≫ e_S.hom := by
    apply HomologicalComplex.hom_ext
    intro z
    by_cases hz : 0 ≤ z
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
      have hExt : (HomologicalComplex.extendMap mapN ComplexShape.embeddingUpNat).f (k : ℤ) ≫
          (T_NS.extendXIso ComplexShape.embeddingUpNat (i' := (k : ℤ)) (i := k) rfl).hom =
          (T_NR.extendXIso ComplexShape.embeddingUpNat (i' := (k : ℤ)) (i := k) rfl).hom ≫
            mapN.f k := by
        rw [HomologicalComplex.extendMap_f mapN ComplexShape.embeddingUpNat (i := k) (i' := (k : ℤ)) rfl]
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      change cechToSheafCohomologyComparison_total_extend_hom_f X A U R (k : ℤ) ≫ mapZ.f (k : ℤ) =
        (HomologicalComplex.extendMap mapN ComplexShape.embeddingUpNat).f (k : ℤ) ≫
          cechToSheafCohomologyComparison_total_extend_hom_f X A U S (k : ℤ)
      let eR_pq (p q : ℕ) : (B_NR.X p).X q ≅ (B_ZR.X (p : ℤ)).X (q : ℤ) :=
        (HomologicalComplex.eval _ _ p).mapIso
            (C_N.mapIso (R.cochainComplexXIso (q : ℤ) q rfl).symm) ≪≫
          ((C_N.obj (R.cochainComplex.X (q : ℤ))).extendXIso ComplexShape.embeddingUpNat
            (i' := (p : ℤ)) (i := p) rfl).symm
      let eS_pq (p q : ℕ) : (B_NS.X p).X q ≅ (B_ZS.X (p : ℤ)).X (q : ℤ) :=
        (HomologicalComplex.eval _ _ p).mapIso
            (C_N.mapIso (S.cochainComplexXIso (q : ℤ) q rfl).symm) ≪≫
          ((C_N.obj (S.cochainComplex.X (q : ℤ))).extendXIso ComplexShape.embeddingUpNat
            (i' := (p : ℤ)) (i := p) rfl).symm
      have hπ : ∀ (p q : ℕ), ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
          (ComplexShape.up ℕ) (p, q) = k →
          ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
            ((p : ℤ), (q : ℤ)) = (k : ℤ) := by
        intro p q h; change p + q = k at h; change (p : ℤ) + (q : ℤ) = (k : ℤ); exact_mod_cast h
      change ((T_NR.extendXIso ComplexShape.embeddingUpNat (i' := (k : ℤ)) (i := k) rfl).hom ≫
            B_NR.totalDesc (fun p q hpq => (eR_pq p q).hom ≫
              B_ZR.ιTotal (ComplexShape.up ℤ) (p : ℤ) (q : ℤ) (k : ℤ) (hπ p q hpq))) ≫ mapZ.f (k : ℤ) =
        (HomologicalComplex.extendMap mapN ComplexShape.embeddingUpNat).f (k : ℤ) ≫
          ((T_NS.extendXIso ComplexShape.embeddingUpNat (i' := (k : ℤ)) (i := k) rfl).hom ≫
            B_NS.totalDesc (fun p q hpq => (eS_pq p q).hom ≫
              B_ZS.ιTotal (ComplexShape.up ℤ) (p : ℤ) (q : ℤ) (k : ℤ) (hπ p q hpq)))
      rw [Category.assoc, ← Category.assoc _ (T_NS.extendXIso _ _).hom, hExt, Category.assoc]
      congr 1
      apply HomologicalComplex₂.total.hom_ext (K := B_NR)
      intro p q hpq
      rw [HomologicalComplex₂.ι_totalDesc_assoc, Category.assoc,
        HomologicalComplex₂.ιTotal_map, HomologicalComplex₂.ιTotal_map_assoc,
        HomologicalComplex₂.ι_totalDesc]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      change ((C_N.map (R.cocomplex.extendXIso ComplexShape.embeddingUpNat (i' := (q : ℤ)) (i := q) rfl).inv).f p ≫
          ((C_N.obj ((R.cocomplex.extend ComplexShape.embeddingUpNat).X (q : ℤ))).extendXIso
            ComplexShape.embeddingUpNat (i' := (p : ℤ)) (i := p) rfl).inv) ≫
        (HomologicalComplex.extendMap (C_N.map ((HomologicalComplex.extendMap f.hom
          ComplexShape.embeddingUpNat).f (q : ℤ))) ComplexShape.embeddingUpNat).f (p : ℤ) =
        (C_N.map (f.hom.f q)).f p ≫
          ((C_N.map (S.cocomplex.extendXIso ComplexShape.embeddingUpNat (i' := (q : ℤ)) (i := q) rfl).inv).f p ≫
            ((C_N.obj ((S.cocomplex.extend ComplexShape.embeddingUpNat).X (q : ℤ))).extendXIso
              ComplexShape.embeddingUpNat (i' := (p : ℤ)) (i := p) rfl).inv)
      rw [Category.assoc, HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat
        (i := p) (i' := (p : ℤ)) rfl, Iso.inv_hom_id_assoc, ← Category.assoc, ← Category.assoc]
      congr 1
      have hq : (R.cocomplex.extendXIso ComplexShape.embeddingUpNat (i' := (q : ℤ)) (i := q) rfl).inv ≫
          (HomologicalComplex.extendMap f.hom ComplexShape.embeddingUpNat).f (q : ℤ) =
          f.hom.f q ≫ (S.cocomplex.extendXIso ComplexShape.embeddingUpNat (i' := (q : ℤ)) (i := q) rfl).inv := by
        rw [HomologicalComplex.extendMap_f f.hom ComplexShape.embeddingUpNat (i := q) (i' := (q : ℤ)) rfl,
          Iso.inv_hom_id_assoc]
      have hq' := congrArg (fun m => (C_N.map m).f p) hq
      simpa only [Functor.map_comp, HomologicalComplex.comp_f] using hq'
    · exact (CochainComplex.isZero_of_isStrictlyGE
        (T_NR.extend ComplexShape.embeddingUpNat) 0 z (by omega)).eq_of_src _ _
  have hH_comm : HomologicalComplex.homologyMap e_R.inv (n : ℤ) ≫
      HomologicalComplex.homologyMap
        (HomologicalComplex.extendMap mapN ComplexShape.embeddingUpNat) (n : ℤ) =
      HomologicalComplex.homologyMap mapZ (n : ℤ) ≫
        HomologicalComplex.homologyMap e_S.inv (n : ℤ) := by
    have h1 := congrArg (fun g => HomologicalComplex.homologyMap g (n : ℤ)) h_comm
    simp only [HomologicalComplex.homologyMap_comp] at h1
    have h3 : HomologicalComplex.homologyMap e_R.inv (n : ℤ) ≫
        HomologicalComplex.homologyMap e_R.hom (n : ℤ) = 𝟙 _ := by
      rw [← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id, HomologicalComplex.homologyMap_id]
    have h4 : HomologicalComplex.homologyMap e_S.hom (n : ℤ) ≫
        HomologicalComplex.homologyMap e_S.inv (n : ℤ) = 𝟙 _ := by
      rw [← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id, HomologicalComplex.homologyMap_id]
    calc HomologicalComplex.homologyMap e_R.inv (n : ℤ) ≫
          HomologicalComplex.homologyMap (HomologicalComplex.extendMap mapN ComplexShape.embeddingUpNat) (n : ℤ)
        = HomologicalComplex.homologyMap e_R.inv (n : ℤ) ≫
          (HomologicalComplex.homologyMap (HomologicalComplex.extendMap mapN ComplexShape.embeddingUpNat) (n : ℤ) ≫
            HomologicalComplex.homologyMap e_S.hom (n : ℤ)) ≫
          HomologicalComplex.homologyMap e_S.inv (n : ℤ) := by
            rw [Category.assoc, h4, Category.comp_id]
      _ = (HomologicalComplex.homologyMap e_R.inv (n : ℤ) ≫
            HomologicalComplex.homologyMap e_R.hom (n : ℤ)) ≫
          HomologicalComplex.homologyMap mapZ (n : ℤ) ≫
          HomologicalComplex.homologyMap e_S.inv (n : ℤ) := by
            rw [← h1]; simp only [Category.assoc]
      _ = _ := by rw [h3, Category.id_comp]
  have hFinal :
      (HomologicalComplex.homologyMap e_R.inv (n : ℤ) ≫
        (T_NR.extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom) ≫
        HomologicalComplex.homologyMap mapN n =
      HomologicalComplex.homologyMap mapZ (n : ℤ) ≫
        (HomologicalComplex.homologyMap e_S.inv (n : ℤ) ≫
          (T_NS.extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom) := by
    rw [Category.assoc,
      ← HomologicalComplex.extendHomologyIso_hom_naturality mapN
        ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl,
      ← Category.assoc, hH_comm, Category.assoc]
  exact hFinal

end HodgeAtoms

end
