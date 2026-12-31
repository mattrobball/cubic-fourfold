module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.child3

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace Limits HomologicalComplex

namespace HodgeAtoms

/-- The canonical degreewise bidegree-summand comparison morphisms from the extended
natural-number-indexed total Čech-resolution complex to the integer-indexed total
Čech-resolution complex commute with the total differentials and are degreewise isomorphisms. -/
@[blueprint "def.cech_to_sheaf_cohomology_comparison.child4"]
theorem cechToSheafCohomologyComparison_total_extend_hom_comm_and_isIso
    (X : TopCat.{0}) (A : Type) (U : A → TopologicalSpace.Opens X)
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (R : CategoryTheory.InjectiveResolution F) :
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
      map_zero F G := by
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
        exact zero_comp.symm }
    let C_U :=
      CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
        CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
          (A := AddCommGrpCat.{0}) U ⋙
        ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{0}
    letI : C_U.PreservesZeroMorphisms :=
      cechResolutionAugmentation_preservesZeroMorphisms A U
    let T_ℕ := (HomologicalComplex₂.flip
      (((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
          CategoryTheory.cechComplexFunctor U).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj R.cocomplex)).total (ComplexShape.up ℕ)
    let T_ℤ := (HomologicalComplex₂.flip
      ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (R.cocomplex.extend ComplexShape.embeddingUpNat))).total (ComplexShape.up ℤ)
    (∀ i j : ℤ, (ComplexShape.up ℤ).Rel i j →
      cechToSheafCohomologyComparison_total_extend_hom_f X A U R i ≫ T_ℤ.d i j =
        (T_ℕ.extend ComplexShape.embeddingUpNat).d i j ≫
          cechToSheafCohomologyComparison_total_extend_hom_f X A U R j) ∧
    (∀ z : ℤ, CategoryTheory.IsIso
      (cechToSheafCohomologyComparison_total_extend_hom_f X A U R z)) := by
  extract_lets C_U T_ℕ T_ℤ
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
  letI : C_U.PreservesZeroMorphisms :=
    cechResolutionAugmentation_preservesZeroMorphisms A U
  let C_ℕ :=
    CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
      CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
        (A := AddCommGrpCat.{0}) U
  have : C_ℕ.PreservesZeroMorphisms := {
    map_zero P Q := by
      change (CategoryTheory.cechComplexFunctor U).map
        ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
          (0 : P ⟶ Q)) = 0
      apply HomologicalComplex.hom_ext
      intro n
      apply Limits.Pi.hom_ext
      intro t
      simp only [CategoryTheory.cechComplexFunctor,
        CategoryTheory.Limits.FormalCoproduct.cochainComplexFunctor]
      change (Limits.Pi.map (fun i => (0 : _ ⟶ _)) ≫ Limits.Pi.π _ t) = _
      rw [Limits.Pi.map_π]
      simp
      exact zero_comp.symm }
  let B_ℕ := HomologicalComplex₂.flip
    ((C_ℕ.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex)
  let B_ℤ := HomologicalComplex₂.flip
    ((C_U.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (R.cocomplex.extend ComplexShape.embeddingUpNat))
  -- The summand comparison isomorphisms.
  let e : ∀ p q : ℕ, (B_ℕ.X p).X q ≅ (B_ℤ.X (p : ℤ)).X (q : ℤ) := fun p q =>
    (HomologicalComplex.eval _ _ p).mapIso
        (C_ℕ.mapIso (R.cochainComplexXIso (q : ℤ) q rfl).symm) ≪≫
      ((C_ℕ.obj (R.cochainComplex.X (q : ℤ))).extendXIso ComplexShape.embeddingUpNat
        (i' := (p : ℤ)) (i := p) rfl).symm
  have hπ : ∀ (p q k : ℕ), ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (ComplexShape.up ℕ) (p, q) = k →
      ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        ((p : ℤ), (q : ℤ)) = (k : ℤ) := by
    intro p q k h
    change p + q = k at h
    change (p : ℤ) + (q : ℤ) = (k : ℤ)
    exact_mod_cast h
  have hf : ∀ k : ℕ, cechToSheafCohomologyComparison_total_extend_hom_f X A U R (k : ℤ) =
      (T_ℕ.extendXIso ComplexShape.embeddingUpNat (i' := (k : ℤ)) (i := k) rfl).hom ≫
        B_ℕ.totalDesc (fun p q hpq => (e p q).hom ≫
          B_ℤ.ιTotal (ComplexShape.up ℤ) (p : ℤ) (q : ℤ) (k : ℤ) (hπ p q k hpq)) := by
    intro k
    rfl
  have summand_zero : ∀ p q : ℤ, p < 0 ∨ q < 0 → IsZero ((B_ℤ.X p).X q) := by
    intro p q h
    rcases h with hp | hq
    · exact HomologicalComplex.isZero_extend_X (C_ℕ.obj _) ComplexShape.embeddingUpNat p
        (fun i hi => by change (i : ℤ) = p at hi; omega)
    · have hS : IsZero ((R.cocomplex.extend ComplexShape.embeddingUpNat).X q) :=
        HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat q
          (fun i hi => by change (i : ℤ) = q at hi; omega)
      exact Functor.map_isZero (C_U ⋙ HomologicalComplex.eval _ _ p) hS
  have hπ' : ∀ (p q k : ℕ), ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) ((p : ℤ), (q : ℤ)) = (k : ℤ) →
      ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
        (ComplexShape.up ℕ) (p, q) = k := by
    intro p q k h
    change (p : ℤ) + (q : ℤ) = (k : ℤ) at h
    change p + q = k
    omega
  have N1 : ∀ p q : ℕ, (e p q).hom ≫ (B_ℤ.d (p : ℤ) ((p + 1 : ℕ) : ℤ)).f (q : ℤ) =
      (B_ℕ.d p (p + 1)).f q ≫ (e (p + 1) q).hom := by
    intro p q
    have hd := HomologicalComplex.extend_d_eq (C_ℕ.obj (R.cochainComplex.X (q : ℤ)))
      ComplexShape.embeddingUpNat (i := p) (j := p + 1) (i' := (p : ℤ))
      (j' := ((p + 1 : ℕ) : ℤ)) rfl rfl
    have hcomm := (C_ℕ.map (R.cochainComplexXIso (q : ℤ) q rfl).inv).comm p (p + 1)
    change ((C_ℕ.map (R.cochainComplexXIso (q : ℤ) q rfl).inv).f p ≫
        ((C_ℕ.obj (R.cochainComplex.X (q : ℤ))).extendXIso ComplexShape.embeddingUpNat
          (i' := (p : ℤ)) (i := p) rfl).inv) ≫
        ((C_ℕ.obj (R.cochainComplex.X (q : ℤ))).extend ComplexShape.embeddingUpNat).d
          (p : ℤ) ((p + 1 : ℕ) : ℤ) =
      _ ≫ ((C_ℕ.map (R.cochainComplexXIso (q : ℤ) q rfl).inv).f (p + 1) ≫
        ((C_ℕ.obj (R.cochainComplex.X (q : ℤ))).extendXIso ComplexShape.embeddingUpNat
          (i' := ((p + 1 : ℕ) : ℤ)) (i := p + 1) rfl).inv)
    rw [hd]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% hcomm]
    rfl
  have N2 : ∀ p q : ℕ, (e p q).hom ≫ (B_ℤ.X (p : ℤ)).d (q : ℤ) ((q + 1 : ℕ) : ℤ) =
      (B_ℕ.X p).d q (q + 1) ≫ (e p (q + 1)).hom := by
    intro p q
    have hm := HomologicalComplex.extendMap_f
      (C_ℕ.map (R.cochainComplex.d (q : ℤ) ((q + 1 : ℕ) : ℤ))) ComplexShape.embeddingUpNat
      (i := p) (i' := (p : ℤ)) rfl
    have key : (R.cochainComplexXIso (q : ℤ) q rfl).inv ≫
        R.cochainComplex.d (q : ℤ) ((q + 1 : ℕ) : ℤ) =
        R.cocomplex.d q (q + 1) ≫ (R.cochainComplexXIso ((q + 1 : ℕ) : ℤ) (q + 1) rfl).inv := by
      rw [R.cochainComplex_d (q : ℤ) ((q + 1 : ℕ) : ℤ) q (q + 1) rfl rfl]
      simp
    have key' := congrArg (fun φ => (C_ℕ.map φ).f p) key
    simp only [Functor.map_comp, HomologicalComplex.comp_f] at key'
    change ((C_ℕ.map (R.cochainComplexXIso (q : ℤ) q rfl).inv).f p ≫
        ((C_ℕ.obj (R.cochainComplex.X (q : ℤ))).extendXIso ComplexShape.embeddingUpNat
          (i' := (p : ℤ)) (i := p) rfl).inv) ≫
        (HomologicalComplex.extendMap
          (C_ℕ.map (R.cochainComplex.d (q : ℤ) ((q + 1 : ℕ) : ℤ)))
          ComplexShape.embeddingUpNat).f (p : ℤ) =
      (C_ℕ.map (R.cocomplex.d q (q + 1))).f p ≫
        ((C_ℕ.map (R.cochainComplexXIso ((q + 1 : ℕ) : ℤ) (q + 1) rfl).inv).f p ≫
          ((C_ℕ.obj (R.cochainComplex.X ((q + 1 : ℕ) : ℤ))).extendXIso
            ComplexShape.embeddingUpNat (i' := (p : ℤ)) (i := p) rfl).inv)
    rw [hm]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% key']
  have hdℕ : ∀ k k' : ℕ, T_ℕ.d k k' =
      B_ℕ.D₁ (ComplexShape.up ℕ) k k' + B_ℕ.D₂ (ComplexShape.up ℕ) k k' := fun _ _ => rfl
  have hdℤ : ∀ k k' : ℤ, T_ℤ.d k k' =
      B_ℤ.D₁ (ComplexShape.up ℤ) k k' + B_ℤ.D₂ (ComplexShape.up ℤ) k k' := fun _ _ => rfl
  constructor
  · intro i j hij
    by_cases hi : 0 ≤ i
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      obtain rfl : j = ((k + 1 : ℕ) : ℤ) := by
        change (k : ℤ) + 1 = j at hij
        omega
      have hd : (T_ℕ.extend ComplexShape.embeddingUpNat).d (k : ℤ) ((k + 1 : ℕ) : ℤ) =
          (T_ℕ.extendXIso ComplexShape.embeddingUpNat (i' := (k : ℤ)) (i := k) rfl).hom ≫
            T_ℕ.d k (k + 1) ≫
              (T_ℕ.extendXIso ComplexShape.embeddingUpNat (i' := ((k + 1 : ℕ) : ℤ))
                (i := k + 1) rfl).inv :=
        HomologicalComplex.extend_d_eq T_ℕ ComplexShape.embeddingUpNat rfl rfl
      rw [hf k, hf (k + 1), hd]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      congr 1
      apply HomologicalComplex₂.total.hom_ext (K := B_ℕ)
      intro p q hpq
      change p + q = k at hpq
      rw [HomologicalComplex₂.ι_totalDesc_assoc, hdℤ, hdℕ]
      simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
        HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂, HomologicalComplex₂.ι_D₁_assoc,
        HomologicalComplex₂.ι_D₂_assoc]
      rw [HomologicalComplex₂.d₁_eq B_ℕ (ComplexShape.up ℕ) (i₁' := p + 1) rfl q (k + 1)
          (by change p + 1 + q = k + 1; omega),
        HomologicalComplex₂.d₂_eq B_ℕ (ComplexShape.up ℕ) p (i₂' := q + 1) rfl (k + 1)
          (by change p + (q + 1) = k + 1; omega),
        HomologicalComplex₂.d₁_eq B_ℤ (ComplexShape.up ℤ) (i₁' := ((p + 1 : ℕ) : ℤ))
          (by change (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ); push_cast; rfl) (q : ℤ) ((k + 1 : ℕ) : ℤ)
          (hπ (p + 1) q (k + 1) (by change p + 1 + q = k + 1; omega)),
        HomologicalComplex₂.d₂_eq B_ℤ (ComplexShape.up ℤ) (p : ℤ) (i₂' := ((q + 1 : ℕ) : ℤ))
          (by change (q : ℤ) + 1 = ((q + 1 : ℕ) : ℤ); push_cast; rfl) ((k + 1 : ℕ) : ℤ)
          (hπ p (q + 1) (k + 1) (by change p + (q + 1) = k + 1; omega))]
      simp only [Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc,
        HomologicalComplex₂.ι_totalDesc, reassoc_of% N1, reassoc_of% N2]
      have hε₁ : ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          ((p : ℤ), (q : ℤ)) =
          ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) (p, q) :=
        rfl
      have hε₂ : ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          ((p : ℤ), (q : ℤ)) =
          ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) (p, q) := by
        change (ComplexShape.up ℤ).ε (p : ℤ) = (-1 : ℤˣ) ^ p
        rw [ComplexShape.ε_up_ℤ, Int.negOnePow_def, zpow_natCast]
      rw [hε₁, hε₂]
    · exact (CochainComplex.isZero_of_isStrictlyGE
        (T_ℕ.extend ComplexShape.embeddingUpNat) 0 i (by omega)).eq_of_src _ _
  · intro z
    by_cases hz : 0 ≤ z
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
      rw [hf k]
      let g : T_ℤ.X (k : ℤ) ⟶ T_ℕ.X k := B_ℤ.totalDesc (fun p q h => match p, q, h with
        | Int.ofNat p, Int.ofNat q, h =>
            (e p q).inv ≫ B_ℕ.ιTotal (ComplexShape.up ℕ) p q k (hπ' p q k h)
        | Int.ofNat _, Int.negSucc _, _ => 0
        | Int.negSucc _, _, _ => 0)
      have hg : ∀ (p q : ℕ) (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ) ((p : ℤ), (q : ℤ)) = (k : ℤ)),
          B_ℤ.ιTotal (ComplexShape.up ℤ) (p : ℤ) (q : ℤ) (k : ℤ) h ≫ g =
            (e p q).inv ≫ B_ℕ.ιTotal (ComplexShape.up ℕ) p q k (hπ' p q k h) :=
        fun p q h => HomologicalComplex₂.ι_totalDesc B_ℤ _ (p : ℤ) (q : ℤ) h
      have hiso : IsIso (B_ℕ.totalDesc (fun p q hpq => (e p q).hom ≫
          B_ℤ.ιTotal (ComplexShape.up ℤ) (p : ℤ) (q : ℤ) (k : ℤ) (hπ p q k hpq))) := by
        refine ⟨⟨g, ?_, ?_⟩⟩
        · apply HomologicalComplex₂.total.hom_ext (K := B_ℕ)
          intro p q hpq
          rw [HomologicalComplex₂.ι_totalDesc_assoc, Category.assoc, hg, Iso.hom_inv_id_assoc,
            Category.comp_id]
        · apply HomologicalComplex₂.total.hom_ext (K := B_ℤ)
          intro p q hpq
          rw [Category.comp_id]
          rcases p with p | p
          · rcases q with q | q
            · rw [← Category.assoc]
              erw [hg p q hpq]
              rw [Category.assoc, HomologicalComplex₂.ι_totalDesc, Iso.inv_hom_id_assoc]
              rfl
            · exact (summand_zero _ _ (Or.inr (Int.negSucc_lt_zero _))).eq_of_src _ _
          · exact (summand_zero _ _ (Or.inl (Int.negSucc_lt_zero _))).eq_of_src _ _
      infer_instance
    · have hsrc : IsZero ((T_ℕ.extend ComplexShape.embeddingUpNat).X z) :=
        CochainComplex.isZero_of_isStrictlyGE _ 0 z (by omega)
      have htgt : IsZero (T_ℤ.X z) := by
        rw [IsZero.iff_id_eq_zero]
        apply HomologicalComplex₂.total.hom_ext (K := B_ℤ)
        intro p q hpq
        have hpq' : p + q = z := hpq
        exact (summand_zero p q (by omega)).eq_of_src _ _
      rw [hsrc.eq_of_src (cechToSheafCohomologyComparison_total_extend_hom_f X A U R z)
        (IsZero.iso hsrc htgt).hom]
      infer_instance

end HodgeAtoms
