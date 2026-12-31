module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.scheme_gluing.restrict

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace HodgeAtoms

/-!
# Preimage isomorphisms for scheme gluing: parts of sources over opens, and restriction
of isomorphisms over a smaller open.
-/

/-- The parts of the source of `f` lying over two opens that contain each other are
canonically isomorphic over the target. -/
theorem iso_preimage_of_le_eq {W P : Scheme.{u}} (f : P ⟶ W) {A B : W.Opens}
    (hAB : A ≤ B) (hBA : B ≤ A) :
    ∃ e : (f ⁻¹ᵁ A).toScheme ≅ (f ⁻¹ᵁ B).toScheme,
      e.hom ≫ (f ∣_ B) = (f ∣_ A) ≫ W.homOfLE hAB := by
  refine ⟨⟨P.homOfLE (f.preimage_mono hAB), P.homOfLE (f.preimage_mono hBA), ?_, ?_⟩,
    (morphismRestrict_homOfLE f A B hAB).symm⟩
  · rw [Scheme.homOfLE_homOfLE]; exact Scheme.homOfLE_rfl _ _
  · rw [Scheme.homOfLE_homOfLE]; exact Scheme.homOfLE_rfl _ _

/-- The part of the restriction of `f` to `A` lying over `O` is the part of the source of `f`
lying over `A ⊓ O`. -/
theorem exists_iso_preimage_comp_morphismRestrict {W P : Scheme.{u}} (f : P ⟶ W)
    (A O : W.Opens) :
    ∃ e : (((f ∣_ A) ≫ A.ι) ⁻¹ᵁ O).toScheme ≅ (f ⁻¹ᵁ (A ⊓ O)).toScheme,
      e.hom ≫ (f ∣_ (A ⊓ O)) ≫ (A ⊓ O).ι = ((f ∣_ A) ≫ A.ι) ∣_ O ≫ O.ι := by
  have happly : ∀ x : (f ⁻¹ᵁ A).toScheme, ((f ∣_ A) x).1 = f x.1 :=
    fun x => morphismRestrict_base_coe f A x
  have hr1 : Set.range ((((f ∣_ A) ≫ A.ι) ⁻¹ᵁ O).ι ≫ (f ⁻¹ᵁ A).ι).base ⊆
      Set.range (f ⁻¹ᵁ (A ⊓ O)).ι.base := by
    rintro _ ⟨t, rfl⟩
    refine ⟨⟨t.1.1, ?_⟩, rfl⟩
    show f t.1.1 ∈ A ⊓ O
    refine ⟨t.1.2, ?_⟩
    have ht2 : ((f ∣_ A) t.1).1 ∈ O := t.2
    rwa [happly] at ht2
  have hr2 : Set.range (f ⁻¹ᵁ (A ⊓ O)).ι.base ⊆
      Set.range ((((f ∣_ A) ≫ A.ι) ⁻¹ᵁ O).ι ≫ (f ⁻¹ᵁ A).ι).base := by
    rintro _ ⟨s, rfl⟩
    have hsA : f s.1 ∈ A := s.2.1
    have hsO : f s.1 ∈ O := s.2.2
    refine ⟨⟨⟨s.1, hsA⟩, ?_⟩, rfl⟩
    show ((f ∣_ A) ⟨s.1, hsA⟩).1 ∈ O
    rw [happly ⟨s.1, hsA⟩]
    exact hsO
  refine ⟨⟨IsOpenImmersion.lift (f ⁻¹ᵁ (A ⊓ O)).ι
      ((((f ∣_ A) ≫ A.ι) ⁻¹ᵁ O).ι ≫ (f ⁻¹ᵁ A).ι) hr1,
    IsOpenImmersion.lift ((((f ∣_ A) ≫ A.ι) ⁻¹ᵁ O).ι ≫ (f ⁻¹ᵁ A).ι) (f ⁻¹ᵁ (A ⊓ O)).ι hr2,
    ?_, ?_⟩, ?_⟩
  · apply (cancel_mono ((((f ∣_ A) ≫ A.ι) ⁻¹ᵁ O).ι ≫ (f ⁻¹ᵁ A).ι)).mp
    simp only [Category.assoc, IsOpenImmersion.lift_fac, Category.id_comp]
  · apply (cancel_mono (f ⁻¹ᵁ (A ⊓ O)).ι).mp
    simp only [Category.assoc, IsOpenImmersion.lift_fac, Category.id_comp]
  · rw [morphismRestrict_ι f (A ⊓ O), ← Category.assoc, IsOpenImmersion.lift_fac,
      morphismRestrict_ι ((f ∣_ A) ≫ A.ι) O, morphismRestrict_ι f A, Category.assoc]

/-- An isomorphism over `W` between the parts of two sources lying over `O'` restricts to an
isomorphism between the parts lying over a smaller open `O`. -/
theorem exists_iso_preimage_of_iso_preimage {W P Q : Scheme.{u}} (g : P ⟶ W) (h : Q ⟶ W)
    [IsSeparated g] [IsSeparated h] [IsReduced P] [IsReduced Q] {U : W.Opens}
    (hgU : Mono (g ∣_ U)) (hhU : Mono (h ∣_ U))
    (hgd : Dense ((g ⁻¹ᵁ U : P.Opens) : Set P)) (hhd : Dense ((h ⁻¹ᵁ U : Q.Opens) : Set Q))
    {O O' : W.Opens} (hOO' : O ≤ O')
    (e : (g ⁻¹ᵁ O').toScheme ≅ (h ⁻¹ᵁ O').toScheme) (he : e.hom ≫ (h ∣_ O') = g ∣_ O') :
    ∃ e' : (g ⁻¹ᵁ O).toScheme ≅ (h ⁻¹ᵁ O).toScheme, e'.hom ≫ (h ∣_ O) = g ∣_ O := by
  have happly_g : ∀ x : (g ⁻¹ᵁ O').toScheme, ((g ∣_ O') x).1 = g x.1 :=
    fun x => morphismRestrict_base_coe g O' x
  have happly_h : ∀ x : (h ⁻¹ᵁ O').toScheme, ((h ∣_ O') x).1 = h x.1 :=
    fun x => morphismRestrict_base_coe h O' x
  have he_inv : e.inv ≫ (g ∣_ O') = h ∣_ O' := by
    rw [← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  obtain ⟨βg0, hβg0⟩ := exists_iso_preimage_comp_morphismRestrict g O' O
  obtain ⟨βh0, hβh0⟩ := exists_iso_preimage_comp_morphismRestrict h O' O
  obtain ⟨τg, hτg⟩ := iso_preimage_of_le_eq g inf_le_right (inf_eq_right.mpr hOO').ge
  obtain ⟨τh, hτh⟩ := iso_preimage_of_le_eq h inf_le_right (inf_eq_right.mpr hOO').ge
  have hτg2 : τg.hom ≫ (g ∣_ O) ≫ O.ι = (g ∣_ (O' ⊓ O)) ≫ (O' ⊓ O).ι := by
    rw [← Category.assoc, hτg, Category.assoc, Scheme.homOfLE_ι]
  have hτh2 : τh.hom ≫ (h ∣_ O) ≫ O.ι = (h ∣_ (O' ⊓ O)) ≫ (O' ⊓ O).ι := by
    rw [← Category.assoc, hτh, Category.assoc, Scheme.homOfLE_ι]
  set βg := βg0.trans τg with hβgdef
  set βh := βh0.trans τh with hβhdef
  have hβg : βg.hom ≫ (g ∣_ O) ≫ O.ι =
      (((g ∣_ O') ≫ O'.ι) ⁻¹ᵁ O).ι ≫ ((g ∣_ O') ≫ O'.ι) := by
    have htmp : βg.hom ≫ (g ∣_ O) ≫ O.ι = βg0.hom ≫ (g ∣_ (O' ⊓ O)) ≫ (O' ⊓ O).ι := by
      simp only [hβgdef, Iso.trans_hom, Category.assoc, hτg2]
    rw [htmp, hβg0, morphismRestrict_ι ((g ∣_ O') ≫ O'.ι) O]
  have hβh : βh.hom ≫ (h ∣_ O) ≫ O.ι =
      (((h ∣_ O') ≫ O'.ι) ⁻¹ᵁ O).ι ≫ ((h ∣_ O') ≫ O'.ι) := by
    have htmp : βh.hom ≫ (h ∣_ O) ≫ O.ι = βh0.hom ≫ (h ∣_ (O' ⊓ O)) ≫ (O' ⊓ O).ι := by
      simp only [hβhdef, Iso.trans_hom, Category.assoc, hτh2]
    rw [htmp, hβh0, morphismRestrict_ι ((h ∣_ O') ≫ O'.ι) O]
  have hle_hom : (((g ∣_ O') ≫ O'.ι) ⁻¹ᵁ O) ≤ e.hom ⁻¹ᵁ (((h ∣_ O') ≫ O'.ι) ⁻¹ᵁ O) := by
    intro t ht
    have htO : g t.1 ∈ O := by
      have ht2 : ((g ∣_ O') t).1 ∈ O := ht
      rwa [happly_g] at ht2
    show ((h ∣_ O') (e.hom t)).1 ∈ O
    rw [happly_h]
    have h2 : h (e.hom t).1 = g t.1 := by
      have h3 : ((e.hom ≫ (h ∣_ O')) t).1 = ((g ∣_ O') t).1 := by rw [he]
      simpa only [Scheme.Hom.comp_apply, happly_h, happly_g] using h3
    rw [h2]; exact htO
  have hle_inv : (((h ∣_ O') ≫ O'.ι) ⁻¹ᵁ O) ≤ e.inv ⁻¹ᵁ (((g ∣_ O') ≫ O'.ι) ⁻¹ᵁ O) := by
    intro t ht
    have htO : h t.1 ∈ O := by
      have ht2 : ((h ∣_ O') t).1 ∈ O := ht
      rwa [happly_h] at ht2
    show ((g ∣_ O') (e.inv t)).1 ∈ O
    rw [happly_g]
    have h2 : g (e.inv t).1 = h t.1 := by
      have h3 : ((e.inv ≫ (g ∣_ O')) t).1 = ((h ∣_ O') t).1 := by rw [he_inv]
      simpa only [Scheme.Hom.comp_apply, happly_g, happly_h] using h3
    rw [h2]; exact htO
  have step2 : βg.inv ≫ ((((g ∣_ O') ≫ O'.ι) ⁻¹ᵁ O).ι ≫ ((g ∣_ O') ≫ O'.ι)) =
      (g ∣_ O) ≫ O.ι := by
    rw [← hβg]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have over_hom : βg.inv ≫ e.hom.resLE _ _ hle_hom ≫ βh.hom ≫ (h ∣_ O) = g ∣_ O := by
    apply (cancel_mono O.ι).mp
    calc (βg.inv ≫ e.hom.resLE _ _ hle_hom ≫ βh.hom ≫ (h ∣_ O)) ≫ O.ι
        = βg.inv ≫ e.hom.resLE _ _ hle_hom ≫
            ((((h ∣_ O') ≫ O'.ι) ⁻¹ᵁ O).ι ≫ ((h ∣_ O') ≫ O'.ι)) := by
          simp only [Category.assoc, hβh]
      _ = βg.inv ≫ ((((g ∣_ O') ≫ O'.ι) ⁻¹ᵁ O).ι ≫ (e.hom ≫ ((h ∣_ O') ≫ O'.ι))) := by
          rw [← Category.assoc (e.hom.resLE _ _ hle_hom) ((((h ∣_ O') ≫ O'.ι) ⁻¹ᵁ O).ι)
            ((h ∣_ O') ≫ O'.ι), Scheme.Hom.resLE_comp_ι, Category.assoc]
      _ = βg.inv ≫ ((((g ∣_ O') ≫ O'.ι) ⁻¹ᵁ O).ι ≫ ((g ∣_ O') ≫ O'.ι)) := by
          have htmp : e.hom ≫ ((h ∣_ O') ≫ O'.ι) = (g ∣_ O') ≫ O'.ι := by
            rw [← Category.assoc, he]
          rw [htmp]
      _ = (g ∣_ O) ≫ O.ι := step2
  have step2' : βh.inv ≫ ((((h ∣_ O') ≫ O'.ι) ⁻¹ᵁ O).ι ≫ ((h ∣_ O') ≫ O'.ι)) =
      (h ∣_ O) ≫ O.ι := by
    rw [← hβh]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have over_inv : βh.inv ≫ e.inv.resLE _ _ hle_inv ≫ βg.hom ≫ (g ∣_ O) = h ∣_ O := by
    apply (cancel_mono O.ι).mp
    calc (βh.inv ≫ e.inv.resLE _ _ hle_inv ≫ βg.hom ≫ (g ∣_ O)) ≫ O.ι
        = βh.inv ≫ e.inv.resLE _ _ hle_inv ≫
            ((((g ∣_ O') ≫ O'.ι) ⁻¹ᵁ O).ι ≫ ((g ∣_ O') ≫ O'.ι)) := by
          simp only [Category.assoc, hβg]
      _ = βh.inv ≫ ((((h ∣_ O') ≫ O'.ι) ⁻¹ᵁ O).ι ≫ (e.inv ≫ ((g ∣_ O') ≫ O'.ι))) := by
          rw [← Category.assoc (e.inv.resLE _ _ hle_inv) ((((g ∣_ O') ≫ O'.ι) ⁻¹ᵁ O).ι)
            ((g ∣_ O') ≫ O'.ι), Scheme.Hom.resLE_comp_ι, Category.assoc]
      _ = βh.inv ≫ ((((h ∣_ O') ≫ O'.ι) ⁻¹ᵁ O).ι ≫ ((h ∣_ O') ≫ O'.ι)) := by
          have htmp : e.inv ≫ ((g ∣_ O') ≫ O'.ι) = (h ∣_ O') ≫ O'.ι := by
            rw [← Category.assoc, he_inv]
          rw [htmp]
      _ = (h ∣_ O) ≫ O.ι := step2'
  refine ⟨⟨βg.inv ≫ e.hom.resLE _ _ hle_hom ≫ βh.hom,
    βh.inv ≫ e.inv.resLE _ _ hle_inv ≫ βg.hom, ?_, ?_⟩,
    by simpa only [Category.assoc] using over_hom⟩
  · apply hom_ext_over (g ∣_ O) (mono_morphismRestrict_preimage g hgU O)
    · simp only [Category.assoc, over_inv, over_hom, Category.id_comp]
    · have hm : ((βg.inv ≫ e.hom.resLE _ _ hle_hom ≫ βh.hom) ≫
          (βh.inv ≫ e.inv.resLE _ _ hle_inv ≫ βg.hom)) ≫ (g ∣_ O) = g ∣_ O := by
        simp only [Category.assoc, over_inv, over_hom]
      rw [hm]
      exact dense_preimage_morphismRestrict g hgd O
  · apply hom_ext_over (h ∣_ O) (mono_morphismRestrict_preimage h hhU O)
    · simp only [Category.assoc, over_hom, over_inv, Category.id_comp]
    · have hm : ((βh.inv ≫ e.inv.resLE _ _ hle_inv ≫ βg.hom) ≫
          (βg.inv ≫ e.hom.resLE _ _ hle_hom ≫ βh.hom)) ≫ (h ∣_ O) = h ∣_ O := by
        simp only [Category.assoc, over_hom, over_inv]
      rw [hm]
      exact dense_preimage_morphismRestrict h hhd O

/-- An isomorphism over `W` between the parts of two sources lying over `O₁`, transported to the
restrictions to `A`, gives an isomorphism between the parts of the restricted morphisms lying
over `O₁ ⊓ A`. -/
theorem exists_iso_preimage_comp_morphismRestrict_of_exists_iso_preimage
    {W P Q : Scheme.{u}} (g : P ⟶ W) (h : Q ⟶ W)
    [IsSeparated g] [IsSeparated h] [IsReduced P] [IsReduced Q] {U : W.Opens}
    (hgU : Mono (g ∣_ U)) (hhU : Mono (h ∣_ U))
    (hgd : Dense ((g ⁻¹ᵁ U : P.Opens) : Set P)) (hhd : Dense ((h ⁻¹ᵁ U : Q.Opens) : Set Q))
    (A O₁ : W.Opens)
    (e : (g ⁻¹ᵁ O₁).toScheme ≅ (h ⁻¹ᵁ O₁).toScheme) (he : e.hom ≫ (h ∣_ O₁) = g ∣_ O₁) :
    ∃ e' : (((g ∣_ A) ≫ A.ι) ⁻¹ᵁ (O₁ ⊓ A)).toScheme ≅ (((h ∣_ A) ≫ A.ι) ⁻¹ᵁ (O₁ ⊓ A)).toScheme,
      e'.hom ≫ (((h ∣_ A) ≫ A.ι) ∣_ (O₁ ⊓ A)) = ((g ∣_ A) ≫ A.ι) ∣_ (O₁ ⊓ A) := by
  obtain ⟨βg0, hβg0⟩ := exists_iso_preimage_comp_morphismRestrict g A (O₁ ⊓ A)
  obtain ⟨βh0, hβh0⟩ := exists_iso_preimage_comp_morphismRestrict h A (O₁ ⊓ A)
  have hAA : A ⊓ (O₁ ⊓ A) = O₁ ⊓ A :=
    le_antisymm (le_inf (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right))
      (le_inf inf_le_right le_rfl)
  obtain ⟨τg, hτg⟩ := iso_preimage_of_le_eq g inf_le_right hAA.ge
  obtain ⟨τh, hτh⟩ := iso_preimage_of_le_eq h inf_le_right hAA.ge
  have hτg2 : τg.hom ≫ (g ∣_ (O₁ ⊓ A)) ≫ (O₁ ⊓ A).ι =
      (g ∣_ (A ⊓ (O₁ ⊓ A))) ≫ (A ⊓ (O₁ ⊓ A)).ι := by
    rw [← Category.assoc, hτg, Category.assoc, Scheme.homOfLE_ι]
  have hτh2 : τh.hom ≫ (h ∣_ (O₁ ⊓ A)) ≫ (O₁ ⊓ A).ι =
      (h ∣_ (A ⊓ (O₁ ⊓ A))) ≫ (A ⊓ (O₁ ⊓ A)).ι := by
    rw [← Category.assoc, hτh, Category.assoc, Scheme.homOfLE_ι]
  set βg := βg0.trans τg with hβgdef
  set βh := βh0.trans τh with hβhdef
  have hβg : βg.hom ≫ (g ∣_ (O₁ ⊓ A)) ≫ (O₁ ⊓ A).ι =
      ((g ∣_ A) ≫ A.ι) ∣_ (O₁ ⊓ A) ≫ (O₁ ⊓ A).ι := by
    have htmp : βg.hom ≫ (g ∣_ (O₁ ⊓ A)) ≫ (O₁ ⊓ A).ι =
        βg0.hom ≫ (g ∣_ (A ⊓ (O₁ ⊓ A))) ≫ (A ⊓ (O₁ ⊓ A)).ι := by
      simp only [hβgdef, Iso.trans_hom, Category.assoc, hτg2]
    rw [htmp, hβg0]
  have hβh : βh.hom ≫ (h ∣_ (O₁ ⊓ A)) ≫ (O₁ ⊓ A).ι =
      ((h ∣_ A) ≫ A.ι) ∣_ (O₁ ⊓ A) ≫ (O₁ ⊓ A).ι := by
    have htmp : βh.hom ≫ (h ∣_ (O₁ ⊓ A)) ≫ (O₁ ⊓ A).ι =
        βh0.hom ≫ (h ∣_ (A ⊓ (O₁ ⊓ A))) ≫ (A ⊓ (O₁ ⊓ A)).ι := by
      simp only [hβhdef, Iso.trans_hom, Category.assoc, hτh2]
    rw [htmp, hβh0]
  obtain ⟨eO, heO⟩ := exists_iso_preimage_of_iso_preimage g h hgU hhU hgd hhd inf_le_left e he
  refine ⟨βg.trans (eO.trans βh.symm), ?_⟩
  apply (cancel_mono (O₁ ⊓ A).ι).mp
  have stepβh : βh.inv ≫ (((h ∣_ A) ≫ A.ι) ∣_ (O₁ ⊓ A)) ≫ (O₁ ⊓ A).ι =
      (h ∣_ (O₁ ⊓ A)) ≫ (O₁ ⊓ A).ι := by
    rw [← hβh]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have heO2 : eO.hom ≫ (h ∣_ (O₁ ⊓ A)) ≫ (O₁ ⊓ A).ι = (g ∣_ (O₁ ⊓ A)) ≫ (O₁ ⊓ A).ι := by
    rw [← Category.assoc, heO]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, stepβh, heO2, hβg]

end HodgeAtoms
