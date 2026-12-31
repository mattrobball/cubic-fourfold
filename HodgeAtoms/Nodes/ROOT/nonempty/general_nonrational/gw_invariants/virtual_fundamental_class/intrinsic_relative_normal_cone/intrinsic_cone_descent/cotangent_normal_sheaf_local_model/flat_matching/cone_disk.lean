module
public import TauCeti.Algebra.Homology.Disk
public import StacksFrontier.Cotangent.SheavesOfRings.RingedToposNaiveComparison
public import StacksFrontier.Homology.Injectives.KInjective.Enlargement

public section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace HodgeAtoms.Stack

/-- A two-term subcomplex is a model for a two-term complex if the
differential identifies the two quotients. -/
theorem exists_quasiIso_double_of_disk {E : Type*} [Category* E] [Abelian E]
    {M G Q : E} (d : M ⟶ G) (K : CochainComplex E ℤ)
    (hK : ∀ i, i ≠ -1 → i ≠ 0 → IsZero (K.X i))
    (m : M ⟶ K.X (-1)) (g : G ⟶ K.X 0) (q : K.X 0 ⟶ Q)
    (comm : m ≫ K.d (-1) 0 = d ≫ g)
    (wm : m ≫ K.d (-1) 0 ≫ q = 0) (wg : g ≫ q = 0)
    (hm : (ShortComplex.mk _ _ wm).ShortExact)
    (hg : (ShortComplex.mk _ _ wg).ShortExact) :
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    ∃ j : double d h ⟶ K, QuasiIso j ∧
      (doubleXIso₀ d h).inv ≫ j.f (-1) = m ∧
      (doubleXIso₁ d h (by decide)).inv ≫ j.f 0 = g := by
  intro h
  have ne : (-1 : ℤ) ≠ 0 := by decide
  let j := mkHomFromDouble h ne m g comm (by
    intro k hk
    change 0 + 1 = k at hk
    exact (hK k (by omega) (by omega)).eq_of_tgt _ _)
  let p := Stacks.HomologicalComplex.mkHomToDouble (f := 𝟙 Q) h ne
    (K.d (-1) 0 ≫ q) q (by simp) (by simp) (by
      intro k hk
      change 0 + 1 = k at hk
      omega)
  have p₀ : p.f (-1) = K.d (-1) 0 ≫ q ≫ (doubleXIso₀ (𝟙 Q) h).inv := by
    simp only [p, Stacks.HomologicalComplex.mkHomToDouble_f,
      Stacks.HomologicalComplex.toDoubleF_i₀, Category.assoc]
  have p₁ : p.f 0 = q ≫ (doubleXIso₁ (𝟙 Q) h ne).inv := by
    simp only [p, Stacks.HomologicalComplex.mkHomToDouble_f,
      Stacks.HomologicalComplex.toDoubleF_i₁]
  have w : j ≫ p = 0 := by
    apply from_double_hom_ext <;> simp [j, p₀, p₁, reassoc_of% wg, reassoc_of% wm]
  let S := ShortComplex.mk j p w
  have hs : S.ShortExact := by
    apply shortExact_of_degreewise_shortExact
    intro i
    by_cases h₀ : i = -1
    · subst i
      refine ShortComplex.shortExact_of_iso (S₁ := ShortComplex.mk _ _ wm) (ShortComplex.isoMk
        (doubleXIso₀ d h).symm (Iso.refl _) (doubleXIso₀ (𝟙 Q) h).symm ?_ ?_) hm
      · change (doubleXIso₀ d h).inv ≫ j.f (-1) = m ≫ 𝟙 _
        simp [j]
      · change 𝟙 _ ≫ p.f (-1) = (K.d (-1) 0 ≫ q) ≫ (doubleXIso₀ (𝟙 Q) h).inv
        simp [p₀]
    by_cases h₁ : i = 0
    · subst i
      refine ShortComplex.shortExact_of_iso (S₁ := ShortComplex.mk _ _ wg) (ShortComplex.isoMk
        (doubleXIso₁ d h ne).symm (Iso.refl _) (doubleXIso₁ (𝟙 Q) h ne).symm ?_ ?_) hg
      · change (doubleXIso₁ d h ne).inv ≫ j.f 0 = g ≫ 𝟙 _
        simp [j]
      · change 𝟙 _ ≫ p.f 0 = q ≫ (doubleXIso₁ (𝟙 Q) h ne).inv
        simp [p₁]
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ (hK i h₀ h₁))
      ⟨fun _ _ _ => (isZero_double_X d h i h₀ h₁).eq_of_tgt _ _⟩
      ⟨fun _ _ _ => (isZero_double_X (𝟙 Q) h i h₀ h₁).eq_of_src _ _⟩
  exact ⟨j, Stacks.Injectives.quasiIso_of_shortExact_of_acyclic_X₃ hs
    (CochainComplex.acyclic_double_id Q h), by simp [j], by simp [j]⟩

end HodgeAtoms.Stack
