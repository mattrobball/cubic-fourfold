module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_two_term_projective_ranks
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Double
import TauCeti.Algebra.Homology.ModuleCat.QuasiIso
import Mathlib.RingTheory.Finiteness.Prod

public section

open CategoryTheory

universe u

/-- A quasi-isomorphism between two-term finite-projective complexes admits a common roof
whose legs are termwise surjective quasi-isomorphisms. -/
@[blueprint "data_leaf3_roof_exists"]
theorem HodgeAtoms.affineTwoTermDetIso_roof_exists (A : Type u) [CommRing A] :
    let C := CochainComplex (ModuleCat.{u} A) ℤ
    let ranks := @HodgeAtoms.HasTwoTermProjectiveRanks A _
    ∀ {K L : C} {k₀ k₁ l₀ l₁ : ℕ}
      (hK : ranks K k₀ k₁) (hL : ranks L l₀ l₁) (f : K ⟶ L) [QuasiIso f],
      ∃ (T : C) (t₀ t₁ : ℕ) (_ : ranks T t₀ t₁) (b : T ⟶ K) (c : T ⟶ L),
        QuasiIso b ∧ QuasiIso c ∧
        Function.Surjective (b.f 0).hom ∧ Function.Surjective (b.f (-1)).hom ∧
        Function.Surjective (c.f 0).hom ∧ Function.Surjective (c.f (-1)).hom ∧
        Nonempty (Homotopy (b ≫ f) c) := by
  dsimp only
  intro K L k₀ k₁ l₀ l₁ hK hL f hf
  let : Module.Finite A (K.X 0) := hK.finite₀
  let : Module.Projective A (K.X 0) := hK.projective₀
  let : Module.Finite A (K.X (-1)) := hK.finite₁
  let : Module.Projective A (K.X (-1)) := hK.projective₁
  let : Module.Finite A (L.X 0) := hL.finite₀
  let : Module.Projective A (L.X 0) := hL.projective₀
  let : Module.Finite A (L.X (-1)) := hL.finite₁
  let : Module.Projective A (L.X (-1)) := hL.projective₁
  let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
  have hne : (-1 : ℤ) ≠ 0 := by decide
  let dT : ModuleCat.of A (K.X (-1) × L.X (-1)) ⟶ ModuleCat.of A (K.X 0 × L.X (-1)) :=
    ModuleCat.ofHom (LinearMap.prodMap (K.d (-1) 0).hom LinearMap.id)
  let T : CochainComplex (ModuleCat.{u} A) ℤ := HomologicalComplex.double dT hRel
  let eT₁ := HomologicalComplex.doubleXIso₀ dT hRel
  let eT₀ := HomologicalComplex.doubleXIso₁ dT hRel hne
  -- Helper: rankAtStalk of a product of finite projective modules
  have hrankProd : ∀ {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
      [Module.Finite A M] [Module.Projective A M] [Module.Finite A N] [Module.Projective A N]
      {rM rN : ℕ},
      (∀ p, Module.rankAtStalk (R := A) M p = rM) →
      (∀ p, Module.rankAtStalk (R := A) N p = rN) →
      ∀ p, Module.rankAtStalk (R := A) (M × N) p = rM + rN := by
    intro M N _ _ _ _ _ _ _ _ rM rN hrM hrN p
    have h1 := congrFun (Module.rankAtStalk_prod (R := A) (M := M) (N := N)) p
    simp only [Pi.add_apply] at h1
    rw [h1, hrM p, hrN p]
  have hT : HodgeAtoms.HasTwoTermProjectiveRanks T (k₀ + l₁) (k₁ + l₁) :=
    { support := fun j hj₁ hj₀ => by
        have hz := HomologicalComplex.isZero_double_X dT hRel j hj₁ hj₀
        exact ModuleCat.isZero_iff_subsingleton.mp hz
      finite₀ := Module.Finite.equiv eT₀.symm.toLinearEquiv
      projective₀ := Module.Projective.of_equiv eT₀.symm.toLinearEquiv
      finite₁ := Module.Finite.equiv eT₁.symm.toLinearEquiv
      projective₁ := Module.Projective.of_equiv eT₁.symm.toLinearEquiv
      rank₀ := fun p => by
        rw [Module.rankAtStalk_eq_of_equiv eT₀.toLinearEquiv]
        exact hrankProd hK.rank₀ hL.rank₁ p
      rank₁ := fun p => by
        rw [Module.rankAtStalk_eq_of_equiv eT₁.toLinearEquiv]
        exact hrankProd hK.rank₁ hL.rank₁ p }
  -- Projection b : T ⟶ K
  let b : T ⟶ K :=
    HomologicalComplex.mkHomFromDouble hRel hne
      (ModuleCat.ofHom (LinearMap.fst A (K.X (-1)) (L.X (-1))))
      (ModuleCat.ofHom (LinearMap.fst A (K.X 0) (L.X (-1))))
      (by
        apply ModuleCat.hom_ext
        ext x <;> simp [dT])
      (fun k hk => by
        have hk' : 0 + 1 = k := hk
        have : Subsingleton (K.X k) := hK.support k (by omega) (by omega)
        exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _))
  -- Comparison c : T ⟶ L
  let c : T ⟶ L :=
    HomologicalComplex.mkHomFromDouble hRel hne
      (ModuleCat.ofHom ((f.f (-1)).hom.coprod LinearMap.id))
      (ModuleCat.ofHom ((f.f 0).hom.coprod (L.d (-1) 0).hom))
      (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        rintro ⟨x, u⟩
        simp [dT, HomologicalComplex.Hom.comm_apply])
      (fun k hk => by
        have hk' : 0 + 1 = k := hk
        have : Subsingleton (L.X k) := hL.support k (by omega) (by omega)
        exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _))
  -- Section s : K ⟶ T for homotopy equivalence b
  let s : K ⟶ T :=
    { f := fun j =>
        if h₁ : j = -1 then
          eqToHom (by rw [h₁]) ≫ ModuleCat.ofHom (LinearMap.inl A (K.X (-1)) (L.X (-1))) ≫
            eT₁.inv ≫ eqToHom (by rw [h₁])
        else if h₀ : j = 0 then
          eqToHom (by rw [h₀]) ≫ ModuleCat.ofHom (LinearMap.inl A (K.X 0) (L.X (-1))) ≫
            eT₀.inv ≫ eqToHom (by rw [h₀])
        else 0
      comm' := fun i j hij => by
        have hji : i + 1 = j := hij
        by_cases hi₁ : i = -1
        · subst hi₁
          have hj₀ : j = 0 := by omega
          subst hj₀
          simp only [↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id]
          rw [HomologicalComplex.double_d dT hRel hne]
          dsimp only [eT₀, eT₁]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          apply (cancel_mono (HomologicalComplex.doubleXIso₁ dT hRel hne).hom).mp
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          simp [dT]
        · by_cases hj₁ : j = -1
          · have : Subsingleton (K.X i) := hK.support i hi₁ (by omega)
            exact ModuleCat.hom_ext (LinearMap.ext fun x => by
              have hx : x = 0 := Subsingleton.elim _ _
              subst hx; simp)
          · by_cases hj₀ : j = 0
            · have : i = -1 := by omega
              exact (hi₁ this).elim
            · have : Subsingleton (T.X j) := hT.support j hj₁ hj₀
              exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _) }
  have hsb : s ≫ b = 𝟙 K := by
    apply HomologicalComplex.hom_ext
    intro j
    by_cases h₁ : j = -1
    · subst h₁
      have hs1 : s.f (-1) = ModuleCat.ofHom (LinearMap.inl A (K.X (-1)) (L.X (-1))) ≫ eT₁.inv := by
        simp [s]
      have hb1 : eT₁.inv ≫ b.f (-1) = ModuleCat.ofHom (LinearMap.fst A (K.X (-1)) (L.X (-1))) := by
        simp [b, eT₁]
      change s.f (-1) ≫ b.f (-1) = 𝟙 (K.X (-1))
      rw [hs1, Category.assoc, hb1]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      simp
    · by_cases h₀ : j = 0
      · subst h₀
        change (s.f 0) ≫ (b.f 0) = 𝟙 (K.X 0)
        have hs0 : s.f 0 = ModuleCat.ofHom (LinearMap.inl A (K.X 0) (L.X (-1))) ≫ eT₀.inv := by
          simp [s, hne.symm]
        have hb0 : eT₀.inv ≫ b.f 0 = ModuleCat.ofHom (LinearMap.fst A (K.X 0) (L.X (-1))) := by
          simp [b, eT₀]
        rw [hs0, Category.assoc, hb0]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        simp
      · have : Subsingleton (K.X j) := hK.support j h₁ h₀
        exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
  -- Homotopy H_b : Homotopy (b ≫ s) (𝟙 T)
  have hHb : Homotopy (b ≫ s) (𝟙 T) :=
    { hom := fun i j =>
        if hi : i = 0 then
          if hj : j = -1 then
            -(eqToHom (by rw [hi]) ≫ eT₀.hom ≫
              ModuleCat.ofHom (LinearMap.inr A (K.X (-1)) (L.X (-1)) ∘ₗ
                LinearMap.snd A (K.X 0) (L.X (-1))) ≫
              eT₁.inv ≫ eqToHom (by rw [hj]))
          else 0
        else 0
      zero := fun i j hij => by
        split_ifs with hi hj
        · exfalso; apply hij; simp [hi, hj]
        · rfl
        · rfl
      comm := fun i => by
        by_cases h₁ : i = -1
        · subst h₁
          rw [dNext_eq _ hRel, prevD_eq _ (show (ComplexShape.up ℤ).Rel (-2) (-1) by simp)]
          simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
            ↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id,
            show (-1 : ℤ) ≠ 0 by decide, Limits.comp_zero, add_zero]
          rw [HomologicalComplex.double_d dT hRel hne]
          apply (cancel_epi eT₁.inv).mp
          apply (cancel_mono eT₁.hom).mp
          have hb1 : eT₁.inv ≫ b.f (-1) = ModuleCat.ofHom (LinearMap.fst A (K.X (-1)) (L.X (-1))) := by
            simp [b, eT₁]
          have hs1 : s.f (-1) = ModuleCat.ofHom (LinearMap.inl A (K.X (-1)) (L.X (-1))) ≫ eT₁.inv := by
            simp [s]
          rw [hs1]
          dsimp only [eT₀, eT₁, T]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_neg,
            Preadditive.neg_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
            Category.comp_id, Category.id_comp, Limits.zero_comp, Limits.comp_zero, add_zero]
          rw [← Category.assoc (HomologicalComplex.doubleXIso₀ dT hRel).inv (b.f (-1)),
            show (HomologicalComplex.doubleXIso₀ dT hRel).inv ≫ b.f (-1) =
              ModuleCat.ofHom (LinearMap.fst A (K.X (-1)) (L.X (-1))) from hb1]
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          rintro ⟨x, u⟩
          simp [dT]
        · by_cases h₀ : i = 0
          · subst h₀
            rw [prevD_eq _ hRel, dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by simp)]
            simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
              ↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id,
              show (1 : ℤ) ≠ 0 by decide, Limits.comp_zero, zero_add]
            rw [HomologicalComplex.double_d dT hRel hne]
            apply (cancel_epi eT₀.inv).mp
            apply (cancel_mono eT₀.hom).mp
            have hb0 : eT₀.inv ≫ b.f 0 = ModuleCat.ofHom (LinearMap.fst A (K.X 0) (L.X (-1))) := by
              simp [b, eT₀]
            have hs0 : s.f 0 = ModuleCat.ofHom (LinearMap.inl A (K.X 0) (L.X (-1))) ≫ eT₀.inv := by
              simp [s, hne.symm]
            rw [hs0]
            dsimp only [eT₀, eT₁, T]
            simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_neg,
              Preadditive.neg_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
              Category.comp_id, Category.id_comp, Limits.zero_comp, Limits.comp_zero, add_zero]
            rw [← Category.assoc (HomologicalComplex.doubleXIso₁ dT hRel hne).inv (b.f 0),
              show (HomologicalComplex.doubleXIso₁ dT hRel hne).inv ≫ b.f 0 =
                ModuleCat.ofHom (LinearMap.fst A (K.X 0) (L.X (-1))) from hb0]
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            rintro ⟨y, u⟩
            simp [dT]
          · have : Subsingleton (T.X i) := hT.support i h₁ h₀
            exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _) }
  have hbQI : QuasiIso b := by
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact ⟨⟨HomologicalComplex.homologyMap s i,
      by rw [← HomologicalComplex.homologyMap_comp, hHb.homologyMap_eq i,
        HomologicalComplex.homologyMap_id],
      by rw [← HomologicalComplex.homologyMap_comp, hsb, HomologicalComplex.homologyMap_id]⟩⟩
  -- Homotopy H : Homotopy (b ≫ f) c
  have hH : Homotopy (b ≫ f) c :=
    { hom := fun i j =>
        if hi : i = 0 then
          if hj : j = -1 then
            -(eqToHom (by rw [hi]) ≫ eT₀.hom ≫
              ModuleCat.ofHom (LinearMap.snd A (K.X 0) (L.X (-1))) ≫
              eqToHom (by rw [hj]))
          else 0
        else 0
      zero := fun i j hij => by
        split_ifs with hi hj
        · exfalso; apply hij; simp [hi, hj]
        · rfl
        · rfl
      comm := fun i => by
        by_cases h₁ : i = -1
        · subst h₁
          rw [dNext_eq _ hRel, prevD_eq _ (show (ComplexShape.up ℤ).Rel (-2) (-1) by simp)]
          simp only [HomologicalComplex.comp_f, ↓reduceDIte,
            eqToHom_refl, Category.id_comp, Category.comp_id,
            show (-1 : ℤ) ≠ 0 by decide, Limits.comp_zero, add_zero]
          rw [HomologicalComplex.double_d dT hRel hne]
          apply (cancel_epi eT₁.inv).mp
          have hb1 : eT₁.inv ≫ b.f (-1) = ModuleCat.ofHom (LinearMap.fst A (K.X (-1)) (L.X (-1))) := by
            simp [b, eT₁]
          have hc1 : eT₁.inv ≫ c.f (-1) = ModuleCat.ofHom ((f.f (-1)).hom.coprod LinearMap.id) := by
            simp [c, eT₁]
          dsimp only [eT₀, eT₁]
          simp only [Preadditive.comp_add, Preadditive.comp_neg, Category.assoc,
            Iso.inv_hom_id_assoc]
          rw [show (HomologicalComplex.doubleXIso₀ dT hRel).inv ≫ c.f (-1) =
              ModuleCat.ofHom ((f.f (-1)).hom.coprod LinearMap.id) from hc1,
            ← Category.assoc (HomologicalComplex.doubleXIso₀ dT hRel).inv (b.f (-1)),
            show (HomologicalComplex.doubleXIso₀ dT hRel).inv ≫ b.f (-1) =
              ModuleCat.ofHom (LinearMap.fst A (K.X (-1)) (L.X (-1))) from hb1]
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          rintro ⟨x, u⟩
          simp [dT]
        · by_cases h₀ : i = 0
          · subst h₀
            rw [prevD_eq _ hRel, dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by simp)]
            simp only [HomologicalComplex.comp_f, ↓reduceDIte,
              eqToHom_refl, Category.id_comp, Category.comp_id,
              show (1 : ℤ) ≠ 0 by decide, Limits.comp_zero, zero_add]
            apply (cancel_epi eT₀.inv).mp
            have hb0 : eT₀.inv ≫ b.f 0 = ModuleCat.ofHom (LinearMap.fst A (K.X 0) (L.X (-1))) := by
              simp [b, eT₀]
            have hc0 : eT₀.inv ≫ c.f 0 = ModuleCat.ofHom ((f.f 0).hom.coprod (L.d (-1) 0).hom) := by
              simp [c, eT₀]
            dsimp only [eT₀]
            simp only [Preadditive.comp_add, Preadditive.comp_neg, Preadditive.neg_comp,
              Category.assoc, Iso.inv_hom_id_assoc]
            rw [show (HomologicalComplex.doubleXIso₁ dT hRel hne).inv ≫ c.f 0 =
                ModuleCat.ofHom ((f.f 0).hom.coprod (L.d (-1) 0).hom) from hc0,
              ← Category.assoc (HomologicalComplex.doubleXIso₁ dT hRel hne).inv (b.f 0),
              show (HomologicalComplex.doubleXIso₁ dT hRel hne).inv ≫ b.f 0 =
                ModuleCat.ofHom (LinearMap.fst A (K.X 0) (L.X (-1))) from hb0]
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            rintro ⟨y, u⟩
            simp
          · have : Subsingleton (L.X i) := hL.support i h₁ h₀
            exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _) }
  have hbfQI : QuasiIso (b ≫ f) := quasiIso_comp b f
  have hcQI : QuasiIso c := by
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap, ← hH.homologyMap_eq i]
    exact (quasiIsoAt_iff_isIso_homologyMap (b ≫ f) i).mp (inferInstance : QuasiIsoAt (b ≫ f) i)
  -- Surjectivity of b and c in degrees 0 and -1
  have hb₀ : Function.Surjective (b.f 0).hom := by
    intro y
    refine ⟨eT₀.inv (y, (0 : L.X (-1))), ?_⟩
    change (eT₀.inv ≫ b.f 0) (y, (0 : L.X (-1))) = y
    simp [b, eT₀]
  have hb₁ : Function.Surjective (b.f (-1)).hom := by
    intro x
    refine ⟨eT₁.inv (x, (0 : L.X (-1))), ?_⟩
    change (eT₁.inv ≫ b.f (-1)) (x, (0 : L.X (-1))) = x
    simp [b, eT₁]
  have hc₁ : Function.Surjective (c.f (-1)).hom := by
    intro u
    refine ⟨eT₁.inv ((0 : K.X (-1)), u), ?_⟩
    change (eT₁.inv ≫ c.f (-1)) ((0 : K.X (-1)), u) = u
    simp [c, eT₁]
  have hc₀ : Function.Surjective (c.f 0).hom := by
    intro z
    have hq0 := (CochainComplex.moduleCat_quasiIsoAt_iff f 0).mp
      (inferInstance : QuasiIsoAt f 0)
    have hz_cyc : (L.d 0 (0 + 1)).hom z = 0 := by
      have : Subsingleton (L.X (0 + 1)) := hL.support (0 + 1) (by omega) (by omega)
      exact Subsingleton.elim _ _
    obtain ⟨y, _, u, hu⟩ := hq0.1 z hz_cyc
    have hidx : (0 : ℤ) - 1 = -1 := by norm_num
    let u' : L.X (-1) := hidx ▸ u
    have hu' : (L.d (-1) 0).hom u' = z - (f.f 0).hom y := by
      simpa [u', hidx] using hu
    refine ⟨eT₀.inv (y, u'), ?_⟩
    change (eT₀.inv ≫ c.f 0) (y, u') = z
    have hc0 : eT₀.inv ≫ c.f 0 = ModuleCat.ofHom ((f.f 0).hom.coprod (L.d (-1) 0).hom) := by
      simp [c, eT₀]
    rw [hc0]
    simp [hu']
  exact ⟨T, k₀ + l₁, k₁ + l₁, hT, b, c, hbQI, hcQI, hb₀, hb₁, hc₀, hc₁, ⟨hH⟩⟩
