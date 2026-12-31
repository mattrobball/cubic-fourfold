module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.PullbackCarrier

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- **Affineness off a simple pole.** Let `π : X ⟶ Y` be proper with `Y` affine, `X = D ∪ W`,
and let `f` on `D` and `u` on `W` be inverse to each other on `D ∩ W`, with `u` invertible only
on `D`. If geometric points of `X` over `Y` are separated by membership in `D` and by the value of
`f`, then `D` is affine: the map `(f : 1) : X ⟶ ℙ¹` over `Y` is finite. -/
theorem isAffineOpen_of_simple_pole_ratio {X Y : Scheme.{u}} [IsAffine Y] (π : X ⟶ Y)
    [IsProper π] (D W : X.Opens) (hcov : D ⊔ W = ⊤) (u : Γ(X, W)) (f : Γ(X, D))
    (huf : X.presheaf.map (homOfLE (inf_le_left : D ⊓ W ≤ D)).op f *
      X.presheaf.map (homOfLE (inf_le_right : D ⊓ W ≤ W)).op u = 1)
    (huD : X.basicOpen u ≤ D)
    (hpts : ∀ (K : Type u) [Field K] [IsAlgClosed K] (a b : Spec (.of K) ⟶ X),
      a ≫ π = b ≫ π → (a (IsLocalRing.closedPoint K) ∈ D ↔ b (IsLocalRing.closedPoint K) ∈ D) →
      (∀ (ha : ⊤ ≤ a ⁻¹ᵁ D) (hb : ⊤ ≤ b ⁻¹ᵁ D), a.appLE D ⊤ ha f = b.appLE D ⊤ hb f) →
      a = b) :
    IsAffineOpen D := by
  let ρ : ∀ O : X.Opens, Γ(Y, ⊤) →+* Γ(X, O) := fun O => (π.appLE ⊤ O le_top).hom
  have hρ : ∀ {O O' : X.Opens} (h : O' ≤ O),
      (X.presheaf.map (homOfLE h).op).hom.comp (ρ O) = ρ O' := by
    intro O O' h
    ext x
    exact ConcreteCategory.congr_hom (π.appLE_map (le_top : O ≤ π ⁻¹ᵁ ⊤) (homOfLE h).op) x
  let φD : D.toScheme ⟶ projectiveLine Γ(Y, ⊤) :=
    D.toSpecΓ ≫ projectiveLine.polynomialPoint Γ(Y, ⊤) (ρ D) 0 f
  let φW : W.toScheme ⟶ projectiveLine Γ(Y, ⊤) :=
    W.toSpecΓ ≫ projectiveLine.polynomialPoint Γ(Y, ⊤) (ρ W) 1 u
  have hres : ∀ (O O' : X.Opens) (h : O' ≤ O) (i : Fin 2) (s : Γ(X, O)),
      X.homOfLE h ≫ O.toSpecΓ ≫ projectiveLine.polynomialPoint Γ(Y, ⊤) (ρ O) i s =
        O'.toSpecΓ ≫ projectiveLine.polynomialPoint Γ(Y, ⊤) (ρ O') i
          (X.presheaf.map (homOfLE h).op s) := by
    intro O O' h i s
    rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc O' O h]
    congr 1
    refine (projectiveLine.SpecMap_polynomialPoint Γ(Y, ⊤) (ρ O)
      (X.presheaf.map (homOfLE h).op).hom i s).trans ?_
    rw [hρ h]
  have hover : X.homOfLE (inf_le_left : D ⊓ W ≤ D) ≫ φD =
      X.homOfLE (inf_le_right : D ⊓ W ≤ W) ≫ φW := by
    simp only [φD, φW]
    rw [hres D (D ⊓ W) inf_le_left, hres W (D ⊓ W) inf_le_right]
    congr 1
    exact projectiveLine.polynomialPoint_rev_of_mul_eq_one Γ(Y, ⊤) (ρ (D ⊓ W)) 0 huf
  have hkey : ∀ (Z : Scheme.{u}) (g : Z ⟶ D.toScheme) (h : Z ⟶ W.toScheme),
      g ≫ D.ι = h ≫ W.ι → g ≫ φD = h ≫ φW := by
    intro Z g h hgh
    have hrange : Set.range (g ≫ D.ι) ⊆ Set.range (D ⊓ W).ι := by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      refine ⟨(g z).2, ?_⟩
      rw [hgh]
      exact (h z).2
    let k := IsOpenImmersion.lift (D ⊓ W).ι (g ≫ D.ι) hrange
    have hk : k ≫ (D ⊓ W).ι = g ≫ D.ι := IsOpenImmersion.lift_fac _ _ _
    have hg : g = k ≫ X.homOfLE inf_le_left := by
      rw [← cancel_mono D.ι, Category.assoc, Scheme.homOfLE_ι, hk]
    have hh : h = k ≫ X.homOfLE inf_le_right := by
      rw [← cancel_mono W.ι, Category.assoc, Scheme.homOfLE_ι, hk, hgh]
    rw [hg, hh, Category.assoc, Category.assoc, hover]
  let U : Bool → X.Opens := fun i => bif i then D else W
  have hU : IsOpenCover U := by
    change ⨆ i, U i = ⊤
    rw [iSup_bool_eq]
    exact hcov
  let 𝒰 := X.openCoverOfIsOpenCover U hU
  let φ : ∀ i : Bool, (U i).toScheme ⟶ projectiveLine Γ(Y, ⊤) :=
    fun i => Bool.rec (motive := fun i => (U i).toScheme ⟶ projectiveLine Γ(Y, ⊤)) φW φD i
  have hcompat : ∀ i j : Bool,
      pullback.fst (U i).ι (U j).ι ≫ φ i = pullback.snd (U i).ι (U j).ι ≫ φ j := by
    intro i j
    have hc := pullback.condition (f := (U i).ι) (g := (U j).ι)
    cases i <;> cases j
    · have h : pullback.fst (U false).ι (U false).ι = pullback.snd (U false).ι (U false).ι :=
        (cancel_mono (U false).ι).1 hc
      rw [h]
    · exact (hkey _ (pullback.snd (U false).ι (U true).ι) (pullback.fst (U false).ι (U true).ι)
        hc.symm).symm
    · exact hkey _ (pullback.fst (U true).ι (U false).ι) (pullback.snd (U true).ι (U false).ι) hc
    · have h : pullback.fst (U true).ι (U true).ι = pullback.snd (U true).ι (U true).ι :=
        (cancel_mono (U true).ι).1 hc
      rw [h]
  let Φ : X ⟶ projectiveLine Γ(Y, ⊤) := 𝒰.glueMorphisms φ hcompat
  have hΦD : D.ι ≫ Φ = φD := 𝒰.ι_glueMorphisms φ hcompat true
  have hΦW : W.ι ≫ Φ = φW := 𝒰.ι_glueMorphisms φ hcompat false
  have hstr : ∀ (O : X.Opens) (i : Fin 2) (s : Γ(X, O)),
      (O.toSpecΓ ≫ projectiveLine.polynomialPoint Γ(Y, ⊤) (ρ O) i s) ≫
        (projectiveLine Γ(Y, ⊤) ↘ Spec (.of Γ(Y, ⊤))) = O.ι ≫ π ≫ Y.toSpecΓ := by
    intro O i s
    rw [Category.assoc, projectiveLine.polynomialPoint_over]
    change O.toSpecΓ ≫ Spec.map (π.appLE ⊤ O le_top) = _
    refine (Scheme.Opens.toSpecΓ_SpecMap_appLE π ⊤ O le_top).trans ?_
    rw [Scheme.Opens.toSpecΓ_top]
    exact Scheme.Hom.resLE_comp_ι_assoc π _ Y.toSpecΓ
  have hΦstr : Φ ≫ (projectiveLine Γ(Y, ⊤) ↘ Spec (.of Γ(Y, ⊤))) = π ≫ Y.toSpecΓ := by
    refine 𝒰.hom_ext _ _ fun i => ?_
    change (U i).ι ≫ Φ ≫ _ = (U i).ι ≫ π ≫ Y.toSpecΓ
    cases i
    · change W.ι ≫ Φ ≫ _ = W.ι ≫ π ≫ Y.toSpecΓ
      rw [← Category.assoc, hΦW]
      exact hstr W 1 u
    · change D.ι ≫ Φ ≫ _ = D.ι ≫ π ≫ Y.toSpecΓ
      rw [← Category.assoc, hΦD]
      exact hstr D 0 f
  have : IsProper (Φ ≫ (projectiveLine Γ(Y, ⊤) ↘ Spec (.of Γ(Y, ⊤)))) := by
    rw [hΦstr]
    infer_instance
  have : IsProper Φ :=
    IsProper.of_comp Φ (projectiveLine Γ(Y, ⊤) ↘ Spec (.of Γ(Y, ⊤)))
  set C : (projectiveLine Γ(Y, ⊤)).Opens :=
    (projectiveLine.polynomialChartι Γ(Y, ⊤) 0).opensRange with hC
  have hpre : Φ ⁻¹ᵁ C = D := by
    apply le_antisymm
    · intro x hx
      by_contra hxD
      have hxW : x ∈ W := by
        have : x ∈ D ⊔ W := by rw [hcov]; trivial
        exact this.resolve_left hxD
      apply hxD
      apply huD
      let y : W.toScheme := ⟨x, hxW⟩
      have hy : φW y ∈ C := by
        rw [← hΦW]
        exact hx
      have h1 : W.toSpecΓ ⁻¹ᵁ (projectiveLine.polynomialPoint Γ(Y, ⊤) (ρ W) 1 u ⁻¹ᵁ C) =
          W.ι ⁻¹ᵁ X.basicOpen u := by
        have h2 : projectiveLine.polynomialPoint Γ(Y, ⊤) (ρ W) 1 u ⁻¹ᵁ C =
            PrimeSpectrum.basicOpen u := by
          have h3 := projectiveLine.polynomialChartι_preimage_basicOpen_rev Γ(Y, ⊤) 1
          have h4 : (1 : Fin 2).rev = 0 := rfl
          rw [h4, ← projectiveLine.opensRange_polynomialChartι] at h3
          rw [projectiveLine.polynomialPoint_def, Scheme.Hom.comp_preimage, hC, h3,
            SpecMap_preimage_basicOpen]
          simp
          rfl
        rw [h2]
        exact Scheme.Opens.toSpecΓ_preimage_basicOpen W u
      have hy' : y ∈ W.toSpecΓ ⁻¹ᵁ (projectiveLine.polynomialPoint Γ(Y, ⊤) (ρ W) 1 u ⁻¹ᵁ C) :=
        hy
      rw [h1] at hy'
      exact hy'
    · intro x hx
      let y : D.toScheme := ⟨x, hx⟩
      have hy : φD y ∈ C := by
        have h : ∀ z : Spec Γ(X, D),
            projectiveLine.polynomialPoint Γ(Y, ⊤) (ρ D) 0 f z ∈ C := by
          intro z
          rw [projectiveLine.polynomialPoint_def]
          exact ⟨_, rfl⟩
        exact h (D.toSpecΓ y)
      rw [← hΦD] at hy
      exact hy
  have hfib : ∀ y : projectiveLine Γ(Y, ⊤), (Φ ⁻¹' {y}).Finite := by
    intro y
    refine Set.Subsingleton.finite fun x1 h1 x2 h2 => ?_
    obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := Φ) (g := Φ) x1 x2
      (h1.trans h2.symm)
    let K := AlgebraicClosure ((pullback Φ Φ).residueField z)
    let s : Spec (.of K) ⟶ pullback Φ Φ :=
      Spec.map (CommRingCat.ofHom (algebraMap ((pullback Φ Φ).residueField z) K)) ≫
        (pullback Φ Φ).fromSpecResidueField z
    have hs : s (IsLocalRing.closedPoint K) = z := by
      exact Scheme.fromSpecResidueField_apply z _
    let a : Spec (.of K) ⟶ X := s ≫ pullback.fst Φ Φ
    let b : Spec (.of K) ⟶ X := s ≫ pullback.snd Φ Φ
    have hab : a ≫ Φ = b ≫ Φ := by
      simp only [a, b, Category.assoc, pullback.condition]
    have ha1 : a (IsLocalRing.closedPoint K) = x1 := by
      change pullback.fst Φ Φ (s (IsLocalRing.closedPoint K)) = x1
      rw [hs, hz1]
    have hb2 : b (IsLocalRing.closedPoint K) = x2 := by
      change pullback.snd Φ Φ (s (IsLocalRing.closedPoint K)) = x2
      rw [hs, hz2]
    rw [← ha1, ← hb2]
    suffices a = b by rw [this]
    refine hpts K a b ?_ ?_ ?_
    · rw [← cancel_mono Y.toSpecΓ, Category.assoc, Category.assoc, ← hΦstr,
        ← Category.assoc, ← Category.assoc, hab, Category.assoc, Category.assoc, hΦstr]
      simp only [b, Category.assoc]
    · rw [← hpre]
      change (a ≫ Φ) (IsLocalRing.closedPoint K) ∈ C ↔ (b ≫ Φ) (IsLocalRing.closedPoint K) ∈ C
      rw [hab]
    · intro ha hb
      have hfac : ∀ (c : Spec (.of K) ⟶ X) (hc : ⊤ ≤ c ⁻¹ᵁ D),
          c ≫ Φ = (Spec (.of K)).toSpecΓ ≫ projectiveLine.polynomialPoint Γ(Y, ⊤)
            (A := Γ(Spec (.of K), ⊤))
            ((c.appLE D ⊤ hc).hom.comp (ρ D)) 0 (c.appLE D ⊤ hc f) := by
        intro c hc
        let cD : Spec (.of K) ⟶ D.toScheme := (Spec (.of K)).topIso.inv ≫ c.resLE D ⊤ hc
        have h1 : cD ≫ D.ι = c := by
          simp only [cD, Category.assoc, Scheme.Hom.resLE_comp_ι]
          rw [← Scheme.topIso_hom, Iso.inv_hom_id_assoc]
        have h2 : cD ≫ D.toSpecΓ = (Spec (.of K)).toSpecΓ ≫ Spec.map (c.appLE D ⊤ hc) := by
          simp only [cD, Category.assoc]
          rw [← Scheme.Opens.toSpecΓ_SpecMap_appLE c D ⊤ hc, Scheme.Opens.toSpecΓ_top,
            Category.assoc, ← Scheme.topIso_hom, Iso.inv_hom_id_assoc]
        calc c ≫ Φ = cD ≫ D.ι ≫ Φ := by rw [← Category.assoc, h1]
          _ = (cD ≫ D.toSpecΓ) ≫ projectiveLine.polynomialPoint Γ(Y, ⊤) (ρ D) 0 f := by
            rw [hΦD]
            exact (Category.assoc _ _ _).symm
          _ = _ := by
            rw [h2, Category.assoc]
            congr 1
            exact projectiveLine.SpecMap_polynomialPoint Γ(Y, ⊤) (ρ D) (c.appLE D ⊤ hc).hom 0 f
      have h := (hfac a ha).symm.trans (hab.trans (hfac b hb))
      have h' := (cancel_epi (Spec (.of K)).toSpecΓ).1 h
      have hcoef : (a.appLE D ⊤ ha).hom.comp (ρ D) = (b.appLE D ⊤ hb).hom.comp (ρ D) := by
        have h5 := congrArg (· ≫ (projectiveLine Γ(Y, ⊤) ↘ Spec (.of Γ(Y, ⊤)))) h'
        simp only [projectiveLine.polynomialPoint_over] at h5
        exact congrArg CommRingCat.Hom.hom (Spec.map_injective h5)
      rw [hcoef] at h'
      exact projectiveLine.polynomialPoint_injective Γ(Y, ⊤) _ 0 h'
  have : LocallyQuasiFinite Φ := LocallyQuasiFinite.of_finite_preimage_singleton Φ hfib
  have : IsFinite Φ := IsFinite.of_isProper_of_locallyQuasiFinite Φ
  have hCaff : IsAffineOpen C := isAffineOpen_opensRange _
  rw [← hpre]
  exact hCaff.preimage Φ

end HodgeAtoms
