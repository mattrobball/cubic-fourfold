module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L1c_section
public import StacksFrontier.AlgebraicGeometry.Properties.QuasiAffine

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A section of the marking line bundle which is locally a local equation times a local basis is
regular: only the zero function annihilates it, over every open. -/
theorem eq_zero_of_smul_markingSection_eq_zero {S : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily S n) (i : Fin n)
    (σ : Γ((markingSectionLineBundle P i).obj, ⊤))
    (hσ : ∀ x : P.total,
      ∃ (U : P.total.affineOpens) (g : Γ(P.total, U))
        (e : Γ((markingSectionLineBundle P i).obj, U)),
        x ∈ (U : P.total.Opens) ∧ IsSMulRegular Γ(P.total, U) g ∧
        (P.marking i).ker.ideal U = Ideal.span {g} ∧
        (markingSectionLineBundle P i).obj.presheaf.map (homOfLE le_top).op σ = g • e ∧
        ∀ (W : P.total.Opens) (h : W ≤ (U : P.total.Opens))
          (s : Γ((markingSectionLineBundle P i).obj, W)),
          ∃! a : Γ(P.total, W),
            s = a • (markingSectionLineBundle P i).obj.presheaf.map (homOfLE h).op e)
    (W : P.total.Opens) (a : Γ(P.total, W))
    (ha : a • (markingSectionLineBundle P i).obj.presheaf.map
      (homOfLE (le_top : W ≤ ⊤)).op σ = 0) :
    a = 0 := by
  let L : P.total.Modules := (markingSectionLineBundle P i).obj
  have key : ∀ x : W, ∃ (V : P.total.Opens) (hVW : V ≤ W), (x : P.total) ∈ V ∧
      P.total.presheaf.map (homOfLE hVW).op a = 0 := by
    intro x
    obtain ⟨U, g, e, hxU, hg, -, hσg, hframe⟩ := hσ x
    obtain ⟨f, hf, hxf⟩ := U.2.exists_basicOpen_le (V := (U : P.total.Opens) ⊓ W)
      ⟨x, hxU, x.2⟩ hxU
    have hVU : P.total.basicOpen f ≤ (U : P.total.Opens) := hf.trans inf_le_left
    have hVW : P.total.basicOpen f ≤ W := hf.trans inf_le_right
    refine ⟨P.total.basicOpen f, hVW, hxf, ?_⟩
    let V := P.total.basicOpen f
    let ρ : Γ(P.total, U) →+* Γ(P.total, V) := (P.total.presheaf.map (homOfLE hVU).op).hom
    let g' : Γ(P.total, V) := ρ g
    let a' : Γ(P.total, V) := P.total.presheaf.map (homOfLE hVW).op a
    have hg' : g' ∈ nonZeroDivisors Γ(P.total, V) := by
      letI : Algebra Γ(P.total, U) Γ(P.total, V) := ρ.toAlgebra
      haveI : IsLocalization.Away f Γ(P.total, V) := U.2.isLocalization_basicOpen f
      have h2 : g ∈ nonZeroDivisors Γ(P.total, U) := by
        refine mem_nonZeroDivisors_iff_right.mpr fun z hz ↦ hg ?_
        show g * z = g * 0
        rw [mul_comm, hz, mul_zero]
      exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers f) Γ(P.total, V) h2
    have h1 := congrArg (L.presheaf.map (homOfLE hVW).op) ha
    rw [map_zero, Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp] at h1
    have h2 : L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ =
        g' • L.presheaf.map (homOfLE hVU).op e := by
      have h := congrArg (L.presheaf.map (homOfLE hVU).op) hσg
      rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp] at h
      exact h
    have h3 : (a' * g') • L.presheaf.map (homOfLE hVU).op e = 0 := by
      rw [mul_smul, ← h2]
      exact h1
    obtain ⟨d, -, huniq⟩ := hframe V hVU 0
    have e1 : a' * g' = d := huniq _ (by exact h3.symm)
    have e2 : (0 : Γ(P.total, V)) = d := huniq _ (by exact (zero_smul _ _).symm)
    exact mem_nonZeroDivisors_iff_right.mp hg' a' (e1.trans e2.symm)
  choose V hVW hxV hzero using key
  refine TopCat.Sheaf.eq_of_locally_eq' P.total.sheaf V W (fun x ↦ homOfLE (hVW x))
    (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩) a 0 fun x ↦ ?_
  rw [map_zero]
  exact hzero x

/-- **L3: the simple pole.** Let `r` be a map from the total space of a pointed prestable family
to a scheme `Y` with `r_* O = O`, taking the `i`th marking to `δ`, and let `σ` be the canonical
section of the marking line bundle. For a function `f` on an open `W` of `Y` vanishing on `δ` and
a section `h` of the line bundle over the preimage of `W`, the section `f · h` is a unique function
on `W` times `σ`. -/
theorem existsUnique_smul_markingSection_of_comp_eq {S Y : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily S n) (i : Fin n)
    (r : P.total ⟶ Y) (hr : ∀ W : Y.Opens, IsIso (r.app W))
    (δ : S ⟶ Y) (hδ : P.marking i ≫ r = δ)
    (σ : Γ((markingSectionLineBundle P i).obj, ⊤))
    (hσ : ∀ x : P.total,
      ∃ (U : P.total.affineOpens) (g : Γ(P.total, U))
        (e : Γ((markingSectionLineBundle P i).obj, U)),
        x ∈ (U : P.total.Opens) ∧ IsSMulRegular Γ(P.total, U) g ∧
        (P.marking i).ker.ideal U = Ideal.span {g} ∧
        (markingSectionLineBundle P i).obj.presheaf.map (homOfLE le_top).op σ = g • e ∧
        ∀ (W : P.total.Opens) (h : W ≤ (U : P.total.Opens))
          (s : Γ((markingSectionLineBundle P i).obj, W)),
          ∃! a : Γ(P.total, W),
            s = a • (markingSectionLineBundle P i).obj.presheaf.map (homOfLE h).op e)
    (W : Y.Opens) (f : Γ(Y, W)) (hf : δ.app W f = 0)
    (h : Γ((markingSectionLineBundle P i).obj, r ⁻¹ᵁ W)) :
    ∃! ψ : Γ(Y, W), r.app W f • h =
      r.app W ψ • (markingSectionLineBundle P i).obj.presheaf.map
        (homOfLE (le_top : r ⁻¹ᵁ W ≤ ⊤)).op σ := by
  let L : P.total.Modules := (markingSectionLineBundle P i).obj
  let W' : P.total.Opens := r ⁻¹ᵁ W
  let fF : Γ(P.total, W') := r.app W f
  let h' : Γ(L, W') := h
  have hreg : ∀ (V : P.total.Opens) (a : Γ(P.total, V)),
      a • L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ = 0 → a = 0 :=
    fun V a ha ↦ eq_zero_of_smul_markingSection_eq_zero P i σ hσ V a ha
  have hcancel : ∀ (V : P.total.Opens) (a b : Γ(P.total, V)),
      a • L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ =
        b • L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ → a = b := by
    intro V a b hab
    refine sub_eq_zero.mp (hreg V (a - b) ?_)
    rw [sub_smul, hab, sub_self]
  -- the function exists locally
  have key : ∀ x : W', ∃ (V : P.total.Opens) (hVW : V ≤ W'), (x : P.total) ∈ V ∧
      ∃ φ : Γ(P.total, V), P.total.presheaf.map (homOfLE hVW).op fF •
          L.presheaf.map (homOfLE hVW).op h' =
        φ • L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ := by
    intro x
    obtain ⟨U, g, e, hxU, -, hIg, hσg, hframe⟩ := hσ x
    obtain ⟨k, hk, hxk⟩ := U.2.exists_basicOpen_le (V := (U : P.total.Opens) ⊓ W')
      ⟨x, hxU, x.2⟩ hxU
    have hVU : P.total.basicOpen k ≤ (U : P.total.Opens) := hk.trans inf_le_left
    have hVW : P.total.basicOpen k ≤ W' := hk.trans inf_le_right
    refine ⟨P.total.basicOpen k, hVW, hxk, ?_⟩
    let V : P.total.Opens := P.total.basicOpen k
    let ρ : Γ(P.total, U) →+* Γ(P.total, V) := (P.total.presheaf.map (homOfLE hVU).op).hom
    let g' : Γ(P.total, V) := ρ g
    let f' : Γ(P.total, V) := P.total.presheaf.map (homOfLE hVW).op fF
    have hIg' : (P.marking i).ker.ideal (P.total.affineBasicOpen k) = Ideal.span {g'} := by
      have h1 := (P.marking i).ker.map_ideal_basicOpen U k
      rw [hIg, Ideal.map_span, Set.image_singleton] at h1
      exact h1.symm
    have hfmark : (P.marking i).app V f' = 0 := by
      have h1 : (P.marking i).app V f' =
          S.presheaf.map ((TopologicalSpace.Opens.map (P.marking i).base).map
              (homOfLE hVW)).op
            ((P.marking i).app W' fF) := by
        exact ConcreteCategory.congr_hom ((P.marking i).naturality (homOfLE hVW).op) fF
      have h2 : (P.marking i).app W' fF = 0 := by
        have h3 : (P.marking i ≫ r).app W f = 0 := by
          subst hδ
          exact hf
        exact h3
      rw [h1, h2, map_zero]
    have hmem : f' ∈ (P.marking i).ker.ideal (P.total.affineBasicOpen k) := by
      haveI : IsClosedImmersion (P.marking i) := by
        haveI : IsProper P.toBase := P.prestableFamily.toIsProper
        haveI : IsClosedImmersion (P.marking i ≫ P.toBase) := by
          rw [P.marking_comp_toBase i]; infer_instance
        exact IsClosedImmersion.of_comp (P.marking i) P.toBase
      rw [Scheme.Hom.ker_apply (P.marking i) (P.total.affineBasicOpen k)]
      exact hfmark
    rw [hIg'] at hmem
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
    obtain ⟨c, hc, -⟩ := hframe V hVU (L.presheaf.map (homOfLE hVW).op h')
    refine ⟨a * c, ?_⟩
    have h2 : L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ =
        g' • L.presheaf.map (homOfLE hVU).op e := by
      have h3 := congrArg (L.presheaf.map (homOfLE hVU).op) hσg
      rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp] at h3
      exact h3
    change f' • L.presheaf.map (homOfLE hVW).op h' =
      (a * c) • L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ
    rw [h2, hc, ← ha, smul_smul, smul_smul]
    congr 1
    ring
  choose V hVW hxV φ hφ using key
  have hcover : W' ≤ iSup V := fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  -- the local functions glue
  have hres : ∀ (x : W') (Z : P.total.Opens) (hZ : Z ≤ V x),
      P.total.presheaf.map (homOfLE (hZ.trans (hVW x))).op fF •
          L.presheaf.map (homOfLE (hZ.trans (hVW x))).op h' =
        P.total.presheaf.map (homOfLE hZ).op (φ x) •
          L.presheaf.map (homOfLE (le_top : Z ≤ ⊤)).op σ := by
    intro x Z hZ
    have h1 := congrArg (L.presheaf.map (homOfLE hZ).op) (hφ x)
    simp only [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      at h1 ⊢
    exact h1
  have hcompat : TopCat.Presheaf.IsCompatible P.total.presheaf V φ := by
    intro x y
    refine hcancel _ _ _ ?_
    exact (hres x (V x ⊓ V y) inf_le_left).symm.trans (hres y (V x ⊓ V y) inf_le_right)
  obtain ⟨Φ0, hΦ, -⟩ := TopCat.Sheaf.existsUnique_gluing' P.total.sheaf V W'
    (fun x ↦ homOfLE (hVW x)) hcover φ hcompat
  let Φ : Γ(P.total, W') := Φ0
  have hΦσ : fF • h' = Φ • L.presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op σ := by
    refine TopCat.Sheaf.eq_of_locally_eq' ⟨L.presheaf, L.isSheaf⟩ V W'
      (fun x ↦ homOfLE (hVW x)) hcover _ _ fun x ↦ ?_
    change L.presheaf.map (homOfLE (hVW x)).op (fF • h') =
      L.presheaf.map (homOfLE (hVW x)).op
        (Φ • L.presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op σ)
    have hΦx : P.total.presheaf.map (homOfLE (hVW x)).op Φ = φ x := hΦ x
    rw [Scheme.Modules.map_smul, Scheme.Modules.map_smul, hΦx, hφ x,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  haveI := hr W
  have hbij := ConcreteCategory.bijective_of_isIso (r.app W)
  obtain ⟨ψ, hψ⟩ := hbij.2 Φ
  refine ⟨ψ, ?_, fun ψ' hψ' ↦ hbij.1 ?_⟩
  · show fF • h' = r.app W ψ • L.presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op σ
    rw [hψ]
    exact hΦσ
  · rw [hψ]
    exact hcancel _ _ _ (hψ'.symm.trans hΦσ)

end HodgeAtoms
