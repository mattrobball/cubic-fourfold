module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Scheme
import TauCeti.Topology.Sheaves.Stalks.FiniteFamilies
import StacksFrontier.Deformation.Examples.Geometric.SmoothingFitting

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms.Stack

/-- Near a point of a model, a factorization of the germ of a uniformizer in the stalk as a
unit times two powers lifts to an affine open neighborhood of the point, with the same
factorization in the coordinate ring of that neighborhood. -/
theorem exists_affine_open_sections_of_factorization
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra ℚ R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)} [SmoothOfRelativeDimension 1 toK]
    (M : TauCeti.Model R K C toK) {π : R} (x : M.total)
    (z : Fin 2 → M.total.presheaf.stalk x) (w : (M.total.presheaf.stalk x)ˣ)
    {a b : ℕ} (ha : 0 < a)
    (ht : ((Scheme.ΓSpecIso (.of R)).inv ≫ M.toBase.appTop ≫
        M.total.presheaf.germ ⊤ x trivial).hom π =
        (w : M.total.presheaf.stalk x) * z 0 ^ a * z 1 ^ b) :
    ∃ (V : M.total.Opens) (hV : IsAffineOpen V) (hxV : x ∈ V)
      (y0 y1 sw swi : Γ(M.total, V)),
        sw * swi = 1 ∧
        ((Scheme.ΓSpecIso (.of R)).inv ≫
            M.toBase.appLE ⊤ V (by simp)).hom π = sw * y0 ^ a * y1 ^ b ∧
        (M.total.presheaf.germ V x hxV).hom y0 = z 0 ∧
        (M.total.presheaf.germ V x hxV).hom y1 = z 1 ∧
        (M.total.presheaf.germ V x hxV).hom sw = (w : M.total.presheaf.stalk x) ∧
        (M.total.presheaf.germ V x hxV).hom swi =
          ((w⁻¹ : (M.total.presheaf.stalk x)ˣ) : M.total.presheaf.stalk x) := by
  classical
  let X := M.total
  let O := X.presheaf.stalk x
  -- Choose an affine open around `x`.
  obtain ⟨V0, hV0aff, hxV0, -⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset
      (X := X) (x := x) (U := ⊤) (by simp)
  -- Lift each stalk element to a section on some open neighborhood of `x`.
  obtain ⟨U0, hxU0, s0, hs0⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf (z 0)
  obtain ⟨U1, hxU1, s1, hs1⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf (z 1)
  obtain ⟨Uw, hxUw, sw0, hsw0⟩ :=
    TopCat.Presheaf.exists_germ_eq X.presheaf (w : M.total.presheaf.stalk x)
  obtain ⟨Uwi, hxUwi, swi0, hswi0⟩ :=
    TopCat.Presheaf.exists_germ_eq X.presheaf
      ((w⁻¹ : (M.total.presheaf.stalk x)ˣ) : M.total.presheaf.stalk x)
  let W0 : X.Opens := V0 ⊓ U0 ⊓ U1 ⊓ Uw ⊓ Uwi
  have hxW0 : x ∈ W0 := by
    simp only [W0, Set.mem_inter_iff, SetLike.mem_coe]
    exact ⟨⟨⟨⟨hxV0, hxU0⟩, hxU1⟩, hxUw⟩, hxUwi⟩
  -- Shrink to an affine basic open `V1` inside all four opens.
  obtain ⟨f1, hf1_le, hxf1⟩ :=
    hV0aff.exists_basicOpen_le (V := W0) ⟨x, hxW0⟩ hxV0
  let V1 : X.Opens := X.basicOpen f1
  have hV1aff : IsAffineOpen V1 := hV0aff.basicOpen f1
  have hxV1 : x ∈ V1 := hxf1
  have hV1U0 : V1 ≤ U0 := by
    intro y hy
    have h := hf1_le hy
    simp only [W0, Set.mem_inter_iff, SetLike.mem_coe] at h
    exact h.1.1.1.2
  have hV1U1 : V1 ≤ U1 := by
    intro y hy
    have h := hf1_le hy
    simp only [W0, Set.mem_inter_iff, SetLike.mem_coe] at h
    exact h.1.1.2
  have hV1Uw : V1 ≤ Uw := by
    intro y hy
    have h := hf1_le hy
    simp only [W0, Set.mem_inter_iff, SetLike.mem_coe] at h
    exact h.1.2
  have hV1Uwi : V1 ≤ Uwi := by
    intro y hy
    have h := hf1_le hy
    simp only [W0, Set.mem_inter_iff, SetLike.mem_coe] at h
    exact h.2
  -- Restrict the four sections to `V1`.
  let y0' : Γ(X, V1) := X.presheaf.map (homOfLE hV1U0).op s0
  let y1' : Γ(X, V1) := X.presheaf.map (homOfLE hV1U1).op s1
  let sw' : Γ(X, V1) := X.presheaf.map (homOfLE hV1Uw).op sw0
  let swi' : Γ(X, V1) := X.presheaf.map (homOfLE hV1Uwi).op swi0
  have hy0' : X.presheaf.germ V1 x hxV1 y0' = z 0 := by
    dsimp only [y0']
    have h := ConcreteCategory.congr_hom
      (TopCat.Presheaf.germ_res X.presheaf (homOfLE hV1U0) x hxV1) s0
    simpa only [ConcreteCategory.comp_apply] using h.trans hs0
  have hy1' : X.presheaf.germ V1 x hxV1 y1' = z 1 := by
    dsimp only [y1']
    have h := ConcreteCategory.congr_hom
      (TopCat.Presheaf.germ_res X.presheaf (homOfLE hV1U1) x hxV1) s1
    simpa only [ConcreteCategory.comp_apply] using h.trans hs1
  have hsw' : X.presheaf.germ V1 x hxV1 sw' = (w : M.total.presheaf.stalk x) := by
    dsimp only [sw']
    have h := ConcreteCategory.congr_hom
      (TopCat.Presheaf.germ_res X.presheaf (homOfLE hV1Uw) x hxV1) sw0
    simpa only [ConcreteCategory.comp_apply] using h.trans hsw0
  have hswi' : X.presheaf.germ V1 x hxV1 swi' =
      ((w⁻¹ : (M.total.presheaf.stalk x)ˣ) : M.total.presheaf.stalk x) := by
    dsimp only [swi']
    have h := ConcreteCategory.congr_hom
      (TopCat.Presheaf.germ_res X.presheaf (homOfLE hV1Uwi) x hxV1) swi0
    simpa only [ConcreteCategory.comp_apply] using h.trans hswi0
  -- The ring map from `R` to the sections on `V1`.
  let φHom : CommRingCat.of R ⟶ Γ(X, V1) :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ M.toBase.appLE ⊤ V1 (by simp)
  let ψTop : CommRingCat.of R ⟶ O :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ M.toBase.appTop ≫ X.presheaf.germ ⊤ x trivial
  have hφ_germ : φHom ≫ X.presheaf.germ V1 x hxV1 = ψTop := by
    dsimp only [φHom, ψTop]
    rw [Category.assoc]
    congr 1
    exact (Stacks.Deformation.Examples.Smoothing.appTop_germ_eq_appLE_germ
      (R) M.toBase x hxV1).symm
  -- Equality of the two relations in the stalk.
  let ρ : Γ(X, V1) →+* O := (X.presheaf.germ V1 x hxV1).hom
  have hρπ : ρ (φHom.hom π) = ψTop.hom π := by
    exact ConcreteCategory.congr_hom hφ_germ π
  have hrel_germ : ρ (φHom.hom π) = ρ (sw' * y0' ^ a * y1' ^ b) := by
    rw [hρπ]
    change ψTop.hom π = _
    rw [ht]
    dsimp only [ρ]
    rw [map_mul, map_mul, map_pow, map_pow, hsw', hy0', hy1']
  have hunit_germ : ρ (sw' * swi') = ρ (1 : Γ(X, V1)) := by
    dsimp only [ρ]
    rw [map_mul, map_one, hsw', hswi']
    have h := w.mul_inv
    exact_mod_cast h
  -- Witness both relations simultaneously on one neighborhood of `x`.
  let srel : Fin 2 → Γ(X, V1) := ![φHom.hom π, sw' * swi']
  let trel : Fin 2 → Γ(X, V1) := ![sw' * y0' ^ a * y1' ^ b, (1 : Γ(X, V1))]
  have hgerm_family : ∀ i : Fin 2,
      X.presheaf.germ V1 x hxV1 (srel i) = X.presheaf.germ V1 x hxV1 (trel i) := by
    intro i
    fin_cases i
    · exact hrel_germ
    · exact hunit_germ
  obtain ⟨W, hxW, aW, bW, hfamily⟩ :=
    TopCat.Presheaf.germ_eq_family (P := X.presheaf) (x := x) (ι := Fin 2)
      (U := V1) (V := V1) hxV1 hxV1 srel trel hgerm_family
  have hWV1 : W ≤ V1 := aW.le
  have hbW : bW = aW := Subsingleton.elim _ _
  rw [hbW] at hfamily
  -- Shrink once more to an affine basic open `V` inside `W`.
  obtain ⟨f2, hf2_le, hxf2⟩ :=
    hV1aff.exists_basicOpen_le (V := W) ⟨x, hxW⟩ hxV1
  let V : X.Opens := X.basicOpen f2
  have hVaff : IsAffineOpen V := hV1aff.basicOpen f2
  have hxV : x ∈ V := hxf2
  have hVW : V ≤ W := hf2_le
  have hVV1 : V ≤ V1 := X.basicOpen_le f2
  -- Restrict the sections from `V1` to `V`.
  let y0 : Γ(X, V) := X.presheaf.map (homOfLE hVV1).op y0'
  let y1 : Γ(X, V) := X.presheaf.map (homOfLE hVV1).op y1'
  let sw : Γ(X, V) := X.presheaf.map (homOfLE hVV1).op sw'
  let swi : Γ(X, V) := X.presheaf.map (homOfLE hVV1).op swi'
  have hmap_comp_apply (s : Γ(X, V1)) :
      X.presheaf.map (homOfLE hVV1).op s =
        X.presheaf.map (homOfLE hVW).op (X.presheaf.map aW.op s) := by
    have hfg : (homOfLE hVW ≫ aW : V ⟶ V1) = homOfLE hVV1 := Subsingleton.elim _ _
    have hop : (homOfLE hVV1).op = aW.op ≫ (homOfLE hVW).op := by
      rw [← op_comp, hfg]
    rw [hop, Functor.map_comp]
    rfl
  have hfamilyV : ∀ i : Fin 2,
      X.presheaf.map (homOfLE hVV1).op (srel i) =
        X.presheaf.map (homOfLE hVV1).op (trel i) := by
    intro i
    calc X.presheaf.map (homOfLE hVV1).op (srel i)
        = X.presheaf.map (homOfLE hVW).op (X.presheaf.map aW.op (srel i)) :=
          hmap_comp_apply (srel i)
      _ = X.presheaf.map (homOfLE hVW).op (X.presheaf.map aW.op (trel i)) := by
          rw [hfamily i]
      _ = X.presheaf.map (homOfLE hVV1).op (trel i) := (hmap_comp_apply (trel i)).symm
  -- The two relations in `Γ(X, V)`.
  let φHomV : CommRingCat.of R ⟶ Γ(X, V) :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ M.toBase.appLE ⊤ V (by simp)
  have hφ_restrict :
      X.presheaf.map (homOfLE hVV1).op (φHom.hom π) = φHomV.hom π := by
    have h := M.toBase.appLE_map (U := ⊤) (V := V1) (V' := V)
      (by simp) (homOfLE hVV1).op
    have h' := congrArg
      (fun g => g.hom ((Scheme.ΓSpecIso (.of R)).inv.hom π)) h
    simpa [φHom, φHomV, CommRingCat.hom_comp] using h'
  have hunit : sw * swi = 1 := by
    have h := hfamilyV 1
    dsimp only [srel, trel, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    have hleft : X.presheaf.map (homOfLE hVV1).op (sw' * swi') = sw * swi := by
      dsimp only [sw, swi, sw', swi']
      rw [map_mul]
    have hright : X.presheaf.map (homOfLE hVV1).op (1 : Γ(X, V1)) = 1 := by
      exact map_one (X.presheaf.map (homOfLE hVV1).op).hom
    rw [hleft, hright] at h
    exact h
  have hrel : φHomV.hom π = sw * y0 ^ a * y1 ^ b := by
    have h := hfamilyV 0
    dsimp only [srel, trel, Matrix.cons_val_zero] at h
    have hleft : X.presheaf.map (homOfLE hVV1).op (φHom.hom π) = φHomV.hom π :=
      hφ_restrict
    have hright :
        X.presheaf.map (homOfLE hVV1).op (sw' * y0' ^ a * y1' ^ b) =
          sw * y0 ^ a * y1 ^ b := by
      dsimp only [sw, y0, y1, sw', y0', y1']
      rw [map_mul, map_mul, map_pow, map_pow]
    rw [hleft, hright] at h
    exact h
  -- Germs of the restricted sections at `x`.
  have hy0 : (X.presheaf.germ V x hxV).hom y0 = z 0 := by
    dsimp only [y0]
    have h := ConcreteCategory.congr_hom
      (TopCat.Presheaf.germ_res X.presheaf (homOfLE hVV1) x hxV) y0'
    simpa only [ConcreteCategory.comp_apply] using h.trans hy0'
  have hy1 : (X.presheaf.germ V x hxV).hom y1 = z 1 := by
    dsimp only [y1]
    have h := ConcreteCategory.congr_hom
      (TopCat.Presheaf.germ_res X.presheaf (homOfLE hVV1) x hxV) y1'
    simpa only [ConcreteCategory.comp_apply] using h.trans hy1'
  have hsw : (X.presheaf.germ V x hxV).hom sw = (w : M.total.presheaf.stalk x) := by
    dsimp only [sw]
    have h := ConcreteCategory.congr_hom
      (TopCat.Presheaf.germ_res X.presheaf (homOfLE hVV1) x hxV) sw'
    simpa only [ConcreteCategory.comp_apply] using h.trans hsw'
  have hswi : (X.presheaf.germ V x hxV).hom swi =
      ((w⁻¹ : (M.total.presheaf.stalk x)ˣ) : M.total.presheaf.stalk x) := by
    dsimp only [swi]
    have h := ConcreteCategory.congr_hom
      (TopCat.Presheaf.germ_res X.presheaf (homOfLE hVV1) x hxV) swi'
    simpa only [ConcreteCategory.comp_apply] using h.trans hswi'
  exact ⟨V, hVaff, hxV, y0, y1, sw, swi, hunit, hrel, hy0, hy1, hsw, hswi⟩

end HodgeAtoms.Stack
