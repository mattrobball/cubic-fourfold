module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.LineBundle.Class
import all TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency.types false

/-- Denominator clearing from a finite affine nonvanishing-section cover produces a
projective-space immersion, with its canonical structure-map compatibility. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.affine_section_basis_gives_immersion.projective_chart_construction.child1"]
theorem HodgeAtoms.affine_section_basis_projective_map_is_immersion
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (m : ℕ) (U : Fin m → X.Opens) (s : Fin m → Γ(L.obj, ⊤))
    (hU : TopologicalSpace.IsOpenCover U)
    (hAffine : ∀ i, IsAffineOpen (U i))
    (hBasis : ∀ i, ∀ x : X, x ∈ U i ↔
      ∃ (V : X.Opens) (_ : x ∈ V)
        (e : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V),
          L.obj.presheaf.map V.leTop.op (s i) =
            Scheme.Modules.trivializationGenerator L.obj e) :
    ∃ (n : ℕ) (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)),
      IsImmersion j ∧
        j ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0))) = f := by
  classical
  -- Edge case m = 0: X is empty, so any morphism to P^0_k is an immersion.
  by_cases hm0 : m = 0
  · subst hm0
    have hXempty : IsEmpty X := ⟨fun x => by
      have hx : x ∈ (⊤ : X.Opens) := trivial
      rw [← hU.iSup_eq_top] at hx
      obtain ⟨i, -⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      exact i.elim0⟩
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 1) k
    have h01 : (0 : Γ(X, ⊤)) = 1 :=
      TopCat.Presheaf.section_ext X.sheaf ⊤ 0 1 fun x _ => isEmptyElim x
    let φ : MvPolynomial (Fin 1) k →+* Γ(X, ⊤) :=
      MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom (fun _ => 0)
    have hφ : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map φ = ⊤ := by
      rw [Ideal.eq_top_iff_one, ← h01]
      exact Ideal.zero_mem _
    let j : X ⟶ Proj 𝒜 := Proj.fromOfGlobalSections 𝒜 φ hφ
    refine ⟨0, j, ?_, ?_⟩
    · have hSurj : SurjectiveOnStalks j := ⟨fun x => isEmptyElim x⟩
      have hPre : IsPreimmersion j :=
        { stalkMap_surjective := hSurj.stalkMap_surjective
          isEmbedding := ⟨⟨Subsingleton.elim _ _⟩, fun x => isEmptyElim x⟩ }
      exact
        { toIsPreimmersion := hPre
          isLocallyClosed_range := by
            rw [Set.range_eq_empty]
            exact isClosed_empty.isLocallyClosed }
    · exact (X.openCoverOfIsOpenCover U hU).hom_ext _ _ fun i => i.elim0
  -- Step 1: Identify U i with L.obj.nonvanishingLocus (s i) and extract transition functions g i j.
  have hNonvan : ∀ i : Fin m, U i = L.obj.nonvanishingLocus (s i) := by
    intro i
    ext x
    constructor
    · intro hx
      obtain ⟨V, hxV, e, he⟩ := (hBasis i x).mp hx
      have hV : V = V ⊓ L.obj.nonvanishingLocus (s i) := by
        rw [← Scheme.Modules.nonvanishingLocus_map V.leTop (s i), he,
          Scheme.Modules.nonvanishingLocus_trivializationGenerator]
      have hx' : x ∈ V ⊓ L.obj.nonvanishingLocus (s i) := hV ▸ hxV
      exact hx'.2
    · intro hx
      refine (hBasis i x).mpr ?_
      let V : X.Opens := L.obj.nonvanishingLocus (s i)
      have hbij : ∀ (W : Over V),
          Function.Bijective fun r : Γ(X, W.left) =>
            r • L.obj.presheaf.map (W.hom ≫ V.leTop).op (s i) :=
        fun W => (Scheme.Modules.le_nonvanishingLocus_iff (s i) V.leTop).mp le_rfl W.left W.hom
      let eW (W : Over V) : Γ(X, W.left) ≃ₗ[Γ(X, W.left)] Γ(L.obj, W.left) :=
        LinearEquiv.ofBijective
          { toFun := fun r => r • L.obj.presheaf.map (W.hom ≫ V.leTop).op (s i)
            map_add' := fun r₁ r₂ => add_smul r₁ r₂ _
            map_smul' := fun r₁ r₂ => by
              simp only [RingHom.id_apply, smul_eq_mul, mul_smul] }
          (hbij W)
      have hnat_hom : ∀ {W₁ W₂ : (Over V)ᵒᵖ} (u : W₁ ⟶ W₂) (r : Γ(X, W₁.unop.left)),
          L.obj.presheaf.map u.unop.left.op (eW W₁.unop r) =
            eW W₂.unop (X.presheaf.map u.unop.left.op r) := by
        intro W₁ W₂ u r
        change L.obj.presheaf.map u.unop.left.op
            (r • L.obj.presheaf.map (W₁.unop.hom ≫ V.leTop).op (s i)) =
          X.presheaf.map u.unop.left.op r • L.obj.presheaf.map (W₂.unop.hom ≫ V.leTop).op (s i)
        rw [Scheme.Modules.map_smul L.obj u.unop.left]
        congr 1
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
        congr 2
      let φ_hom : SheafOfModules.unit (X.ringCatSheaf.over V) ⟶ L.obj.over V :=
        ⟨{ app := fun W =>
             let m := ModuleCat.ofHom (eW W.unop).toLinearMap
             m
           naturality := fun {W₁ W₂} u => by
             ext
             exact (hnat_hom u 1).symm }⟩
      let φ_inv : L.obj.over V ⟶ SheafOfModules.unit (X.ringCatSheaf.over V) :=
        ⟨{ app := fun W =>
             let m := ModuleCat.ofHom (eW W.unop).symm.toLinearMap
             m
           naturality := fun {W₁ W₂} u => by
             ext y
             apply (eW W₂.unop).injective
             change eW W₂.unop ((eW W₂.unop).symm (L.obj.presheaf.map u.unop.left.op y)) =
               eW W₂.unop (X.presheaf.map u.unop.left.op ((eW W₁.unop).symm y))
             rw [(eW W₂.unop).apply_symm_apply, ← hnat_hom u ((eW W₁.unop).symm y)]
             congr 1
             exact ((eW W₁.unop).apply_symm_apply y).symm }⟩
      let φ : SheafOfModules.unit (X.ringCatSheaf.over V) ≅ L.obj.over V :=
        { hom := φ_hom
          inv := φ_inv
          hom_inv_id := by
            ext W
            exact (eW W.unop).symm_apply_apply 1
          inv_hom_id := by
            ext W y
            exact (eW W.unop).apply_symm_apply y }
      let e : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V :=
        TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over V) ≪≫ φ
      refine ⟨V, hx, e, ?_⟩
      have hcoord : (Scheme.Modules.trivializationCoordinateIso L.obj e).inv = φ.hom := by
        dsimp only [Scheme.Modules.trivializationCoordinateIso, e]
        rw [Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.inv_hom_id_assoc]
      unfold Scheme.Modules.trivializationGenerator
      change L.obj.presheaf.map V.leTop.op (s i) =
        (Scheme.Modules.trivializationCoordinateIso L.obj e).inv.val.app
          (Opposite.op (Over.mk (𝟙 V))) (1 : Γ(X, V))
      rw [hcoord]
      change L.obj.presheaf.map V.leTop.op (s i) =
        (1 : Γ(X, V)) • L.obj.presheaf.map (𝟙 V ≫ V.leTop).op (s i)
      rw [one_smul, Category.id_comp]
  have hTrans : ∃ g : ∀ i : Fin m, Fin m → Γ(X, U i),
      (∀ i, g i i = 1) ∧
      (∀ i j, X.basicOpen (g i j) = U i ⊓ U j) ∧
      (∀ i j l,
        X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (g i l) =
          X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (g i j) *
            X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (g j l)) := by
    have hle : ∀ i : Fin m,
        U i ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map (U i).leTop.op (s i)) := by
      intro i
      rw [Scheme.Modules.nonvanishingLocus_map, ← hNonvan i, inf_idem]
    have hex : ∀ i j : Fin m, ∃ r : Γ(X, U i),
        r • L.obj.presheaf.map (U i).leTop.op (s i) = L.obj.presheaf.map (U i).leTop.op (s j) :=
      fun i j => Scheme.Modules.surjective_smul_of_le_nonvanishingLocus (hle i) _
    choose g hg using hex
    refine ⟨g, ?_, ?_, ?_⟩
    · intro i
      refine Scheme.Modules.injective_smul_of_le_nonvanishingLocus (hle i) ?_
      dsimp only
      rw [hg i i, one_smul]
    · intro i j
      rw [Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus (U i).leTop (s j) (hle i) (hg i j),
        ← hNonvan j]
    · intro i j l
      let p : U i ⊓ U j ⟶ U i := homOfLE inf_le_left
      let q : U i ⊓ U j ⟶ U j := homOfLE inf_le_right
      have hleij : U i ⊓ U j ≤ L.obj.nonvanishingLocus
          (L.obj.presheaf.map (p ≫ (U i).leTop).op (s i)) := by
        rw [Scheme.Modules.nonvanishingLocus_map, ← hNonvan i]
        exact le_inf le_rfl inf_le_left
      refine Scheme.Modules.injective_smul_of_le_nonvanishingLocus hleij ?_
      dsimp only
      have h1 : X.presheaf.map p.op (g i l) • L.obj.presheaf.map (p ≫ (U i).leTop).op (s i) =
          L.obj.presheaf.map (p ≫ (U i).leTop).op (s l) := by
        have h := congrArg (L.obj.presheaf.map p.op) (hg i l)
        rw [Scheme.Modules.map_smul L.obj p] at h
        simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using h
      have h2 : X.presheaf.map p.op (g i j) • L.obj.presheaf.map (p ≫ (U i).leTop).op (s i) =
          L.obj.presheaf.map (q ≫ (U j).leTop).op (s j) := by
        have h := congrArg (L.obj.presheaf.map p.op) (hg i j)
        rw [Scheme.Modules.map_smul L.obj p] at h
        have hpq : p ≫ (U i).leTop = q ≫ (U j).leTop := Subsingleton.elim _ _
        rw [← hpq]
        simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using h
      have h3 : X.presheaf.map q.op (g j l) • L.obj.presheaf.map (q ≫ (U j).leTop).op (s j) =
          L.obj.presheaf.map (q ≫ (U j).leTop).op (s l) := by
        have h := congrArg (L.obj.presheaf.map q.op) (hg j l)
        rw [Scheme.Modules.map_smul L.obj q] at h
        simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using h
      have hpq : p ≫ (U i).leTop = q ≫ (U j).leTop := Subsingleton.elim _ _
      change X.presheaf.map p.op (g i l) • L.obj.presheaf.map (p ≫ (U i).leTop).op (s i) =
        (X.presheaf.map p.op (g i j) * X.presheaf.map q.op (g j l)) •
          L.obj.presheaf.map (p ≫ (U i).leTop).op (s i)
      rw [h1, mul_comm, mul_smul, h2, h3, hpq]
  obtain ⟨g, hgi, hbasic, hcocycle⟩ := hTrans
  -- Step 2: Denominator clearing for a single element a ∈ Γ(X, U i).
  have hClear : ∀ (i : Fin m) (a : Γ(X, U i)),
      ∃ (d : ℕ) (b : ∀ j : Fin m, Γ(X, U j)),
        0 < d ∧ b i = a ∧
        ∀ j l,
          X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (b j) =
            (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j l)) ^ d *
              X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (b l) := by
    intro i a
    have hLoc_exists : ∀ (j : Fin m) (x : Γ(X, U j ⊓ U i)),
        ∃ (N : ℕ) (c : Γ(X, U j)),
          X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U i ≤ U j)).op c =
            (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U i ≤ U j)).op (g j i)) ^ N * x := by
      intro j x
      have haux : ∀ (W : X.Opens) (hW : W ≤ U j) (heq : X.basicOpen (g j i) = W) (y : Γ(X, W)),
          ∃ (N : ℕ) (c : Γ(X, U j)),
            X.presheaf.map (homOfLE hW).op c =
              (X.presheaf.map (homOfLE hW).op (g j i)) ^ N * y := by
        rintro W hW rfl y
        have := (hAffine j).isLocalization_basicOpen (g j i)
        obtain ⟨⟨c, ⟨_, N, rfl⟩⟩, hc⟩ := IsLocalization.surj (Submonoid.powers (g j i)) y
        refine ⟨N, c, ?_⟩
        rw [map_pow, mul_comm] at hc
        exact hc.symm
      exact haux (U j ⊓ U i) inf_le_left (hbasic j i) x
    have hLoc_zero : ∀ (j l : Fin m) (δ : Γ(X, U j ⊓ U l)),
        X.presheaf.map (homOfLE (inf_le_left : (U j ⊓ U l) ⊓ U i ≤ U j ⊓ U l)).op δ = 0 →
        ∃ M : ℕ,
          (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j i)) ^ M * δ = 0 := by
      intro j l δ hδ
      have hAff_jl : IsAffineOpen (U j ⊓ U l) := by
        rw [← hbasic j l]
        exact (hAffine j).basicOpen (g j l)
      let r : Γ(X, U j ⊓ U l) :=
        X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j i)
      have hbasic_r : X.basicOpen r = (U j ⊓ U l) ⊓ U i := by
        rw [X.basicOpen_res, hbasic j i]
        ext x
        exact ⟨fun ⟨⟨h1, h2⟩, _, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, h1, h3⟩⟩
      have haux : ∀ (W : X.Opens) (hW : W ≤ U j ⊓ U l) (heq : X.basicOpen r = W),
          X.presheaf.map (homOfLE hW).op δ = 0 → ∃ M : ℕ, r ^ M * δ = 0 := by
        rintro W hW rfl hδ'
        have := hAff_jl.isLocalization_basicOpen r
        have hzero : algebraMap Γ(X, U j ⊓ U l) Γ(X, X.basicOpen r) δ = 0 := hδ'
        obtain ⟨⟨_, M, rfl⟩, hM⟩ :=
          (IsLocalization.map_eq_zero_iff (Submonoid.powers r) Γ(X, X.basicOpen r) δ).mp hzero
        exact ⟨M, hM⟩
      exact haux ((U j ⊓ U l) ⊓ U i) inf_le_left hbasic_r hδ
    have hstep1 : ∀ j : Fin m, ∃ (N : ℕ) (c : Γ(X, U j)),
        X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U i ≤ U j)).op c =
          (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U i ≤ U j)).op (g j i)) ^ N *
            X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U i ≤ U i)).op a :=
      fun j => hLoc_exists j (X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U i ≤ U i)).op a)
    choose N₀ c₀ hc₀ using hstep1
    let N : ℕ := Finset.univ.sup N₀
    let c : ∀ j : Fin m, Γ(X, U j) :=
      fun j => if hji : j = i then hji ▸ a else (g j i) ^ (N - N₀ j) * c₀ j
    have hc_i : c i = a := by
      simp only [c, dite_true]
    have hc_res : ∀ j : Fin m,
        X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U i ≤ U j)).op (c j) =
          (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U i ≤ U j)).op (g j i)) ^ N *
            X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U i ≤ U i)).op a := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [c, dite_true, hgi j, map_one, one_pow, one_mul]
      · have hleN : N₀ j ≤ N := Finset.le_sup (Finset.mem_univ j)
        have hcj : c j = (g j i) ^ (N - N₀ j) * c₀ j := by
          dsimp only [c]
          split_ifs
          rfl
        rw [hcj, map_mul, map_pow, hc₀ j, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hleN]
    let δ : ∀ j l : Fin m, Γ(X, U j ⊓ U l) := fun j l =>
      X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (c j) -
        (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j l)) ^ N *
          X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (c l)
    have hδ_zero : ∀ j l : Fin m,
        X.presheaf.map (homOfLE (inf_le_left : (U j ⊓ U l) ⊓ U i ≤ U j ⊓ U l)).op (δ j l) = 0 := by
      intro j l
      let p1 : (U j ⊓ U l) ⊓ U i ⟶ U j ⊓ U l := homOfLE inf_le_left
      let pj : (U j ⊓ U l) ⊓ U i ⟶ U j ⊓ U i :=
        homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
      let pl : (U j ⊓ U l) ⊓ U i ⟶ U l ⊓ U i :=
        homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
      have hcj := congrArg (X.presheaf.map pj.op) (hc_res j)
      have hcl := congrArg (X.presheaf.map pl.op) (hc_res l)
      have hcoc := congrArg (X.presheaf.map p1.op) (hcocycle j l i)
      simp only [δ, map_sub, map_mul, map_pow] at hcj hcl hcoc ⊢
      have hcomp_eq : ∀ {W₁ W₂ W₃ : X.Opens} (u₁ : W₁ ⟶ W₂) (u₂ : W₂ ⟶ W₃) (v : W₁ ⟶ W₃)
          (z : Γ(X, W₃)),
          X.presheaf.map u₁.op (X.presheaf.map u₂.op z) = X.presheaf.map v.op z := by
        intro W₁ W₂ W₃ u₁ u₂ v z
        have : u₁ ≫ u₂ = v := Subsingleton.elim _ _
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, this]
      rw [hcomp_eq p1 (homOfLE inf_le_left) (pj ≫ homOfLE inf_le_left) (c j)]
      rw [hcomp_eq p1 (homOfLE inf_le_right) (pl ≫ homOfLE inf_le_left) (c l)]
      have hcj' : X.presheaf.map (pj ≫ homOfLE (inf_le_left : U j ⊓ U i ≤ U j)).op (c j) =
          (X.presheaf.map (pj ≫ homOfLE (inf_le_left : U j ⊓ U i ≤ U j)).op (g j i)) ^ N *
            X.presheaf.map (pj ≫ homOfLE (inf_le_right : U j ⊓ U i ≤ U i)).op a := by
        simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using hcj
      have hcl' : X.presheaf.map (pl ≫ homOfLE (inf_le_left : U l ⊓ U i ≤ U l)).op (c l) =
          (X.presheaf.map (pl ≫ homOfLE (inf_le_left : U l ⊓ U i ≤ U l)).op (g l i)) ^ N *
            X.presheaf.map (pl ≫ homOfLE (inf_le_right : U l ⊓ U i ≤ U i)).op a := by
        simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using hcl
      have hcoc' : X.presheaf.map (pj ≫ homOfLE (inf_le_left : U j ⊓ U i ≤ U j)).op (g j i) =
          X.presheaf.map (p1 ≫ homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j l) *
            X.presheaf.map (pl ≫ homOfLE (inf_le_left : U l ⊓ U i ≤ U l)).op (g l i) := by
        rw [← hcomp_eq p1 (homOfLE inf_le_left) (pj ≫ homOfLE inf_le_left) (g j i),
          ← hcomp_eq p1 (homOfLE inf_le_left) (p1 ≫ homOfLE inf_le_left) (g j l),
          ← hcomp_eq p1 (homOfLE inf_le_right) (pl ≫ homOfLE inf_le_left) (g l i)]
        exact hcoc
      have ha_eq : X.presheaf.map (pj ≫ homOfLE (inf_le_right : U j ⊓ U i ≤ U i)).op a =
          X.presheaf.map (pl ≫ homOfLE (inf_le_right : U l ⊓ U i ≤ U i)).op a := by
        congr 1
      rw [hcj', hcl', hcoc', ha_eq, mul_pow,
        hcomp_eq p1 (homOfLE inf_le_left) (p1 ≫ homOfLE inf_le_left) (g j l)]
      ring
    have hM_exists : ∀ p : Fin m × Fin m, ∃ M : ℕ,
        (X.presheaf.map (homOfLE (inf_le_left : U p.1 ⊓ U p.2 ≤ U p.1)).op (g p.1 i)) ^ M *
          δ p.1 p.2 = 0 :=
      fun p => hLoc_zero p.1 p.2 (δ p.1 p.2) (hδ_zero p.1 p.2)
    choose M₀ hM₀ using hM_exists
    let M : ℕ := Finset.univ.sup M₀ + 1
    let d : ℕ := N + M
    let b : ∀ j : Fin m, Γ(X, U j) := fun j => (g j i) ^ M * c j
    refine ⟨d, b, Nat.add_pos_right N (Nat.succ_pos _), ?_, ?_⟩
    · simp only [b, hgi i, one_pow, one_mul, hc_i]
    · intro j l
      have hleM : M₀ (j, l) ≤ M :=
        (Finset.le_sup (Finset.mem_univ (j, l))).trans (Nat.le_succ _)
      have hkill : (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j i)) ^ M *
          δ j l = 0 := by
        have hsplit : M = (M - M₀ (j, l)) + M₀ (j, l) := (Nat.sub_add_cancel hleM).symm
        rw [hsplit, pow_add, mul_assoc, hM₀ (j, l), mul_zero]
      have hdiff :
          X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (b j) -
            (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j l)) ^ d *
              X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (b l) = 0 := by
        simp only [b, d, map_mul, map_pow, pow_add]
        have hcoc := hcocycle j l i
        have hrewrite :
            (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j l)) ^ M *
              (X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (g l i)) ^ M =
            (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j i)) ^ M := by
          rw [← mul_pow, ← hcoc]
        calc
          (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j i)) ^ M *
              X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (c j) -
            (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j l)) ^ N *
              (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j l)) ^ M *
              ((X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (g l i)) ^ M *
                X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (c l))
            = (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j i)) ^ M *
                X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (c j) -
              ((X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j l)) ^ M *
                (X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (g l i)) ^ M) *
              ((X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j l)) ^ N *
                X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (c l)) := by ring
          _ = (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j i)) ^ M * δ j l := by
            rw [hrewrite]; simp only [δ]; ring
          _ = 0 := hkill
      exact sub_eq_zero.mp hdiff
  -- Step 3: Using LocallyOfFiniteType f, choose finitely many generators on each U i,
  -- clear denominators to a common degree d > 0, and include the m unit cocycles g j i ^ d.
  have hFamily :
      ∃ (n : ℕ) (d : ℕ) (c : Fin m → Fin (n + 1))
        (b : Fin (n + 1) → ∀ i : Fin m, Γ(X, U i)),
        0 < d ∧
        (∀ i j, b (c i) j = (g j i) ^ d) ∧
        (∀ α j l,
          X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (b α j) =
            (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j l)) ^ d *
              X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (b α l)) ∧
        (∀ i,
          letI : Algebra k Γ(X, U i) :=
            ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ (U i) le_top).hom.toAlgebra
          Algebra.adjoin k (Set.range fun α => b α i) = ⊤) := by
    have hGens : ∀ i : Fin m, ∃ S : Finset Γ(X, U i),
        letI : Algebra k Γ(X, U i) :=
          ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ (U i) le_top).hom.toAlgebra
        Algebra.adjoin k (S : Set Γ(X, U i)) = ⊤ := by
      intro i
      have hft_app : (f.appLE ⊤ (U i) le_top).hom.FiniteType :=
        LocallyOfFiniteType.finiteType_appLE f (isAffineOpen_top (Spec (.of k))) (hAffine i) le_top
      have hft_inv : ((Scheme.ΓSpecIso (.of k)).inv.hom).FiniteType :=
        RingHom.FiniteType.of_surjective _
          ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of k)).inv).mp inferInstance).2
      have hft : ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ (U i) le_top).hom.FiniteType :=
        hft_app.comp hft_inv
      let : Algebra k Γ(X, U i) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ (U i) le_top).hom.toAlgebra
      have : Algebra.FiniteType k Γ(X, U i) := RingHom.finiteType_algebraMap.mp hft
      exact Algebra.FiniteType.out (R := k) (A := Γ(X, U i))
    choose S hS using hGens
    let ι := Fin m ⊕ (Σ i : Fin m, { a : Γ(X, U i) // a ∈ S i })
    have hcard_pos : 0 < Fintype.card ι := by
      have : Nonempty ι := ⟨Sum.inl ⟨0, Nat.pos_of_ne_zero hm0⟩⟩
      exact Fintype.card_pos
    let n : ℕ := Fintype.card ι - 1
    have hcard : Fintype.card ι = n + 1 := (Nat.sub_add_cancel hcard_pos).symm
    let eι : Fin (n + 1) ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
    have hClearP : ∀ p : (Σ i : Fin m, { a : Γ(X, U i) // a ∈ S i }),
        ∃ (d₀ : ℕ) (b₀ : ∀ j : Fin m, Γ(X, U j)),
          0 < d₀ ∧ b₀ p.1 = p.2.1 ∧
          ∀ j l,
            X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (b₀ j) =
              (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j l)) ^ d₀ *
                X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (b₀ l) :=
      fun p => hClear p.1 p.2.1
    choose d₀ b₀ hd₀ hb₀_eq hb₀_coc using hClearP
    let d : ℕ := max 1 (Finset.univ.sup d₀)
    have hd : 0 < d := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    let b_raw : ι → ∀ j : Fin m, Γ(X, U j)
      | Sum.inl i => fun j => (g j i) ^ d
      | Sum.inr p => fun j => (g j p.1) ^ (d - d₀ p) * b₀ p j
    let c : Fin m → Fin (n + 1) := fun i => eι.symm (Sum.inl i)
    let b : Fin (n + 1) → ∀ j : Fin m, Γ(X, U j) := fun α => b_raw (eι α)
    refine ⟨n, d, c, b, hd, ?_, ?_, ?_⟩
    · intro i j
      simp only [b, c, Equiv.apply_symm_apply, b_raw]
    · intro α j l
      cases hα : eι α with
      | inl i =>
        simp only [b, hα, b_raw, map_pow, hcocycle j l i, mul_pow]
      | inr p =>
        have hle : d₀ p ≤ d :=
          (Finset.le_sup (Finset.mem_univ p)).trans (le_max_right _ _)
        simp only [b, hα, b_raw, map_mul, map_pow, hb₀_coc p j l, hcocycle j l p.1, mul_pow]
        have hexp :
            (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j l)) ^ (d - d₀ p) *
              (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j l)) ^ (d₀ p) =
            (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j l)) ^ d := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        calc
          (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j l)) ^ (d - d₀ p) *
              (X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (g l p.1)) ^ (d - d₀ p) *
              ((X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j l)) ^ (d₀ p) *
                X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (b₀ p l))
            = ((X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j l)) ^ (d - d₀ p) *
                (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j l)) ^ (d₀ p)) *
              ((X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (g l p.1)) ^ (d - d₀ p) *
                X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (b₀ p l)) := by ring
          _ = (X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (g j l)) ^ d *
              ((X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (g l p.1)) ^ (d - d₀ p) *
                X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (b₀ p l)) := by
            rw [hexp]
    · intro i
      let : Algebra k Γ(X, U i) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ (U i) le_top).hom.toAlgebra
      rw [eq_top_iff, ← hS i]
      refine Algebra.adjoin_mono fun a ha => ?_
      refine ⟨eι.symm (Sum.inr ⟨i, ⟨a, ha⟩⟩), ?_⟩
      simp only [b, Equiv.apply_symm_apply, b_raw, hgi i, one_pow, one_mul, hb₀_eq]
  obtain ⟨n, d, c, b, hd, hbc, hbcocycle, hgen⟩ := hFamily
  -- Step 4: Construct the glued morphism j : X ⟶ Proj k[T_0,...,T_n] and verify IsImmersion
  -- and structure-map compatibility.
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  let 𝒰 := X.openCoverOfIsOpenCover U hU
  let k_to_Ui : ∀ i : Fin m, k →+* Γ(X, U i) :=
    fun i => ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ (U i) le_top).hom
  let φ_raw : ∀ i : Fin m, MvPolynomial (Fin (n + 1)) k →+* Γ(X, U i) :=
    fun i => MvPolynomial.eval₂Hom (k_to_Ui i) (fun α => b α i)
  let φ : ∀ i : Fin m, MvPolynomial (Fin (n + 1)) k →+* Γ((U i).toScheme, ⊤) :=
    fun i => (U i).topIso.inv.hom.comp (φ_raw i)
  have hX_mem : ∀ α : Fin (n + 1), (MvPolynomial.X α : MvPolynomial (Fin (n + 1)) k) ∈ 𝒜 1 :=
    fun α => (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X k α)
  have hφ_c : ∀ i : Fin m, φ i (MvPolynomial.X (c i)) = 1 := by
    intro i
    simp only [φ, φ_raw, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', hbc i i, hgi i, one_pow,
      map_one]
  have hunit : ∀ i : Fin m, IsUnit (φ i (MvPolynomial.X (c i))) := by
    intro i
    rw [hφ_c i]
    exact isUnit_one
  have hφ : ∀ i : Fin m, (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map (φ i) = ⊤ := by
    intro i
    rw [Ideal.eq_top_iff_one, ← hφ_c i]
    exact Ideal.mem_map_of_mem (φ i)
      (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 Nat.zero_lt_one (hX_mem (c i)))
  let j_loc : ∀ i : Fin m, (U i).toScheme ⟶ Proj 𝒜 :=
    fun i => Proj.fromOfGlobalSections 𝒜 (φ i) (hφ i)
  -- Helper for evaluating a homogeneous polynomial after scaling all variables by u.
  have heval₂_scale : ∀ {R : Type u} [CommRing R] (ψ : k →+* R) (v : Fin (n + 1) → R) (u : R)
      {p : MvPolynomial (Fin (n + 1)) k} {r : ℕ}, p ∈ 𝒜 r →
      MvPolynomial.eval₂ ψ (fun α => u * v α) p = u ^ r * MvPolynomial.eval₂ ψ v p := by
    intro R _ ψ v u p r hp
    have hhom : p.IsHomogeneous r := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hp
    rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hdeg : ∑ α ∈ e.support, e α = r := by
      have h := hhom (MvPolynomial.mem_support_iff.mp he)
      rw [Finsupp.weight_apply, Finsupp.sum] at h
      simpa using h
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
    ring
  -- Helper relating (X.homOfLE h).appTop to X.presheaf.map (homOfLE h).op via topIso.
  have hhomOfLE_appTop : ∀ {W₁ W₂ : X.Opens} (h : W₁ ≤ W₂),
      W₂.topIso.inv ≫ (X.homOfLE h).appTop =
        X.presheaf.map (homOfLE h).op ≫ W₁.topIso.inv := by
    intro W₁ W₂ h
    simp only [Scheme.Opens.topIso_inv, Scheme.homOfLE_appTop]
    change X.presheaf.map _ ≫ X.presheaf.map _ = X.presheaf.map _ ≫ X.presheaf.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg X.presheaf.map (Subsingleton.elim _ _)
  -- Gluing compatibility on overlaps U i ⊓ U l.
  have hglue : ∀ i l : Fin m,
      Limits.pullback.fst (𝒰.f i) (𝒰.f l) ≫ j_loc i =
        Limits.pullback.snd (𝒰.f i) (𝒰.f l) ≫ j_loc l := by
    intro i l
    have hrange : Set.range (U i ⊓ U l).ι =
        Set.range (Limits.pullback.fst (U i).ι (U l).ι ≫ (U i).ι) := by
      rw [IsOpenImmersion.range_pullback_to_base_of_left]
      simp [Scheme.Opens.range_ι]
    let e_il : (U i ⊓ U l).toScheme ≅ Limits.pullback (U i).ι (U l).ι :=
      IsOpenImmersion.isoOfRangeEq (U i ⊓ U l).ι
        (Limits.pullback.fst (U i).ι (U l).ι ≫ (U i).ι) hrange
    have he_fst : e_il.hom ≫ Limits.pullback.fst (U i).ι (U l).ι = X.homOfLE inf_le_left := by
      rw [← cancel_mono (U i).ι, Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac,
        Scheme.homOfLE_ι]
    have he_snd : e_il.hom ≫ Limits.pullback.snd (U i).ι (U l).ι = X.homOfLE inf_le_right := by
      rw [← cancel_mono (U l).ι, Category.assoc, ← Limits.pullback.condition,
        ← Category.assoc, he_fst, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
    change Limits.pullback.fst (U i).ι (U l).ι ≫ j_loc i =
      Limits.pullback.snd (U i).ι (U l).ι ≫ j_loc l
    rw [← cancel_epi e_il.hom, reassoc_of% he_fst, reassoc_of% he_snd]
    dsimp only [j_loc]
    rw [Proj.fromOfGlobalSections_naturality, Proj.fromOfGlobalSections_naturality]
    let p_il : U i ⊓ U l ⟶ U i := homOfLE inf_le_left
    let q_il : U i ⊓ U l ⟶ U l := homOfLE inf_le_right
    let u_val : Γ(X, U i ⊓ U l) := (X.presheaf.map p_il.op (g i l)) ^ d
    let u_inv : Γ(X, U i ⊓ U l) := (X.presheaf.map q_il.op (g l i)) ^ d
    have huv : u_val * u_inv = 1 := by
      simp only [u_val, u_inv, p_il, q_il, ← mul_pow, ← hcocycle i l i, hgi i, map_one, one_pow]
    let u : Γ(X, U i ⊓ U l)ˣ := Units.mkOfMulEqOne u_val u_inv huv
    let c_unit : Γ((U i ⊓ U l).toScheme, ⊤)ˣ :=
      Units.map (U i ⊓ U l).topIso.inv.hom.toMonoidHom u
    have hscale : ∀ (r : ℕ) (p : MvPolynomial (Fin (n + 1)) k), p ∈ 𝒜 r →
        ((X.homOfLE (inf_le_left : U i ⊓ U l ≤ U i)).appTop.hom.comp (φ i)) p =
          (c_unit : Γ((U i ⊓ U l).toScheme, ⊤)) ^ r *
            ((X.homOfLE (inf_le_right : U i ⊓ U l ≤ U l)).appTop.hom.comp (φ l)) p := by
      intro r p hp
      have hleft : ((X.homOfLE (inf_le_left : U i ⊓ U l ≤ U i)).appTop.hom.comp (φ i)) p =
          (U i ⊓ U l).topIso.inv.hom (X.presheaf.map p_il.op (φ_raw i p)) := by
        have hcomp := congrArg (fun t => t.hom (φ_raw i p)) (hhomOfLE_appTop (inf_le_left : U i ⊓ U l ≤ U i))
        simpa only [φ, RingHom.comp_apply, CommRingCat.hom_comp] using hcomp
      have hright : ((X.homOfLE (inf_le_right : U i ⊓ U l ≤ U l)).appTop.hom.comp (φ l)) p =
          (U i ⊓ U l).topIso.inv.hom (X.presheaf.map q_il.op (φ_raw l p)) := by
        have hcomp := congrArg (fun t => t.hom (φ_raw l p)) (hhomOfLE_appTop (inf_le_right : U i ⊓ U l ≤ U l))
        simpa only [φ, RingHom.comp_apply, CommRingCat.hom_comp] using hcomp
      rw [hleft, hright]
      have hcu : (c_unit : Γ((U i ⊓ U l).toScheme, ⊤)) = (U i ⊓ U l).topIso.inv.hom u_val := rfl
      rw [hcu, ← map_pow, ← map_mul]
      congr 1
      have hbase_eq : (X.presheaf.map p_il.op).hom.comp (k_to_Ui i) =
          (X.presheaf.map q_il.op).hom.comp (k_to_Ui l) := by
        have h1 : f.appLE ⊤ (U i) le_top ≫ X.presheaf.map p_il.op =
            f.appLE ⊤ (U i ⊓ U l) le_top :=
          f.appLE_map le_top p_il.op
        have h2 : f.appLE ⊤ (U l) le_top ≫ X.presheaf.map q_il.op =
            f.appLE ⊤ (U i ⊓ U l) le_top :=
          f.appLE_map le_top q_il.op
        change ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ (U i) le_top ≫
            X.presheaf.map p_il.op).hom =
          ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ (U l) le_top ≫
            X.presheaf.map q_il.op).hom
        rw [h1, h2]
      have hL : X.presheaf.map p_il.op (φ_raw i p) =
          MvPolynomial.eval₂ ((X.presheaf.map p_il.op).hom.comp (k_to_Ui i))
            (fun α => u_val * X.presheaf.map q_il.op (b α l)) p := by
        change (X.presheaf.map p_il.op).hom (MvPolynomial.eval₂ (k_to_Ui i) (fun α => b α i) p) = _
        rw [MvPolynomial.hom_eval₂]
        congr 1
        funext α
        exact hbcocycle α i l
      have hR : X.presheaf.map q_il.op (φ_raw l p) =
          MvPolynomial.eval₂ ((X.presheaf.map q_il.op).hom.comp (k_to_Ui l))
            (fun α => X.presheaf.map q_il.op (b α l)) p := by
        change (X.presheaf.map q_il.op).hom (MvPolynomial.eval₂ (k_to_Ui l) (fun α => b α l) p) = _
        rw [MvPolynomial.hom_eval₂]
      rw [hL, hR, hbase_eq]
      exact heval₂_scale _ _ u_val hp
    exact TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling
      𝒜 _ _ c_unit hscale (by rw [← Ideal.map_map, hφ l, Ideal.map_top])
  let j : X ⟶ Proj 𝒜 := 𝒰.glueMorphisms j_loc hglue
  have hj_loc : ∀ i : Fin m, (U i).ι ≫ j = j_loc i :=
    fun i => 𝒰.ι_glueMorphisms j_loc hglue i
  -- Structure map compatibility.
  have hBase : j ≫ Proj.toSpecZero 𝒜 ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0))) = f := by
    refine 𝒰.hom_ext _ _ fun (i : Fin m) => ?_
    change (U i).ι ≫ j ≫ Proj.toSpecZero 𝒜 ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0))) = (U i).ι ≫ f
    rw [← Category.assoc, hj_loc i]
    dsimp only [j_loc]
    rw [Proj.fromOfGlobalSections_toSpecZero_assoc, ← Spec.map_comp]
    have hnat := Scheme.toSpecΓ_naturality ((U i).ι ≫ f)
    have hspec : (Spec (.of k)).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of k)).inv = 𝟙 (Spec (.of k)) := by
      rw [← Scheme.isoSpec_Spec_inv, Scheme.toSpecΓ_isoSpec_inv]
    have hUi_f : (U i).ι ≫ f =
        (U i).toScheme.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ ((U i).ι ≫ f).appTop) := by
      rw [Spec.map_comp, ← Category.assoc, ← hnat, Category.assoc, hspec, Category.comp_id]
    rw [hUi_f]
    congr 2
    apply CommRingCat.hom_ext
    ext a
    change (φ i) (MvPolynomial.C a) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ (U i).ι.appTop).hom a
    have happ : f.appTop ≫ (U i).ι.appTop = f.appLE ⊤ (U i) le_top ≫ (U i).topIso.inv := by
      rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv]
      simp only [Scheme.Hom.appTop, Scheme.Hom.appLE, Category.assoc, ← Functor.map_comp]
      congr 2
      change X.presheaf.map _ = X.presheaf.map _ ≫ X.presheaf.map _
      rw [← Functor.map_comp]
      exact congrArg X.presheaf.map (Subsingleton.elim _ _)
    rw [happ]
    simp only [φ, φ_raw, k_to_Ui, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
      CommRingCat.hom_comp, Category.assoc]
  -- Preimage of each standard chart D_+(X_{c i}) is U i.
  let V : Fin m → (Proj 𝒜).Opens := fun i => Proj.basicOpen 𝒜 (MvPolynomial.X (c i))
  have hpre : ∀ i : Fin m, j ⁻¹ᵁ V i = U i := by
    intro i
    ext x
    have hx_cov : x ∈ (⊤ : X.Opens) := trivial
    rw [← hU.iSup_eq_top] at hx_cov
    obtain ⟨l, hxl⟩ := TopologicalSpace.Opens.mem_iSup.mp hx_cov
    let y : (U l).toScheme := ⟨x, hxl⟩
    have h1 : x ∈ j ⁻¹ᵁ V i ↔ y ∈ j_loc l ⁻¹ᵁ V i := by
      change j x ∈ V i ↔ j_loc l y ∈ V i
      rw [← hj_loc l]
      rfl
    change x ∈ j ⁻¹ᵁ V i ↔ x ∈ U i
    rw [h1]
    dsimp only [j_loc, V]
    rw [Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 (φ l) (hφ l) Nat.zero_lt_one (hX_mem (c i))]
    have hφ_ci : φ l (MvPolynomial.X (c i)) = (U l).topIso.inv.hom ((g l i) ^ d) := by
      simp only [φ, φ_raw, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', hbc i l]
    rw [hφ_ci, map_pow, Scheme.basicOpen_pow _ _ hd]
    have hbasic_top : y ∈ (U l).toScheme.basicOpen ((U l).topIso.inv.hom (g l i)) ↔
        x ∈ X.basicOpen (g l i) := by
      have hι : (U l).ι ⁻¹ᵁ X.basicOpen (g l i) =
          (U l).toScheme.basicOpen ((U l).topIso.inv.hom (g l i)) := by
        rw [Scheme.preimage_basicOpen]
        have htop : (U l).ι ⁻¹ᵁ U l = ⊤ := by
          ext z
          exact ⟨fun _ => trivial, fun _ => z.2⟩
        have happ : (U l).ι.app (U l) = (U l).topIso.inv ≫
            (U l).toScheme.presheaf.map (eqToHom htop).op := by
          rw [Scheme.Opens.ι_app_self, Scheme.Opens.topIso_inv]
          change X.presheaf.map _ = X.presheaf.map _ ≫ X.presheaf.map _
          rw [← Functor.map_comp]
          exact congrArg X.presheaf.map (Subsingleton.elim _ _)
        rw [happ]
        change (U l).toScheme.basicOpen ((U l).toScheme.presheaf.map (eqToHom htop).op
            ((U l).topIso.inv.hom (g l i))) = _
        rw [Scheme.basicOpen_res_eq]
      rw [← hι]
      rfl
    rw [hbasic_top, hbasic l i]
    exact ⟨fun h => h.2, fun h => ⟨hxl, h⟩⟩
  -- For each i, j ∣_ V i is a closed immersion.
  have hClosed_Vi : ∀ i : Fin m, IsClosedImmersion (j ∣_ V i) := by
    intro i
    have hsurj : Function.Surjective (HomogeneousLocalization.Away.lift 𝒜 (φ i) (hunit i)) := by
      let : Algebra k Γ(X, U i) := (k_to_Ui i).toAlgebra
      intro z
      obtain ⟨w, rfl⟩ :=
        ((ConcreteCategory.isIso_iff_bijective (U i).topIso.inv).mp inferInstance).2 z
      have hw : w ∈ Algebra.adjoin k (Set.range fun α => b α i) := by
        rw [hgen i]; trivial
      change (U i).topIso.inv.hom w ∈ (HomogeneousLocalization.Away.lift 𝒜 (φ i) (hunit i)).range
      induction hw using Algebra.adjoin_induction with
      | mem r hr =>
        obtain ⟨α, rfl⟩ := hr
        refine ⟨HomogeneousLocalization.Away.mk 𝒜 (hX_mem (c i)) 1 (MvPolynomial.X α)
          (by simpa using hX_mem α), ?_⟩
        rw [HomogeneousLocalization.Away.lift_mk]
        have hu1 : (hunit i).unit = 1 := Units.ext (hφ_c i)
        rw [hu1, one_pow, inv_one, Units.val_one, mul_one]
        simp [φ, φ_raw]
      | algebraMap r =>
        refine ⟨algebraMap (𝒜 0) (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (c i)))
          (algebraMap k (𝒜 0) r), ?_⟩
        rw [HomogeneousLocalization.Away.lift_algebraMap, SetLike.GradeZero.coe_algebraMap,
          MvPolynomial.algebraMap_eq]
        simp only [φ, φ_raw, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
        rfl
      | add x₁ x₂ _ _ hx₁ hx₂ =>
        rw [map_add]
        exact add_mem hx₁ hx₂
      | mul x₁ x₂ _ _ hx₁ hx₂ =>
        rw [map_mul]
        exact mul_mem hx₁ hx₂
    have hClosedSpec : IsClosedImmersion
        (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.lift 𝒜 (φ i) (hunit i)))) :=
      IsClosedImmersion.spec_of_surjective _ hsurj
    have hAff_Ui : IsAffine (U i).toScheme := hAffine i
    have hIso_toSpec : IsIso (U i).toScheme.toSpecΓ :=
      inferInstanceAs (IsIso (U i).toScheme.isoSpec.hom)
    have hfac : (X.isoOfEq (hpre i)).inv ≫ (j ∣_ V i) ≫
        (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X (c i)) (hX_mem (c i)) Nat.zero_lt_one).hom =
        (U i).toScheme.toSpecΓ ≫
          Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.lift 𝒜 (φ i) (hunit i))) := by
      rw [← cancel_mono (Proj.awayι 𝒜 (MvPolynomial.X (c i)) (hX_mem (c i)) Nat.zero_lt_one)]
      simp only [Category.assoc]
      have hlift := Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift (𝒜 := 𝒜) (φ i) (hφ i)
        Nat.zero_lt_one (hX_mem (c i)) (hunit i)
      refine Eq.trans ?_ hlift
      change (X.isoOfEq (hpre i)).inv ≫ (j ∣_ V i) ≫
        (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X (c i)) (hX_mem (c i)) Nat.zero_lt_one).hom ≫
        (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X (c i)) (hX_mem (c i)) Nat.zero_lt_one).inv ≫
        (V i).ι = j_loc i
      rw [Iso.hom_inv_id_assoc, morphismRestrict_ι, Scheme.isoOfEq_inv_ι_assoc, hj_loc i]
    have hEq : j ∣_ V i =
        (X.isoOfEq (hpre i)).hom ≫
          ((U i).toScheme.toSpecΓ ≫
            Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.lift 𝒜 (φ i) (hunit i)))) ≫
          (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X (c i)) (hX_mem (c i)) Nat.zero_lt_one).inv := by
      rw [← hfac]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hEq]
    haveI := hClosedSpec
    haveI := hIso_toSpec
    haveI : IsClosedImmersion ((X.isoOfEq (hpre i)).hom) := inferInstance
    haveI : IsClosedImmersion
        ((Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X (c i)) (hX_mem (c i)) Nat.zero_lt_one).inv) :=
      inferInstance
    haveI : IsClosedImmersion ((U i).toScheme.toSpecΓ) := inferInstance
    haveI : IsClosedImmersion
        (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.lift 𝒜 (φ i) (hunit i)))) :=
      hClosedSpec
    haveI : IsClosedImmersion
        ((U i).toScheme.toSpecΓ ≫
          Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.lift 𝒜 (φ i) (hunit i)))) :=
      @IsClosedImmersion.comp _ _ _ _ _ inferInstance hClosedSpec
    haveI : IsClosedImmersion
        (((U i).toScheme.toSpecΓ ≫
            Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.lift 𝒜 (φ i) (hunit i)))) ≫
          (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X (c i)) (hX_mem (c i)) Nat.zero_lt_one).inv) :=
      IsClosedImmersion.comp _ _
    haveI : IsClosedImmersion
        ((X.isoOfEq (hpre i)).hom ≫
          (((U i).toScheme.toSpecΓ ≫
              Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.lift 𝒜 (φ i) (hunit i)))) ≫
            (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X (c i)) (hX_mem (c i)) Nat.zero_lt_one).inv)) :=
      IsClosedImmersion.comp _ _
    infer_instance
  -- Glue over W = ⨆ i, V i to get j = j_W ≫ W.ι with IsClosedImmersion j_W.
  let W : (Proj 𝒜).Opens := ⨆ i : Fin m, V i
  have hjW : j ⁻¹ᵁ W = ⊤ := by
    rw [← hU.iSup_eq_top]
    simp only [W, TopologicalSpace.Opens.map_iSup, Function.comp_apply]
    exact iSup_congr hpre
  let j_W : X ⟶ W.toScheme := X.topIso.inv ≫ (X.isoOfEq hjW).inv ≫ (j ∣_ W)
  have hj_fac : j_W ≫ W.ι = j := by
    simp only [j_W, Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_inv_ι_assoc]
    rw [← Scheme.topIso_hom, Iso.inv_hom_id_assoc]
  have hClosed_W : IsClosedImmersion j_W := by
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion)
      (fun i : Fin m => W.ι ⁻¹ᵁ V i) ?_ ?_
    · ext x
      simp
      exact TopologicalSpace.Opens.mem_iSup.mp x.2
    · intro i
      have hViW : V i ≤ W := le_iSup V i
      have hIso_W : IsIso (W.ι ∣_ V i) := by
        rw [isIso_iff_isOpenImmersion_and_surjective]
        refine ⟨inferInstance, ⟨fun y => ?_⟩⟩
        refine ⟨⟨⟨y.1, hViW y.2⟩, y.2⟩, by rw [morphismRestrict_base]; rfl⟩
      have hpre_eq : j_W ⁻¹ᵁ (W.ι ⁻¹ᵁ V i) = j ⁻¹ᵁ V i := by
        rw [← Scheme.Hom.comp_preimage, hj_fac]
      have hEq : j_W ∣_ (W.ι ⁻¹ᵁ V i) = (X.isoOfEq hpre_eq).hom ≫ (j ∣_ V i) ≫ inv (W.ι ∣_ V i) := by
        rw [← cancel_mono (W.ι ⁻¹ᵁ V i).ι, ← cancel_mono W.ι]
        simp only [Category.assoc]
        simp [← morphismRestrict_ι, Scheme.isoOfEq_hom_ι, hj_fac, IsIso.inv_hom_id_assoc]
        simp [morphismRestrict_ι, Scheme.isoOfEq_hom_ι, hj_fac]
      have hC : IsClosedImmersion (j ∣_ V i) := hClosed_Vi i
      rw [hEq]
      haveI := hC
      haveI : IsClosedImmersion ((X.isoOfEq hpre_eq).hom) := inferInstance
      haveI : IsClosedImmersion (inv (W.ι ∣_ V i)) := inferInstance
      haveI : IsClosedImmersion ((j ∣_ V i) ≫ inv (W.ι ∣_ V i)) :=
        IsClosedImmersion.comp _ _
      haveI : IsClosedImmersion
          ((X.isoOfEq hpre_eq).hom ≫ (j ∣_ V i) ≫ inv (W.ι ∣_ V i)) :=
        IsClosedImmersion.comp _ _
      infer_instance
  refine ⟨n, j, ?_, hBase⟩
  rw [← hj_fac]
  exact IsImmersion.comp _ _
