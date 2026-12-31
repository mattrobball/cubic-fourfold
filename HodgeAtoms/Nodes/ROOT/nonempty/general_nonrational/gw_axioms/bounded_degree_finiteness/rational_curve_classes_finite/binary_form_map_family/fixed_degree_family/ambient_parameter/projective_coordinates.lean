module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import Oka.AlgebraicGeometry.ProjectiveSpace.Twist
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.AlgebraicGeometry.Gluing
import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1.data_leaf1

@[expose] public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "std𝒜 " n => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ

private theorem nonvanishingLocus_pullback_coord (n : ℕ) (X : Scheme)
    (g : X ⟶ Proj (std𝒜 n)) (i : Fin (n + 1)) :
    let O1 : InvertibleSheaf (Proj (std𝒜 n)) :=
      ⟨Proj.twistingSheaf (std𝒜 n) 1, standardProjectiveO1_isInvertible n⟩
    let x := fun k : Fin (n + 1) ↦ Proj.toTwistingSheaf (std𝒜 n) (j := 1) rfl ⊤
      ⟨MvPolynomial.X k, MvPolynomial.isHomogeneous_X ℂ k⟩
    ((InvertibleSheaf.pullback g).obj O1).obj.nonvanishingLocus
      (g.pullbackSections O1.obj ⊤ (x i)) = g ⁻¹ᵁ Proj.basicOpen (std𝒜 n) (MvPolynomial.X i) := by
  extract_lets O1 x
  let D : Fin (n + 1) → (Proj (std𝒜 n)).Opens := fun k ↦ Proj.basicOpen (std𝒜 n) (MvPolynomial.X k)
  have hXdeg : ∀ k : Fin (n + 1), (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) ℂ) ∈ (std𝒜 n) 1 :=
    fun k ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X ℂ k)
  have hDcover : ⨆ k, D k = ⊤ :=
    Proj.iSup_basicOpen_eq_top (std𝒜 n) (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)
      (MvPolynomial.irrelevant_eq_span_X (Fin (n + 1)) ℂ).le
  have hO1_qcoh : O1.obj.IsQuasicoherent :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.isQuasicoherent_obj O1
  have hx_chartGen (k : Fin (n + 1)) :
      O1.obj.presheaf.map (D k).leTop.op (x k) =
        Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X k) (hXdeg k) (D k) le_rfl := by
    have h := Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator (𝒜 := std𝒜 n) 1
      ⟨MvPolynomial.X k, hXdeg k⟩ (hXdeg k)
    rw [← TauCeti.MvPolynomial.awayXRatio_def, TauCeti.MvPolynomial.awayXRatio_self,
      map_one, one_smul] at h
    exact (Proj.res_toTwistingSheaf rfl (D k).leTop _).trans h
  have hx_ratio (k l : Fin (n + 1)) :
      O1.obj.presheaf.map (D k).leTop.op (x l) =
        Proj.awayToSection (std𝒜 n) (MvPolynomial.X k) (TauCeti.MvPolynomial.awayXRatio k l) •
          O1.obj.presheaf.map (D k).leTop.op (x k) := by
    rw [hx_chartGen k]
    have h := Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator (𝒜 := std𝒜 n) 1
      ⟨MvPolynomial.X l, hXdeg l⟩ (hXdeg k)
    rw [← TauCeti.MvPolynomial.awayXRatio_def] at h
    exact (Proj.res_toTwistingSheaf rfl (D k).leTop _).trans h
  have : SheafOfModules.isInvertible (Proj (std𝒜 n)) O1.obj := O1.property
  let M' : X.Modules := (Scheme.Modules.pullback g).obj O1.obj
  have : SheafOfModules.isInvertible X M' :=
    SheafOfModules.isInvertible_pullback g O1.obj
  have hge (j : Fin (n + 1)) :
      g ⁻¹ᵁ D j ≤ M'.nonvanishingLocus (g.pullbackSections O1.obj ⊤ (x j)) := by
    intro z hz
    obtain ⟨V, t, hzV⟩ := Scheme.Modules.exists_mem_trivialization M' z
    obtain ⟨_, ⟨W', hW, rfl⟩, hzW, hWle⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (show z ∈ V ⊓ g ⁻¹ᵁ D j from ⟨hzV, hz⟩) (V ⊓ g ⁻¹ᵁ D j).isOpen
    let W : X.Opens := W'
    have hWV : W ≤ V := fun _ hy ↦ (hWle hy).1
    have hWD : W ≤ g ⁻¹ᵁ D j := fun _ hy ↦ (hWle hy).2
    have hgen_D : Submodule.span Γ(Proj (std𝒜 n), D j)
        {O1.obj.presheaf.map (D j).leTop.op (x j)} = ⊤ := by
      rw [hx_chartGen j]
      refine eq_top_iff.mpr fun m _ ↦ Submodule.mem_span_singleton.mpr ?_
      let c := Proj.twistingSheaf.chartSectionsLinearEquiv 1 (MvPolynomial.X j) (hXdeg j) (D j)
        le_rfl
      exact ⟨c.symm m, by
        rw [← Proj.twistingSheaf.chartSectionsLinearEquiv_apply, LinearEquiv.apply_symm_apply]⟩
    let f : W.toScheme ⟶ Proj (std𝒜 n) := W.ι ≫ g
    have hf_pre : f ⁻¹ᵁ D j = ⊤ := by
      ext y
      exact ⟨fun _ ↦ trivial, fun _ ↦ hWD y.2⟩
    have hW_aff : IsAffineOpen (f ⁻¹ᵁ D j) := by
      rw [hf_pre]
      have : IsAffine W.toScheme := hW
      exact isAffineOpen_top W.toScheme
    have hgen_f : Submodule.span Γ(W.toScheme, f ⁻¹ᵁ D j)
        {f.pullbackSections O1.obj (D j) (O1.obj.presheaf.map (D j).leTop.op (x j))} = ⊤ :=
      f.span_singleton_pullbackSections_eq_top O1.obj
        (Proj.isAffineOpen_basicOpen (std𝒜 n) (MvPolynomial.X j) (hXdeg j) one_pos) hW_aff hgen_D
    let e_triv : Γ(M', W) := M'.presheaf.map (homOfLE hWV).op
      (Scheme.Modules.trivializationGenerator M' t)
    have he_nonvan : M'.nonvanishingLocus e_triv = W := by
      rw [Scheme.Modules.nonvanishingLocus_map,
        Scheme.Modules.nonvanishingLocus_trivializationGenerator]
      exact inf_eq_left.mpr hWV
    have htop_le : (⊤ : W.toScheme.Opens) ≤ f ⁻¹ᵁ D j := hf_pre.ge
    let sW : Γ(M', W) := M'.presheaf.map W.leTop.op (g.pullbackSections O1.obj ⊤ (x j))
    have hcomp_s : ((Scheme.Modules.pullbackComp W.ι g).inv.app O1.obj).app ⊤
        (f.pullbackSectionsLE O1.obj (D j) ⊤ htop_le
          (O1.obj.presheaf.map (D j).leTop.op (x j))) =
        W.ι.pullbackSectionsLE M' W ⊤ (by simp) sW := by
      have h1 := Scheme.Hom.pullbackSectionsLE_comp g O1.obj (D j) W.ι W hWD
        (W := ⊤) (by simp) (O1.obj.presheaf.map (D j).leTop.op (x j))
      have h2 := Scheme.Hom.pullbackSectionsLE_map g O1.obj ⊤ W (by simp) (D j).leTop hWD (x j)
      exact h1.trans (congrArg _ (h2.trans (Scheme.Hom.pullbackSectionsLE_apply g O1.obj ⊤ W
        (by simp) (x j))))
    have hgen_W : ∃ c : Γ(X, W), c • sW = e_triv := by
      let y0 : Γ((Scheme.Modules.pullback W.ι).obj M', ⊤) :=
        W.ι.pullbackSectionsLE M' W ⊤ (by simp) e_triv
      let y1 : Γ((Scheme.Modules.pullback f).obj O1.obj, ⊤) :=
        ((Scheme.Modules.pullbackComp W.ι g).hom.app O1.obj).app ⊤ y0
      let y2 : Γ((Scheme.Modules.pullback f).obj O1.obj, f ⁻¹ᵁ D j) :=
        ((Scheme.Modules.pullback f).obj O1.obj).presheaf.map (eqToHom hf_pre).op y1
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hgen_f ▸ Submodule.mem_top (x := y2))
      let btop : Γ(W.toScheme, ⊤) := W.toScheme.presheaf.map (homOfLE htop_le).op b
      let c : Γ(X, W) := W.topIso.hom btop
      refine ⟨c, ?_⟩
      apply (Scheme.Modules.bijective_pullbackSectionsLE_ι M' W ⊤ rfl).1
      have hb_app : W.ι.appLE W ⊤ (by simp) c = btop := by
        change (W.ι.appLE W ⊤ (by simp)) (W.topIso.hom btop) = btop
        have hι : W.ι.appLE W ⊤ (by simp) = W.topIso.inv := by
          rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
          congr 1
        rw [hι]
        exact congrArg (fun φ : Γ(W.toScheme, ⊤) ⟶ Γ(W.toScheme, ⊤) ↦ φ btop)
          W.topIso.hom_inv_id
      rw [map_smulₛₗ, hb_app, ← hcomp_s]
      have hb_res : btop • f.pullbackSectionsLE O1.obj (D j) ⊤ htop_le
            (O1.obj.presheaf.map (D j).leTop.op (x j)) = y1 := by
        have h' := congrArg (((Scheme.Modules.pullback f).obj O1.obj).presheaf.map
          (homOfLE htop_le).op) hb
        rw [Scheme.Modules.map_smul, ← Scheme.Hom.pullbackSectionsLE_apply] at h'
        refine h'.trans ?_
        dsimp only [y2]
        rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
        have heq : homOfLE htop_le ≫ eqToHom hf_pre = 𝟙 ⊤ := Subsingleton.elim _ _
        rw [heq, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
      rw [← Scheme.Modules.Hom.app_smul ((Scheme.Modules.pullbackComp W.ι g).inv.app O1.obj) btop,
        hb_res]
      dsimp only [y1, y0]
      exact congrArg (fun φ : (Scheme.Modules.pullback W.ι).obj M' ⟶ _ ↦ φ.app ⊤ y0)
        ((Scheme.Modules.pullbackComp W.ι g).app O1.obj).hom_inv_id
    obtain ⟨c, hc⟩ := hgen_W
    have hle : W ≤ M'.nonvanishingLocus (g.pullbackSections O1.obj ⊤ (x j)) := by
      have hmap : M'.nonvanishingLocus sW =
          W ⊓ M'.nonvanishingLocus (g.pullbackSections O1.obj ⊤ (x j)) :=
        Scheme.Modules.nonvanishingLocus_map (M := M') (U := ⊤) (W := W) W.leTop
          (g.pullbackSections O1.obj ⊤ (x j))
      rw [← he_nonvan, ← hc, Scheme.Modules.nonvanishingLocus_smul, hmap]
      exact inf_le_right.trans inf_le_right
    exact hle hzW
  have hloc (j : Fin (n + 1)) :
      g ⁻¹ᵁ D j ⊓ M'.nonvanishingLocus (g.pullbackSections O1.obj ⊤ (x i)) =
        g ⁻¹ᵁ D j ⊓ g ⁻¹ᵁ D i := by
    have hrel := congrArg (g.pullbackSections O1.obj (D j)) (hx_ratio j i)
    rw [LinearMap.map_smulₛₗ (g.pullbackSections O1.obj (D j)),
      ← Scheme.Hom.pullbackSections_restrict, ← Scheme.Hom.pullbackSections_restrict] at hrel
    have hgen_j : g ⁻¹ᵁ D j ≤ M'.nonvanishingLocus
        (M'.presheaf.map ((Opens.map g.base).map (D j).leTop).op
          (g.pullbackSections O1.obj ⊤ (x j))) := by
      rw [Scheme.Modules.nonvanishingLocus_map (M := M')]
      exact le_inf le_rfl (hge j)
    have hbas := Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus (M := M')
      ((Opens.map g.base).map (D j).leTop) (g.pullbackSections O1.obj ⊤ (x i)) hgen_j hrel.symm
    rw [← hbas, ← Scheme.preimage_basicOpen, TauCeti.MvPolynomial.awayXRatio_def,
      Proj.basicOpen_awayToSection_mk (hXdeg j) 1 (MvPolynomial.X i)
        (by simpa using hXdeg i), Proj.basicOpen_mul, Scheme.Hom.preimage_inf]
  have hres : M'.nonvanishingLocus (g.pullbackSections O1.obj ⊤ (x i)) = g ⁻¹ᵁ D i := by
    ext z
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hDcover.symm ▸ Opens.mem_top (g.base z))
    have hzj : z ∈ g ⁻¹ᵁ D j := hj
    have h := congrArg (fun W : X.Opens ↦ z ∈ W) (hloc j)
    simpa only [SetLike.mem_coe, Opens.mem_inf, hzj, true_and] using iff_of_eq h
  exact hres

private theorem unique_classifying_morphism (n : ℕ) (X : Scheme)
    (p : X ⟶ Spec (.of ℂ)) (L : InvertibleSheaf X)
    (s : Fin (n + 1) → Γ(L.obj, ⊤))
    (hs : (⨆ i, L.obj.nonvanishingLocus (s i)) = ⊤) :
    let π : Proj (std𝒜 n) ⟶ Spec (.of ℂ) :=
      Proj.toSpecZero (std𝒜 n) ≫
        (Scheme.Spec.mapIso
          (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) ℂ).toCommRingCatIso.op).inv
    let x := fun k : Fin (n + 1) ↦ Proj.toTwistingSheaf (std𝒜 n) (j := 1) rfl ⊤
      ⟨MvPolynomial.X k, MvPolynomial.isHomogeneous_X ℂ k⟩
    ∀ (g₁ g₂ : X ⟶ Proj (std𝒜 n)),
      (g₁ ≫ π = p ∧ ∃ e : (Scheme.Modules.pullback g₁).obj (Proj.twistingSheaf (std𝒜 n) 1) ≅ L.obj,
        ∀ i, e.hom.app ⊤ (g₁.pullbackSections (Proj.twistingSheaf (std𝒜 n) 1) ⊤ (x i)) = s i) →
      (g₂ ≫ π = p ∧ ∃ e : (Scheme.Modules.pullback g₂).obj (Proj.twistingSheaf (std𝒜 n) 1) ≅ L.obj,
        ∀ i, e.hom.app ⊤ (g₂.pullbackSections (Proj.twistingSheaf (std𝒜 n) 1) ⊤ (x i)) = s i) →
      g₁ = g₂ := by
  extract_lets π x
  intro g₁ g₂ ⟨hg₁, e₁, he₁⟩ ⟨hg₂, e₂, he₂⟩
  let D : Fin (n + 1) → (Proj (std𝒜 n)).Opens := fun k ↦ Proj.basicOpen (std𝒜 n) (MvPolynomial.X k)
  let U : Fin (n + 1) → X.Opens := fun k ↦ L.obj.nonvanishingLocus (s k)
  have hXdeg : ∀ k : Fin (n + 1), (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) ℂ) ∈ (std𝒜 n) 1 :=
    fun k ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X ℂ k)
  have hx_ratio (i j : Fin (n + 1)) :
      (Proj.twistingSheaf (std𝒜 n) 1).presheaf.map (D i).leTop.op (x j) =
        Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j) •
          (Proj.twistingSheaf (std𝒜 n) 1).presheaf.map (D i).leTop.op (x i) := by
    have h1 := Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator (𝒜 := std𝒜 n) 1
      ⟨MvPolynomial.X i, hXdeg i⟩ (hXdeg i)
    rw [← TauCeti.MvPolynomial.awayXRatio_def, TauCeti.MvPolynomial.awayXRatio_self,
      map_one, one_smul] at h1
    have h2 := Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator (𝒜 := std𝒜 n) 1
      ⟨MvPolynomial.X j, hXdeg j⟩ (hXdeg i)
    rw [← TauCeti.MvPolynomial.awayXRatio_def] at h2
    rw [Proj.res_toTwistingSheaf, Proj.res_toTwistingSheaf, h1]
    exact h2
  have hchart_ring_ext (i : Fin (n + 1)) {R : Type} [CommRing R]
      (α β : HomogeneousLocalization.Away (std𝒜 n) (MvPolynomial.X i) →+* R)
      (hC : ∀ c : ℂ, α (algebraMap ℂ _ c) = β (algebraMap ℂ _ c))
      (hX : ∀ j : Fin (n + 1),
        α (TauCeti.MvPolynomial.awayXRatio i j) = β (TauCeti.MvPolynomial.awayXRatio i j)) :
      α = β := by
    let _ : Algebra ℂ R := (α.comp (algebraMap ℂ _)).toAlgebra
    let αa : HomogeneousLocalization.Away (std𝒜 n) (MvPolynomial.X i) →ₐ[ℂ] R :=
      { α with commutes' := fun _ ↦ rfl }
    let βa : HomogeneousLocalization.Away (std𝒜 n) (MvPolynomial.X i) →ₐ[ℂ] R :=
      { β with commutes' := fun c ↦ (hC c).symm }
    have hEq : αa = βa := AlgHom.ext_of_adjoin_eq_top (φ₁ := αa) (φ₂ := βa)
      (TauCeti.MvPolynomial.adjoin_range_awayXRatio i) (by rintro _ ⟨j, rfl⟩; exact hX j)
    exact congrArg AlgHom.toRingHom hEq
  have hr_exists (i j : Fin (n + 1)) :
      ∃! r : Γ(X, U i), r • L.obj.presheaf.map (U i).leTop.op (s i) =
        L.obj.presheaf.map (U i).leTop.op (s j) := by
    have hbij := (Scheme.Modules.le_nonvanishingLocus_iff (s i) (U i).leTop).mp le_rfl
      (U i) (𝟙 (U i))
    simp only [Category.id_comp] at hbij
    obtain ⟨r, hr⟩ := hbij.2 (L.obj.presheaf.map (U i).leTop.op (s j))
    exact ⟨r, hr, fun r' hr' ↦ hbij.1 (hr'.trans hr.symm)⟩
  choose r _ hr_uniq using hr_exists
  have hconst_eq (i : Fin (n + 1)) (c : ℂ) :
      Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) (algebraMap ℂ _ c) =
        π.appLE ⊤ (D i) (by simp) ((Scheme.ΓSpecIso (.of ℂ)).inv c) := by
    let deg0 := ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) ℂ
    have h0 := Proj.toSpecZero_appLE_basicOpen (std𝒜 n) (hXdeg i) one_pos
    have hp_app : π.appLE ⊤ (D i) (by simp) =
        (Scheme.Spec.mapIso deg0.toCommRingCatIso.op).inv.app ⊤ ≫
          (Proj.toSpecZero (std𝒜 n)).appLE ⊤ (D i) le_top := by
      have h1 := (Scheme.Hom.appLE_comp_appLE (Proj.toSpecZero (std𝒜 n))
        (Scheme.Spec.mapIso deg0.toCommRingCatIso.op).inv ⊤ ⊤ (D i) (by simp) (by simp)).symm
      have h2 : (Scheme.Spec.mapIso deg0.toCommRingCatIso.op).inv.appLE ⊤ ⊤ (by simp) =
          (Scheme.Spec.mapIso deg0.toCommRingCatIso.op).inv.app ⊤ :=
        Scheme.Hom.appLE_eq_app _
      rw [h2] at h1
      exact h1
    rw [hp_app, h0]
    have hspec : (Scheme.ΓSpecIso (.of ((std𝒜 n) 0))).hom
        (((Scheme.Spec.mapIso deg0.toCommRingCatIso.op).inv.app ⊤)
          ((Scheme.ΓSpecIso (.of ℂ)).inv c)) = deg0.symm c := by
      have hinv : (Scheme.Spec.mapIso deg0.toCommRingCatIso.op).inv =
          Spec.map deg0.toCommRingCatIso.inv := rfl
      rw [hinv]
      have hnat := Scheme.ΓSpecIso_inv_naturality deg0.toCommRingCatIso.inv
      have h1 := congrArg (fun φ : CommRingCat.of ℂ ⟶ _ ↦ (Scheme.ΓSpecIso _).hom (φ c)) hnat
      have h1' : (Scheme.ΓSpecIso (.of ((std𝒜 n) 0))).hom
          ((Spec.map deg0.toCommRingCatIso.inv).app ⊤ ((Scheme.ΓSpecIso (.of ℂ)).inv c)) =
          (Scheme.ΓSpecIso (.of ((std𝒜 n) 0))).hom
            ((Scheme.ΓSpecIso (.of ((std𝒜 n) 0))).inv (deg0.symm c)) := h1.symm
      rw [h1']
      exact congrArg (fun φ : CommRingCat.of ((std𝒜 n) 0) ⟶ _ ↦ φ (deg0.symm c))
        (Scheme.ΓSpecIso (.of ((std𝒜 n) 0))).inv_hom_id
    change Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) (algebraMap ℂ _ c) =
      Proj.awayToSection (std𝒜 n) (MvPolynomial.X i)
        (HomogeneousLocalization.fromZeroRingHom (std𝒜 n) _
          ((Scheme.ΓSpecIso (.of ((std𝒜 n) 0))).hom
            (((Scheme.Spec.mapIso deg0.toCommRingCatIso.op).inv.app ⊤)
              ((Scheme.ΓSpecIso (.of ℂ)).inv c))))
    rw [hspec]
    congr 1
  have hchar (g : X ⟶ Proj (std𝒜 n)) (hg : g ≫ π = p)
      (e : (Scheme.Modules.pullback g).obj (Proj.twistingSheaf (std𝒜 n) 1) ≅ L.obj)
      (he : ∀ i, e.hom.app ⊤ (g.pullbackSections (Proj.twistingSheaf (std𝒜 n) 1) ⊤ (x i)) = s i)
      (i : Fin (n + 1)) :
      ∃ hpre : U i ≤ g ⁻¹ᵁ D i,
        (∀ c : ℂ, g.appLE (D i) (U i) hpre
          (Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) (algebraMap ℂ _ c)) =
          p.appLE ⊤ (U i) (by simp) ((Scheme.ΓSpecIso (.of ℂ)).inv c)) ∧
        (∀ j : Fin (n + 1), g.appLE (D i) (U i) hpre
          (Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j)) =
          r i j) := by
    have hO1_inv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj (std𝒜 n))
        (Proj.twistingSheaf (std𝒜 n) 1) := standardProjectiveO1_isInvertible n
    have hpre_eq : g ⁻¹ᵁ D i = U i := by
      rw [← nonvanishingLocus_pullback_coord n X g i]
      have hloc_e : L.obj.nonvanishingLocus (e.hom.app ⊤
          (g.pullbackSections (Proj.twistingSheaf (std𝒜 n) 1) ⊤ (x i))) =
          ((Scheme.Modules.pullback g).obj (Proj.twistingSheaf (std𝒜 n) 1)).nonvanishingLocus
            (g.pullbackSections (Proj.twistingSheaf (std𝒜 n) 1) ⊤ (x i)) :=
        Scheme.Modules.nonvanishingLocus_hom_app e (U := ⊤)
          (g.pullbackSections (Proj.twistingSheaf (std𝒜 n) 1) ⊤ (x i))
      rw [he i] at hloc_e
      exact hloc_e.symm
    refine ⟨hpre_eq.ge, fun c ↦ ?_, fun j ↦ ?_⟩
    · rw [hconst_eq i c]
      have hcomp : π.appLE ⊤ (D i) (by simp) ≫ g.appLE (D i) (U i) hpre_eq.ge =
          p.appLE ⊤ (U i) (by simp) :=
        (Scheme.Hom.appLE_comp_appLE g π ⊤ (D i) (U i) (by simp) hpre_eq.ge).trans
          (by subst hg; rfl)
      exact congrArg (fun φ : Γ(Spec (.of ℂ), ⊤) ⟶ Γ(X, U i) ↦ φ ((Scheme.ΓSpecIso (.of ℂ)).inv c))
        hcomp
    · apply hr_uniq i j
      have hrel := congrArg (g.pullbackSectionsLE (Proj.twistingSheaf (std𝒜 n) 1) (D i) (U i) hpre_eq.ge)
        (hx_ratio i j)
      rw [LinearMap.map_smulₛₗ (g.pullbackSectionsLE (Proj.twistingSheaf (std𝒜 n) 1) (D i) (U i) hpre_eq.ge),
        Scheme.Hom.pullbackSectionsLE_map g _ ⊤ (U i) (by simp) (D i).leTop hpre_eq.ge,
        Scheme.Hom.pullbackSectionsLE_map g _ ⊤ (U i) (by simp) (D i).leTop hpre_eq.ge] at hrel
      have he_app := congrArg (e.hom.app (U i)) hrel
      rw [Scheme.Modules.Hom.app_smul] at he_app
      have hnat (k : Fin (n + 1)) :
          e.hom.app (U i) (g.pullbackSectionsLE (Proj.twistingSheaf (std𝒜 n) 1) ⊤ (U i) (by simp) (x k)) =
            L.obj.presheaf.map (U i).leTop.op (s k) := by
        have h1 : g.pullbackSectionsLE (Proj.twistingSheaf (std𝒜 n) 1) ⊤ (U i) (by simp) (x k) =
            ((Scheme.Modules.pullback g).obj (Proj.twistingSheaf (std𝒜 n) 1)).presheaf.map
              (U i).leTop.op
              (g.pullbackSections (Proj.twistingSheaf (std𝒜 n) 1) ⊤ (x k)) :=
          Scheme.Hom.pullbackSectionsLE_apply g (Proj.twistingSheaf (std𝒜 n) 1) ⊤ (U i) (by simp) (x k)
        rw [h1]
        have hn := e.hom.mapPresheaf.naturality_apply (U i).leTop.op
          (g.pullbackSections (Proj.twistingSheaf (std𝒜 n) 1) ⊤ (x k))
        simpa only [Scheme.Modules.mapPresheaf_app, Opposite.unop_op, he k] using hn
      rw [hnat j, hnat i] at he_app
      exact he_app.symm
  have happ (i : Fin (n + 1)) (g : X ⟶ Proj (std𝒜 n)) (hpre : U i ≤ g ⁻¹ᵁ D i) :
      (Scheme.ΓSpecIso _).inv ≫ Scheme.Γ.map
          (g.resLE (D i) (U i) hpre ≫
            (Proj.basicOpenIsoSpec (std𝒜 n) (MvPolynomial.X i) (hXdeg i) one_pos).hom).op =
        Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) ≫ g.appLE (D i) (U i) hpre ≫ (U i).topIso.inv := by
    have hcomp : Scheme.Γ.map
        (g.resLE (D i) (U i) hpre ≫
          (Proj.basicOpenIsoSpec (std𝒜 n) (MvPolynomial.X i) (hXdeg i) one_pos).hom).op =
        (Proj.basicOpenToSpec (std𝒜 n) (MvPolynomial.X i)).appTop ≫ (g.resLE (D i) (U i) hpre).appTop := by
      change (g.resLE (D i) (U i) hpre ≫
        (Proj.basicOpenIsoSpec (std𝒜 n) (MvPolynomial.X i) (hXdeg i) one_pos).hom).appTop = _
      rw [Scheme.Hom.comp_appTop, Proj.basicOpenIsoSpec_hom]
    rw [hcomp]
    have htop1 : (Proj.basicOpenToSpec (std𝒜 n) (MvPolynomial.X i)).appTop =
        (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) ≫ (D i).topIso.inv :=
      Proj.basicOpenToSpec_app_top (std𝒜 n) (MvPolynomial.X i)
    have htop2 : (g.resLE (D i) (U i) hpre).appTop =
        (D i).topIso.hom ≫ g.appLE (D i) (U i) hpre ≫ (U i).topIso.inv :=
      Scheme.Hom.resLE_app_top g hpre
    rw [htop1, htop2]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact Iso.inv_hom_id_assoc (Scheme.ΓSpecIso _) _
  refine (X.openCoverOfIsOpenCover U (IsOpenCover.mk hs)).hom_ext _ _ fun (i : Fin (n + 1)) ↦ ?_
  change (U i).ι ≫ g₁ = (U i).ι ≫ g₂
  obtain ⟨hpre₁, hC₁, hX₁⟩ := hchar g₁ hg₁ e₁ he₁ i
  obtain ⟨hpre₂, hC₂, hX₂⟩ := hchar g₂ hg₂ e₂ he₂ i
  rw [← Scheme.Hom.resLE_comp_ι g₁ hpre₁, ← Scheme.Hom.resLE_comp_ι g₂ hpre₂]
  congr 1
  rw [← cancel_mono (Proj.basicOpenIsoSpec (std𝒜 n) (MvPolynomial.X i) (hXdeg i) one_pos).hom]
  apply ext_to_Spec
  rw [happ i g₁ hpre₁, happ i g₂ hpre₂]
  exact CommRingCat.hom_ext <| hchart_ring_ext i _ _
    (fun c ↦ by simp only [CommRingCat.hom_comp, RingHom.comp_apply, hC₁ c, hC₂ c])
    (fun j ↦ by simp only [CommRingCat.hom_comp, RingHom.comp_apply, hX₁ j, hX₂ j])

private theorem exists_classifying_map (n : ℕ) (X : Scheme)
    (p : X ⟶ Spec (.of ℂ)) (L : InvertibleSheaf X)
    (s : Fin (n + 1) → Γ(L.obj, ⊤))
    (hs : (⨆ i, L.obj.nonvanishingLocus (s i)) = ⊤) :
    ∃ g : X ⟶ AlgebraicGeometry.ProjectiveSpace n ℂ,
      g ≫ AlgebraicGeometry.ProjectiveSpace.toSpec n ℂ = p ∧
      ∃ hpre : ∀ i : Fin (n + 1),
        g ⁻¹ᵁ AlgebraicGeometry.ProjectiveSpace.U n ℂ i = L.obj.nonvanishingLocus (s i),
        ∀ i j : Fin (n + 1),
          g.appLE (AlgebraicGeometry.ProjectiveSpace.U n ℂ i) (L.obj.nonvanishingLocus (s i))
              (hpre i).ge
              (AlgebraicGeometry.ProjectiveSpace.xDiv (R := ℂ) i j) •
            L.obj.presheaf.map (L.obj.nonvanishingLocus (s i)).leTop.op (s i) =
          L.obj.presheaf.map (L.obj.nonvanishingLocus (s i)).leTop.op (s j) := by
  let D : Fin (n + 1) → (AlgebraicGeometry.ProjectiveSpace n ℂ).Opens :=
    fun k ↦ AlgebraicGeometry.ProjectiveSpace.U n ℂ k
  let U : Fin (n + 1) → X.Opens := fun k ↦ L.obj.nonvanishingLocus (s k)
  have hXdeg : ∀ k : Fin (n + 1), (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) ℂ) ∈ (std𝒜 n) 1 :=
    fun k ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X ℂ k)
  have hD_eq : ∀ k : Fin (n + 1), D k = Proj.basicOpen (std𝒜 n) (MvPolynomial.X k) :=
    fun _ ↦ rfl
  have hAway_eq : ∀ i j : Fin (n + 1), MvPolynomial.awayXDiv ℂ i j =
      TauCeti.MvPolynomial.awayXRatio (R := ℂ) i j := by
    intro i j
    apply HomogeneousLocalization.val_injective
    simp only [MvPolynomial.awayXDiv, TauCeti.MvPolynomial.awayXRatio_def,
      HomogeneousLocalization.Away.val_mk]
  have hxDiv_eq : ∀ i j : Fin (n + 1), AlgebraicGeometry.ProjectiveSpace.xDiv (R := ℂ) i j =
      Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j) :=
    fun i j ↦ congrArg (Proj.awayToSection (std𝒜 n) (MvPolynomial.X i)) (hAway_eq i j)
  -- Ratio functions `r i j ∈ Γ(X, U i)` with `r i j • s_i = s_j`.
  have hr_exists (i j : Fin (n + 1)) :
      ∃! r : Γ(X, U i), r • L.obj.presheaf.map (U i).leTop.op (s i) =
        L.obj.presheaf.map (U i).leTop.op (s j) := by
    have hbij := (Scheme.Modules.le_nonvanishingLocus_iff (s i) (U i).leTop).mp le_rfl
      (U i) (𝟙 (U i))
    simp only [Category.id_comp] at hbij
    obtain ⟨r, hr⟩ := hbij.2 (L.obj.presheaf.map (U i).leTop.op (s j))
    exact ⟨r, hr, fun r' hr' ↦ hbij.1 (hr'.trans hr.symm)⟩
  choose r hr_spec hr_uniq using hr_exists
  have hr_self (i : Fin (n + 1)) : r i i = 1 :=
    (hr_uniq i i 1 (one_smul _ _)).symm
  have hbas_r (i j : Fin (n + 1)) : X.basicOpen (r i j) = U i ⊓ U j := by
    have hsi : U i ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map (U i).leTop.op (s i)) := by
      rw [Scheme.Modules.nonvanishingLocus_map]
      exact le_inf le_rfl le_rfl
    exact Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus (U i).leTop (s j) hsi (hr_spec i j)
  -- Cocycle law on overlaps `U i ⊓ U k`: `r i j = r i k * r k j`.
  have hr_cocycle (i k j : Fin (n + 1)) :
      X.presheaf.map (Opens.infLELeft (U i) (U k)).op (r i j) =
        X.presheaf.map (Opens.infLELeft (U i) (U k)).op (r i k) *
          X.presheaf.map (Opens.infLERight (U i) (U k)).op (r k j) := by
    have hsi : U i ⊓ U k ≤
        L.obj.nonvanishingLocus (L.obj.presheaf.map (U i ⊓ U k).leTop.op (s i)) := by
      rw [Scheme.Modules.nonvanishingLocus_map]
      exact le_inf le_rfl inf_le_left
    apply Scheme.Modules.injective_smul_of_le_nonvanishingLocus hsi
    have hres_eq {V : X.Opens} (ιV : U i ⊓ U k ⟶ V) (a : Fin (n + 1)) :
        L.obj.presheaf.map ιV.op (L.obj.presheaf.map V.leTop.op (s a)) =
          L.obj.presheaf.map (U i ⊓ U k).leTop.op (s a) := by
      rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
      congr 2
    have hL (a : Fin (n + 1)) :
        X.presheaf.map (Opens.infLELeft (U i) (U k)).op (r i a) •
            L.obj.presheaf.map (U i ⊓ U k).leTop.op (s i) =
          L.obj.presheaf.map (U i ⊓ U k).leTop.op (s a) := by
      have h := congrArg (L.obj.presheaf.map (Opens.infLELeft (U i) (U k)).op) (hr_spec i a)
      rw [Scheme.Modules.map_smul, hres_eq, hres_eq] at h
      exact h
    have hR (a : Fin (n + 1)) :
        X.presheaf.map (Opens.infLERight (U i) (U k)).op (r k a) •
            L.obj.presheaf.map (U i ⊓ U k).leTop.op (s k) =
          L.obj.presheaf.map (U i ⊓ U k).leTop.op (s a) := by
      have h := congrArg (L.obj.presheaf.map (Opens.infLERight (U i) (U k)).op) (hr_spec k a)
      rw [Scheme.Modules.map_smul, hres_eq, hres_eq] at h
      exact h
    dsimp only
    rw [hL j, mul_comm, mul_smul, hL k, hR j]
  -- Local chart ring homs `α i : Away (std𝒜 n) (X i) →+* Γ(X, U i)` and local maps `g_loc i`.
  let c : ∀ i : Fin (n + 1), ℂ →+* Γ(X, U i) := fun i ↦
    ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appLE ⊤ (U i) (by simp)).hom
  let Φ : ∀ i : Fin (n + 1), MvPolynomial (Fin (n + 1)) ℂ →+* Γ(X, U i) := fun i ↦
    MvPolynomial.eval₂Hom (c i) (r i)
  have hΦ_unit (i : Fin (n + 1)) : IsUnit (Φ i (MvPolynomial.X i)) := by
    simp only [Φ, MvPolynomial.eval₂Hom_X', hr_self i, isUnit_one]
  let α : ∀ i : Fin (n + 1),
      HomogeneousLocalization.Away (std𝒜 n) (MvPolynomial.X i) →+* Γ(X, U i) := fun i ↦
    HomogeneousLocalization.Away.lift (std𝒜 n) (Φ i) (hΦ_unit i)
  let α_top : ∀ i : Fin (n + 1),
      CommRingCat.of (HomogeneousLocalization.Away (std𝒜 n) (MvPolynomial.X i)) ⟶
        Γ((U i).toScheme, ⊤) :=
    fun i ↦ CommRingCat.ofHom (((U i).topIso.inv).hom.comp (α i))
  let h_loc : ∀ i : Fin (n + 1),
      (U i).toScheme ⟶ Spec (.of (HomogeneousLocalization.Away (std𝒜 n) (MvPolynomial.X i))) :=
    fun i ↦ (U i).toScheme.toSpecΓ ≫ Spec.map (α_top i)
  let g_loc : ∀ i : Fin (n + 1), (U i).toScheme ⟶ Proj (std𝒜 n) :=
    fun i ↦ h_loc i ≫ Proj.awayι (std𝒜 n) (MvPolynomial.X i) (hXdeg i) one_pos
  -- Auxiliary Spec / `toSpecΓ` identities.
  have htoSpecΓ_app {Y : Scheme} {R : CommRingCat} (φ : R ⟶ Γ(Y, ⊤)) :
      (Scheme.ΓSpecIso R).inv ≫ (Y.toSpecΓ ≫ Spec.map φ).appTop = φ := by
    rw [Scheme.Hom.comp_appTop]
    have hnat := Scheme.ΓSpecIso_inv_naturality φ
    change (Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appTop ≫ Y.toSpecΓ.appTop = φ
    rw [← Category.assoc, ← hnat, Category.assoc]
    have htop : (Scheme.ΓSpecIso Γ(Y, ⊤)).inv ≫ Y.toSpecΓ.appTop = 𝟙 Γ(Y, ⊤) := by
      rw [Scheme.toSpecΓ_appTop]
      exact (Scheme.ΓSpecIso Γ(Y, ⊤)).inv_hom_id
    rw [htop, Category.comp_id]
  have hcomp_toSpecΓ {Z Y : Scheme} {R : CommRingCat} (f : Z ⟶ Y) (φ : R ⟶ Γ(Y, ⊤)) :
      f ≫ Y.toSpecΓ ≫ Spec.map φ = Z.toSpecΓ ≫ Spec.map (φ ≫ f.appTop) := by
    apply ext_to_Spec
    change (Scheme.ΓSpecIso R).inv ≫ (f ≫ Y.toSpecΓ ≫ Spec.map φ).appTop =
      (Scheme.ΓSpecIso R).inv ≫ (Z.toSpecΓ ≫ Spec.map (φ ≫ f.appTop)).appTop
    rw [htoSpecΓ_app, Scheme.Hom.comp_appTop, ← Category.assoc, htoSpecΓ_app]
  have hlift_comp {R S : Type} [CommRing R] [CommRing S] (i : Fin (n + 1))
      (ψ : R →+* S) (F : MvPolynomial (Fin (n + 1)) ℂ →+* R) (hF : IsUnit (F (MvPolynomial.X i))) :
      ψ.comp (HomogeneousLocalization.Away.lift (std𝒜 n) F hF) =
        HomogeneousLocalization.Away.lift (std𝒜 n) (ψ.comp F) (hF.map ψ) := by
    ext z
    obtain ⟨d, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (std𝒜 n) (hXdeg i) z
    simp only [RingHom.comp_apply, HomogeneousLocalization.Away.lift_mk, map_mul]
    congr 1
    rw [← inv_pow, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow]
    congr 1
    have hu1 : ψ (F (MvPolynomial.X i)) * ψ (↑(hF.unit⁻¹)) = 1 := by
      rw [← map_mul, IsUnit.mul_val_inv hF, map_one]
    have hu2 : ψ (F (MvPolynomial.X i)) * ↑((hF.map ψ).unit⁻¹) = 1 :=
      IsUnit.mul_val_inv (hF.map ψ)
    exact (hF.map ψ).mul_right_inj.mp (hu1.trans hu2.symm)
  -- Glue `g_loc` along the open cover `𝒰` by `U i`.
  let 𝒰 := X.openCoverOfIsOpenCover U (IsOpenCover.mk hs)
  have hglue : ∀ i k : 𝒰.I₀,
      Limits.pullback.fst (𝒰.f i) (𝒰.f k) ≫ g_loc i =
        Limits.pullback.snd (𝒰.f i) (𝒰.f k) ≫ g_loc k := by
    intro (i : Fin (n + 1)) (k : Fin (n + 1))
    let Z : Scheme := Limits.pullback (U i).ι (U k).ι
    let p₁ : Z ⟶ (U i).toScheme := Limits.pullback.fst (U i).ι (U k).ι
    let p₂ : Z ⟶ (U k).toScheme := Limits.pullback.snd (U i).ι (U k).ι
    let q : Z ⟶ X := p₁ ≫ (U i).ι
    have hq_eq : p₂ ≫ (U k).ι = q := Limits.pullback.condition.symm
    have hq_i : ⊤ ≤ q ⁻¹ᵁ U i := fun y _ ↦ (p₁.base y).2
    have hq_k : ⊤ ≤ q ⁻¹ᵁ U k := fun y _ ↦ by
      have h : q.base y = (p₂ ≫ (U k).ι).base y := congrArg (fun f : Z ⟶ X ↦ f.base y) hq_eq.symm
      change q.base y ∈ U k
      rw [h]
      exact (p₂.base y).2
    have hq_ik : ⊤ ≤ q ⁻¹ᵁ (U i ⊓ U k) := le_inf hq_i hq_k
    let ψ₁ : Γ(X, U i) →+* Γ(Z, ⊤) := ((U i).topIso.inv ≫ p₁.appTop).hom
    let ψ₂ : Γ(X, U k) →+* Γ(Z, ⊤) := ((U k).topIso.inv ≫ p₂.appTop).hom
    have hψ₁_eq : (U i).topIso.inv ≫ p₁.appTop = q.appLE (U i) ⊤ hq_i := by
      have hι : (U i).topIso.inv = (U i).ι.appLE (U i) ⊤ (by simp) := by
        rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; congr 1
      have hp1 : p₁.appTop = p₁.appLE ⊤ ⊤ (by simp) := (Scheme.Hom.appLE_eq_app p₁).symm
      rw [hι, hp1]
      exact Scheme.Hom.appLE_comp_appLE p₁ (U i).ι (U i) ⊤ ⊤ (by simp) (by simp)
    have hψ₂_eq : (U k).topIso.inv ≫ p₂.appTop = q.appLE (U k) ⊤ hq_k := by
      have hι : (U k).topIso.inv = (U k).ι.appLE (U k) ⊤ (by simp) := by
        rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; congr 1
      have hp2 : p₂.appTop = p₂.appLE ⊤ ⊤ (by simp) := (Scheme.Hom.appLE_eq_app p₂).symm
      rw [hι, hp2]
      revert hq_k
      rw [← hq_eq]
      intro hq_k
      exact Scheme.Hom.appLE_comp_appLE p₂ (U k).ι (U k) ⊤ ⊤ (by simp) (by simp)
    have hψ_rel (a : Fin (n + 1)) :
        ψ₁ (r i a) = ψ₁ (r i k) * ψ₂ (r k a) := by
      let ρZ : Γ(X, U i ⊓ U k) →+* Γ(Z, ⊤) := (q.appLE (U i ⊓ U k) ⊤ hq_ik).hom
      have hψ₁ : ψ₁ = ρZ.comp (X.presheaf.map (Opens.infLELeft (U i) (U k)).op).hom := by
        change ((U i).topIso.inv ≫ p₁.appTop).hom =
          (X.presheaf.map (Opens.infLELeft (U i) (U k)).op ≫ q.appLE (U i ⊓ U k) ⊤ hq_ik).hom
        rw [hψ₁_eq, Scheme.Hom.map_appLE]
      have hψ₂ : ψ₂ = ρZ.comp (X.presheaf.map (Opens.infLERight (U i) (U k)).op).hom := by
        change ((U k).topIso.inv ≫ p₂.appTop).hom =
          (X.presheaf.map (Opens.infLERight (U i) (U k)).op ≫ q.appLE (U i ⊓ U k) ⊤ hq_ik).hom
        rw [hψ₂_eq, Scheme.Hom.map_appLE]
      rw [hψ₁, hψ₂]
      simp only [RingHom.comp_apply, ← map_mul, hr_cocycle i k a]
    have hψ_c : ψ₁.comp (c i) = ψ₂.comp (c k) := by
      have h1 : p.appLE ⊤ (U i) (by simp) ≫ (U i).topIso.inv ≫ p₁.appTop =
          (q ≫ p).appLE ⊤ ⊤ (by simp) := by
        rw [hψ₁_eq]
        exact Scheme.Hom.appLE_comp_appLE q p ⊤ (U i) ⊤ (by simp) hq_i
      have h2 : p.appLE ⊤ (U k) (by simp) ≫ (U k).topIso.inv ≫ p₂.appTop =
          (q ≫ p).appLE ⊤ ⊤ (by simp) := by
        rw [hψ₂_eq]
        exact Scheme.Hom.appLE_comp_appLE q p ⊤ (U k) ⊤ (by simp) hq_k
      change ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appLE ⊤ (U i) (by simp) ≫
          (U i).topIso.inv ≫ p₁.appTop).hom =
        ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appLE ⊤ (U k) (by simp) ≫
          (U k).topIso.inv ≫ p₂.appTop).hom
      rw [h1, h2]
    have huZ : IsUnit (ψ₁ (r i k)) := by
      have h1 := hψ_rel i
      rw [hr_self i, map_one] at h1
      exact IsUnit.of_mul_eq_one _ h1.symm
    have hscale : ∀ d, ∀ a ∈ (std𝒜 n) d,
        (ψ₁.comp (Φ i)) a = (huZ.unit : Γ(Z, ⊤)) ^ d * (ψ₂.comp (Φ k)) a := by
      intro d a ha
      have ha' : a.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule _ _).mp ha
      have hcomp1 : ψ₁.comp (Φ i) = MvPolynomial.eval₂Hom (ψ₁.comp (c i)) (fun j ↦ ψ₁ (r i j)) := by
        apply MvPolynomial.ringHom_ext <;> simp [Φ]
      have hcomp2 : ψ₂.comp (Φ k) = MvPolynomial.eval₂Hom (ψ₂.comp (c k)) (fun j ↦ ψ₂ (r k j)) := by
        apply MvPolynomial.ringHom_ext <;> simp [Φ]
      rw [hcomp1, hcomp2, hψ_c]
      change MvPolynomial.eval₂ (ψ₂.comp (c k)) (fun j ↦ ψ₁ (r i j)) a =
        (huZ.unit : Γ(Z, ⊤)) ^ d * MvPolynomial.eval₂ (ψ₂.comp (c k)) (fun j ↦ ψ₂ (r k j)) a
      have hfun : (fun j ↦ ψ₁ (r i j)) = fun j ↦ (huZ.unit : Γ(Z, ⊤)) * ψ₂ (r k j) := by
        ext j
        rw [IsUnit.unit_spec huZ, hψ_rel j]
      rw [hfun]
      exact _root_.MvPolynomial.IsHomogeneous.eval₂_const_mul ha' (ψ₂.comp (c k)) (fun j ↦ ψ₂ (r k j)) (huZ.unit : Γ(Z, ⊤))
    have hunit2i : IsUnit ((ψ₂.comp (Φ k)) (MvPolynomial.X i)) := by
      have h1 := hscale 1 (MvPolynomial.X i) (hXdeg i)
      simp only [pow_one, RingHom.comp_apply, Φ, MvPolynomial.eval₂Hom_X', hr_self i, map_one] at h1
      simp only [RingHom.comp_apply, Φ, MvPolynomial.eval₂Hom_X']
      exact IsUnit.of_mul_eq_one_right _ h1.symm
    change p₁ ≫ h_loc i ≫ Proj.awayι (std𝒜 n) (MvPolynomial.X i) (hXdeg i) one_pos =
      p₂ ≫ h_loc k ≫ Proj.awayι (std𝒜 n) (MvPolynomial.X k) (hXdeg k) one_pos
    dsimp only [h_loc]
    rw [← Category.assoc p₁, hcomp_toSpecΓ p₁, ← Category.assoc p₂, hcomp_toSpecΓ p₂,
      Category.assoc, Category.assoc]
    congr 1
    have hL1 : α_top i ≫ p₁.appTop =
        CommRingCat.ofHom (HomogeneousLocalization.Away.lift (std𝒜 n) (ψ₁.comp (Φ i))
          ((hΦ_unit i).map ψ₁)) := by
      apply CommRingCat.hom_ext
      exact hlift_comp i ψ₁ (Φ i) (hΦ_unit i)
    have hR1 : α_top k ≫ p₂.appTop =
        CommRingCat.ofHom (HomogeneousLocalization.Away.lift (std𝒜 n) (ψ₂.comp (Φ k))
          ((hΦ_unit k).map ψ₂)) := by
      apply CommRingCat.hom_ext
      exact hlift_comp k ψ₂ (Φ k) (hΦ_unit k)
    rw [hL1, hR1]
    have hL2 : HomogeneousLocalization.Away.lift (std𝒜 n) (ψ₁.comp (Φ i)) ((hΦ_unit i).map ψ₁) =
        HomogeneousLocalization.Away.lift (std𝒜 n) (ψ₂.comp (Φ k)) hunit2i :=
      HomogeneousLocalization.Away.lift_eq_of_forall_mem (ψ₂.comp (Φ k)) (ψ₁.comp (Φ i)) huZ.unit
        hscale (hXdeg i) ((hΦ_unit i).map ψ₁) hunit2i
    rw [hL2]
    exact Proj.SpecMap_awayLift_awayι_eq (ψ₂.comp (Φ k)) (hXdeg i) one_pos (hXdeg k) one_pos
      hunit2i ((hΦ_unit k).map ψ₂)
  let g : X ⟶ AlgebraicGeometry.ProjectiveSpace n ℂ := 𝒰.glueMorphisms g_loc hglue
  have hg_loc (i : Fin (n + 1)) : (U i).ι ≫ g = g_loc i :=
    𝒰.ι_glueMorphisms g_loc hglue i
  have hg_pi : g ≫ AlgebraicGeometry.ProjectiveSpace.toSpec n ℂ = p := by
    let deg0 := (ProjectiveSpace.gradeZeroEquiv n ℂ).symm
    refine 𝒰.hom_ext _ _ fun (i : Fin (n + 1)) ↦ ?_
    change (U i).ι ≫ g ≫ AlgebraicGeometry.ProjectiveSpace.toSpec n ℂ = (U i).ι ≫ p
    rw [← Category.assoc, hg_loc i]
    dsimp only [g_loc, h_loc]
    have htoSpec : AlgebraicGeometry.ProjectiveSpace.toSpec n ℂ =
        Proj.toSpecZero (std𝒜 n) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ ((std𝒜 n) 0))) := rfl
    rw [htoSpec, Category.assoc, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
      ← Spec.map_comp]
    apply ext_to_Spec
    change (Scheme.ΓSpecIso (.of ℂ)).inv ≫
        ((U i).toScheme.toSpecΓ ≫ Spec.map _).appTop =
      (Scheme.ΓSpecIso (.of ℂ)).inv ≫ ((U i).ι ≫ p).appTop
    rw [htoSpecΓ_app]
    have hp_top : ((U i).ι ≫ p).appTop = p.appLE ⊤ (U i) (by simp) ≫ (U i).topIso.inv := by
      have h1 := Scheme.Hom.appLE_comp_appLE (U i).ι p ⊤ (U i) ⊤ (by simp) (by simp)
      have hι : (U i).ι.appLE (U i) ⊤ (by simp) = (U i).topIso.inv := by
        rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; congr 1
      have htop : ((U i).ι ≫ p).appLE ⊤ ⊤ (by simp) = ((U i).ι ≫ p).appTop :=
        Scheme.Hom.appLE_eq_app _
      rw [← htop, ← h1, hι]
    rw [hp_top]
    apply CommRingCat.hom_ext
    ext z
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, α_top, α]
    apply congrArg (U i).topIso.inv
    change HomogeneousLocalization.Away.lift (std𝒜 n) (Φ i) (hΦ_unit i)
        (HomogeneousLocalization.fromZeroRingHom (std𝒜 n) _ (deg0.symm z)) = c i z
    have hmk : HomogeneousLocalization.fromZeroRingHom (std𝒜 n)
        (Submonoid.powers (MvPolynomial.X i)) (deg0.symm z) =
        HomogeneousLocalization.Away.mk (std𝒜 n) (hXdeg i) 0 (MvPolynomial.C z) (by simp) := by
      apply HomogeneousLocalization.val_injective
      exact (HomogeneousLocalization.val_mk _).trans (HomogeneousLocalization.val_mk _).symm
    rw [hmk, HomogeneousLocalization.Away.lift_mk]
    simp [Φ]
  have hpre (j : Fin (n + 1)) : g ⁻¹ᵁ D j = U j := by
    have hloc (i : Fin (n + 1)) : U i ⊓ g ⁻¹ᵁ D j = U i ⊓ U j := by
      have h1 : g_loc i ⁻¹ᵁ D j = (U i).toScheme.basicOpen ((U i).topIso.inv (r i j)) := by
        dsimp only [g_loc]
        rw [hD_eq j, Proj.preimage_basicOpen_X (R := ℂ) i j (h_loc i)]
        congr 1
        dsimp only [h_loc]
        rw [htoSpecΓ_app]
        change (U i).topIso.inv (α i (TauCeti.MvPolynomial.awayXRatio i j)) =
          (U i).topIso.inv (r i j)
        congr 1
        dsimp only [α]
        rw [TauCeti.MvPolynomial.awayXRatio_def, HomogeneousLocalization.Away.lift_mk]
        simp [Φ, hr_self i]
      have h2 : (U i).ι ⁻¹ᵁ (g ⁻¹ᵁ D j) = (U i).ι ⁻¹ᵁ (U i ⊓ U j) := by
        rw [← Scheme.Hom.comp_preimage, hg_loc i, h1, ← hbas_r i j]
        have hι : (U i).topIso.inv = (U i).ι.appLE (U i) ⊤ (by simp) := by
          rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; congr 1
        rw [hι, Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res,
          ← Scheme.preimage_basicOpen, top_inf_eq]
      ext z
      refine ⟨fun ⟨hzi, hzg⟩ ↦ ?_, fun ⟨hzi, hzj⟩ ↦ ⟨hzi, ?_⟩⟩
      · have hz' : (⟨z, hzi⟩ : U i) ∈ (U i).ι ⁻¹ᵁ (U i ⊓ U j) := h2 ▸ hzg
        exact hz'
      · have hz' : (⟨z, hzi⟩ : U i) ∈ (U i).ι ⁻¹ᵁ (g ⁻¹ᵁ D j) := h2.symm ▸ ⟨hzi, hzj⟩
        exact hz'
    ext z
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hs.symm ▸ Opens.mem_top z)
    have hzi : z ∈ U i := hi
    have h := congrArg (fun W : X.Opens ↦ z ∈ W) (hloc i)
    simpa only [SetLike.mem_coe, Opens.mem_inf, hzi, true_and] using iff_of_eq h
  refine ⟨g, hg_pi, hpre, fun i j ↦ ?_⟩
  have hU_eq : AlgebraicGeometry.ProjectiveSpace.U n ℂ i =
      Proj.basicOpen (std𝒜 n) (MvPolynomial.X i) := rfl
  have hpre_basic : U i ≤ g ⁻¹ᵁ Proj.basicOpen (std𝒜 n) (MvPolynomial.X i) := by
    rw [← hD_eq i]; exact (hpre i).ge
  have hres_eq : g.resLE (Proj.basicOpen (std𝒜 n) (MvPolynomial.X i)) (U i) hpre_basic ≫
      (Proj.basicOpenIsoSpec (std𝒜 n) (MvPolynomial.X i) (hXdeg i) one_pos).hom = h_loc i := by
    rw [← cancel_mono (Proj.basicOpenIsoSpec (std𝒜 n) (MvPolynomial.X i) (hXdeg i) one_pos).inv,
      Category.assoc, Iso.hom_inv_id, Category.comp_id,
      ← cancel_mono (Proj.basicOpen (std𝒜 n) (MvPolynomial.X i)).ι, Category.assoc,
      Proj.basicOpenIsoSpec_inv_ι, Scheme.Hom.resLE_comp_ι, hg_loc i]
  have happ_eq : Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) ≫
      g.appLE (Proj.basicOpen (std𝒜 n) (MvPolynomial.X i)) (U i) hpre_basic ≫
        (U i).topIso.inv = α_top i := by
    have h1 : (Scheme.ΓSpecIso _).inv ≫
        (g.resLE (Proj.basicOpen (std𝒜 n) (MvPolynomial.X i)) (U i) hpre_basic ≫
          (Proj.basicOpenIsoSpec (std𝒜 n) (MvPolynomial.X i) (hXdeg i) one_pos).hom).appTop =
        Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) ≫
          g.appLE (Proj.basicOpen (std𝒜 n) (MvPolynomial.X i)) (U i) hpre_basic ≫
            (U i).topIso.inv := by
      rw [Scheme.Hom.comp_appTop, Proj.basicOpenIsoSpec_hom]
      have htop1 : (Proj.basicOpenToSpec (std𝒜 n) (MvPolynomial.X i)).appTop =
          (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) ≫
            (Proj.basicOpen (std𝒜 n) (MvPolynomial.X i)).topIso.inv :=
        Proj.basicOpenToSpec_app_top (std𝒜 n) (MvPolynomial.X i)
      have htop2 : (g.resLE (Proj.basicOpen (std𝒜 n) (MvPolynomial.X i)) (U i) hpre_basic).appTop =
          (Proj.basicOpen (std𝒜 n) (MvPolynomial.X i)).topIso.hom ≫
            g.appLE (Proj.basicOpen (std𝒜 n) (MvPolynomial.X i)) (U i) hpre_basic ≫
              (U i).topIso.inv :=
        Scheme.Hom.resLE_app_top g hpre_basic
      rw [htop1, htop2]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← h1, hres_eq]
    exact htoSpecΓ_app (α_top i)
  have hval : g.appLE (Proj.basicOpen (std𝒜 n) (MvPolynomial.X i)) (U i) hpre_basic
      (Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j)) =
      r i j := by
    apply (ConcreteCategory.bijective_of_isIso (U i).topIso.inv).injective
    have h := congrArg (fun φ :
        CommRingCat.of (HomogeneousLocalization.Away (std𝒜 n) (MvPolynomial.X i)) ⟶
          Γ((U i).toScheme, ⊤) ↦ φ (TauCeti.MvPolynomial.awayXRatio i j)) happ_eq
    refine h.trans ?_
    change (U i).topIso.inv (α i (TauCeti.MvPolynomial.awayXRatio i j)) = (U i).topIso.inv (r i j)
    congr 1
    dsimp only [α]
    rw [TauCeti.MvPolynomial.awayXRatio_def, HomogeneousLocalization.Away.lift_mk]
    simp [Φ, hr_self i]
  have hEq : g.appLE (AlgebraicGeometry.ProjectiveSpace.U n ℂ i) (U i) (hpre i).ge
        (AlgebraicGeometry.ProjectiveSpace.xDiv (R := ℂ) i j) =
      g.appLE (Proj.basicOpen (std𝒜 n) (MvPolynomial.X i)) (U i) hpre_basic
        (Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j)) := by
    have hsec : AlgebraicGeometry.ProjectiveSpace.xDiv (R := ℂ) i j =
        Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j) :=
      hxDiv_eq i j
    congr 2
  rw [hEq, hval]
  exact hr_spec i j

private theorem exists_classifying_iso (n : ℕ) (X : Scheme)
    (L : InvertibleSheaf X) (s : Fin (n + 1) → Γ(L.obj, ⊤))
    (hs : (⨆ i, L.obj.nonvanishingLocus (s i)) = ⊤)
    (g : X ⟶ Proj (std𝒜 n))
    (hpre : ∀ i : Fin (n + 1),
      g ⁻¹ᵁ Proj.basicOpen (std𝒜 n) (MvPolynomial.X i) = L.obj.nonvanishingLocus (s i))
    (hratio : ∀ i j : Fin (n + 1),
      g.appLE (Proj.basicOpen (std𝒜 n) (MvPolynomial.X i)) (L.obj.nonvanishingLocus (s i))
          (hpre i).ge
          (Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j)) •
        L.obj.presheaf.map (L.obj.nonvanishingLocus (s i)).leTop.op (s i) =
      L.obj.presheaf.map (L.obj.nonvanishingLocus (s i)).leTop.op (s j)) :
    let x := fun i : Fin (n + 1) ↦ Proj.toTwistingSheaf (std𝒜 n) (j := 1) rfl ⊤
      ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i⟩
    ∃ e : (Scheme.Modules.pullback g).obj (Proj.twistingSheaf (std𝒜 n) 1) ≅ L.obj,
      ∀ i, e.hom.app ⊤ (g.pullbackSections (Proj.twistingSheaf (std𝒜 n) 1) ⊤ (x i)) = s i := by
  extract_lets x
  let D : Fin (n + 1) → (Proj (std𝒜 n)).Opens := fun k ↦ Proj.basicOpen (std𝒜 n) (MvPolynomial.X k)
  let U : Fin (n + 1) → X.Opens := fun k ↦ L.obj.nonvanishingLocus (s k)
  have hXdeg : ∀ k : Fin (n + 1), (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) ℂ) ∈ (std𝒜 n) 1 :=
    fun k ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X ℂ k)
  have hDcover : ⨆ k, D k = ⊤ :=
    Proj.iSup_basicOpen_eq_top (std𝒜 n) (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)
      (MvPolynomial.irrelevant_eq_span_X (Fin (n + 1)) ℂ).le
  have hO1_inv : SheafOfModules.isInvertible (Proj (std𝒜 n)) (Proj.twistingSheaf (std𝒜 n) 1) :=
    standardProjectiveO1_isInvertible n
  have hpull_inv : SheafOfModules.isInvertible X
      ((Scheme.Modules.pullback g).obj (Proj.twistingSheaf (std𝒜 n) 1)) :=
    SheafOfModules.isInvertible_pullback g (Proj.twistingSheaf (std𝒜 n) 1)
  -- On `D i ⊓ D k`, `chartGenerator k = (X k / X i) • chartGenerator i`.
  have hgen_ratio (i k : Fin (n + 1)) {O : (Proj (std𝒜 n)).Opens}
      (hOi : O ≤ D i) (hOk : O ≤ D k) :
      Proj.twistingSheaf.chartGenerator (𝒜 := std𝒜 n) 1 (MvPolynomial.X k) (hXdeg k) O hOk =
        (Proj (std𝒜 n)).presheaf.map (homOfLE hOi).op
            (Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i k)) •
          Proj.twistingSheaf.chartGenerator (𝒜 := std𝒜 n) 1 (MvPolynomial.X i) (hXdeg i) O hOi := by
    have h1 := Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator (𝒜 := std𝒜 n) 1
      ⟨MvPolynomial.X k, hXdeg k⟩ (hXdeg k)
    rw [← TauCeti.MvPolynomial.awayXRatio_def, TauCeti.MvPolynomial.awayXRatio_self,
      map_one, one_smul] at h1
    have h2 := Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator (𝒜 := std𝒜 n) 1
      ⟨MvPolynomial.X k, hXdeg k⟩ (hXdeg i)
    rw [← TauCeti.MvPolynomial.awayXRatio_def] at h2
    have h1' : (Proj.twistingSheaf (std𝒜 n) 1).presheaf.map (homOfLE hOk).op
        (Proj.toTwistingSheaf (std𝒜 n) rfl (D k) ⟨MvPolynomial.X k, hXdeg k⟩) =
        Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X k) (hXdeg k) O hOk := by
      rw [h1]
      exact Proj.twistingSheaf.res_chartGenerator 1 (MvPolynomial.X k) (hXdeg k) (D k) le_rfl
        (homOfLE hOk)
    have h2' : (Proj.twistingSheaf (std𝒜 n) 1).presheaf.map (homOfLE hOi).op
        (Proj.toTwistingSheaf (std𝒜 n) rfl (D i) ⟨MvPolynomial.X k, hXdeg k⟩) =
        (Proj (std𝒜 n)).presheaf.map (homOfLE hOi).op
            (Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i k)) •
          Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i) (hXdeg i) O hOi := by
      rw [h2, Scheme.Modules.map_smul]
      congr 1
      exact Proj.twistingSheaf.res_chartGenerator 1 (MvPolynomial.X i) (hXdeg i) (D i) le_rfl
        (homOfLE hOi)
    rw [Proj.res_toTwistingSheaf] at h1' h2'
    exact h1'.symm.trans h2'
  -- Local coordinates on `W ⊓ D i` and local glued pieces in `Γ(L.obj, g⁻¹ (W ⊓ D i))`.
  let a : ∀ (W : (Proj (std𝒜 n)).Opens) (i : Fin (n + 1)),
      Γ(Proj.twistingSheaf (std𝒜 n) 1, W) → Γ(Proj (std𝒜 n), W ⊓ D i) := fun W i t ↦
    (Proj.twistingSheaf.chartSectionsLinearEquiv 1 (MvPolynomial.X i) (hXdeg i) (W ⊓ D i)
      inf_le_right).symm
      ((Proj.twistingSheaf (std𝒜 n) 1).presheaf.map (Opens.infLELeft W (D i)).op t)
  have ha_spec (W : (Proj (std𝒜 n)).Opens) (i : Fin (n + 1))
      (t : Γ(Proj.twistingSheaf (std𝒜 n) 1, W)) :
      a W i t • Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i) (hXdeg i) (W ⊓ D i)
          inf_le_right =
        (Proj.twistingSheaf (std𝒜 n) 1).presheaf.map (Opens.infLELeft W (D i)).op t := by
    rw [← Proj.twistingSheaf.chartSectionsLinearEquiv_apply]
    exact (Proj.twistingSheaf.chartSectionsLinearEquiv 1 (MvPolynomial.X i) (hXdeg i) (W ⊓ D i)
      inf_le_right).apply_symm_apply _
  have ha_overlap (W : (Proj (std𝒜 n)).Opens) (i k : Fin (n + 1))
      (t : Γ(Proj.twistingSheaf (std𝒜 n) 1, W)) :
      (Proj (std𝒜 n)).presheaf.map (Opens.infLELeft (W ⊓ D i) (W ⊓ D k)).op (a W i t) =
        (Proj (std𝒜 n)).presheaf.map (Opens.infLERight (W ⊓ D i) (W ⊓ D k)).op (a W k t) *
          (Proj (std𝒜 n)).presheaf.map
            (homOfLE (inf_le_left.trans inf_le_right : (W ⊓ D i) ⊓ (W ⊓ D k) ≤ D i)).op
            (Proj.awayToSection (std𝒜 n) (MvPolynomial.X i)
              (TauCeti.MvPolynomial.awayXRatio i k)) := by
    let O := (W ⊓ D i) ⊓ (W ⊓ D k)
    have hOi : O ≤ D i := inf_le_left.trans inf_le_right
    have hOk : O ≤ D k := inf_le_right.trans inf_le_right
    apply (Proj.twistingSheaf.chartSectionsLinearEquiv 1 (MvPolynomial.X i) (hXdeg i) O hOi).injective
    rw [Proj.twistingSheaf.chartSectionsLinearEquiv_apply,
      Proj.twistingSheaf.chartSectionsLinearEquiv_apply, mul_smul, ← hgen_ratio i k hOi hOk]
    have hL := congrArg ((Proj.twistingSheaf (std𝒜 n) 1).presheaf.map
      (Opens.infLELeft (W ⊓ D i) (W ⊓ D k)).op) (ha_spec W i t)
    have hR := congrArg ((Proj.twistingSheaf (std𝒜 n) 1).presheaf.map
      (Opens.infLERight (W ⊓ D i) (W ⊓ D k)).op) (ha_spec W k t)
    rw [Scheme.Modules.map_smul, Proj.twistingSheaf.res_chartGenerator] at hL hR
    refine hL.trans (Eq.trans ?_ hR.symm)
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
      ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
    congr 2
  -- Glued local sections on `g⁻¹ (W ⊓ D i)`.
  let loc : ∀ (W : (Proj (std𝒜 n)).Opens) (i : Fin (n + 1)),
      Γ(Proj.twistingSheaf (std𝒜 n) 1, W) → Γ(L.obj, g ⁻¹ᵁ (W ⊓ D i)) := fun W i t ↦
    g.app (W ⊓ D i) (a W i t) • L.obj.presheaf.map (g ⁻¹ᵁ (W ⊓ D i)).leTop.op (s i)
  have hhratio_res (i k : Fin (n + 1)) {V : (Proj (std𝒜 n)).Opens} (hVi : V ≤ D i) :
      g.app V ((Proj (std𝒜 n)).presheaf.map (homOfLE hVi).op
          (Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i k))) •
        L.obj.presheaf.map (g ⁻¹ᵁ V).leTop.op (s i) =
      L.obj.presheaf.map (g ⁻¹ᵁ V).leTop.op (s k) := by
    have hVU : g ⁻¹ᵁ V ≤ U i := by
      dsimp only [U]
      rw [← hpre i]
      exact ((Opens.map g.base).map (homOfLE hVi)).le
    have hnat : (Proj (std𝒜 n)).presheaf.map (homOfLE hVi).op ≫ g.app V =
        g.appLE (D i) (U i) (hpre i).ge ≫ X.presheaf.map (homOfLE hVU).op := by
      rw [Scheme.Hom.appLE_map, Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE]
    have h1 := congrArg (L.obj.presheaf.map (homOfLE hVU).op) (hratio i k)
    rw [Scheme.Modules.map_smul] at h1
    have hres (a : Fin (n + 1)) :
        L.obj.presheaf.map (homOfLE hVU).op (L.obj.presheaf.map (U i).leTop.op (s a)) =
          L.obj.presheaf.map (g ⁻¹ᵁ V).leTop.op (s a) := by
      rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
      congr 2
    rw [hres i, hres k] at h1
    have hfun := congrArg (fun φ : Γ(Proj (std𝒜 n), D i) ⟶ Γ(X, g ⁻¹ᵁ V) ↦
      φ (Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i k))) hnat
    exact (congrArg (· • L.obj.presheaf.map (g ⁻¹ᵁ V).leTop.op (s i)) hfun).trans h1
  let Lsh : TopCat.Sheaf AddCommGrpCat X := ⟨L.obj.presheaf, L.obj.isSheaf⟩
  have hcover_W (W : (Proj (std𝒜 n)).Opens) :
      g ⁻¹ᵁ W ≤ ⨆ i : Fin (n + 1), g ⁻¹ᵁ (W ⊓ D i) := by
    rw [← Scheme.Hom.preimage_iSup]
    intro z hz
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hDcover.symm ▸ Opens.mem_top (g.base z))
    exact Opens.mem_iSup.mpr ⟨i, ⟨hz, hi⟩⟩
  have hglue_W (W : (Proj (std𝒜 n)).Opens) (t : Γ(Proj.twistingSheaf (std𝒜 n) 1, W)) :
      ∃! u : Γ(L.obj, g ⁻¹ᵁ W), ∀ i : Fin (n + 1),
        L.obj.presheaf.map ((Opens.map g.base).map (Opens.infLELeft W (D i))).op u =
          loc W i t := by
    refine Lsh.existsUnique_gluing' (fun i ↦ g ⁻¹ᵁ (W ⊓ D i)) (g ⁻¹ᵁ W)
      (fun i ↦ (Opens.map g.base).map (Opens.infLELeft W (D i))) (hcover_W W)
      (fun i ↦ loc W i t) fun i k ↦ ?_
    let O := (W ⊓ D i) ⊓ (W ⊓ D k)
    have hOi : O ≤ D i := inf_le_left.trans inf_le_right
    have hL : L.obj.presheaf.map (Opens.infLELeft (g ⁻¹ᵁ (W ⊓ D i)) (g ⁻¹ᵁ (W ⊓ D k))).op
          (loc W i t) =
        g.app O ((Proj (std𝒜 n)).presheaf.map (Opens.infLELeft (W ⊓ D i) (W ⊓ D k)).op (a W i t)) •
          L.obj.presheaf.map (g ⁻¹ᵁ O).leTop.op (s i) := by
      dsimp only [loc]
      rw [Scheme.Modules.map_smul]
      congr 1
      · exact (congrArg (fun φ : Γ(Proj (std𝒜 n), W ⊓ D i) ⟶ Γ(X, g ⁻¹ᵁ O) ↦ φ (a W i t))
          (g.naturality (Opens.infLELeft (W ⊓ D i) (W ⊓ D k)).op)).symm
      · rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
        congr 2
    have hR : L.obj.presheaf.map (Opens.infLERight (g ⁻¹ᵁ (W ⊓ D i)) (g ⁻¹ᵁ (W ⊓ D k))).op
          (loc W k t) =
        g.app O ((Proj (std𝒜 n)).presheaf.map (Opens.infLERight (W ⊓ D i) (W ⊓ D k)).op (a W k t)) •
          L.obj.presheaf.map (g ⁻¹ᵁ O).leTop.op (s k) := by
      dsimp only [loc]
      rw [Scheme.Modules.map_smul]
      congr 1
      · exact (congrArg (fun φ : Γ(Proj (std𝒜 n), W ⊓ D k) ⟶ Γ(X, g ⁻¹ᵁ O) ↦ φ (a W k t))
          (g.naturality (Opens.infLERight (W ⊓ D i) (W ⊓ D k)).op)).symm
      · rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
        congr 2
    change L.obj.presheaf.map (Opens.infLELeft (g ⁻¹ᵁ (W ⊓ D i)) (g ⁻¹ᵁ (W ⊓ D k))).op (loc W i t) =
      L.obj.presheaf.map (Opens.infLERight (g ⁻¹ᵁ (W ⊓ D i)) (g ⁻¹ᵁ (W ⊓ D k))).op (loc W k t)
    rw [hL, hR, ha_overlap W i k t, map_mul, mul_smul, hhratio_res i k hOi]
  choose ψ_fun hψ_res hψ_uniq using hglue_W
  have hsection_ext (W : (Proj (std𝒜 n)).Opens) {u v : Γ(L.obj, g ⁻¹ᵁ W)}
      (h : ∀ i : Fin (n + 1),
        L.obj.presheaf.map ((Opens.map g.base).map (Opens.infLELeft W (D i))).op u =
          L.obj.presheaf.map ((Opens.map g.base).map (Opens.infLELeft W (D i))).op v) :
      u = v := by
    refine Lsh.eq_of_locally_eq' (fun i ↦ g ⁻¹ᵁ (W ⊓ D i)) (g ⁻¹ᵁ W)
      (fun i ↦ (Opens.map g.base).map (Opens.infLELeft W (D i))) (hcover_W W) u v h
  -- Assemble `ψ : O(1) ⟶ g_* L`.
  let ψ : Proj.twistingSheaf (std𝒜 n) 1 ⟶ (Scheme.Modules.pushforward g).obj L.obj :=
    { val :=
        { app W := by
            obtain ⟨W⟩ := W
            exact ModuleCat.ofHom
              (X := (Proj.twistingSheaf (std𝒜 n) 1).val.obj (Opposite.op W))
              (Y := ((Scheme.Modules.pushforward g).obj L.obj).val.obj (Opposite.op W))
              { toFun := ψ_fun W
                map_add' t₁ t₂ := by
                  apply hsection_ext W
                  intro i
                  have hadd : L.obj.presheaf.map ((Opens.map g.base).map (Opens.infLELeft W (D i))).op
                      (ψ_fun W t₁ + ψ_fun W t₂) =
                      L.obj.presheaf.map ((Opens.map g.base).map (Opens.infLELeft W (D i))).op
                        (ψ_fun W t₁) +
                      L.obj.presheaf.map ((Opens.map g.base).map (Opens.infLELeft W (D i))).op
                        (ψ_fun W t₂) := map_add _ _ _
                  change L.obj.presheaf.map _ (ψ_fun W (t₁ + t₂)) =
                    L.obj.presheaf.map _ (ψ_fun W t₁ + ψ_fun W t₂)
                  rw [hadd, hψ_res W (t₁ + t₂) i, hψ_res W t₁ i, hψ_res W t₂ i]
                  dsimp only [loc, a]
                  have hres_add : (Proj.twistingSheaf (std𝒜 n) 1).presheaf.map (W.infLELeft (D i)).op
                      (t₁ + t₂) =
                      (Proj.twistingSheaf (std𝒜 n) 1).presheaf.map (W.infLELeft (D i)).op t₁ +
                      (Proj.twistingSheaf (std𝒜 n) 1).presheaf.map (W.infLELeft (D i)).op t₂ :=
                    map_add _ _ _
                  rw [hres_add, map_add, map_add, add_smul]
                map_smul' r t := by
                  apply hsection_ext W
                  intro i
                  have hsmul : L.obj.presheaf.map
                      ((Opens.map g.base).map (Opens.infLELeft W (D i))).op
                        (g.app W r • ψ_fun W t) =
                      g.app (W ⊓ D i)
                          ((Proj (std𝒜 n)).presheaf.map (Opens.infLELeft W (D i)).op r) •
                        L.obj.presheaf.map
                          ((Opens.map g.base).map (Opens.infLELeft W (D i))).op
                          (ψ_fun W t) := by
                    rw [Scheme.Modules.map_smul]
                    congr 1
                    exact (congrArg (fun φ : Γ(Proj (std𝒜 n), W) ⟶
                        Γ(X, g ⁻¹ᵁ (W ⊓ D i)) ↦ φ r)
                      (g.naturality (Opens.infLELeft W (D i)).op)).symm
                  change L.obj.presheaf.map _ (ψ_fun W (r • t)) =
                    L.obj.presheaf.map _ (g.app W r • ψ_fun W t)
                  rw [hsmul, hψ_res W (r • t) i, hψ_res W t i]
                  dsimp only [loc, a]
                  have hres_smul : (Proj.twistingSheaf (std𝒜 n) 1).presheaf.map (W.infLELeft (D i)).op
                      (r • t) =
                      (Proj (std𝒜 n)).presheaf.map (W.infLELeft (D i)).op r •
                        (Proj.twistingSheaf (std𝒜 n) 1).presheaf.map (W.infLELeft (D i)).op t :=
                    Scheme.Modules.map_smul _ _ _ _
                  rw [hres_smul, LinearEquiv.map_smul, smul_eq_mul, map_mul, mul_smul] }
          naturality {W₁ W₂} ι := by
            obtain ⟨W₁⟩ := W₁
            obtain ⟨W₂⟩ := W₂
            obtain ⟨f⟩ := ι
            ext t
            apply hsection_ext W₂
            intro i
            have hnat_a : (Proj (std𝒜 n)).presheaf.map
                (homOfLE (inf_le_inf_right (D i) f.le : W₂ ⊓ D i ≤ W₁ ⊓ D i)).op
                  (a W₁ i t) =
                a W₂ i ((Proj.twistingSheaf (std𝒜 n) 1).presheaf.map f.op t) := by
              apply (Proj.twistingSheaf.chartSectionsLinearEquiv 1 (MvPolynomial.X i) (hXdeg i)
                (W₂ ⊓ D i) inf_le_right).injective
              rw [Proj.twistingSheaf.chartSectionsLinearEquiv_apply,
                Proj.twistingSheaf.chartSectionsLinearEquiv_apply, ha_spec]
              have h1 := congrArg ((Proj.twistingSheaf (std𝒜 n) 1).presheaf.map
                (homOfLE (inf_le_inf_right (D i) f.le)).op) (ha_spec W₁ i t)
              rw [Scheme.Modules.map_smul, Proj.twistingSheaf.res_chartGenerator] at h1
              refine h1.trans ?_
              have hc1 : (Proj.twistingSheaf (std𝒜 n) 1).presheaf.map
                    (homOfLE (inf_le_inf_right (D i) f.le)).op
                    ((Proj.twistingSheaf (std𝒜 n) 1).presheaf.map (Opens.infLELeft W₁ (D i)).op t) =
                  (Proj.twistingSheaf (std𝒜 n) 1).presheaf.map
                    ((homOfLE (inf_le_inf_right (D i) f.le)) ≫ Opens.infLELeft W₁ (D i)).op t := by
                rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
              have hc2 : (Proj.twistingSheaf (std𝒜 n) 1).presheaf.map (Opens.infLELeft W₂ (D i)).op
                    ((Proj.twistingSheaf (std𝒜 n) 1).presheaf.map f.op t) =
                  (Proj.twistingSheaf (std𝒜 n) 1).presheaf.map
                    (Opens.infLELeft W₂ (D i) ≫ f).op t := by
                rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
              rw [hc1, hc2]
              congr 2
            change L.obj.presheaf.map _
                (ψ_fun W₂ ((Proj.twistingSheaf (std𝒜 n) 1).presheaf.map f.op t)) =
              L.obj.presheaf.map _
                (L.obj.presheaf.map ((Opens.map g.base).map f).op (ψ_fun W₁ t))
            rw [hψ_res W₂ _ i]
            have hcomp : L.obj.presheaf.map
                ((Opens.map g.base).map (Opens.infLELeft W₂ (D i))).op
                  (L.obj.presheaf.map ((Opens.map g.base).map f).op (ψ_fun W₁ t)) =
                L.obj.presheaf.map
                  ((Opens.map g.base).map
                    (homOfLE (inf_le_inf_right (D i) f.le :
                      W₂ ⊓ D i ≤ W₁ ⊓ D i))).op
                  (L.obj.presheaf.map ((Opens.map g.base).map (Opens.infLELeft W₁ (D i))).op
                    (ψ_fun W₁ t)) := by
              have hl : L.obj.presheaf.map ((Opens.map g.base).map (Opens.infLELeft W₂ (D i))).op
                    (L.obj.presheaf.map ((Opens.map g.base).map f).op (ψ_fun W₁ t)) =
                  L.obj.presheaf.map
                    ((Opens.map g.base).map (Opens.infLELeft W₂ (D i) ≫ f)).op (ψ_fun W₁ t) := by
                rw [CategoryTheory.Functor.map_comp, op_comp, CategoryTheory.Functor.map_comp,
                  ConcreteCategory.comp_apply]
              have hr : L.obj.presheaf.map
                    ((Opens.map g.base).map (homOfLE (inf_le_inf_right (D i) f.le))).op
                    (L.obj.presheaf.map ((Opens.map g.base).map (Opens.infLELeft W₁ (D i))).op
                      (ψ_fun W₁ t)) =
                  L.obj.presheaf.map
                    ((Opens.map g.base).map
                      (homOfLE (inf_le_inf_right (D i) f.le) ≫ Opens.infLELeft W₁ (D i))).op
                    (ψ_fun W₁ t) := by
                rw [CategoryTheory.Functor.map_comp, op_comp, CategoryTheory.Functor.map_comp,
                  ConcreteCategory.comp_apply]
              rw [hl, hr]
              congr 2
            rw [hcomp, hψ_res W₁ t i]
            dsimp only [loc]
            rw [Scheme.Modules.map_smul, ← hnat_a]
            congr 1
            · exact congrArg (fun φ : Γ(Proj (std𝒜 n), W₁ ⊓ D i) ⟶
                  Γ(X, g ⁻¹ᵁ (W₂ ⊓ D i)) ↦ φ (a W₁ i t))
                (g.naturality (homOfLE (inf_le_inf_right (D i) f.le)).op)
            · rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
              congr 2 } }
  -- Take its adjunct `φ : g^* O(1) ⟶ L`.
  let φ : (Scheme.Modules.pullback g).obj (Proj.twistingSheaf (std𝒜 n) 1) ⟶ L.obj :=
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm ψ
  have hφ_x (j : Fin (n + 1)) :
      φ.app ⊤ (g.pullbackSections (Proj.twistingSheaf (std𝒜 n) 1) ⊤ (x j)) = s j := by
    have hadj := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply g φ ⊤ (x j)
    have hψφ : (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ φ = ψ :=
      Equiv.apply_symm_apply _ ψ
    rw [hψφ] at hadj
    change φ.app (g ⁻¹ᵁ ⊤) (g.pullbackSections (Proj.twistingSheaf (std𝒜 n) 1) ⊤ (x j)) = s j
    rw [← hadj]
    change ψ_fun ⊤ (x j) = s j
    apply hsection_ext ⊤
    intro i
    rw [hψ_res]
    dsimp only [loc]
    have ha_x : a ⊤ i (x j) =
        (Proj (std𝒜 n)).presheaf.map (homOfLE (inf_le_right : ⊤ ⊓ D i ≤ D i)).op
          (Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j)) := by
      apply (Proj.twistingSheaf.chartSectionsLinearEquiv 1 (MvPolynomial.X i) (hXdeg i)
        (⊤ ⊓ D i) inf_le_right).injective
      rw [Proj.twistingSheaf.chartSectionsLinearEquiv_apply,
        Proj.twistingSheaf.chartSectionsLinearEquiv_apply, ha_spec]
      have h1 := Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator (𝒜 := std𝒜 n) 1
        ⟨MvPolynomial.X j, hXdeg j⟩ (hXdeg i)
      rw [← TauCeti.MvPolynomial.awayXRatio_def] at h1
      have h1' : (Proj.twistingSheaf (std𝒜 n) 1).presheaf.map
          (homOfLE (inf_le_right : ⊤ ⊓ D i ≤ D i)).op
          (Proj.toTwistingSheaf (std𝒜 n) rfl (D i) ⟨MvPolynomial.X j, hXdeg j⟩) =
          (Proj (std𝒜 n)).presheaf.map (homOfLE (inf_le_right : ⊤ ⊓ D i ≤ D i)).op
              (Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j)) •
            Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i) (hXdeg i) (⊤ ⊓ D i) inf_le_right := by
        rw [h1, Scheme.Modules.map_smul]
        congr 1
        exact Proj.twistingSheaf.res_chartGenerator 1 (MvPolynomial.X i) (hXdeg i) (D i) le_rfl
          (homOfLE inf_le_right)
      rw [Proj.res_toTwistingSheaf] at h1'
      exact (Proj.res_toTwistingSheaf rfl _ _).trans h1'
    rw [ha_x, hhratio_res i j (inf_le_right : ⊤ ⊓ D i ≤ D i)]
    congr 1
  -- Show `φ` is an isomorphism using `isIso_of_forall_exists_bijective_smul`.
  have hφ_iso : IsIso φ := by
    refine Scheme.Modules.isIso_of_forall_exists_bijective_smul φ fun z ↦ ?_
    obtain ⟨i, hzi⟩ := Opens.mem_iSup.mp (hs.symm ▸ Opens.mem_top z)
    refine ⟨U i, hzi,
      ((Scheme.Modules.pullback g).obj (Proj.twistingSheaf (std𝒜 n) 1)).presheaf.map (U i).leTop.op
        (g.pullbackSections (Proj.twistingSheaf (std𝒜 n) 1) ⊤ (x i)),
      fun W' j ↦ ?_⟩
    have hnat := φ.mapPresheaf.naturality_apply (U i).leTop.op
      (g.pullbackSections (Proj.twistingSheaf (std𝒜 n) 1) ⊤ (x i))
    have hφU : φ.app (U i)
        (((Scheme.Modules.pullback g).obj (Proj.twistingSheaf (std𝒜 n) 1)).presheaf.map
          (U i).leTop.op (g.pullbackSections (Proj.twistingSheaf (std𝒜 n) 1) ⊤ (x i))) =
        L.obj.presheaf.map (U i).leTop.op (s i) := by
      simpa only [Scheme.Modules.mapPresheaf_app, Opposite.unop_op, hφ_x i] using hnat
    rw [hφU]
    have hbij := (Scheme.Modules.le_nonvanishingLocus_iff (s i) (U i).leTop).mp le_rfl W' j
    simpa only [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply] using hbij
  exact ⟨asIso φ, hφ_x⟩

/-- The homogeneous coordinates of projective space classify generating tuples in line
bundles, up to isomorphism of the line bundle. -/
@[blueprint "standard_projective_generating_coordinates"]
theorem standardProjectiveGeneratingCoordinates (n : ℕ) (X : Scheme) :
    let P := standardProjectiveO1 n
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
    let x := fun i : Fin (n + 1) ↦ Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤
      ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i⟩
    (∀ g : X ⟶ P.1.left,
      (⨆ i, ((InvertibleSheaf.pullback g).obj P.2).obj.nonvanishingLocus
        (g.pullbackSections P.2.obj ⊤ (x i))) = ⊤) ∧
    ∀ (p : X ⟶ Spec (.of ℂ)) (L : InvertibleSheaf X)
      (s : Fin (n + 1) → Γ(L.obj, ⊤)),
      (⨆ i, L.obj.nonvanishingLocus (s i)) = ⊤ →
      ∃! g : X ⟶ P.1.left, g ≫ P.1.hom = p ∧
        ∃ e : (Scheme.Modules.pullback g).obj P.2.obj ≅ L.obj,
          ∀ i, e.hom.app ⊤ (g.pullbackSections P.2.obj ⊤ (x i)) = s i := by
  constructor
  · intro g
    let g' : X ⟶ Proj (std𝒜 n) := g
    have hDcover : ⨆ i : Fin (n + 1), Proj.basicOpen (std𝒜 n) (MvPolynomial.X i) = ⊤ :=
      Proj.iSup_basicOpen_eq_top (std𝒜 n)
        (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)
        (MvPolynomial.irrelevant_eq_span_X (Fin (n + 1)) ℂ).le
    refine (iSup_congr fun i ↦ nonvanishingLocus_pullback_coord n X g' i).trans ?_
    rw [← Scheme.Hom.preimage_iSup, hDcover, Scheme.Hom.preimage_top]
  · intro p L s hs
    obtain ⟨g, hg, hpre, hratio⟩ := exists_classifying_map n X p L s hs
    have hAway_eq2 : ∀ i j : Fin (n + 1), MvPolynomial.awayXDiv ℂ i j =
        TauCeti.MvPolynomial.awayXRatio (R := ℂ) i j := by
      intro i j
      apply HomogeneousLocalization.val_injective
      simp only [MvPolynomial.awayXDiv, TauCeti.MvPolynomial.awayXRatio_def,
        HomogeneousLocalization.Away.val_mk]
    have hxDiv_eq2 : ∀ i j : Fin (n + 1), AlgebraicGeometry.ProjectiveSpace.xDiv (R := ℂ) i j =
        Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j) :=
      fun i j ↦ congrArg (Proj.awayToSection (std𝒜 n) (MvPolynomial.X i)) (hAway_eq2 i j)
    have hratio' : ∀ i j : Fin (n + 1),
        g.appLE (Proj.basicOpen (std𝒜 n) (MvPolynomial.X i)) (L.obj.nonvanishingLocus (s i))
            (hpre i).ge
            (Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j)) •
          L.obj.presheaf.map (L.obj.nonvanishingLocus (s i)).leTop.op (s i) =
        L.obj.presheaf.map (L.obj.nonvanishingLocus (s i)).leTop.op (s j) := by
      intro i j
      have hEq2 : g.appLE (AlgebraicGeometry.ProjectiveSpace.U n ℂ i) (L.obj.nonvanishingLocus (s i))
            (hpre i).ge (AlgebraicGeometry.ProjectiveSpace.xDiv (R := ℂ) i j) =
          g.appLE (Proj.basicOpen (std𝒜 n) (MvPolynomial.X i)) (L.obj.nonvanishingLocus (s i))
            (hpre i).ge
            (Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j)) := by
        have hsec2 : AlgebraicGeometry.ProjectiveSpace.xDiv (R := ℂ) i j =
            Proj.awayToSection (std𝒜 n) (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j) :=
          hxDiv_eq2 i j
        congr 2
      rw [← hEq2]
      exact hratio i j
    obtain ⟨e, he⟩ := exists_classifying_iso n X L s hs g hpre hratio'
    have hEq : (standardProjectiveO1 n).1.hom = ProjectiveSpace.toSpec n ℂ := by
      change Proj.toSpecCoeff (std𝒜 n) = _
      rw [Proj.toSpecCoeff_def,
        show ProjectiveSpace.toSpec n ℂ = Proj.toSpecZero (std𝒜 n) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ ((std𝒜 n) 0))) from rfl]
    have hEqOld : (standardProjectiveO1 n).1.hom =
        Proj.toSpecZero (std𝒜 n) ≫ (Scheme.Spec.mapIso
          (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) ℂ).toCommRingCatIso.op).inv := by
      change Proj.toSpecCoeff (std𝒜 n) = _
      rw [Proj.toSpecCoeff_def]
      congr 1
    have hgHom : g ≫ (standardProjectiveO1 n).1.hom = p := by
      rw [hEq]; exact hg
    have hgOld : g ≫ (Proj.toSpecZero (std𝒜 n) ≫ (Scheme.Spec.mapIso
        (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) ℂ).toCommRingCatIso.op).inv) = p := by
      rw [← hEqOld]; exact hgHom
    exact ⟨g, ⟨hgHom, e, he⟩, fun g' ⟨hg', e', he'⟩ ↦
      unique_classifying_morphism n X p L s hs g' g
        ⟨by rw [← hEqOld]; exact hg', e', he'⟩ ⟨hgOld, e, he⟩⟩

end HodgeAtoms
