module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.rigid_chart_represents.projective_map
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback

/-! # Extending a map to projective space by lifting its line bundle and sections -/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- If the pullback of `O(1)` under a map to projective space extends to a line bundle whose sections
restrict surjectively, then the map extends. -/
theorem exists_standardProjective_lift_of_surjective_sections (r : ℕ)
    {X X' : Scheme.{0}} (p : X ⟶ X') (hp : Function.Surjective p)
    (b : X' ⟶ Spec (CommRingCat.of ℂ)) (μ : X ⟶ (standardProjectiveO1 r).1.left)
    (hμ : μ ≫ (standardProjectiveO1 r).1.hom = p ≫ b) (L' : InvertibleSheaf X')
    (e : (Scheme.Modules.pullback p).obj L'.obj ≅
      (Scheme.Modules.pullback μ).obj (standardProjectiveO1 r).2.obj)
    (hsurj : Function.Surjective (p.pullbackSectionsLE L'.obj ⊤ ⊤ p.preimage_top.ge)) :
    ∃ μ' : X' ⟶ (standardProjectiveO1 r).1.left,
      p ≫ μ' = μ ∧ μ' ≫ (standardProjectiveO1 r).1.hom = b := by
  classical
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ) :=
    MvPolynomial.gradedAlgebra
  -- The coordinate sections transported to `p^* L'` along `e`.
  set s : Fin (r + 1) → Γ((Scheme.Modules.pullback p).obj L'.obj, ⊤) :=
    fun i => e.inv.app ⊤ (μ.pullbackSectionsLE (standardProjectiveO1 r).2.obj ⊤ ⊤
      μ.preimage_top.ge (Proj.polynomialCoordinateSection (R := ℂ) (I := Fin (r + 1)) ⊤ i))
    with hs_def
  choose s' hs' using fun i => hsurj (s i)
  -- The coordinate sections generate `O(1)`.
  have hcover_coord : ⨆ i, (standardProjectiveO1 r).2.obj.nonvanishingLocus
        (Proj.polynomialCoordinateSection (R := ℂ) (I := Fin (r + 1)) ⊤ i) = ⊤ := by
    have h : ⨆ i, (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ)
          1).nonvanishingLocus
          (Proj.polynomialCoordinateSection (R := ℂ) (I := Fin (r + 1)) ⊤ i) = ⊤ := by
      simp only [Proj.nonvanishingLocus_polynomialCoordinateSection, top_inf_eq]
      exact Proj.iSup_basicOpen_X_eq_top ℂ (Fin (r + 1))
    exact h
  -- Hence their pullbacks along `μ` generate `μ^* O(1)`, and so the `s i` generate `p^* L'`.
  have hcover_μ : ⨆ i, ((Scheme.Modules.pullback μ).obj
        (standardProjectiveO1 r).2.obj).nonvanishingLocus
        (μ.pullbackSectionsLE (standardProjectiveO1 r).2.obj ⊤ ⊤ μ.preimage_top.ge
          (Proj.polynomialCoordinateSection (R := ℂ) (I := Fin (r + 1)) ⊤ i)) = ⊤ := by
    have h := InvertibleSheaf.iSup_nonvanishingLocus_pullbackSectionsLE_eq_top
      (standardProjectiveO1 r).2
      (fun i => Proj.polynomialCoordinateSection (R := ℂ) (I := Fin (r + 1)) ⊤ i)
      hcover_coord μ
    exact h
  have hcover_s : ⨆ i, ((Scheme.Modules.pullback p).obj L'.obj).nonvanishingLocus (s i) = ⊤ := by
    have hi : ∀ i, ((Scheme.Modules.pullback p).obj L'.obj).nonvanishingLocus (s i) =
        ((Scheme.Modules.pullback μ).obj (standardProjectiveO1 r).2.obj).nonvanishingLocus
          (μ.pullbackSectionsLE (standardProjectiveO1 r).2.obj ⊤ ⊤ μ.preimage_top.ge
            (Proj.polynomialCoordinateSection (R := ℂ) (I := Fin (r + 1)) ⊤ i)) := by
      intro i
      exact Scheme.Modules.nonvanishingLocus_hom_app e.symm _
    rw [iSup_congr hi]
    exact hcover_μ
  -- The preimage under `p` of the nonvanishing locus of `s' i` is that of `s i`.
  have hpre_i : ∀ i, p ⁻¹ᵁ L'.obj.nonvanishingLocus (s' i) =
      ((Scheme.Modules.pullback p).obj L'.obj).nonvanishingLocus (s i) := by
    intro i
    rw [← hs' i, Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]
  -- Since `p` is surjective, the `s' i` generate `L'`.
  have hcover' : ⨆ i, L'.obj.nonvanishingLocus (s' i) = ⊤ := by
    refine eq_top_iff.mpr fun x' _ => ?_
    obtain ⟨x, hx⟩ := hp x'
    have hxmem : x ∈ ⨆ i, ((Scheme.Modules.pullback p).obj L'.obj).nonvanishingLocus (s i) := by
      rw [hcover_s]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hxmem
    rw [← hpre_i i] at hi
    have hi2 : p x ∈ L'.obj.nonvanishingLocus (s' i) := hi
    rw [hx] at hi2
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi2⟩
  -- The map to projective space defined by the `s' i`.
  obtain ⟨μ', hμ'prop, -⟩ := existsUnique_map_to_standardProjective r b L' s' hcover'
  obtain ⟨e', he', -⟩ := hμ'prop.2
  refine ⟨μ', ?_, hμ'prop.1⟩
  -- Both `μ` and `p ≫ μ'` satisfy the defining property of the map for the sections of
  -- `μ^* O(1)` pulled back along `μ`, so they are equal by uniqueness.
  set tμ : Fin (r + 1) → Γ((Scheme.Modules.pullback μ).obj (standardProjectiveO1 r).2.obj, ⊤) :=
    fun i => μ.pullbackSectionsLE (standardProjectiveO1 r).2.obj ⊤ ⊤ μ.preimage_top.ge
      (Proj.polynomialCoordinateSection (R := ℂ) (I := Fin (r + 1)) ⊤ i) with htμ_def
  obtain ⟨ν₀, -, huniq⟩ := existsUnique_map_to_standardProjective r (p ≫ b)
    ((InvertibleSheaf.pullback μ).obj (standardProjectiveO1 r).2) tμ hcover_μ
  obtain ⟨e2, he2⟩ := Scheme.Hom.exists_pullbackIso_comp_of_pullback μ'
    (standardProjectiveO1 r).2.obj ⊤ p ⊤ μ'.preimage_top.ge e'
    (fun i => Proj.polynomialCoordinateSection (R := ℂ) (I := Fin (r + 1)) ⊤ i) s' he'
    p.preimage_top.ge
  have he_s : ∀ i, e.hom.app ⊤ (s i) = tμ i := by
    intro i
    show e.hom.app ⊤ (e.inv.app ⊤ _) = _
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.inv_hom_id]
    rfl
  have hs_pμ' : ∀ i, (e2 ≪≫ e).hom.app ⊤ ((p ≫ μ').pullbackSectionsLE
        (standardProjectiveO1 r).2.obj ⊤ ⊤ (p ≫ μ').preimage_top.ge
        (Proj.polynomialCoordinateSection (R := ℂ) (I := Fin (r + 1)) ⊤ i)) = tμ i := by
    intro i
    simp only [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [he2 i, hs' i]
    exact he_s i
  have hPμ : μ ≫ (standardProjectiveO1 r).1.hom = p ≫ b ∧
      ∃! eμ : (Scheme.Modules.pullback μ).obj (standardProjectiveO1 r).2.obj ≅
          ((InvertibleSheaf.pullback μ).obj (standardProjectiveO1 r).2).obj,
        ∀ i, eμ.hom.app ⊤ (μ.pullbackSectionsLE (standardProjectiveO1 r).2.obj ⊤ ⊤
          μ.preimage_top.ge
          (Proj.polynomialCoordinateSection (R := ℂ) (I := Fin (r + 1)) ⊤ i)) = tμ i :=
    ⟨hμ, Iso.refl _, fun i => rfl, fun eμ hμ' => Iso.ext
      (μ.pullbackPolynomialTwistingSheaf_hom_ext eμ.hom (Iso.refl _).hom fun i => hμ' i)⟩
  have hPpμ' : (p ≫ μ') ≫ (standardProjectiveO1 r).1.hom = p ≫ b ∧
      ∃! eμ : (Scheme.Modules.pullback (p ≫ μ')).obj (standardProjectiveO1 r).2.obj ≅
          ((InvertibleSheaf.pullback μ).obj (standardProjectiveO1 r).2).obj,
        ∀ i, eμ.hom.app ⊤ ((p ≫ μ').pullbackSectionsLE (standardProjectiveO1 r).2.obj ⊤ ⊤
          (p ≫ μ').preimage_top.ge
          (Proj.polynomialCoordinateSection (R := ℂ) (I := Fin (r + 1)) ⊤ i)) = tμ i :=
    ⟨by rw [Category.assoc, hμ'prop.1], e2 ≪≫ e, hs_pμ', fun eμ hμ' => Iso.ext
      ((p ≫ μ').pullbackPolynomialTwistingSheaf_hom_ext eμ.hom (e2 ≪≫ e).hom
        fun i => (hμ' i).trans (hs_pμ' i).symm)⟩
  exact (huniq (p ≫ μ') hPpμ').trans (huniq μ hPμ).symm

end HodgeAtoms.Stack
