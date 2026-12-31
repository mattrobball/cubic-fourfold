module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.two_term_complex
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.square

public section
open CategoryTheory Limits

namespace HodgeAtoms
universe v u w

/-- Let two exact functors be compared by structures which pass to kernels, cokernels and zero
objects. A two-term complex with such structures, whose cohomology carries compatible structures
and invariant projections, has a subcomplex and a quotient of it which remove the complementary
summands and carry structures compatible with all maps. -/
theorem twoTermCorrection_linearized {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]
    {ℬ : Type*} [Category* ℬ] [Abelian ℬ] (P A : 𝒜 ⥤ ℬ) [P.Additive] [A.Additive]
    [PreservesFiniteLimits A] [PreservesFiniteColimits P]
    (L : 𝒜 → Type w) (θ : ∀ M, L M → (P.obj M ⟶ A.obj M))
    (hker : ∀ {M N K : 𝒜} (x : L M) (y : L N) (φ : M ⟶ N)
      (_ : P.map φ ≫ θ _ y = θ _ x ≫ A.map φ) (ι : K ⟶ M) (w : ι ≫ φ = 0)
      (_ : IsLimit (KernelFork.ofι ι w)), ∃ k : L K, P.map ι ≫ θ _ x = θ _ k ≫ A.map ι)
    (hcok : ∀ {M N Q : 𝒜} (x : L M) (y : L N) (φ : M ⟶ N)
      (_ : P.map φ ≫ θ _ y = θ _ x ≫ A.map φ) (π : N ⟶ Q) (w : φ ≫ π = 0)
      (_ : IsColimit (CokernelCofork.ofπ π w)), ∃ k : L Q, P.map π ≫ θ _ k = θ _ y ≫ A.map π)
    (hzero : ∀ {Z : 𝒜}, IsZero Z → Nonempty (L Z))
    (hiso : ∀ {M N : 𝒜} (x : L M) (e : M ≅ N), ∃ y : L N,
      P.map e.hom ≫ θ _ y = θ _ x ≫ A.map e.hom)
    (J : CochainComplex 𝒜 ℤ) [J.IsStrictlyGE (-1)] [J.IsStrictlyLE 0]
    [IsIso (J.iCycles 0)] [IsIso (J.pOpcycles (-1))]
    (lin : ∀ n : ℤ, L (J.X n))
    (diff : ∀ n : ℤ, P.map (J.d n (n + 1)) ≫ θ _ (lin (n + 1)) =
      θ _ (lin n) ≫ A.map (J.d n (n + 1)))
    {H0 H1 K0 K1 : 𝒜} (e0 : H0 ≅ J.homology 0) (e1 : H1 ≅ J.homology (-1))
    (r0 : H0 ⟶ K0) (h0 : K0 ⟶ H0) (hr0 : h0 ≫ r0 = 𝟙 K0)
    (r1 : H1 ⟶ K1) (h1 : K1 ⟶ H1) (hr1 : h1 ≫ r1 = 𝟙 K1)
    (b0 : L H0) (b1 : L H1)
    (hb0 : P.map (inv (J.iCycles 0) ≫ J.homologyπ 0 ≫ e0.inv) ≫ θ _ b0 =
      θ _ (lin 0) ≫ A.map (inv (J.iCycles 0) ≫ J.homologyπ 0 ≫ e0.inv))
    (hb1 : P.map (e1.hom ≫ J.homologyι (-1) ≫ inv (J.pOpcycles (-1))) ≫ θ _ (lin (-1)) =
      θ _ b1 ≫ A.map (e1.hom ≫ J.homologyι (-1) ≫ inv (J.pOpcycles (-1))))
    (hc0 : P.map (r0 ≫ h0) ≫ θ _ b0 = θ _ b0 ≫ A.map (r0 ≫ h0))
    (hc1 : P.map (r1 ≫ h1) ≫ θ _ b1 = θ _ b1 ≫ A.map (r1 ≫ h1)) :
    ∃ (V C W : CochainComplex 𝒜 ℤ) (l : V ⟶ J) (p : J ⟶ W) (q : V ⟶ C) (w : l ≫ p = 0)
      (linV : ∀ n : ℤ, L (V.X n)) (linC : ∀ n : ℤ, L (C.X n)),
      (ShortComplex.mk l p w).ShortExact ∧ W.IsStrictlyGE 0 ∧ C.IsStrictlyLE 0 ∧
      h0 ≫ e0.hom ≫ HomologicalComplex.homologyMap p 0 = 0 ∧
      (∀ n : ℤ, Mono (HomologicalComplex.homologyMap l n)) ∧
      (∃ e : C.homology 0 ≅ K0, HomologicalComplex.homologyMap l 0 ≫ e0.inv ≫ r0 =
        HomologicalComplex.homologyMap q 0 ≫ e.hom) ∧
      (∃ e : C.homology (-1) ≅ K1, HomologicalComplex.homologyMap l (-1) ≫ e1.inv ≫ r1 =
        HomologicalComplex.homologyMap q (-1) ≫ e.hom) ∧
      (∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (J.homology n) ∧ IsZero (C.homology n)) ∧
      (∀ n : ℤ, P.map (V.d n (n + 1)) ≫ θ _ (linV (n + 1)) =
        θ _ (linV n) ≫ A.map (V.d n (n + 1))) ∧
      (∀ n : ℤ, P.map (C.d n (n + 1)) ≫ θ _ (linC (n + 1)) =
        θ _ (linC n) ≫ A.map (C.d n (n + 1))) ∧
      (∀ n : ℤ, P.map (l.f n) ≫ θ _ (lin n) = θ _ (linV n) ≫ A.map (l.f n)) ∧
      (∀ n : ℤ, P.map (q.f n) ≫ θ _ (linC n) = θ _ (linV n) ≫ A.map (q.f n)) := by
  have hR0 : (h0 ≫ e0.hom) ≫ e0.inv ≫ r0 = 𝟙 K0 := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, hr0]
  have hR1 : (h1 ≫ e1.hom) ≫ e1.inv ≫ r1 = 𝟙 K1 := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, hr1]
  obtain ⟨π, V, C, l, p, s, q, wl, ws, hπ, hp0, hs1, hSES, _, hV, hC, hW, hCle, hh, hmono,
    hdeg0, hdeg1, hother⟩ :=
    twoTermCorrection_exists J (e0.inv ≫ r0) (h0 ≫ e0.hom) hR0 (e1.inv ≫ r1) (h1 ≫ e1.hom) hR1
  -- structures on the cohomology of `J`, and invariance of the projections there
  obtain ⟨c0, hc⟩ := hiso b0 e0
  obtain ⟨c1, hc'⟩ := hiso b1 e1
  have hE0 : P.map ((e0.inv ≫ r0) ≫ h0 ≫ e0.hom) ≫ θ _ c0 =
      θ _ c0 ≫ A.map ((e0.inv ≫ r0) ≫ h0 ≫ e0.hom) := by
    simpa only [Category.assoc] using
      linearSquare_comp P A (linearSquare_inv P A e0 hc) (linearSquare_comp P A hc0 hc)
  have hE1 : P.map ((e1.inv ≫ r1) ≫ h1 ≫ e1.hom) ≫ θ _ c1 =
      θ _ c1 ≫ A.map ((e1.inv ≫ r1) ≫ h1 ≫ e1.hom) := by
    simpa only [Category.assoc] using
      linearSquare_comp P A (linearSquare_inv P A e1 hc') (linearSquare_comp P A hc1 hc')
  have hπ0 : P.map (inv (J.iCycles 0) ≫ J.homologyπ 0) ≫ θ _ c0 =
      θ _ (lin 0) ≫ A.map (inv (J.iCycles 0) ≫ J.homologyπ 0) := by
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      linearSquare_comp P A hb0 hc
  have hι1 : P.map (J.homologyι (-1) ≫ inv (J.pOpcycles (-1))) ≫ θ _ (lin (-1)) =
      θ _ c1 ≫ A.map (J.homologyι (-1) ≫ inv (J.pOpcycles (-1))) := by
    simpa only [Iso.inv_hom_id_assoc] using
      linearSquare_comp P A (linearSquare_inv P A e1 hc') hb1
  -- the quotient `W`
  obtain ⟨w0, hw0⟩ := hker c0 c0 _ hE0 (kernel.ι _) (kernel.condition _) (kernelIsKernel _)
  have hπW : P.map π ≫ θ _ w0 = θ _ c0 ≫ A.map π := by
    refine linearSquare_of_mono P A π _ hw0 ?_
    rw [hπ, P.map_sub, A.map_sub, P.map_id, A.map_id, Preadditive.sub_comp,
      Preadditive.comp_sub, Category.id_comp, Category.comp_id, hE0]
  obtain ⟨w0', hw0'⟩ := hiso w0 (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).symm
  have hWex : ∀ n : ℤ, ∃ k : L (((HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) 0).obj
      (kernel ((e0.inv ≫ r0) ≫ h0 ≫ e0.hom))).X n),
      P.map (p.f n) ≫ θ _ k = θ _ (lin n) ≫ A.map (p.f n) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      refine ⟨w0', ?_⟩
      rw [hp0]
      simpa only [Category.assoc, Iso.symm_hom] using
        linearSquare_comp P A hπ0 (linearSquare_comp P A hπW hw0')
    · have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
        (kernel ((e0.inv ≫ r0) ≫ h0 ≫ e0.hom)) n hn
      obtain ⟨k⟩ := hzero hz
      exact ⟨k, (A.map_isZero hz).eq_of_tgt _ _⟩
  choose linW hpW using hWex
  -- the subcomplex `V`
  have hVex := fun n => hker (lin n) (linW n) (p.f n) (hpW n) (l.f n) _ (hV n).some
  choose linV hl using hVex
  have hlm : ∀ n, Mono (l.f n) := fun n => mono_of_isLimit_fork (hV n).some
  have hqe : ∀ n, Epi (q.f n) := fun n => epi_of_isColimit_cofork (hC n).some
  have dV : ∀ n : ℤ, P.map (V.d n (n + 1)) ≫ θ _ (linV (n + 1)) =
      θ _ (linV n) ≫ A.map (V.d n (n + 1)) := by
    intro n
    refine linearSquare_of_mono P A _ (l.f (n + 1)) (hl (n + 1)) ?_
    rw [← l.comm n (n + 1)]
    exact linearSquare_comp P A (hl n) (diff n)
  -- the subcomplex `S` of `V`
  obtain ⟨s1, hs⟩ := hker c1 c1 _ hE1 (kernel.ι _) (kernel.condition _) (kernelIsKernel _)
  obtain ⟨s1', hs'⟩ :=
    hiso s1 (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) _).symm
  have hSex : ∀ n : ℤ, ∃ k : L (((HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) (-1)).obj
      (kernel ((e1.inv ≫ r1) ≫ h1 ≫ e1.hom))).X n),
      P.map (s.f n) ≫ θ _ (linV n) = θ _ k ≫ A.map (s.f n) := by
    intro n
    by_cases hn : n = -1
    · subst hn
      refine ⟨s1', linearSquare_of_mono P A _ (l.f (-1)) (hl (-1)) ?_⟩
      rw [hs1]
      simpa only [Category.assoc, Iso.symm_inv] using
        linearSquare_comp P A (linearSquare_inv P A _ hs') (linearSquare_comp P A hs hι1)
    · have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-1)
        (kernel ((e1.inv ≫ r1) ≫ h1 ≫ e1.hom)) n hn
      obtain ⟨k⟩ := hzero hz
      exact ⟨k, (P.map_isZero hz).eq_of_src _ _⟩
  choose linS hsS using hSex
  -- the quotient `C` of `V`
  have hCex := fun n => hcok (linS n) (linV n) (s.f n) (hsS n) (q.f n) _ (hC n).some
  choose linC hq using hCex
  have dC : ∀ n : ℤ, P.map (C.d n (n + 1)) ≫ θ _ (linC (n + 1)) =
      θ _ (linC n) ≫ A.map (C.d n (n + 1)) := by
    intro n
    refine linearSquare_of_epi P A (q.f n) _ (hq n) ?_
    rw [q.comm n (n + 1)]
    exact linearSquare_comp P A (dV n) (hq (n + 1))
  refine ⟨V, C, _, l, p, q, wl, linV, linC, hSES, hW, hCle, ?_, hmono, hdeg0, hdeg1, hother,
    dV, dC, hl, hq⟩
  exact (Category.assoc _ _ _).symm.trans hh

end HodgeAtoms
