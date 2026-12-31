module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_expansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.section_ideal_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.marking_ideal_cartier
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import StacksFrontier.AlgebraicGeometry.Chow.InfinityCentreResidualDivisor

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles
namespace HodgeAtoms.Stack
universe u

/-- Polynomial coordinates for the contraction itself near a surviving mark. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_expansion_atlas"]
theorem forgettingCartier_expansion_atlas {S V : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q (n + 1)) (G : PrestableMap q n)
    (hF : GenusZero F.curve.toBase) (hG : GenusZero G.curve.toBase)
    (sF : F.IsStableMap) (sG : G.IsStableMap)
    (ρ : F.curve.total ⟶ G.curve.total) (hr : ρ ≫ G.curve.toBase = F.curve.toBase)
    (hfib : IsForgottenMarkFiberContraction F G 0 ρ hr)
    (hm : ρ ≫ G.map = F.map)
    (hs : ∀ i : Fin n, F.curve.marking i.succ ≫ ρ = G.curve.marking i)
    (δ : S ⟶ G.curve.total) (hδ : δ ≫ G.curve.toBase = 𝟙 S)
    (hzero : F.curve.marking 0 ≫ ρ = δ)
    (i : Fin n) (hreg : ((G.curve.marking i).ker.comap δ).IsEffectiveCartier)
    (s : S) (hmeet : δ s = G.curve.marking i s) :
    ∃ (A : Type u) (_ : CommRing A) (b : Spec (.of A) ⟶ S) (_ : Etale b) (a : A),
      let X := Spec (CommRingCat.of (Polynomial A))
      let σ (x : A) := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom x))
      s ∈ Set.range b.base ∧ Function.Injective (fun y => y * (Scheme.ΓSpecIso (.of A)).inv.hom a) ∧
      (∀ {T : Scheme.{u}} (z : T ⟶ Spec (.of A)), z ≫ b ≫ δ = z ≫ b ≫ G.curve.marking i ↔
        z.appTop ((Scheme.ΓSpecIso (.of A)).inv.hom a) = 0) ∧
      ∃ (U W : Scheme.{u}) (t : U ⟶ G.curve.total) (g : U ⟶ X)
        (e : W ⟶ F.curve.total)
        (v : W ⟶ X) (r : W ⟶ U) (l : Spec (.of A) ⟶ W)
        (h : Polynomial A →ₐ[A] Polynomial A),
        Etale t ∧ Etale g ∧ Etale e ∧ Etale v ∧
        t ≫ G.curve.toBase = g ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A))) ≫ b ∧
        e ≫ ρ = r ≫ t ∧ r ≫ g = v ≫ Spec.map (CommRingCat.ofHom h.toRingHom) ∧
        h Polynomial.X = algebraMap A (Polynomial A) a * Polynomial.X ∧
        l ≫ e = b ≫ F.curve.marking i.succ ∧ l ≫ v = σ 0 := by
  let P := G.curve
  have : PrestableFamily P.toBase := P.prestableFamily
  have : IsClosedImmersion δ := δ.isClosedImmersion_of_comp_eq_id hδ
  have hδfp := sectionIdeal_isFinitePresentation
    (show AtWorstNodalOfRelativeDimensionOne P.toBase from
      PrestableFamily.atWorstNodalOfRelativeDimensionOne) hδ
  let J := ∏ j, (P.marking j).ker
  have hJfp : J.sheaf.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation
      (R := P.total.ringCatSheaf) (M := J.sheaf)
      (hM := (markingIdeal_isEffectiveCartier P).isInvertible_sheaf)
  obtain ⟨e, he, _⟩ := forgettingCartier_expansion_projection F G hF hG sF sG ρ hr hfib hm hs δ hδ hzero
  let K := ∏ j : {j : Fin n // j ≠ i}, (P.marking j.val).ker
  let V : P.total.Opens := K.support.compl
  have hK : (K.support : Set P.total) =
      ⋃ j : {j : Fin n // j ≠ i}, ((P.marking j.val).ker.support : Set P.total) :=
    Scheme.IdealSheafData.coe_support_prod _
  have hV : Set.range (P.marking i) ⊆ V := by
    intro x hi
    change x ∉ (K.support : Set P.total)
    rw [hK]
    intro hm
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hm
    rw [Scheme.Hom.support_ker, (P.marking j.val).isClosedEmbedding.isClosed_range.closure_eq] at hj
    exact Set.disjoint_left.mp (P.pairwise_disjoint_range j.property) hj hi
  have hVJ : J.comap V.ι = (P.marking i).ker.comap V.ι := by
    dsimp only [J]
    rw [Scheme.IdealSheafData.comap_prod]
    refine Finset.prod_eq_single_of_mem i (Finset.mem_univ _) ?_
    intro j _ hji
    rw [Scheme.IdealSheafData.one_eq_top]
    apply Stacks.AlgebraicGeometry.Scheme.IdealSheafData.comap_ι_eq_top_of_le_support_compl
    intro y hx hxj
    apply (show y ∉ (K.support : Set P.total) from hx)
    rw [hK]
    exact Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hxj⟩
  
  have hc := (forgettingCartier_equalizer hδ (P.marking_comp_toBase i)).1
  obtain ⟨A, c, b, hb, a, hcov, hk, htest, U, W, t, g, e', v, r, l, h, ht, hg,
    he', hv, htf, hep, hrg, hx, hle, hlv⟩ :=
    forgettingCartier_etale_chart hδ (P.marking_comp_toBase i) J s hmeet
      (P.range_marking_subset_smoothLocus i ⟨s,hmeet.symm⟩) V hV hVJ
      (by rw [hc]; exact hreg) (F.curve.marking i.succ ≫ e.hom)
      (by rw [Category.assoc, he, hs])
  obtain ⟨hreg', hzero'⟩ := forgettingCartier_parameter_regular a hk
  refine ⟨A, c, b, hb, a, hcov, hreg', fun z => (htest z).trans (hzero' z),
    U, W, t, g, e' ≫ e.inv, v, r, l, h, ht, hg, inferInstance, hv, htf, ?_,
    hrg, hx, ?_, hlv⟩
  · rw [← he, Category.assoc, Iso.inv_hom_id_assoc, hep]
  · rw [← Category.assoc, hle, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end HodgeAtoms.Stack
