module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism.euclidean_open_duality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism.cap_mayer_vietoris
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism.finite_convex_open_union_duality
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Basic
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace Topology

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace HodgeAtoms

/-- Finite-chart Poincaré duality on a Hausdorff topological manifold.  Compactly supported
cohomology and singular homology vanish above the manifold dimension, and every
compact-support cap map in complementary degrees is bijective. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism.finite_chart_duality"]
theorem finiteChartDuality (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n)
    (L : ModuleCat.{0} ℤ) (m : ℕ) (U : Fin m → Opens M)
    (hcover : ⨆ i, U i = ⊤)
    (hchart : ∀ i, ∃ W : Set (Fin n → ℝ), IsOpen W ∧
      Nonempty ({x : M // x ∈ U i} ≃ₜ {x : Fin n → ℝ // x ∈ W})) :
    let X := TopCat.of M
    let I := ModuleCat.of ℤ (ULift.{0} ℤ)
    let e : I ≅ 𝟙_ (ModuleCat.{0} ℤ) :=
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
    let u : I ⟶ I ⊗ I := TauCeti.integralCoeffComul
    let act : L ⊗ I ⟶ L := (L ◁ e.hom) ≫ (ρ_ L).hom
    have hn : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    (m = 0 → ∀ j : ℕ, Subsingleton (X.compactSupportCohomology I ℤ L j)) ∧
    (m = 0 → ∀ j : ℕ,
      Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj L).obj X)) ∧
    (∀ j : ℕ, n < j → Subsingleton (X.compactSupportCohomology I ℤ L j)) ∧
    (∀ j : ℕ, n < j →
      Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj L).obj X)) ∧
    ∀ (p q : ℕ) (h : p + q = n)
      (D : X.compactSupportCohomology I ℤ L p ⟶
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj X),
      (∀ (A : Compacts X) (α : (TopPair.ofSubset (A : Set X)ᶜ).singularCohomology I ℤ L p),
        D (TopCat.compactSupportCohomologyι p A α) =
          (TopPair.ofSubset (A : Set X)ᶜ).singularCap ℤ u act p q n h α
            (o.fundamentalClassOn hn A.isCompact)) →
      Function.Bijective D := by
  intro X I e u act hn
  have hempty (hm : m = 0) : IsEmpty M := by
    subst m
    refine ⟨fun x ↦ ?_⟩
    have hx : x ∈ (⨆ i, U i : Opens M) := by rw [hcover]; trivial
    rw [Opens.mem_iSup] at hx
    obtain ⟨i, _⟩ := hx
    exact Fin.elim0 i
  have hcohEmpty (hm : m = 0) (j : ℕ) : Subsingleton (X.compactSupportCohomology I ℤ L j) := by
    have : IsEmpty M := hempty hm
    exact ModuleCat.subsingleton_of_isZero
      ((TauCeti.isZero_singularCohomology_of_isEmpty I ℤ L X j).of_iso
        (TopCat.compactSupportCohomologyIsoOfCompactSpace j))
  have hhomEmpty (hm : m = 0) (j : ℕ) : Subsingleton
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj L).obj X) := by
    have : IsEmpty M := hempty hm
    exact ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularHomology_of_isEmpty L X j)
  -- Extension by a homeomorphism is inverted by extension along its inverse.
  have hext {Y Z : TopCat.{0}} [T2Space Y] [T2Space Z] (g : Y ≅ Z) (j : ℕ) :
      IsIso (TopCat.compactSupportCohomologyExtend (R := I) (k := ℤ) (M := L)
        (TopCat.homeoOfIso g).isOpenEmbedding j) := by
    have hc {A B : TopCat.{0}} [T2Space A] [T2Space B] (f : A ⟶ B) (g : B ⟶ A)
        (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (hfg : f ≫ g = 𝟙 A) :
        TopCat.compactSupportCohomologyExtend (R := I) (k := ℤ) (M := L) hf j ≫
          TopCat.compactSupportCohomologyExtend hg j = 𝟙 _ := by
      have hid : IsOpenEmbedding (𝟙 A : A ⟶ A) := IsOpenEmbedding.id
      rw [← TopCat.compactSupportCohomologyExtend_comp hf hg j,
        TopCat.compactSupportCohomologyExtend_congr hfg _ hid,
        TopCat.compactSupportCohomologyExtend_id]
    exact ⟨⟨TopCat.compactSupportCohomologyExtend (TopCat.homeoOfIso g.symm).isOpenEmbedding j,
      hc _ _ _ _ g.hom_inv_id, hc _ _ _ _ g.inv_hom_id⟩⟩
  have hlocal (N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace (Fin n → ℝ) N]
      (oN : TauCeti.HomologicalOrientation N (Fin n → ℝ) n) (f : N → (Fin n → ℝ))
      (hf : IsOpenEmbedding f) :
      (∀ p q (h : p + q = n), Function.Bijective (oN.dualityMap hn L p q h)) ∧
      (∀ j, n < j → IsZero ((TopCat.of N).compactSupportCohomology I ℤ L j)) := by
    -- Pull the orientation back to the Euclidean image and use cap naturality.
    let W : Opens (Fin n → ℝ) := ⟨Set.range f, hf.isOpen_range⟩
    let : ChartedSpace (Fin n → ℝ) W := Opens.instChartedSpace W
    let g : W ≃ₜ N := hf.isEmbedding.toHomeomorph.symm
    let G : TopCat.of W ≅ TopCat.of N := TopCat.isoOfHomeo g
    let oW := oN.comap g.isOpenEmbedding
    have hw := euclideanOpenDuality n (W : Set (Fin n → ℝ)) W.isOpen oW L
    refine ⟨?_, ?_⟩
    · intro p q h
      have hb := hw.2.2 p q h (oW.dualityMap hn L p q h) (by
        intro A α
        rw [oW.dualityMap_compactSupportCohomologyι_apply hn L p q h A α,
          singularCap_integralCoeffComul_eq])
      let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L
      have : IsIso (TopCat.compactSupportCohomologyExtend (R := I) (k := ℤ) (M := L)
          g.isOpenEmbedding p) := hext G p
      have hExt := ConcreteCategory.bijective_of_isIso
        (TopCat.compactSupportCohomologyExtend (R := I) (k := ℤ) (M := L)
          (f := G.hom) g.isOpenEmbedding p)
      apply (Function.Bijective.of_comp_iff _ hExt).mp
      have eq := oN.compactSupportCohomologyExtend_dualityMap hn L
        (j := G.hom.hom) g.isOpenEmbedding p q h
      change Function.Bijective (fun x ↦
        (TopCat.compactSupportCohomologyExtend g.isOpenEmbedding p ≫
          oN.dualityMap hn L p q h) x)
      rw [eq]
      exact (ConcreteCategory.bijective_of_isIso (F.map G.hom)).comp hb
    · intro j hj
      have := hext G j
      have := hw.1 j hj
      have hzero := ModuleCat.isZero_of_subsingleton ((TopCat.of W).compactSupportCohomology I ℤ L j)
      exact hzero.of_iso (asIso
        (TopCat.compactSupportCohomologyExtend (R := I) (k := ℤ) (M := L)
          (TopCat.homeoOfIso G).isOpenEmbedding j)).symm
  have hkey :
      (∀ p q (h : p + q = n), Function.Bijective (o.dualityMap hn L p q h)) ∧
      (∀ j, n < j → IsZero (X.compactSupportCohomology I ℤ L j)) := by
    have finite (k : ℕ) :
        ∀ (N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace (Fin n → ℝ) N]
          (oN : TauCeti.HomologicalOrientation N (Fin n → ℝ) n) (V : Fin k → Opens N),
          (⨆ i, V i) = ⊤ →
          (∀ i, ∃ f : V i → (Fin n → ℝ), IsOpenEmbedding f) →
          (∀ p q (h : p + q = n), Function.Bijective (oN.dualityMap hn L p q h)) ∧
          (∀ j, n < j → IsZero ((TopCat.of N).compactSupportCohomology I ℤ L j)) := by
      induction k with
      | zero =>
        intro N _ _ _ oN V hV _
        have : IsEmpty N := ⟨fun x ↦ by
          have hx : x ∈ (⨆ i, V i : Opens N) := by rw [hV]; trivial
          obtain ⟨i, _⟩ := Opens.mem_iSup.mp hx
          exact Fin.elim0 i⟩
        exact ⟨fun p q h ↦ oN.bijective_dualityMap_of_isEmpty hn L h, fun j _ ↦
          (TauCeti.isZero_singularCohomology_of_isEmpty I ℤ L (TopCat.of N) j).of_iso
            (TopCat.compactSupportCohomologyIsoOfCompactSpace j)⟩
      | succ k ih =>
        intro N _ _ _ oN V hV hchartV
        choose f hf using hchartV
        have : ∀ i, SecondCountableTopology (V i) :=
          fun i ↦ (hf i).isEmbedding.secondCountableTopology
        have : SecondCountableTopology N := secondCountableTopology_of_countable_cover
          (fun i ↦ (V i).isOpen)
          (by simpa only [Opens.coe_iSup, Opens.coe_top] using
            congrArg ((↑) : Opens N → Set N) hV)
        let A : Opens N := ⨆ i : Fin k, V i.castSucc
        let B : Opens N := V (Fin.last k)
        have hAB : A ⊔ B = ⊤ := by
          apply Opens.ext
          refine Set.eq_univ_of_forall fun x ↦ ?_
          have hx : x ∈ (⨆ i, V i : Opens N) := by rw [hV]; trivial
          obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
          induction i using Fin.lastCases with
          | last => exact Or.inr hi
          | cast i => exact Or.inl (Opens.mem_iSup.mpr ⟨i, hi⟩)
        obtain ⟨δc, -, -, -, -, -, -, -, -, -, -, hfive⟩ := capMayerVietoris n N oN L A B hAB
        refine (fun hh ↦ ⟨hh.1, fun j hj ↦ (hh.2 j hj).1⟩) (hfive ?_)
        intro C hC
        have hhom (j : ℕ) (hj : n < j) := TauCeti.isZero_singularHomology_of_lt
          (M := C) (E := Fin n → ℝ) L hn hj
        have hc :
            (∀ p q (h : p + q = n), Function.Bijective
              ((oN.comap C.isOpenEmbedding').dualityMap hn L p q h)) ∧
            (∀ j, n < j → IsZero ((TopCat.of C).compactSupportCohomology I ℤ L j)) := by
          rcases hC with rfl | rfl | rfl
          · -- The earlier charts cover their union by preimage.
            let P (i : Fin k) : Opens A := Opens.comap
              (ContinuousMap.subtypeVal (A : Set N)) (V i.castSucc)
            have hP : (⨆ i, P i) = ⊤ := by
              apply Opens.ext
              refine Set.eq_univ_of_forall fun x ↦ ?_
              obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.property
              exact Opens.mem_iSup.mpr ⟨i, hi⟩
            exact ih A (oN.comap A.isOpenEmbedding') P hP fun i ↦
              ⟨_, (hf i.castSucc).comp
                (A.isOpenEmbedding'.restrictPreimage (V i.castSucc : Set N))⟩
          · exact hlocal B (oN.comap B.isOpenEmbedding') (f (Fin.last k)) (hf (Fin.last k))
          · -- The intersection is an open subset of the last chart.
            have hABle : A ⊓ B ≤ B := inf_le_right
            exact hlocal (A ⊓ B : Opens N) (oN.comap (A ⊓ B : Opens N).isOpenEmbedding') _
              ((hf (Fin.last k)).comp (Opens.isOpenEmbedding_of_le hABle))
        exact ⟨hc.1, fun j hj ↦ ⟨hc.2 j hj, hhom j hj⟩⟩
    exact finite m M o U hcover fun i ↦ by
      obtain ⟨W, hW, ⟨g⟩⟩ := hchart i
      exact ⟨_, hW.isOpenEmbedding_subtypeVal.comp g.isOpenEmbedding⟩
  refine ⟨hcohEmpty, hhomEmpty, fun j hj ↦ ModuleCat.subsingleton_of_isZero (hkey.2 j hj),
    fun j hj ↦ ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularHomology_of_lt L hn hj),
    ?_⟩
  intro p q h D hD
  have hcanonical : D = o.dualityMap hn L p q h := by
    refine TopCat.compactSupportCohomology_hom_ext fun A ↦ ?_
    ext α
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hD A α,
      o.dualityMap_compactSupportCohomologyι_apply hn L p q h A α]
    exact congrArg (fun c ↦ (c α).hom (o.fundamentalClassOn hn A.isCompact))
      (singularCap_integralCoeffComul_eq (TopPair.ofSubset (A : Set X)ᶜ) L p q n h)
  rw [hcanonical]
  exact hkey.1 p q h

end HodgeAtoms
