module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Basic
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.MayerVietoris

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism.cap_mayer_vietoris.compact_stage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism.cap_mayer_vietoris.extension_mono_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism.cap_mayer_vietoris.from_biprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism.cap_mayer_vietoris.graded_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism.cap_mayer_vietoris.to_biprod

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace AlgebraicTopology

namespace HodgeAtoms

/-- Compact-support Mayer–Vietoris compatibility for the Poincaré-duality cap maps supplied by
`TauCeti.HomologicalOrientation.dualityMap`. The compact-support row uses Tau Ceti
compactSupportCohomology; the homology row uses the Tau Ceti Mayer–Vietoris sequence over
`ModuleCat ℤ`. Both rows include the degree-zero endpoint. The connecting square has sign
`(-1)^(p + 1)`. From bijectivity and vanishing on `U`, `V`, and `U ∩ V`, the five lemma gives
the corresponding conclusions on `M`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism.cap_mayer_vietoris"]
theorem capMayerVietoris (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (Fin n → ℝ) M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n) (L : ModuleCat.{0} ℤ)
    (U V : Opens M) (hcover : U ⊔ V = ⊤) :
    let X := TopCat.of M
    let I := ModuleCat.of ℤ (ULift.{0} ℤ)
    let W := U ⊓ V
    let hn : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    let HcO (A : Opens M) (p : ℕ) :=
      ((Opens.toTopCat X).obj A).compactSupportCohomology I ℤ L p
    let Hc (p : ℕ) := X.compactSupportCohomology I ℤ L p
    let HomO (A : Opens M) (q : ℕ) :=
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj
        ((Opens.toTopCat X).obj A)
    let HomM (q : ℕ) :=
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj X
    let flipV (p : ℕ) : HcO U p ⊞ HcO V p ⟶ HcO U p ⊞ HcO V p :=
      biprod.map (𝟙 (HcO U p)) (-(𝟙 (HcO V p)))
    let toC (p : ℕ) :=
      TopCat.compactSupportCohomologyMayerVietorisToBiprod (X := X) I ℤ L U V p ≫ flipV p
    let fromC (p : ℕ) :=
      flipV p ≫
        TopCat.compactSupportCohomologyMayerVietorisFromBiprod (X := X) I ℤ L U V p
    let DRes (A : Opens M) (p q : ℕ) (h : p + q = n) :=
      letI : ChartedSpace (Fin n → ℝ) A := Opens.instChartedSpace A
      (o.comap (j := (Subtype.val : A → M))
        A.2.isOpenEmbedding_subtypeVal).dualityMap hn L p q h
    let D (p q : ℕ) (h : p + q = n) := o.dualityMap hn L p q h
    let DU (p q : ℕ) (h : p + q = n) := DRes U p q h
    let DV (p q : ℕ) (h : p + q = n) := DRes V p q h
    let DW (p q : ℕ) (h : p + q = n) := DRes W p q h
    let ψTo (q : ℕ) :=
      SSet.mayerVietorisToBiprod L
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion
            (Set.inter_subset_left (t := (V : Set M))))))
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion
            (Set.inter_subset_right (s := (U : Set M)))))) q
    let ψFrom (q : ℕ) :=
      SSet.mayerVietorisFromBiprod L
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U : Set M))))
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (V : Set M)))) q
    let hU : IsOpen (U : Set M) := U.isOpen
    let hV : IsOpen (V : Set M) := V.isOpen
    let hUV : (U : Set M) ∪ V = Set.univ := by
      simpa only [Opens.coe_sup, Opens.coe_top] using congrArg ((↑) : Opens M → Set M) hcover
    let boundaryHom (q : ℕ) := TopCat.mayerVietorisδ L hU hV hUV (q + 1) q
    ∃ δc : ∀ p : ℕ, Hc p ⟶ HcO W (p + 1),
      (∀ p : ℕ,
        LinearMap.range (toC p).hom = LinearMap.ker (fromC p).hom) ∧
      (∀ p : ℕ,
        LinearMap.range (fromC p).hom = LinearMap.ker (δc p).hom) ∧
      (∀ p : ℕ,
        LinearMap.range (δc p).hom = LinearMap.ker (toC (p + 1)).hom) ∧
      Mono (toC 0) ∧
      (ShortComplex.mk _ _
        (TopCat.mayerVietorisδ_toBiprod (X := X) (U := (U : Set M)) (V := (V : Set M))
          L hU hV hUV 1 0)).Exact ∧
      (ShortComplex.mk _ _
        (SSet.mayerVietorisToBiprod_fromBiprod L
          ((TopCat.commSq_ofHom_inter (U : Set M) (V : Set M)).map TopCat.toSSet) 0)).Exact ∧
      Epi (ψFrom 0) ∧
      (∀ p q (h : p + q = n),
        DW p q h ≫ ψTo q =
          toC p ≫ biprod.map (DU p q h) (-(DV p q h))) ∧
      (∀ p q (h : p + q = n),
        fromC p ≫ D p q h =
          biprod.map (DU p q h) (-(DV p q h)) ≫ ψFrom q) ∧
      (∀ p q (hpq : p + q + 1 = n),
        let hM : p + (q + 1) = n := by omega
        let hW : p + 1 + q = n := by omega
        D p (q + 1) hM ≫ boundaryHom q =
          ((-1 : ℤ) ^ (p + 1)) • (δc p ≫ DW (p + 1) q hW)) ∧
      ((∀ (A : Opens M), A = U ∨ A = V ∨ A = W →
          (∀ p q (h : p + q = n),
            Function.Bijective (DRes A p q h)) ∧
          (∀ j, n < j → IsZero (HcO A j) ∧ IsZero (HomO A j))) →
        (∀ p q (h : p + q = n), Function.Bijective (D p q h)) ∧
        (∀ j, n < j → IsZero (Hc j) ∧ IsZero (HomM j))) := by
  intro X I W hn HcO Hc HomO HomM flipV toC fromC DRes D DU DV DW ψTo ψFrom hU hV hUV boundaryHom
  let δc (p : ℕ) := TopCat.compactSupportCohomologyMayerVietorisδ (X := X) I ℤ L U V hcover p (p + 1)
  have hflip (p : ℕ) : flipV p ≫ flipV p = 𝟙 _ := by
    dsimp only [flipV]
    apply biprod.hom_ext
    · simp
    · simp
  have hflip_apply (p : ℕ) (x : (HcO U p ⊞ HcO V p : ModuleCat ℤ)) :
      flipV p (flipV p x) = x := by
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using
      ConcreteCategory.congr_hom (hflip p) x
  let e (p : ℕ) : (HcO U p ⊞ HcO V p : ModuleCat ℤ) ≃ₗ[ℤ]
      (HcO U p ⊞ HcO V p : ModuleCat ℤ) :=
    { (flipV p).hom with
      invFun := (flipV p).hom
      left_inv := hflip_apply p
      right_inv := hflip_apply p }
  have hExactToFrom (p : ℕ) :
      LinearMap.range (toC p).hom = LinearMap.ker (fromC p).hom := by
    symm
    apply LinearMap.exact_iff.1
    exact (LinearEquiv.conj_exact_iff_exact _ _ (e p)).2
      (LinearMap.exact_iff.2
        (TopCat.compactSupportCohomologyMayerVietoris_exact₂
          (X := X) I ℤ L U V hcover p).moduleCat_range_eq_ker.symm)
  have hExactFromδ (p : ℕ) :
      LinearMap.range (fromC p).hom = LinearMap.ker (δc p).hom := by
    symm
    apply LinearMap.exact_iff.1
    exact (e p).surjective.comp_exact_iff_exact.2
      (LinearMap.exact_iff.2
        (TopCat.compactSupportCohomologyMayerVietoris_exact₃
          (X := X) I ℤ L U V hcover p (p + 1)).moduleCat_range_eq_ker.symm)
  have hExactδTo (p : ℕ) :
      LinearMap.range (δc p).hom = LinearMap.ker (toC (p + 1)).hom := by
    symm
    apply LinearMap.exact_iff.1
    exact (e (p + 1)).injective.comp_exact_iff_exact.2
      (LinearMap.exact_iff.2
        (TopCat.compactSupportCohomologyMayerVietoris_exact₁
          (X := X) I ℤ L U V hcover p (p + 1)).moduleCat_range_eq_ker.symm)
  have hMono : Mono (toC 0) := by
    letI : Mono (TopCat.compactSupportCohomologyExtend
        (Opens.isOpenEmbedding_toTopCat_map (homOfLE inf_le_left : W ⟶ U)) 0 :
          HcO W 0 ⟶ HcO U 0) :=
      mono_compactSupportCohomologyExtend_zero I L
        (Opens.isOpenEmbedding_toTopCat_map (X := X) (homOfLE inf_le_left : W ⟶ U))
    letI : Mono (TopCat.compactSupportCohomologyMayerVietorisToBiprod (X := X) I ℤ L U V 0) :=
      mono_of_mono_fac (TopCat.compactSupportCohomologyMayerVietorisToBiprod_fst
        (X := X) I ℤ L U V 0)
    letI : IsIso (flipV 0) := ⟨⟨flipV 0, hflip 0, hflip 0⟩⟩
    dsimp only [toC]
    infer_instance
  have hTo (p q : ℕ) (h : p + q = n) :
      DW p q h ≫ ψTo q = toC p ≫ biprod.map (DU p q h) (-(DV p q h)) :=
    capMayerVietorisToBiprod n M o L U V p q h
  have hFrom (p q : ℕ) (h : p + q = n) :
      fromC p ≫ D p q h = biprod.map (DU p q h) (-(DV p q h)) ≫ ψFrom q :=
    capMayerVietorisFromBiprod n M o L U V p q h
  have hConn (p q : ℕ) (h : p + q + 1 = n) :
      D p (q + 1) (by omega) ≫ boundaryHom q =
        ((-1 : ℤ) ^ (p + 1)) • (δc p ≫ DW (p + 1) q (by omega)) := by
    apply TopCat.compactSupportCohomology_hom_ext
    intro C
    have hCover : (C : Set X) ⊆ (U : Set X) ∪ V := by
      rw [hUV]
      exact Set.subset_univ _
    obtain ⟨K, S, hK, hS, hKU, hSV, hC⟩ := C.isCompact.binary_compact_cover hU hV hCover
    let C' : Compacts X := ⟨K ∪ S, hK.union hS⟩
    have hCC' : C = C' := SetLike.coe_injective hC
    rw [hCC']
    let j := Opens.inclusion' (X := X) W
    have hj : IsOpenEmbedding j := Opens.isOpenEmbedding (X := X) W
    have hRange : K ∩ S ⊆ Set.range j := by
      dsimp only [j]
      rw [Opens.set_range_inclusion', Opens.coe_inf]
      exact Set.inter_subset_inter hKU hSV
    let N : Compacts ((Opens.toTopCat X).obj W) :=
      ⟨j ⁻¹' (K ∩ S),
        hj.isInducing.isCompact_preimage' (hK.inter_right hS.isClosed) hRange⟩
    have hN : (N.map j j.hom.continuous : Set X) = K ∩ S :=
      Set.image_preimage_eq_of_subset hRange
    have hId : TopCat.singularCohomologyComplRestrict (X := X) I ℤ L
        (Set.Subset.refl (K ∪ S)) p = 𝟙 _ := by
      unfold TopCat.singularCohomologyComplRestrict
      rw [TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id]
    let dRel := TopCat.singularCohomologyComplMayerVietorisδ (X := X) I ℤ L
      hK.isClosed hS.isClosed p (p + 1)
    let rRel := TopCat.singularCohomologyComplRestrict I ℤ L hN.symm.subset (p + 1)
    let exc := TopCat.singularCohomologyComplCompactsMap
      (R := I) (k := ℤ) (M := L) (f := j) hj.injective N (p + 1)
    have hδ : TopCat.compactSupportCohomologyι p C' ≫ δc p =
        dRel ≫ rRel ≫ exc ≫ TopCat.compactSupportCohomologyι (p + 1) N := by
      have hstage := TopCat.compactSupportCohomologyι_compactSupportCohomologyMayerVietorisδ
        (X := X) I ℤ L U V hcover C' hK hS hKU hSV
        (show (C' : Set X) ⊆ K ∪ S from subset_rfl) N hN.symm.subset p (p + 1)
      simpa only [hId, Category.id_comp] using hstage
    have hM : p + (q + 1) = n := by omega
    have hW : p + 1 + q = n := by omega
    letI : ChartedSpace (Fin n → ℝ) W := Opens.instChartedSpace W
    let oW := o.comap (j := (Subtype.val : W → M)) W.2.isOpenEmbedding_subtypeVal
    have hιD := o.compactSupportCohomologyι_dualityMap hn L p (q + 1) hM C'
    have hιDW : TopCat.compactSupportCohomologyι (p + 1) N ≫ DW (p + 1) q hW =
        oW.capFundamentalClassOn hn L N.isCompact (p + 1) q hW :=
      oW.compactSupportCohomologyι_dualityMap hn L (p + 1) q hW N
    have hLeft := (Category.assoc (TopCat.compactSupportCohomologyι p C')
      (D p (q + 1) hM) (boundaryHom q)).symm.trans (congrArg (· ≫ boundaryHom q) hιD)
    have hStage := capMayerVietorisCompactStage n M o L U V hUV hK hS hKU hSV N hN p q h
    have hcomp : TopCat.compactSupportCohomologyι p C' ≫ δc p ≫ DW (p + 1) q hW =
        dRel ≫ rRel ≫ exc ≫ oW.capFundamentalClassOn hn L N.isCompact (p + 1) q hW := by
      let i := TopCat.compactSupportCohomologyι (R := I) (k := ℤ) (M := L) (p + 1) N
      let w := DW (p + 1) q hW
      have hAssoc := (Category.assoc dRel (rRel ≫ exc ≫ i) w).trans
        (congrArg (dRel ≫ ·) ((Category.assoc rRel (exc ≫ i) w).trans
          (congrArg (rRel ≫ ·) (Category.assoc exc i w))))
      exact (Category.assoc _ _ w).symm.trans ((congrArg (· ≫ w) hδ).trans
        (hAssoc.trans (congrArg (fun cap => dRel ≫ rRel ≫ exc ≫ cap) hιDW)))
    have hRight : TopCat.compactSupportCohomologyι p C' ≫
        (((-1 : ℤ) ^ (p + 1)) • (δc p ≫ DW (p + 1) q hW)) =
        ((-1 : ℤ) ^ (p + 1)) •
          (dRel ≫ rRel ≫ exc ≫ oW.capFundamentalClassOn hn L N.isCompact (p + 1) q hW) := by
      rw [Preadditive.comp_zsmul]
      exact congrArg (((-1 : ℤ) ^ (p + 1)) • ·) hcomp
    exact hLeft.trans (hStage.trans hRight.symm)
  have hEpi : Epi (ψFrom 0) := TopCat.epi_mayerVietorisFromBiprod_zero (X := X) L hUV
  refine ⟨δc, hExactToFrom, hExactFromδ, hExactδTo, hMono, ?_, ?_, hEpi, hTo, hFrom, hConn, ?_⟩
  · exact TopCat.mayerVietoris_exact₁ L hU hV hUV 1 0
  · exact TopCat.mayerVietoris_exact₂ (X := X) L hU hV hUV 0
  · intro hLocal
    have hLocalU := hLocal U (Or.inl rfl)
    have hLocalV := hLocal V (Or.inr (Or.inl rfl))
    have hLocalW := hLocal W (Or.inr (Or.inr rfl))
    let B (p q : ℕ) (h : p + q = n) := biprod.map (DU p q h) (-(DV p q h))
    have hB (p q : ℕ) (h : p + q = n) : Function.Bijective (B p q h) := by
      letI : IsIso (DU p q h) :=
        (ConcreteCategory.isIso_iff_bijective _).2 (hLocalU.1 p q h)
      have hv : Function.Bijective (-(DV p q h)).hom := by
        rw [ModuleCat.hom_neg]
        exact neg_involutive.bijective.comp (hLocalV.1 p q h)
      letI : IsIso (-(DV p q h)) := (ConcreteCategory.isIso_iff_bijective _).2 hv
      exact ConcreteCategory.bijective_of_isIso
        (biprod.mapIso (asIso (DU p q h)) (asIso (-(DV p q h)))).hom
    refine gradedMayerVietorisComparison n toC fromC δc ψTo ψFrom boundaryHom DW B D
      (fun p => LinearMap.exact_iff.2 (hExactToFrom p).symm)
      (fun p => LinearMap.exact_iff.2 (hExactFromδ p).symm)
      (fun p => LinearMap.exact_iff.2 (hExactδTo p).symm) ?_ ?_ ?_ hMono hEpi hTo
      (fun p q h => (hFrom p q h).symm) hConn hLocalW.1 hB ?_
    · intro q
      exact LinearMap.exact_iff.2
        (TopCat.mayerVietoris_exact₂ (X := X) L hU hV hUV q).moduleCat_range_eq_ker.symm
    · intro q
      exact LinearMap.exact_iff.2
        (TopCat.mayerVietoris_exact₃ (X := X) L hU hV hUV (q + 1) q).moduleCat_range_eq_ker.symm
    · intro q
      exact LinearMap.exact_iff.2
        (TopCat.mayerVietoris_exact₁ (X := X) L hU hV hUV (q + 1) q).moduleCat_range_eq_ker.symm
    · intro j hj
      obtain ⟨hCU, hHU⟩ := hLocalU.2 j hj
      obtain ⟨hCV, hHV⟩ := hLocalV.2 j hj
      obtain ⟨hCW, hHW⟩ := hLocalW.2 j hj
      exact ⟨hCW, (biprod_isZero_iff _ _).2 ⟨hCU, hCV⟩,
        hHW, (biprod_isZero_iff _ _).2 ⟨hHU, hHV⟩⟩

end HodgeAtoms
