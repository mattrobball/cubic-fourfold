module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ba4375a1242a4c76837e5be9
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.naturality
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Homotopy.Equiv
import TauCeti.AlgebraicTopology.Singular.Excision
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Under the complement-transfer hypotheses, pullback on rational relative singular
cohomology is surjective. -/
@[blueprint "complement_transfer_surjective"]
theorem relative_pair_cohomology_complement_transfer_surjective
    {X Y : TopCat}
    {A : Set X} {B : Set Y}
    (F : TopPair.ofSubset A ⟶ TopPair.ofSubset B)
    (hAB : ∀ x ∈ A, (TopPair.Hom.fst F) x ∈ B)
    (hBA : ∀ y ∈ B, ∃ x ∈ A, (TopPair.Hom.fst F) x = y)
    (hcompl : ∃ e : ↥Aᶜ ≃ₜ ↥Bᶜ,
      ∀ x : ↥Aᶜ, ((e x : Y) = (TopPair.Hom.fst F) (x : X)))
    (hAclosed : IsClosed A) (hBclosed : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hgA : HomotopyRetractionData X A)
    (hgB : HomotopyRetractionData Y B)
    (hcompX : CompactSpace X) (hcompY : CompactSpace Y)
    (ht2X : T2Space X) (ht2Y : T2Space Y)
    (n : ℕ) :
    Function.Surjective
      (AlgebraicTopology.Singular.relativeCohomologyMap ℚ n F) := by
  -- Over a field, pullback on relative cohomology is the dual of pushforward on
  -- relative homology, so surjectivity is injectivity of the homology map.
  have h_hom_inj : Function.Injective (relativeHomologyMap ℚ n F) := by
    -- The inclusion of `A` into its retract neighborhood is a homotopy equivalence.
    let eA : ContinuousMap.HomotopyEquiv (↥A) (↥hgA.U) :=
      { toFun := hgA.i
        invFun := hgA.r
        left_inv := by
          have hri : hgA.r.comp hgA.i = ContinuousMap.id _ := by
            ext x
            simp [ContinuousMap.comp_apply, hgA.hr_retract]
          exact hri ▸ ContinuousMap.Homotopic.refl _
        right_inv := ⟨hgA.H.symm⟩ }
    -- Enlarging the subspace from `A` to that neighborhood is an isomorphism on
    -- relative singular homology.
    have hAU : Set.MapsTo (𝟙 X) A hgA.U := fun _ hx ↦ hgA.hNU hx
    let inclA : TopPair.ofSubset A ⟶ TopPair.ofSubset hgA.U :=
      TopPair.ofSubsetMap (𝟙 X) hAU
    have h_enl :
        IsIso (TopPair.singularHomologyMap inclA (ModuleCat.of ℚ ℚ) n) :=
      TopPair.isIso_singularHomologyMap_of_homotopyEquiv inclA
        (ContinuousMap.HomotopyEquiv.refl _) eA
        (by
          dsimp only [inclA]
          ext x
          exact (TopPair.ofSubsetMap_fst_apply (𝟙 X) hAU x).trans (TopCat.id_app X x))
        (by
          dsimp only [inclA]
          ext x
          apply Subtype.ext
          exact (TopPair.ofSubsetMap_snd_apply (𝟙 X) hAU x).trans
            (hgA.hi_inclusion x).symm)
        (ModuleCat.of ℚ ℚ) n
    -- Collapse `A` to one point. The quotient map of pairs is injective on
    -- relative homology because it factors, after enlarging `A` to `hgA.U`,
    -- through excision and a homeomorphism of complements.
    let sA : Setoid X :=
      ⟨fun x y => x = y ∨ x ∈ A ∧ y ∈ A,
        ⟨fun _ => Or.inl rfl,
          fun h => h.elim (fun hxy => Or.inl hxy.symm) (fun hxy => Or.inr ⟨hxy.2, hxy.1⟩),
          fun hxy hyz => by
            rcases hxy with rfl | ⟨hx, hy⟩
            · exact hyz
            · rcases hyz with rfl | ⟨_, hz⟩
              · exact Or.inr ⟨hx, hy⟩
              · exact Or.inr ⟨hx, hz⟩⟩⟩
    let QX : TopCat := TopCat.of (Quotient sA)
    let a0 : X := hAne.some
    have ha0 : a0 ∈ A := hAne.some_mem
    let ptA : Set QX := {Quotient.mk sA a0}
    let qfst : X ⟶ QX := TopCat.ofHom ⟨Quotient.mk sA, continuous_quotient_mk'⟩
    have hqA : Set.MapsTo qfst A ptA := by
      intro x hx
      change Quotient.mk sA x = Quotient.mk sA a0
      exact Quotient.sound (Or.inr ⟨hx, ha0⟩)
    let qPair : TopPair.ofSubset A ⟶ TopPair.ofSubset ptA :=
      TopPair.ofSubsetMap qfst hqA
    -- Enlarge the collapsed point to the image of the retract neighborhood.
    let qUset : Set QX := Quotient.mk sA '' hgA.U
    have hpt_sub : ptA ⊆ qUset := by
      intro p hp
      obtain rfl : p = Quotient.mk sA a0 := hp
      exact ⟨a0, hgA.hNU ha0, rfl⟩
    have he_maps : Set.MapsTo (𝟙 QX) ptA qUset := fun _ hp => hpt_sub hp
    let ePair : TopPair.ofSubset ptA ⟶ TopPair.ofSubset qUset :=
      TopPair.ofSubsetMap (𝟙 QX) he_maps
    have hqU_maps : Set.MapsTo qfst hgA.U qUset := fun x hx => ⟨x, hx, rfl⟩
    let qU : TopPair.ofSubset hgA.U ⟶ TopPair.ofSubset qUset :=
      TopPair.ofSubsetMap qfst hqU_maps
    have hsquare : qPair ≫ ePair = inclA ≫ qU := by
      dsimp only [qPair, ePair, inclA, qU]
      exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq hqA he_maps hAU hqU_maps
        (by simp)
    have hqU_iso :
        IsIso (TopPair.singularHomologyMap qU (ModuleCat.of ℚ ℚ) n) := by
      have hq_quot : Topology.IsQuotientMap (Quotient.mk sA) := isQuotientMap_quotient_mk'
      have hpre_ptA : Quotient.mk sA ⁻¹' ptA = A := by
        ext x
        simp only [Set.mem_preimage, ptA, Set.mem_singleton_iff]
        constructor
        · intro hx
          rcases Quotient.exact hx with rfl | ⟨hxA, _⟩
          · exact ha0
          · exact hxA
        · intro hx
          exact Quotient.sound (Or.inr ⟨hx, ha0⟩)
      have hpre_qU : Quotient.mk sA ⁻¹' qUset = hgA.U := by
        ext x
        simp only [Set.mem_preimage, qUset, Set.mem_image]
        constructor
        · rintro ⟨u, hu, hux⟩
          rcases Quotient.exact hux with rfl | ⟨_, hx⟩
          · exact hu
          · exact hgA.hNU hx
        · intro hx
          exact ⟨x, hx, rfl⟩
      have hptA_closed : IsClosed ptA := by
        rw [← hq_quot.isClosed_preimage, hpre_ptA]
        exact hAclosed
      have hqU_open : IsOpen qUset := by
        rw [← hq_quot.isOpen_preimage, hpre_qU]
        exact hgA.hU_open
      have hptA_compl_open : IsOpen ptAᶜ := hptA_closed.isOpen_compl
      have hpre_compl : Quotient.mk sA ⁻¹' ptAᶜ = Aᶜ := by
        rw [Set.preimage_compl, hpre_ptA]
      let f_res : ↥(Quotient.mk sA ⁻¹' ptAᶜ) → ↥ptAᶜ := ptAᶜ.restrictPreimage (Quotient.mk sA)
      have hf_quot : Topology.IsQuotientMap f_res :=
        hq_quot.restrictPreimage_isOpen hptA_compl_open
      have hf_inj : Function.Injective f_res := by
        intro x y hxy
        apply Subtype.ext
        have hq : Quotient.mk sA x.1 = Quotient.mk sA y.1 := congrArg Subtype.val hxy
        rcases Quotient.exact hq with h | ⟨hx, _⟩
        · exact h
        · exfalso
          have hx' : x.1 ∈ Aᶜ := hpre_compl ▸ x.2
          exact hx' hx
      have hf_bij : Function.Bijective f_res := ⟨hf_inj, hf_quot.surjective⟩
      let e_pre : ↥(Quotient.mk sA ⁻¹' ptAᶜ) ≃ₜ ↥ptAᶜ :=
        { toEquiv := Equiv.ofBijective f_res hf_bij
          continuous_toFun := hf_quot.continuous
          continuous_invFun := by
            rw [continuous_def]
            intro U hU
            have hpre : (Equiv.ofBijective f_res hf_bij).invFun ⁻¹' U = f_res '' U := by
              ext y
              change (Equiv.ofBijective f_res hf_bij).symm y ∈ U ↔ y ∈ f_res '' U
              constructor
              · intro hy
                exact ⟨(Equiv.ofBijective f_res hf_bij).symm y, hy,
                  (Equiv.ofBijective f_res hf_bij).apply_symm_apply y⟩
              · rintro ⟨x, hx, rfl⟩
                have hleft : (Equiv.ofBijective f_res hf_bij).symm (f_res x) = x :=
                  (Equiv.ofBijective f_res hf_bij).symm_apply_apply x
                rwa [hleft]
            rw [hpre, ← hf_quot.isOpen_preimage, Set.preimage_image_eq _ hf_inj]
            exact hU }
      let e_compl : ↥Aᶜ ≃ₜ ↥ptAᶜ := (Homeomorph.setCongr hpre_compl.symm).trans e_pre
      let pairIso :
          TopPair.ofSubset (X := TopCat.of ↥Aᶜ) (Subtype.val ⁻¹' hgA.U) ≅
            TopPair.ofSubset (X := TopCat.of ↥ptAᶜ) (Subtype.val ⁻¹' qUset) :=
        TopPair.ofSubsetIso (X := TopCat.of ↥Aᶜ) (Y := TopCat.of ↥ptAᶜ) e_compl (fun x => by
          have he : (e_compl x : QX) = Quotient.mk sA x.1 := rfl
          change x.1 ∈ hgA.U ↔ (e_compl x : QX) ∈ qUset
          rw [he, ← hpre_qU]
          rfl)
      have hsq_exc :
          TopPair.excisionMap (X := X) Aᶜ hgA.U ≫ qU =
            pairIso.hom ≫ TopPair.excisionMap (X := QX) ptAᶜ qUset := by
        apply TopPair.hom_ext_of_fst
        ext x
        rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
          ConcreteCategory.comp_apply]
        erw [TopPair.excisionMap_fst_apply, TopPair.excisionMap_fst_apply, TopPair.ofSubsetIso_hom,
          TopPair.ofSubsetMap_fst_apply, TopPair.ofSubsetMap_fst_apply]
        rfl
      have h_exc_X :
          IsIso (TopPair.singularHomologyMap (TopPair.excisionMap (X := X) Aᶜ hgA.U)
            (ModuleCat.of ℚ ℚ) n) :=
        TopPair.isIso_singularHomologyMap_excisionMap_compl (ModuleCat.of ℚ ℚ) hgA.U A
          (by rw [hAclosed.closure_eq, hgA.hU_open.interior_eq]; exact hgA.hNU) n
      have h_exc_Q :
          IsIso (TopPair.singularHomologyMap (TopPair.excisionMap (X := QX) ptAᶜ qUset)
            (ModuleCat.of ℚ ℚ) n) :=
        TopPair.isIso_singularHomologyMap_excisionMap_compl (ModuleCat.of ℚ ℚ) qUset ptA
          (by rw [hptA_closed.closure_eq, hqU_open.interior_eq]; exact hpt_sub) n
      have h_pairIso : IsIso (TopPair.singularHomologyMap pairIso.hom (ModuleCat.of ℚ ℚ) n) := by
        change IsIso (TopPair.singularHomologyMapIso (ModuleCat.of ℚ ℚ) pairIso n).hom
        infer_instance
      have hcomp :
          TopPair.singularHomologyMap (TopPair.excisionMap (X := X) Aᶜ hgA.U)
              (ModuleCat.of ℚ ℚ) n ≫
            TopPair.singularHomologyMap qU (ModuleCat.of ℚ ℚ) n =
          TopPair.singularHomologyMap pairIso.hom (ModuleCat.of ℚ ℚ) n ≫
            TopPair.singularHomologyMap (TopPair.excisionMap (X := QX) ptAᶜ qUset)
              (ModuleCat.of ℚ ℚ) n := by
        rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp, hsq_exc]
      have hcomp_iso :
          IsIso (TopPair.singularHomologyMap (TopPair.excisionMap (X := X) Aᶜ hgA.U)
              (ModuleCat.of ℚ ℚ) n ≫
            TopPair.singularHomologyMap qU (ModuleCat.of ℚ ℚ) n) := by
        rw [hcomp]
        infer_instance
      exact IsIso.of_isIso_comp_left
        (TopPair.singularHomologyMap (TopPair.excisionMap (X := X) Aᶜ hgA.U)
          (ModuleCat.of ℚ ℚ) n)
        (TopPair.singularHomologyMap qU (ModuleCat.of ℚ ℚ) n)
    have hq_inj : Function.Injective
        (TopPair.singularHomologyMap qPair (ModuleCat.of ℚ ℚ) n).hom := by
      have hcomp_iso : IsIso
          (TopPair.singularHomologyMap (qPair ≫ ePair) (ModuleCat.of ℚ ℚ) n) := by
        rw [hsquare, TopPair.singularHomologyMap_comp]
        infer_instance
      have hcomp_inj : Function.Injective
          (TopPair.singularHomologyMap (qPair ≫ ePair) (ModuleCat.of ℚ ℚ) n).hom :=
        (ConcreteCategory.bijective_of_isIso _).1
      have hcomp_eq :
          (TopPair.singularHomologyMap ePair (ModuleCat.of ℚ ℚ) n).hom ∘
            (TopPair.singularHomologyMap qPair (ModuleCat.of ℚ ℚ) n).hom =
          (TopPair.singularHomologyMap (qPair ≫ ePair) (ModuleCat.of ℚ ℚ) n).hom := by
        rw [TopPair.singularHomologyMap_comp]
        rfl
      exact (hcomp_eq ▸ hcomp_inj).of_comp
    -- Collapse `B` in `Y` and descend `F` to a homeomorphism `QX ≃ₜ QY` of pairs.
    have : CompactSpace X := hcompX
    have : CompactSpace Y := hcompY
    have : T2Space X := ht2X
    have : T2Space Y := ht2Y
    obtain ⟨e_compl_F, he_compl_F⟩ := hcompl
    have hmemB_iff : ∀ x : X, (TopPair.Hom.fst F) x ∈ B ↔ x ∈ A := by
      intro x
      refine ⟨fun hxB => ?_, hAB x⟩
      by_contra hxA
      have h1 : (e_compl_F ⟨x, hxA⟩ : Y) = (TopPair.Hom.fst F) x := he_compl_F ⟨x, hxA⟩
      exact (e_compl_F ⟨x, hxA⟩).2 (h1.symm ▸ hxB)
    let sB : Setoid Y :=
      ⟨fun y₁ y₂ => y₁ = y₂ ∨ y₁ ∈ B ∧ y₂ ∈ B,
        ⟨fun _ => Or.inl rfl,
          fun h => h.elim (fun hy => Or.inl hy.symm) (fun hy => Or.inr ⟨hy.2, hy.1⟩),
          fun hyz hzw => by
            rcases hyz with rfl | ⟨hy, hz⟩
            · exact hzw
            · rcases hzw with rfl | ⟨_, hw⟩
              · exact Or.inr ⟨hy, hz⟩
              · exact Or.inr ⟨hy, hw⟩⟩⟩
    let QY : TopCat := TopCat.of (Quotient sB)
    let b0 : Y := hBne.some
    have hb0 : b0 ∈ B := hBne.some_mem
    let ptB : Set QY := {Quotient.mk sB b0}
    let qYfst : Y ⟶ QY := TopCat.ofHom ⟨Quotient.mk sB, continuous_quotient_mk'⟩
    have hqB : Set.MapsTo qYfst B ptB := by
      intro y hy
      change Quotient.mk sB y = Quotient.mk sB b0
      exact Quotient.sound (Or.inr ⟨hy, hb0⟩)
    let qPairY : TopPair.ofSubset B ⟶ TopPair.ofSubset ptB :=
      TopPair.ofSubsetMap qYfst hqB
    have hqY_quot : Topology.IsQuotientMap (Quotient.mk sB) := isQuotientMap_quotient_mk'
    have hsat_open :
        ∀ U : Set Y, IsOpen U → (B ⊆ U ∨ Disjoint B U) → IsOpen (Quotient.mk sB '' U) := by
      intro U hU hsat
      rw [← hqY_quot.isOpen_preimage]
      have hpre : Quotient.mk sB ⁻¹' (Quotient.mk sB '' U) = U := by
        ext y
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨u, hu, huy⟩
          rcases Quotient.exact huy with rfl | ⟨huB, hyB⟩
          · exact hu
          · rcases hsat with hBU | hdisj
            · exact hBU hyB
            · exact (Set.disjoint_left.mp hdisj huB hu).elim
        · intro hy
          exact ⟨y, hy, rfl⟩
      rwa [hpre]
    have : T2Space QY := by
      refine ⟨fun q₁ q₂ hne => ?_⟩
      obtain ⟨y₁, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨y₂, rfl⟩ := Quotient.exists_rep q₂
      by_cases hy₁ : y₁ ∈ B
      · have hy₂ : y₂ ∉ B := fun h => hne (Quotient.sound (Or.inr ⟨hy₁, h⟩))
        obtain ⟨U, V, hUo, hVo, hBU, hy₂V, hUV⟩ :=
          normal_separation hBclosed isClosed_singleton (Set.disjoint_singleton_right.mpr hy₂)
        refine ⟨Quotient.mk sB '' U, Quotient.mk sB '' V,
          hsat_open U hUo (Or.inl hBU),
          hsat_open V hVo (Or.inr (hUV.mono_left hBU)),
          ⟨y₁, hBU hy₁, rfl⟩, ⟨y₂, hy₂V rfl, rfl⟩, ?_⟩
        rw [Set.disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
        rcases Quotient.exact huv with rfl | ⟨hvB, _⟩
        · exact Set.disjoint_left.mp hUV hu hv
        · exact Set.disjoint_left.mp hUV (hBU hvB) hv
      · by_cases hy₂ : y₂ ∈ B
        · obtain ⟨U, V, hUo, hVo, hy₁U, hBV, hUV⟩ :=
            normal_separation isClosed_singleton hBclosed (Set.disjoint_singleton_left.mpr hy₁)
          refine ⟨Quotient.mk sB '' U, Quotient.mk sB '' V,
            hsat_open U hUo (Or.inr (hUV.symm.mono_left hBV)),
            hsat_open V hVo (Or.inl hBV),
            ⟨y₁, hy₁U rfl, rfl⟩, ⟨y₂, hBV hy₂, rfl⟩, ?_⟩
          rw [Set.disjoint_left]
          rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
          rcases Quotient.exact huv with rfl | ⟨_, huB⟩
          · exact Set.disjoint_left.mp hUV hu hv
          · exact Set.disjoint_left.mp hUV hu (hBV huB)
        · have hyne : y₁ ≠ y₂ := fun h => hne (congrArg _ h)
          obtain ⟨U, V, hUo, hVo, hy₁U, hy₂V, hUV⟩ := t2_separation hyne
          refine ⟨Quotient.mk sB '' (U \ B), Quotient.mk sB '' (V \ B),
            hsat_open (U \ B) (hUo.sdiff hBclosed) (Or.inr Set.disjoint_sdiff_right),
            hsat_open (V \ B) (hVo.sdiff hBclosed) (Or.inr Set.disjoint_sdiff_right),
            ⟨y₁, ⟨hy₁U, hy₁⟩, rfl⟩, ⟨y₂, ⟨hy₂V, hy₂⟩, rfl⟩, ?_⟩
          rw [Set.disjoint_left]
          rintro _ ⟨u, ⟨huU, huB⟩, rfl⟩ ⟨v, ⟨hvV, hvB⟩, huv⟩
          rcases Quotient.exact huv with rfl | ⟨hvB', _⟩
          · exact Set.disjoint_left.mp hUV huU hvV
          · exact hvB hvB'
    have : CompactSpace QX := Quotient.compactSpace
    let φ_fun : QX → QY :=
      Quotient.lift (fun x => Quotient.mk sB ((TopPair.Hom.fst F) x)) (by
        intro x₁ x₂ h
        rcases h with rfl | ⟨h₁, h₂⟩
        · rfl
        · exact Quotient.sound (Or.inr ⟨hAB x₁ h₁, hAB x₂ h₂⟩))
    have hφ_cont : Continuous φ_fun :=
      isQuotientMap_quotient_mk'.continuous_iff.mpr
        (continuous_quotient_mk'.comp (TopPair.Hom.fst F).hom.continuous)
    have hφ_bij : Function.Bijective φ_fun := by
      constructor
      · intro q₁ q₂ hq
        obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
        have hq' : Quotient.mk sB ((TopPair.Hom.fst F) x₁) =
            Quotient.mk sB ((TopPair.Hom.fst F) x₂) := hq
        rcases Quotient.exact hq' with hFeq | ⟨hF₁, hF₂⟩
        · by_cases hx₁ : x₁ ∈ A
          · have hx₂ : x₂ ∈ A := (hmemB_iff x₂).1 (hFeq ▸ hAB x₁ hx₁)
            exact Quotient.sound (Or.inr ⟨hx₁, hx₂⟩)
          · have hx₂ : x₂ ∉ A := fun h => hx₁ ((hmemB_iff x₁).1 (hFeq.symm ▸ hAB x₂ h))
            have heq : e_compl_F ⟨x₁, hx₁⟩ = e_compl_F ⟨x₂, hx₂⟩ := by
              apply Subtype.ext
              rw [he_compl_F, he_compl_F, hFeq]
            have hx : x₁ = x₂ := congrArg Subtype.val (e_compl_F.injective heq)
            rw [hx]
        · exact Quotient.sound (Or.inr ⟨(hmemB_iff x₁).1 hF₁, (hmemB_iff x₂).1 hF₂⟩)
      · intro q
        obtain ⟨y, rfl⟩ := Quotient.exists_rep q
        by_cases hy : y ∈ B
        · obtain ⟨x, hx, hFx⟩ := hBA y hy
          exact ⟨Quotient.mk sA x,
            by change Quotient.mk sB ((TopPair.Hom.fst F) x) = _; rw [hFx]⟩
        · let x := e_compl_F.symm ⟨y, hy⟩
          refine ⟨Quotient.mk sA x.1, ?_⟩
          change Quotient.mk sB ((TopPair.Hom.fst F) x.1) = Quotient.mk sB y
          have hFx : (TopPair.Hom.fst F) x.1 = y := by
            have := he_compl_F x
            simp only [x, Homeomorph.apply_symm_apply] at this
            exact this.symm
          rw [hFx]
    let φ_homeo : QX ≃ₜ QY :=
      (show Continuous (Equiv.ofBijective φ_fun hφ_bij) from hφ_cont).homeoOfEquivCompactToT2
    let φIso : TopPair.ofSubset ptA ≅ TopPair.ofSubset ptB :=
      TopPair.ofSubsetIso (X := QX) (Y := QY) φ_homeo (fun q => by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        change Quotient.mk sA x = Quotient.mk sA a0 ↔
          Quotient.mk sB ((TopPair.Hom.fst F) x) = Quotient.mk sB b0
        constructor
        · intro hx
          rcases Quotient.exact hx with rfl | ⟨hxA, _⟩
          · exact Quotient.sound (Or.inr ⟨hAB a0 ha0, hb0⟩)
          · exact Quotient.sound (Or.inr ⟨hAB x hxA, hb0⟩)
        · intro hFx
          rcases Quotient.exact hFx with hFeq | ⟨hFB, _⟩
          · exact Quotient.sound (Or.inr ⟨(hmemB_iff x).1 (hFeq.symm ▸ hb0), ha0⟩)
          · exact Quotient.sound (Or.inr ⟨(hmemB_iff x).1 hFB, ha0⟩))
    have hsq_F : qPair ≫ φIso.hom = F ≫ qPairY := by
      apply TopPair.hom_ext_of_fst
      ext x
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply]
      erw [TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply,
        TopPair.ofSubsetMap_fst_apply, TopPair.ofSubsetMap_fst_apply]
      rfl
    have hφ_iso : IsIso (TopPair.singularHomologyMap φIso.hom (ModuleCat.of ℚ ℚ) n) := by
      change IsIso (TopPair.singularHomologyMapIso (ModuleCat.of ℚ ℚ) φIso n).hom
      infer_instance
    have hφ_inj :
        Function.Injective (TopPair.singularHomologyMap φIso.hom (ModuleCat.of ℚ ℚ) n).hom :=
      (ConcreteCategory.bijective_of_isIso _).1
    have hTC_inj :
        Function.Injective (TopPair.singularHomologyMap F (ModuleCat.of ℚ ℚ) n).hom := by
      have hcomp_inj :
          Function.Injective
            (TopPair.singularHomologyMap (F ≫ qPairY) (ModuleCat.of ℚ ℚ) n).hom := by
        rw [← hsq_F, TopPair.singularHomologyMap_comp]
        exact hφ_inj.comp hq_inj
      have hcomp_eq :
          (TopPair.singularHomologyMap qPairY (ModuleCat.of ℚ ℚ) n).hom ∘
            (TopPair.singularHomologyMap F (ModuleCat.of ℚ ℚ) n).hom =
          (TopPair.singularHomologyMap (F ≫ qPairY) (ModuleCat.of ℚ ℚ) n).hom := by
        rw [TopPair.singularHomologyMap_comp]
        rfl
      exact (hcomp_eq ▸ hcomp_inj).of_comp
    -- Transfer injectivity from Tau Ceti's relative homology to HodgeConjecture's.
    have hnat := relativeHomologyTauCetiIso_naturality ℚ F n
    intro z₁ z₂ hz
    have hz' :
        ((relativeHomologyFunctor ℚ n).map F ≫
          (relativeHomologyTauCetiIso ℚ (TopPair.ofSubset B) n).hom) z₁ =
        ((relativeHomologyFunctor ℚ n).map F ≫
          (relativeHomologyTauCetiIso ℚ (TopPair.ofSubset B) n).hom) z₂ :=
      congrArg (relativeHomologyTauCetiIso ℚ (TopPair.ofSubset B) n).hom hz
    rw [hnat] at hz'
    have hz'' :
        (relativeHomologyTauCetiIso ℚ (TopPair.ofSubset A) n).hom z₁ =
          (relativeHomologyTauCetiIso ℚ (TopPair.ofSubset A) n).hom z₂ :=
      hTC_inj hz'
    exact (ConcreteCategory.bijective_of_isIso
      (relativeHomologyTauCetiIso ℚ (TopPair.ofSubset A) n).hom).1 hz''
  have h_dual_surj :
      Function.Surjective (relativeHomologyMap ℚ n F).dualMap :=
    (LinearMap.dualMap_surjective_iff).2 h_hom_inj
  intro ψ
  obtain ⟨φ, hφ⟩ :=
    h_dual_surj ((relativeCohomologyEquivDualHomology ℚ (TopPair.ofSubset A) n) ψ)
  refine ⟨(relativeCohomologyEquivDualHomology ℚ (TopPair.ofSubset B) n).symm φ, ?_⟩
  apply (relativeCohomologyEquivDualHomology ℚ (TopPair.ofSubset A) n).injective
  ext z
  rw [relativeCohomologyEquivDualHomology_relativeCohomologyMap,
    LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun hφ z

end HodgeAtoms
