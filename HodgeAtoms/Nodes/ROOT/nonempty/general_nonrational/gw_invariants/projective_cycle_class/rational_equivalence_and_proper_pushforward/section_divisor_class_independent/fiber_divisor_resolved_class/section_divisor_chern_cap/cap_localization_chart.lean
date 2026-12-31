module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.AlgebraicTopology.Cohomology.Cap.Excisive
public import SymplecticGeometry.Topology.Category.TopCat.Monoidal
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

public section

open CategoryTheory AlgebraicTopology MonoidalCategory CartesianMonoidalCategory Topology

namespace HodgeAtoms

/-- Composition of the maps on rational relative homology induced by maps of subset pairs. -/
private theorem capLoc_map_map {X Y Z : TopCat.{0}} {A : Set X} {B : Set Y} {C : Set Z}
    (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B C)
    (hk : Set.MapsTo k A C) (h : f ≫ g = k) (n : ℕ)
    (z : ((TopPair.ofSubset A).singularHomology (ModuleCat.of ℚ ℚ) n : ModuleCat.{0} ℚ)) :
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap g hg) (ModuleCat.of ℚ ℚ) n).hom
        ((TopPair.singularHomologyMap (TopPair.ofSubsetMap f hf) (ModuleCat.of ℚ ℚ) n).hom z) =
      (TopPair.singularHomologyMap (TopPair.ofSubsetMap k hk) (ModuleCat.of ℚ ℚ) n).hom z := by
  have e : TopPair.ofSubsetMap k hk = TopPair.ofSubsetMap f hf ≫ TopPair.ofSubsetMap g hg :=
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq hf hg hk h).symm
  rw [e, TopPair.singularHomologyMap_comp]
  rfl

/-- A homotopy of continuous maps which preserves the subsets gives equal maps on relative
homology. -/
private theorem capLoc_homotopy {X Y : TopCat.{0}} {B : Set X} {B' : Set Y} (f g : X ⟶ Y)
    (hf : Set.MapsTo f B B') (hg : Set.MapsTo g B B') (H : f.hom.Homotopy g.hom)
    (hH : ∀ (s : unitInterval) (x : X), x ∈ B → H (s, x) ∈ B') (n : ℕ) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap f hf) (ModuleCat.of ℚ ℚ) n =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap g hg) (ModuleCat.of ℚ ℚ) n := by
  let f' : TopPair.ofSubset B ⟶ TopPair.ofSubset B' :=
    TopPair.ofHom f (TopCat.ofHom ⟨hf.restrict, f.hom.continuous.restrict hf⟩) (by ext; rfl)
  let g' : TopPair.ofSubset B ⟶ TopPair.ofSubset B' :=
    TopPair.ofHom g (TopCat.ofHom ⟨hg.restrict, g.hom.continuous.restrict hg⟩) (by ext; rfl)
  have ef : TopPair.ofSubsetMap f hf = f' :=
    TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst f hf)
  have eg : TopPair.ofSubsetMap g hg = g' :=
    TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst g hg)
  let K : TopPair.Homotopy f' g' :=
    { fst := H
      snd :=
        { toFun := fun p => ⟨H (p.1, p.2.1), hH p.1 p.2.1 p.2.2⟩
          continuous_toFun := by
            refine Continuous.subtype_mk (H.continuous.comp ?_) _
            exact continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
          map_zero_left := fun x => Subtype.ext (H.apply_zero x.1)
          map_one_left := fun x => Subtype.ext (H.apply_one x.1) } }
  rw [ef, eg]
  exact K.congr_singularHomologyMap (ModuleCat.of ℚ ℚ) n

/-- The relative cap with a class supported on a closed subspace `V`, localized in a chart: if a
neighbourhood of `V` retracts onto `V` compatibly with its inclusion, then the cap product lifts
to `V`, and its local value at a point of the chart is the value computed in the chart. -/
@[blueprint "HodgeAtoms.capLocalization_of_chart"]
theorem capLocalization_of_chart
    {M V : TopCat.{0}} [T2Space M] (i : V ⟶ M) (hi : IsClosedEmbedding i)
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : TopCat.of F ⊗ TopCat.of E ⟶ M) (hg : IsOpenEmbedding g)
    (hgi : ∀ w : ↑(TopCat.of F ⊗ TopCat.of E),
      g w ∈ Set.range i ↔ fst (TopCat.of F) (TopCat.of E) w = (0 : F))
    (σ : TopCat.of E ⟶ V)
    (hσ : ∀ t : E, i (σ t) = g (TopCat.prodHomeomorphTensorObj F E (0, t)))
    (N : Set M) (hN : IsOpen N) (hiN : ∀ v : V, i v ∈ N) (ρ : C(N, V))
    (hρ : ∀ v : V, ρ ⟨i v, hiN v⟩ = v)
    (hhom : (⟨Subtype.val, continuous_subtypeVal⟩ : C(N, M)).Homotopic (i.hom.comp ρ))
    (p q n : ℕ) (h : p + q = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj M)
    (α : (TopPair.ofSubset (X := M) (Set.range i)ᶜ).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) p)
    (γ : ((TopPair.ofSubset (X := TopCat.of F ⊗ TopCat.of E)
      (fst (TopCat.of F) (TopCat.of E) ⁻¹' ({0}ᶜ : Set F) ∪
        snd (TopCat.of F) (TopCat.of E) ⁻¹' ({0}ᶜ : Set E))).singularHomology
          (ModuleCat.of ℚ ℚ) n : ModuleCat.{0} ℚ))
    (hgγ : Set.MapsTo g (fst (TopCat.of F) (TopCat.of E) ⁻¹' ({0}ᶜ : Set F) ∪
      snd (TopCat.of F) (TopCat.of E) ⁻¹' ({0}ᶜ : Set E)) ({i (σ (0 : E))}ᶜ : Set M))
    (hγ : ((TopPair.ofSubset (X := M) ({i (σ (0 : E))}ᶜ : Set M)).singularHomologyπ
        (ModuleCat.of ℚ ℚ) n).hom μ =
      (TopPair.singularHomologyMap (TopPair.ofSubsetMap g hgγ) (ModuleCat.of ℚ ℚ) n).hom γ)
    (hgα : Set.MapsTo g (fst (TopCat.of F) (TopCat.of E) ⁻¹' ({0}ᶜ : Set F)) (Set.range i)ᶜ)
    (x : ((TopPair.ofSubset (X := TopCat.of E) ({0}ᶜ : Set E)).singularHomology
      (ModuleCat.of ℚ ℚ) q : ModuleCat.{0} ℚ))
    (hx : (TopPair.singularHomologyMap (TopPair.ofSubsetMap (snd (TopCat.of F) (TopCat.of E))
          (Set.mapsTo_preimage _ ({0}ᶜ : Set E))) (ModuleCat.of ℚ ℚ) q).hom
        ((TopCat.singularRelativeCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
          (fst (TopCat.of F) (TopCat.of E) ⁻¹' ({0}ᶜ : Set F))
          (snd (TopCat.of F) (TopCat.of E) ⁻¹' ({0}ᶜ : Set E))
          ((isOpen_compl_singleton.preimage (fst (TopCat.of F) (TopCat.of E)).hom.continuous).preimage
            continuous_subtypeVal)
          ((isOpen_compl_singleton.preimage (snd (TopCat.of F) (TopCat.of E)).hom.continuous).preimage
            continuous_subtypeVal) p q n h
          (TopPair.singularCohomologyMap (TopPair.ofSubsetMap g hgα) p α)).hom γ) = x)
    (hσx : Set.MapsTo σ ({0}ᶜ : Set E) ({σ (0 : E)}ᶜ : Set V)) :
    ∃ c : ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).obj V,
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).map i).hom c =
          ((TopPair.ofSubset (X := M) (Set.range i)ᶜ).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
            (λ_ (ModuleCat.of ℚ ℚ)).hom p q n h α).hom
            (((TopPair.ofSubset (X := M) (Set.range i)ᶜ).singularHomologyπ
              (ModuleCat.of ℚ ℚ) n).hom μ) ∧
        ((TopPair.ofSubset (X := V) ({σ (0 : E)}ᶜ : Set V)).singularHomologyπ
            (ModuleCat.of ℚ ℚ) q).hom c =
          (TopPair.singularHomologyMap (TopPair.ofSubsetMap σ hσx) (ModuleCat.of ℚ ℚ) q).hom x := by
  let e := TopCat.prodHomeomorphTensorObj F E
  have hfst : ∀ z : F × E, fst (TopCat.of F) (TopCat.of E) (e z) = z.1 :=
    fun z => TopCat.fst_prodHomeomorphTensorObj F E z
  have hsnd : ∀ z : F × E, snd (TopCat.of F) (TopCat.of E) (e z) = z.2 :=
    fun z => TopCat.snd_prodHomeomorphTensorObj F E z
  have heta : ∀ w : ↑(TopCat.of F ⊗ TopCat.of E),
      e (fst (TopCat.of F) (TopCat.of E) w, snd (TopCat.of F) (TopCat.of E) w) = w := by
    intro w
    have h1 : e.symm w = (fst (TopCat.of F) (TopCat.of E) w, snd (TopCat.of F) (TopCat.of E) w) :=
      TopCat.prodHomeomorphTensorObj_symm_apply F E w
    rw [← h1]
    exact e.apply_symm_apply w
  have hcfst : Continuous fun w : ↑(TopCat.of F ⊗ TopCat.of E) =>
      (show F from fst (TopCat.of F) (TopCat.of E) w) := (fst (TopCat.of F) (TopCat.of E)).hom.continuous
  have hcsnd : Continuous fun w : ↑(TopCat.of F ⊗ TopCat.of E) =>
      (show E from snd (TopCat.of F) (TopCat.of E) w) := (snd (TopCat.of F) (TopCat.of E)).hom.continuous
  let S : Set M := Set.range i
  have hSc : IsClosed S := hi.isClosed_range
  -- the chart of the support
  have hσi : Function.Injective σ := by
    intro t s hts
    have h1 : g (e (0, t)) = g (e (0, s)) := by rw [← hσ, ← hσ, hts]
    exact congrArg Prod.snd (e.injective (hg.injective h1))
  have hσo : IsOpenEmbedding σ := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap σ.hom.continuous hσi fun O hO => ?_
    have himage : σ '' O = i ⁻¹' (g '' ((fun w => (show E from
        snd (TopCat.of F) (TopCat.of E) w)) ⁻¹' O)) := by
      ext v
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨e (0, t), ?_, (hσ t).symm⟩
        rw [Set.mem_preimage, hsnd]
        exact ht
      · rintro ⟨w, hw, hwv⟩
        have h0 : fst (TopCat.of F) (TopCat.of E) w = (0 : F) :=
          (hgi w).1 ⟨v, hwv.symm⟩
        refine ⟨snd (TopCat.of F) (TopCat.of E) w, hw, hi.injective ?_⟩
        rw [hσ, ← hwv]
        congr 1
        conv_rhs => rw [← heta w]
        rw [h0]
    rw [himage]
    exact (hg.isOpenMap _ (hO.preimage hcsnd)).preimage i.hom.continuous
  -- the tube on which the retraction stays close to the projection
  let Ω : Set ↑(TopCat.of F ⊗ TopCat.of E) := g ⁻¹' N
  have hΩ : IsOpen Ω := hN.preimage g.hom.continuous
  let κ : Ω → V := fun w => ρ ⟨g w.1, w.2⟩
  have hκ : Continuous κ :=
    ρ.continuous.comp ((g.hom.continuous.comp continuous_subtypeVal).subtype_mk _)
  let Ω' : Set Ω := κ ⁻¹' Set.range σ
  have hΩ' : IsOpen Ω' := hσo.isOpen_range.preimage hκ
  let eσ := hσo.isEmbedding.toHomeomorph
  let τ : Ω' → E := fun w => eσ.symm ⟨κ w.1, w.2⟩
  have hτ : Continuous τ :=
    eσ.symm.continuous.comp ((hκ.comp continuous_subtypeVal).subtype_mk _)
  have hτσ : ∀ w : Ω', σ (τ w) = κ w.1 := fun w =>
    congrArg Subtype.val (eσ.apply_symm_apply ⟨κ w.1, w.2⟩)
  let G : Set ↑(TopCat.of F ⊗ TopCat.of E) := (fun w : Ω' => w.1.1) ''
    {w : Ω' | ‖τ w - (show E from snd (TopCat.of F) (TopCat.of E) w.1.1)‖ < 1 / 2}
  have hG : IsOpen G :=
    (hΩ.isOpenEmbedding_subtypeVal.comp hΩ'.isOpenEmbedding_subtypeVal).isOpenMap _
      (isOpen_lt (hτ.sub (hcsnd.comp
        (continuous_subtypeVal.comp continuous_subtypeVal))).norm continuous_const)
  have hsub : ({0} : Set F) ×ˢ Metric.closedBall (0 : E) 2 ⊆ e ⁻¹' G := by
    rintro ⟨w, t⟩ ⟨hw, -⟩
    rw [Set.mem_singleton_iff] at hw
    subst hw
    have hgt : g (e (0, t)) ∈ N := (hσ t) ▸ hiN (σ t)
    have hκt : κ ⟨e (0, t), hgt⟩ = σ t := by
      refine Eq.trans (congrArg ρ (Subtype.ext ?_)) (hρ (σ t))
      exact (hσ t).symm
    have hmem : (⟨e (0, t), hgt⟩ : Ω) ∈ Ω' := ⟨t, hκt.symm⟩
    refine ⟨⟨⟨e (0, t), hgt⟩, hmem⟩, ?_, rfl⟩
    have hτt : τ ⟨⟨e (0, t), hgt⟩, hmem⟩ = t := hσi (Eq.trans (hτσ _) hκt)
    change ‖τ ⟨⟨e (0, t), hgt⟩, hmem⟩ -
      (show E from snd (TopCat.of F) (TopCat.of E) (e (0, t)))‖ < 1 / 2
    rw [hτt, hsnd, sub_self, norm_zero]
    norm_num
  have := FiniteDimensional.proper_real E
  obtain ⟨u₁, v₁, hu₁, -, h0u, h2v, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : F)))
    (isCompact_closedBall (0 : E) 2) (hG.preimage e.continuous) hsub
  obtain ⟨δ, hδ, hδu⟩ := Metric.isOpen_iff.1 hu₁ 0 (h0u rfl)
  let B : Set ↑(TopCat.of F ⊗ TopCat.of E) :=
    {w | ‖(show F from fst (TopCat.of F) (TopCat.of E) w)‖ < δ ∧
      ‖(show E from snd (TopCat.of F) (TopCat.of E) w)‖ < 2}
  have hB : IsOpen B :=
    (isOpen_lt hcfst.norm continuous_const).inter (isOpen_lt hcsnd.norm continuous_const)
  have hBG : B ⊆ G := by
    intro w hw
    have h1 : (show F × E from (fst (TopCat.of F) (TopCat.of E) w,
        snd (TopCat.of F) (TopCat.of E) w)) ∈ u₁ ×ˢ v₁ :=
      ⟨hδu (mem_ball_zero_iff.2 hw.1), h2v (mem_closedBall_zero_iff.2 hw.2.le)⟩
    have h2 := huv h1
    rwa [Set.mem_preimage, heta] at h2
  have hBΩ' : ∀ w : B, ∃ z : Ω', z.1.1 = w.1 ∧
      ‖τ z - (show E from snd (TopCat.of F) (TopCat.of E) w.1)‖ < 1 / 2 := by
    intro w
    obtain ⟨z, hz, hzw⟩ := hBG w.2
    exact ⟨z, hzw, hzw ▸ hz⟩
  have hBN : ∀ w : B, g w.1 ∈ N := by
    intro w
    obtain ⟨z, hz, -⟩ := hBΩ' w
    exact hz ▸ z.1.2
  have hBr : ∀ w : B, (⟨w.1, hBN w⟩ : Ω) ∈ Ω' := by
    intro w
    obtain ⟨z, hz, -⟩ := hBΩ' w
    have h1 : (⟨w.1, hBN w⟩ : Ω) = z.1 := Subtype.ext hz.symm
    rw [h1]
    exact z.2
  let τB : B → E := fun w => τ ⟨⟨w.1, hBN w⟩, hBr w⟩
  have hτB : Continuous τB :=
    hτ.comp ((continuous_subtypeVal.subtype_mk _).subtype_mk _)
  have hτBσ : ∀ w : B, σ (τB w) = ρ ⟨g w.1, hBN w⟩ := fun w => hτσ _
  have hτBn : ∀ w : B,
      ‖τB w - (show E from snd (TopCat.of F) (TopCat.of E) w.1)‖ < 1 / 2 := by
    intro w
    obtain ⟨z, hz, hzn⟩ := hBΩ' w
    have h1 : (⟨⟨w.1, hBN w⟩, hBr w⟩ : Ω') = z := Subtype.ext (Subtype.ext hz.symm)
    change ‖τ ⟨⟨w.1, hBN w⟩, hBr w⟩ - _‖ < _
    rw [h1]
    exact hzn
  -- the sets and maps
  let x0 : M := i (σ (0 : E))
  have hx0S : x0 ∈ S := ⟨_, rfl⟩
  have hx0g : x0 = g (e (0, 0)) := hσ 0
  let U : Set ↑(TopCat.of F ⊗ TopCat.of E) := fst (TopCat.of F) (TopCat.of E) ⁻¹' ({0}ᶜ : Set F)
  let V0 : Set ↑(TopCat.of F ⊗ TopCat.of E) := snd (TopCat.of F) (TopCat.of E) ⁻¹' ({0}ᶜ : Set E)
  have hU : IsOpen U := isOpen_compl_singleton.preimage hcfst
  have hV0 : IsOpen V0 := isOpen_compl_singleton.preimage hcsnd
  have hUV0 : U ∪ V0 = g ⁻¹' ({x0}ᶜ) := by
    ext w
    have hiff : g w = x0 ↔ fst (TopCat.of F) (TopCat.of E) w = (0 : F) ∧
        snd (TopCat.of F) (TopCat.of E) w = (0 : E) := by
      rw [hx0g]
      constructor
      · intro h1
        have h2 := hg.injective h1
        rw [h2]
        exact ⟨hfst _, hsnd _⟩
      · rintro ⟨h1, h2⟩
        conv_lhs => rw [← heta w]
        rw [h1, h2]
    change (¬ _ ∨ ¬ _) ↔ ¬ (g w = x0)
    rw [hiff, not_and_or]
    rfl
  let incl : TopCat.of N ⟶ M := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
  have hincl : IsOpenEmbedding incl := hN.isOpenEmbedding_subtypeVal
  let ρ' : TopCat.of N ⟶ V := TopCat.ofHom ρ
  let UN : Set (TopCat.of N) := incl ⁻¹' Sᶜ
  let VN : Set (TopCat.of N) := ρ' ⁻¹' ({σ (0 : E)}ᶜ : Set V)
  have hUN : IsOpen UN := hSc.isOpen_compl.preimage incl.hom.continuous
  have : T1Space V := hi.isEmbedding.t1Space
  have hVN : IsOpen VN := isOpen_compl_singleton.preimage ρ'.hom.continuous
  have hUVN : UN ∪ VN = incl ⁻¹' ({x0}ᶜ) := by
    ext y
    change (¬ (y.1 ∈ S) ∨ ¬ (ρ y = σ (0 : E))) ↔ ¬ (y.1 = x0)
    rw [← not_and_or]
    refine not_congr ⟨fun ⟨⟨v, hv⟩, h2⟩ => ?_, fun h1 => ⟨h1 ▸ hx0S, ?_⟩⟩
    · have h3 : y = ⟨i v, hiN v⟩ := Subtype.ext hv.symm
      rw [h3, hρ] at h2
      rw [← hv, h2]
    · have h3 : y = ⟨i (σ 0), hiN _⟩ := Subtype.ext h1
      rw [h3, hρ]
  -- the class near the support
  have hinclS : IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap incl
      (Set.mapsTo_preimage incl Sᶜ)) (ModuleCat.of ℚ ℚ) n) := by
    have h := TauCeti.isIso_localHomologyMap (ModuleCat.of ℚ ℚ) (j := incl.hom) hincl
      (S := incl ⁻¹' S) (T := S) rfl hSc
      (by
        rintro y ⟨v, rfl⟩
        exact ⟨⟨i v, hiN v⟩, rfl⟩) n
    rw [TauCeti.localHomologyMap_def] at h
    exact h
  let μS := ((TopPair.ofSubset (X := M) Sᶜ).singularHomologyπ (ModuleCat.of ℚ ℚ) n).hom μ
  let μN := (inv (TopPair.singularHomologyMap (TopPair.ofSubsetMap incl
      (Set.mapsTo_preimage incl Sᶜ)) (ModuleCat.of ℚ ℚ) n)).hom μS
  have hμN : (TopPair.singularHomologyMap (TopPair.ofSubsetMap incl
      (Set.mapsTo_preimage incl Sᶜ)) (ModuleCat.of ℚ ℚ) n).hom μN = μS :=
    ConcreteCategory.congr_hom (IsIso.inv_hom_id (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap incl (Set.mapsTo_preimage incl Sᶜ)) (ModuleCat.of ℚ ℚ) n)) μS
  let αN := TopPair.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
    (M := ModuleCat.of ℚ ℚ) (TopPair.ofSubsetMap incl (Set.mapsTo_preimage incl Sᶜ)) p α
  let cN := ((TopPair.ofSubset UN).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
    (λ_ (ModuleCat.of ℚ ℚ)).hom p q n h αN).hom μN
  refine ⟨(((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).map ρ').hom cN,
    ?_, ?_⟩
  · have hmap : ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).map ρ' ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).map i =
        ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).map incl := by
      rw [← Functor.map_comp]
      obtain ⟨H⟩ := hhom.symm
      exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
        (f := ρ' ≫ i) (g := incl) H (ModuleCat.of ℚ ℚ) q
    have hnat0 := TopPair.singularCap_naturality
      (TopPair.ofSubsetMap incl (Set.mapsTo_preimage incl Sᶜ)) ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
      (λ_ (ModuleCat.of ℚ ℚ)).hom p q n h α
    rw [TopPair.ofSubsetMap_fst] at hnat0
    have hnat := ConcreteCategory.congr_hom hnat0 μN
    refine (ConcreteCategory.congr_hom hmap cN).trans (hnat.trans ?_)
    erw [ConcreteCategory.comp_apply, hμN]
  -- the local value
  have hVN' : Set.MapsTo ρ' VN ({σ (0 : E)}ᶜ : Set V) := Set.mapsTo_preimage _ _
  have hoUN : IsOpen ((↑) ⁻¹' UN : Set ↥(UN ∪ VN)) := hUN.preimage continuous_subtypeVal
  have hoVN : IsOpen ((↑) ⁻¹' VN : Set ↥(UN ∪ VN)) := hVN.preimage continuous_subtypeVal
  have hlocal := ConcreteCategory.congr_hom (TopCat.singularCap_comp_map_comp_singularHomologyπ ℚ
    (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom ρ' hoUN hoVN hVN' p q n h αN) μN
  refine hlocal.trans ?_
  let D0 : Set ↑(TopCat.of F ⊗ TopCat.of E) := (fun t : E => e (0, t)) '' Metric.closedBall 0 1
  have hD0 : IsCompact D0 := (isCompact_closedBall (0 : E) 1).image
    (e.continuous.comp (continuous_const.prodMk continuous_id))
  have hD0mem : ∀ w, w ∈ D0 ↔ fst (TopCat.of F) (TopCat.of E) w = (0 : F) ∧
      ‖(show E from snd (TopCat.of F) (TopCat.of E) w)‖ ≤ 1 := by
    intro w
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨hfst _, ?_⟩
      rw [hsnd]
      exact mem_closedBall_zero_iff.1 ht
    · rintro ⟨h1, h2⟩
      refine ⟨snd (TopCat.of F) (TopCat.of E) w, mem_closedBall_zero_iff.2 h2, ?_⟩
      conv_rhs => rw [← heta w]
      rw [h1]
  have hD0B : D0 ⊆ B := by
    intro w hw
    obtain ⟨h1, h2⟩ := (hD0mem w).1 hw
    refine ⟨?_, lt_of_le_of_lt h2 one_lt_two⟩
    rw [h1, norm_zero]
    exact hδ
  have hD0c : IsClosed D0 := by
    have h1 : D0 = (fun w => (show F from fst (TopCat.of F) (TopCat.of E) w)) ⁻¹' {0} ∩
        (fun w => ‖(show E from snd (TopCat.of F) (TopCat.of E) w)‖) ⁻¹' Set.Iic 1 := by
      ext w
      exact hD0mem w
    rw [h1]
    exact (isClosed_singleton.preimage hcfst).inter (isClosed_Iic.preimage hcsnd.norm)
  have hx0D0 : x0 ∈ g '' D0 :=
    ⟨e (0, 0), ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩, hx0g.symm⟩
  have hgD0 : IsClosed (g '' D0) := (hD0.image g.hom.continuous).isClosed
  have hgD0m : Set.MapsTo g D0ᶜ (g '' D0)ᶜ := fun w hw ⟨z, hz, hzw⟩ => hw (hg.injective hzw ▸ hz)
  have hgiso : IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap g hgD0m)
      (ModuleCat.of ℚ ℚ) n) := by
    have key : ∀ (s : Set _) (hs : Set.MapsTo g s (g '' D0)ᶜ), s = g ⁻¹' (g '' D0)ᶜ →
        IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap g hs) (ModuleCat.of ℚ ℚ) n) := by
      intro s hs rfl
      have h := TauCeti.isIso_localHomologyMap (ModuleCat.of ℚ ℚ) (j := g.hom) hg
        (S := g ⁻¹' (g '' D0)) (T := g '' D0) rfl hgD0 (Set.image_subset_range _ _) n
      rw [TauCeti.localHomologyMap_def] at h
      exact h
    exact key _ hgD0m (by rw [Set.preimage_compl, hg.injective.preimage_image])
  let γD := (inv (TopPair.singularHomologyMap (TopPair.ofSubsetMap g hgD0m)
      (ModuleCat.of ℚ ℚ) n)).hom
    (((TopPair.ofSubset (X := M) (g '' D0)ᶜ).singularHomologyπ (ModuleCat.of ℚ ℚ) n).hom μ)
  have hγD : (TopPair.singularHomologyMap (TopPair.ofSubsetMap g hgD0m)
        (ModuleCat.of ℚ ℚ) n).hom γD =
      ((TopPair.ofSubset (X := M) (g '' D0)ᶜ).singularHomologyπ (ModuleCat.of ℚ ℚ) n).hom μ :=
    ConcreteCategory.congr_hom (IsIso.inv_hom_id (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap g hgD0m) (ModuleCat.of ℚ ℚ) n)) _
  have hπ : ∀ (T T' : Set M) (hTT : Set.MapsTo (𝟙 M) T T'),
      (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 M) hTT) (ModuleCat.of ℚ ℚ) n).hom
          (((TopPair.ofSubset T).singularHomologyπ (ModuleCat.of ℚ ℚ) n).hom μ) =
        ((TopPair.ofSubset T').singularHomologyπ (ModuleCat.of ℚ ℚ) n).hom μ := by
    intro T T' hTT
    have h1 := TopPair.singularHomologyπ_naturality (TopPair.ofSubsetMap (𝟙 M) hTT)
      (ModuleCat.of ℚ ℚ) n
    have e1 : TopCat.toSSet.map (𝟙 M) = 𝟙 (TopCat.toSSet.obj M) := TopCat.toSSet.map_id M
    rw [TopPair.ofSubsetMap_fst] at h1
    erw [e1, SSet.homologyMap_id, Category.id_comp] at h1
    exact (ConcreteCategory.congr_hom h1 μ).symm
  have hD0W : Set.MapsTo (𝟙 (TopCat.of F ⊗ TopCat.of E)) D0ᶜ (U ∪ V0) := by
    intro w hw
    rw [hUV0]
    intro h1
    exact hw (hg.injective (show g w = g (e (0, 0)) from h1.trans hx0g) ▸
      ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩)
  have hgγiso : IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap g hgγ)
      (ModuleCat.of ℚ ℚ) n) := by
    have key : ∀ (s : Set _) (hs : Set.MapsTo g s ({x0}ᶜ : Set M)), s = g ⁻¹' ({x0}ᶜ : Set M) →
        IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap g hs) (ModuleCat.of ℚ ℚ) n) := by
      intro s hs rfl
      have h := TauCeti.isIso_localHomologyMap (ModuleCat.of ℚ ℚ) (j := g.hom) hg
        (S := g ⁻¹' {x0}) (T := {x0}) rfl isClosed_singleton
        (by
          rintro y rfl
          exact ⟨_, hx0g.symm⟩) n
      rw [TauCeti.localHomologyMap_def] at h
      exact h
    exact key _ hgγ hUV0
  have hF1 : (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 _) hD0W)
      (ModuleCat.of ℚ ℚ) n).hom γD = γ := by
    apply (ConcreteCategory.bijective_of_isIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap g hgγ) (ModuleCat.of ℚ ℚ) n)).1
    have hm : Set.MapsTo (𝟙 M) (g '' D0)ᶜ ({x0}ᶜ) := fun y hy h1 =>
      hy ((show y = x0 from h1) ▸ hx0D0)
    have hgD0x : Set.MapsTo g D0ᶜ ({x0}ᶜ) := hm.comp hgD0m
    refine (capLoc_map_map (𝟙 _) g g hD0W hgγ hgD0x (Category.id_comp g) n γD).trans
      (Eq.trans ?_ hγ)
    rw [← capLoc_map_map g (𝟙 M) g hgD0m hm hgD0x (Category.comp_id g) n γD, hγD]
    exact hπ _ _ hm
  -- the box
  let jB : TopCat.of B ⟶ TopCat.of F ⊗ TopCat.of E :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
  have hjB : IsOpenEmbedding jB := hB.isOpenEmbedding_subtypeVal
  let k : TopCat.of B ⟶ TopCat.of N :=
    TopCat.ofHom ⟨fun w => ⟨g w.1, hBN w⟩,
      (g.hom.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let UB : Set (TopCat.of B) := jB ⁻¹' U
  let V0B : Set (TopCat.of B) := jB ⁻¹' V0
  let V1 : Set (TopCat.of B) :=
    {w | 1 < ‖(show E from snd (TopCat.of F) (TopCat.of E) w.1)‖}
  have hUB : IsOpen UB := hU.preimage jB.hom.continuous
  have hV0B : IsOpen V0B := hV0.preimage jB.hom.continuous
  have hV1 : IsOpen V1 :=
    isOpen_lt continuous_const (hcsnd.comp continuous_subtypeVal).norm
  have hV1V0 : Set.MapsTo (𝟙 (TopCat.of B)) V1 V0B := by
    intro w hw h0
    change 1 < ‖(show E from snd (TopCat.of F) (TopCat.of E) w.1)‖ at hw
    rw [show (show E from snd (TopCat.of F) (TopCat.of E) w.1) = 0 from h0, norm_zero] at hw
    exact not_lt_of_ge zero_le_one hw
  have hUV1 : UB ∪ V1 = jB ⁻¹' D0ᶜ := by
    ext w
    change (¬ (fst (TopCat.of F) (TopCat.of E) w.1 = (0 : F)) ∨
      1 < ‖(show E from snd (TopCat.of F) (TopCat.of E) w.1)‖) ↔ ¬ (w.1 ∈ D0)
    rw [hD0mem, not_and_or, not_le]
  have hjD : Set.MapsTo jB (UB ∪ V1) D0ᶜ := by
    rw [hUV1]
    exact Set.mapsTo_preimage _ _
  have hjiso : IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap jB hjD)
      (ModuleCat.of ℚ ℚ) n) := by
    have key : ∀ (s : Set _) (hs : Set.MapsTo jB s D0ᶜ), s = jB ⁻¹' D0ᶜ →
        IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap jB hs) (ModuleCat.of ℚ ℚ) n) := by
      intro s hs rfl
      have h := TauCeti.isIso_localHomologyMap (ModuleCat.of ℚ ℚ) (j := jB.hom) hjB
        (S := jB ⁻¹' D0) (T := D0) rfl hD0c (fun w hw => ⟨⟨w, hD0B hw⟩, rfl⟩) n
      rw [TauCeti.localHomologyMap_def] at h
      exact h
    exact key _ hjD hUV1
  let γB := (inv (TopPair.singularHomologyMap (TopPair.ofSubsetMap jB hjD)
      (ModuleCat.of ℚ ℚ) n)).hom γD
  have hγB : (TopPair.singularHomologyMap (TopPair.ofSubsetMap jB hjD)
      (ModuleCat.of ℚ ℚ) n).hom γB = γD :=
    ConcreteCategory.congr_hom (IsIso.inv_hom_id (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap jB hjD) (ModuleCat.of ℚ ℚ) n)) _
  have hkU : Set.MapsTo k UB UN := fun w hw => hgα hw
  have hkV : Set.MapsTo k V1 VN := by
    intro w hw h1
    have h2 : σ (τB w) = σ (0 : E) := (hτBσ w).trans h1
    have h3 := hτBn w
    rw [hσi h2, zero_sub, norm_neg] at h3
    change 1 < ‖(show E from snd (TopCat.of F) (TopCat.of E) w.1)‖ at hw
    linarith
  have hoUB : IsOpen ((↑) ⁻¹' UB : Set ↥(UB ∪ V1)) := hUB.preimage continuous_subtypeVal
  have hoV1 : IsOpen ((↑) ⁻¹' V1 : Set ↥(UB ∪ V1)) := hV1.preimage continuous_subtypeVal
  have hUN1 : Set.MapsTo (𝟙 (TopCat.of N)) UN (UN ∪ VN) := fun _ hx => Or.inl hx
  have hF2 : (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of N)) hUN1)
        (ModuleCat.of ℚ ℚ) n).hom μN =
      (TopPair.singularHomologyMap (TopPair.ofSubsetMap k (hkU.union_union hkV))
        (ModuleCat.of ℚ ℚ) n).hom γB := by
    have hix : Set.MapsTo incl (UN ∪ VN) ({x0}ᶜ) := by
      rw [hUVN]
      exact Set.mapsTo_preimage _ _
    have hiso : IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap incl hix)
        (ModuleCat.of ℚ ℚ) n) := by
      have key : ∀ (s : Set _) (hs : Set.MapsTo incl s ({x0}ᶜ : Set M)),
          s = incl ⁻¹' ({x0}ᶜ : Set M) →
          IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap incl hs) (ModuleCat.of ℚ ℚ) n) := by
        intro s hs rfl
        have h := TauCeti.isIso_localHomologyMap (ModuleCat.of ℚ ℚ) (j := incl.hom) hincl
          (S := incl ⁻¹' {x0}) (T := {x0}) rfl isClosed_singleton
          (by
            rintro y rfl
            exact ⟨⟨x0, hiN _⟩, rfl⟩) n
        rw [TauCeti.localHomologyMap_def] at h
        exact h
      exact key _ hix hUVN
    apply (ConcreteCategory.bijective_of_isIso (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap incl hix) (ModuleCat.of ℚ ℚ) n)).1
    have hSx : Set.MapsTo (𝟙 M) Sᶜ ({x0}ᶜ) := fun y hy h1 =>
      hy ((show y = x0 from h1) ▸ hx0S)
    have hNx : Set.MapsTo incl UN ({x0}ᶜ) := hSx.comp (Set.mapsTo_preimage incl Sᶜ)
    have hgD0x : Set.MapsTo g D0ᶜ ({x0}ᶜ) := fun y hy h1 =>
      hy (hg.injective (h1.trans hx0g) ▸ ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩)
    have hBx : Set.MapsTo (jB ≫ g) (UB ∪ V1) ({x0}ᶜ) := hgD0x.comp hjD
    have hL : (TopPair.singularHomologyMap (TopPair.ofSubsetMap incl hix)
          (ModuleCat.of ℚ ℚ) n).hom
          ((TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of N)) hUN1)
            (ModuleCat.of ℚ ℚ) n).hom μN) =
        ((TopPair.ofSubset (X := M) ({x0}ᶜ)).singularHomologyπ (ModuleCat.of ℚ ℚ) n).hom μ := by
      rw [capLoc_map_map (𝟙 (TopCat.of N)) incl incl hUN1 hix hNx (Category.id_comp incl) n,
        ← capLoc_map_map incl (𝟙 M) incl (Set.mapsTo_preimage incl Sᶜ) hSx hNx
          (Category.comp_id incl) n, hμN]
      exact hπ _ _ hSx
    refine hL.trans (Eq.symm ?_)
    rw [capLoc_map_map k incl (jB ≫ g) _ hix hBx rfl n,
      ← capLoc_map_map jB g (jB ≫ g) hjD hgD0x hBx rfl n, hγB,
      ← capLoc_map_map (𝟙 _) g g hD0W hgγ hgD0x (Category.id_comp g) n, hF1]
    exact hγ.symm
  -- naturality of the cap product along the box
  let β := TopPair.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
    (M := ModuleCat.of ℚ ℚ) (TopPair.ofSubsetMap g hgα) p α
  let βB := TopPair.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
    (M := ModuleCat.of ℚ ℚ)
    (TopPair.ofSubsetMap jB (Set.mapsTo_preimage jB U)) p β
  have hβ : TopPair.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) (TopPair.ofSubsetMap k hkU) p αN = βB := by
    have hcomp : TopPair.ofSubsetMap k hkU ≫
          TopPair.ofSubsetMap incl (Set.mapsTo_preimage incl Sᶜ) =
        TopPair.ofSubsetMap jB (Set.mapsTo_preimage jB U) ≫ TopPair.ofSubsetMap g hgα :=
      TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ rfl
    have h1 := congrArg (fun f => (TopPair.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) f p).hom α) hcomp
    simp only [TopPair.singularCohomologyMap_comp] at h1
    exact h1
  have hnatk := ConcreteCategory.congr_hom (TopCat.singularRelativeCap_naturality ℚ
    (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom hoUB hoV1 hoUN hoVN k hkU hkV
    p q n h αN) γB
  erw [hβ] at hnatk
  let capB := ((TopCat.singularRelativeCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
    (λ_ (ModuleCat.of ℚ ℚ)).hom UB V1 hoUB hoV1 p q n h βB).hom γB)
  have hkρ : Set.MapsTo (k ≫ ρ') V1 ({σ (0 : E)}ᶜ : Set V) := hVN'.comp hkV
  have hstep1 : (TopPair.singularHomologyMap (TopPair.ofSubsetMap ρ' hVN') (ModuleCat.of ℚ ℚ) q).hom
        (((TopCat.singularRelativeCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
          (λ_ (ModuleCat.of ℚ ℚ)).hom UN VN hoUN hoVN p q n h αN).hom)
          ((TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of N)) hUN1)
            (ModuleCat.of ℚ ℚ) n).hom μN)) =
      (TopPair.singularHomologyMap (TopPair.ofSubsetMap (k ≫ ρ') hkρ) (ModuleCat.of ℚ ℚ) q).hom
        capB := by
    rw [hF2]
    refine (congrArg _ hnatk.symm).trans ?_
    exact capLoc_map_map k ρ' (k ≫ ρ') hkV hVN' hkρ rfl q capB
  refine hstep1.trans ?_
  -- the homotopy from the retraction to the projection
  have hsm : Set.MapsTo (jB ≫ snd (TopCat.of F) (TopCat.of E) ≫ σ) V1 ({σ (0 : E)}ᶜ : Set V) :=
    hσx.comp ((Set.mapsTo_preimage (snd (TopCat.of F) (TopCat.of E)) ({0}ᶜ : Set E)).comp
      (show Set.MapsTo jB V1 V0 from fun w hw => hV1V0 hw))
  let L : B → unitInterval → E := fun w s =>
    (1 - (s : ℝ)) • τB w + (s : ℝ) • (show E from snd (TopCat.of F) (TopCat.of E) w.1)
  have hL : Continuous fun z : unitInterval × B => L z.2 z.1 := by
    have hs : Continuous fun z : unitInterval × B => (z.1 : ℝ) :=
      continuous_subtypeVal.comp continuous_fst
    exact ((continuous_const.sub hs).smul (hτB.comp continuous_snd)).add
      (hs.smul (hcsnd.comp (continuous_subtypeVal.comp continuous_snd)))
  let H : (k ≫ ρ').hom.Homotopy (jB ≫ snd (TopCat.of F) (TopCat.of E) ≫ σ).hom :=
    { toFun := fun z => σ (L z.2 z.1)
      continuous_toFun := σ.hom.continuous.comp hL
      map_zero_left := fun w => by
        have h1 : L w 0 = τB w := by simp [L]
        change σ (L w 0) = _
        rw [h1]
        exact hτBσ w
      map_one_left := fun w => by
        have h1 : L w 1 = (show E from snd (TopCat.of F) (TopCat.of E) w.1) := by simp [L]
        change σ (L w 1) = _
        rw [h1]
        rfl }
  have hH : ∀ (s : unitInterval) (w : TopCat.of B), w ∈ V1 → H (s, w) ∈ ({σ (0 : E)}ᶜ : Set V) := by
    intro s w hw h1
    have h2 : L w s = 0 := hσi h1
    change 1 < ‖(show E from snd (TopCat.of F) (TopCat.of E) w.1)‖ at hw
    have h3 := hτBn w
    set a : E := (show E from snd (TopCat.of F) (TopCat.of E) w.1) with ha
    have h4 : a = -((1 - (s : ℝ)) • (τB w - a)) := by
      have h5 : L w s = a + (1 - (s : ℝ)) • (τB w - a) := by
        simp only [L, ← ha]
        module
      rw [h5] at h2
      exact eq_neg_of_add_eq_zero_left h2
    have h6 : ‖a‖ ≤ ‖τB w - a‖ := by
      conv_lhs => rw [h4]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (by linarith [s.2.2])]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [s.2.1])
    linarith
  rw [capLoc_homotopy (k ≫ ρ') (jB ≫ snd _ _ ≫ σ) hkρ hsm H hH q]
  -- back to the whole chart
  have hjV : Set.MapsTo jB V0B V0 := Set.mapsTo_preimage _ _
  have hjU : Set.MapsTo jB UB U := Set.mapsTo_preimage _ _
  have hsndm : Set.MapsTo (snd (TopCat.of F) (TopCat.of E)) V0 ({0}ᶜ : Set E) :=
    Set.mapsTo_preimage _ _
  have hfact : (TopPair.singularHomologyMap (TopPair.ofSubsetMap
        (jB ≫ snd (TopCat.of F) (TopCat.of E) ≫ σ) hsm) (ModuleCat.of ℚ ℚ) q).hom capB =
      (TopPair.singularHomologyMap (TopPair.ofSubsetMap σ hσx) (ModuleCat.of ℚ ℚ) q).hom
        ((TopPair.singularHomologyMap (TopPair.ofSubsetMap (snd (TopCat.of F) (TopCat.of E)) hsndm)
            (ModuleCat.of ℚ ℚ) q).hom
          ((TopPair.singularHomologyMap (TopPair.ofSubsetMap jB hjV) (ModuleCat.of ℚ ℚ) q).hom
            ((TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of B)) hV1V0)
              (ModuleCat.of ℚ ℚ) q).hom capB))) := by
    rw [capLoc_map_map (𝟙 (TopCat.of B)) jB jB hV1V0 hjV (hjV.comp hV1V0) (Category.id_comp jB) q,
      capLoc_map_map jB (snd _ _) (jB ≫ snd _ _) (hjV.comp hV1V0) hsndm
        (hsndm.comp (hjV.comp hV1V0)) rfl q,
      capLoc_map_map (jB ≫ snd _ _) σ (jB ≫ snd _ _ ≫ σ) (hsndm.comp (hjV.comp hV1V0)) hσx hsm
        (Category.assoc _ _ _) q]
  refine hfact.trans (congrArg _ (Eq.trans (congrArg _ ?_) hx))
  have hoUB' : IsOpen ((↑) ⁻¹' UB : Set ↥(UB ∪ V0B)) := hUB.preimage continuous_subtypeVal
  have hoV0B : IsOpen ((↑) ⁻¹' V0B : Set ↥(UB ∪ V0B)) := hV0B.preimage continuous_subtypeVal
  have hoU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V0)) := hU.preimage continuous_subtypeVal
  have hoV0 : IsOpen ((↑) ⁻¹' V0 : Set ↥(U ∪ V0)) := hV0.preimage continuous_subtypeVal
  have hidU : Set.MapsTo (𝟙 (TopCat.of B)) UB UB := fun _ hx => hx
  have hnat1 := ConcreteCategory.congr_hom (TopCat.singularRelativeCap_naturality ℚ
    (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom hoUB hoV1 hoUB' hoV0B
    (𝟙 (TopCat.of B)) hidU hV1V0 p q n h βB) γB
  have hβid : TopPair.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) (TopPair.ofSubsetMap (𝟙 (TopCat.of B)) hidU) p βB = βB := by
    rw [TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id]
    rfl
  erw [hβid] at hnat1
  have hnat2 := ConcreteCategory.congr_hom (TopCat.singularRelativeCap_naturality ℚ
    (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom hoUB' hoV0B hoU hoV0 jB hjU hjV
    p q n h β) ((TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of B))
      (hidU.union_union hV1V0)) (ModuleCat.of ℚ ℚ) n).hom γB)
  have key : (TopPair.singularHomologyMap (TopPair.ofSubsetMap jB (hjU.union_union hjV))
          (ModuleCat.of ℚ ℚ) n).hom
        ((TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of B))
          (hidU.union_union hV1V0)) (ModuleCat.of ℚ ℚ) n).hom γB) = γ := by
    rw [capLoc_map_map (𝟙 (TopCat.of B)) jB jB (hidU.union_union hV1V0) (hjU.union_union hjV)
      ((hjU.union_union hjV).comp (hidU.union_union hV1V0)) (Category.id_comp jB) n,
      ← capLoc_map_map jB (𝟙 _) jB hjD hD0W
        ((hjU.union_union hjV).comp (hidU.union_union hV1V0)) (Category.comp_id jB) n, hγB]
    exact hF1
  refine (congrArg _ hnat1).trans (hnat2.trans ?_)
  erw [ConcreteCategory.comp_apply, key]
  rfl

end HodgeAtoms
