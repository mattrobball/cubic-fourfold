module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.line_bundle_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_helpers
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame.bridge
import Oka.Topology.Sheaves.Cohomology.CechDegreeOne

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- On a complex manifold, every first sheaf cohomology class of holomorphic units is the
Yoneda class of the frame extension of a line bundle obtained by holomorphic gluing. -/
@[blueprint "holomorphic_line_bundle_represents_class"]
theorem exists_holomorphic_line_bundle_class
    (d : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    (ξ : Sheaf.H (exponentialSequence d X).X₃ 1) :
    ∃ (ι : Type) (Z : VectorBundleCore ℂ X ℂ ι) (hZ : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω),
      letI := hZ
      lineBundleClass d X Z.Fiber = ξ := by
  classical
  let F := (exponentialSequence d X).X₃
  have hRep :
      ∃ (ι : Type) (U : ι → Opens X) (hU : (⨆ i, U i) = (⊤ : Opens X))
        (z : TopCat.Presheaf.CechCochain (X := TopCat.of X) U F.obj 1)
        (hz : TopCat.Presheaf.cechD (X := TopCat.of X) U F.obj 1 z = 0),
        TopCat.Sheaf.cechToH (X := TopCat.of X) hU F z hz = ξ := by
    let S := TopCat.Sheaf.injSES (X := TopCat.of X) F
    have hS : S.ShortExact := TopCat.Sheaf.injSES_shortExact (X := TopCat.of X) F
    have hX₁ : S.X₁ = F := rfl
    have hX₂ : S.X₂ = Injective.under F := rfl
    have : Injective S.X₂ := hX₂ ▸ Injective.injective_under F
    obtain ⟨q, hq⟩ :=
      (TopCat.Sheaf.H.exact₁ hS 0 1 rfl ξ).1
        (TopCat.Sheaf.H.eq_zero_of_injective S.X₂ (n := 0) _)
    let s : S.X₃.obj.obj (op (⊤ : Opens (TopCat.of X))) :=
      TopCat.Sheaf.H.equiv₀ S.X₃ q
    have hsδ : TopCat.Sheaf.H.δSections hS s = ξ := by
      rw [TopCat.Sheaf.H.δSections_apply, AddEquiv.symm_apply_apply]
      exact hq
    have liftAt (x : X) :
        ∃ (V : Opens X) (t : S.X₂.obj.obj (op V)),
          S.g.hom.app (op V) t =
            S.X₃.obj.map (homOfLE (le_top : V ≤ ⊤)).op s ∧ x ∈ (V : Set X) := by
      have hloc : TopCat.Presheaf.IsLocallySurjective S.g.hom :=
        (TopCat.Sheaf.isLocallySurjective_iff_epi (X := TopCat.of X) S.g).2 hS.epi_g
      obtain ⟨V, hVU, ⟨t, ht⟩, hxV⟩ :=
        (TopCat.Presheaf.isLocallySurjective_iff S.g.hom).1 hloc ⊤ s x (by simp)
      refine ⟨V, t, ?_, hxV⟩
      simpa [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict] using ht
    let U : X → Opens X := fun x => Classical.choose (liftAt x)
    let tv : ∀ x, S.X₂.obj.obj (op (U x)) :=
      fun x => Classical.choose (Classical.choose_spec (liftAt x))
    have htv (x : X) :
        S.g.hom.app (op (U x)) (tv x) =
          S.X₃.obj.map (homOfLE (le_top : U x ≤ ⊤)).op s ∧ x ∈ (U x : Set X) :=
      Classical.choose_spec (Classical.choose_spec (liftAt x))
    let diff (i j : X) : S.X₂.obj.obj (op (U i ⊓ U j)) :=
      S.X₂.obj.map (homOfLE (inf_le_right : (U i ⊓ U j : Opens X) ≤ U j)).op (tv j) -
        S.X₂.obj.map (homOfLE (inf_le_left : (U i ⊓ U j : Opens X) ≤ U i)).op (tv i)
    have hdiff (i j : X) : S.g.hom.app (op (U i ⊓ U j)) (diff i j) = 0 := by
      simp only [diff, map_sub]
      have hnat (k : X) (hk : (U i ⊓ U j : Opens X) ≤ U k) :
          S.g.hom.app (op (U i ⊓ U j))
              (S.X₂.obj.map (homOfLE hk).op (tv k)) =
            S.X₃.obj.map (homOfLE (le_top : (U i ⊓ U j : Opens X) ≤ ⊤)).op s := by
        have hcomm := S.g.hom.naturality (homOfLE hk).op
        rw [← ConcreteCategory.comp_apply, hcomm, ConcreteCategory.comp_apply, (htv k).1]
        rw [← ConcreteCategory.comp_apply, ← S.X₃.obj.map_comp]
        rfl
      rw [hnat j inf_le_right, hnat i inf_le_left, sub_self]
    let zpair (i j : X) : S.X₁.obj.obj (op (U i ⊓ U j)) :=
      Classical.choose
        ((TopCat.Presheaf.sections_exact (X := TopCat.of X) hS (U i ⊓ U j)).2
          (diff i j) (hdiff i j))
    have hzpair (i j : X) :
        S.f.hom.app (op (U i ⊓ U j)) (zpair i j) = diff i j :=
      Classical.choose_spec
        ((TopCat.Presheaf.sections_exact (X := TopCat.of X) hS (U i ⊓ U j)).2
          (diff i j) (hdiff i j))
    have hcover : (⨆ i, U i) = (⊤ : Opens X) :=
      top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, (htv x).2⟩
    let z : TopCat.Presheaf.CechCochain (X := TopCat.of X) U S.X₁.obj 1 :=
      fun σ => S.X₁.obj.map (homOfLE
        (show TopCat.Presheaf.cechOpen (X := TopCat.of X) U σ ≤ U (σ 0) ⊓ U (σ 1) from
          le_inf (iInf_le _ 0) (iInf_le _ 1))).op (zpair (σ 0) (σ 1))
    let t0 : TopCat.Presheaf.CechCochain (X := TopCat.of X) U S.X₂.obj 0 :=
      fun σ => S.X₂.obj.map (homOfLE
        ((iInf_le (fun a => U (σ a)) 0) :
          TopCat.Presheaf.cechOpen (X := TopCat.of X) U σ ≤ U (σ 0))).op (tv (σ 0))
    have hLift : TopCat.Sheaf.IsCechLift (X := TopCat.of X) U S z t0 s := by
      constructor
      · ext τ
        let restrict (j : Fin 2) :
            S.X₂.obj.obj (op (U (τ j))) →+
              S.X₂.obj.obj (op (TopCat.Presheaf.cechOpen (X := TopCat.of X) U τ)) :=
          (S.X₂.obj.map (homOfLE
            (show TopCat.Presheaf.cechOpen (X := TopCat.of X) U τ ≤ U (τ j) from
              iInf_le _ j)).op).hom
        have hd₀ :
            TopCat.Presheaf.cechD (X := TopCat.of X) U S.X₂.obj 0 t0 τ =
              restrict 1 (tv (τ 1)) - restrict 0 (tv (τ 0)) := by
          rw [TopCat.Presheaf.cechD_apply, Fin.sum_univ_two]
          simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul, t0,
            sub_eq_add_neg, restrict, AddCommGrpCat.Hom.hom]
          erw [TopCat.Presheaf.map_homOfLE_map_homOfLE,
            TopCat.Presheaf.map_homOfLE_map_homOfLE]
        have hW : TopCat.Presheaf.cechOpen (X := TopCat.of X) U τ ≤ U (τ 0) ⊓ U (τ 1) :=
          le_inf (iInf_le _ 0) (iInf_le _ 1)
        have hRHS :
            S.f.hom.app (op (TopCat.Presheaf.cechOpen (X := TopCat.of X) U τ)) (z τ) =
              restrict 1 (tv (τ 1)) - restrict 0 (tv (τ 0)) := by
          simp only [z]
          have hnat := S.f.hom.naturality (homOfLE hW).op
          rw [← ConcreteCategory.comp_apply, hnat, ConcreteCategory.comp_apply, hzpair]
          simp only [diff, map_sub]
          erw [TopCat.Presheaf.map_homOfLE_map_homOfLE,
            TopCat.Presheaf.map_homOfLE_map_homOfLE]
        simp only [TopCat.Presheaf.cechCochainMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [hd₀]
        exact hRHS.symm
      · ext σ
        have hk : TopCat.Presheaf.cechOpen (X := TopCat.of X) U σ ≤ U (σ 0) := iInf_le _ 0
        rw [TopCat.Presheaf.cechAugment_apply]
        change S.g.hom.app (op (TopCat.Presheaf.cechOpen (X := TopCat.of X) U σ))
            (S.X₂.obj.map (homOfLE hk).op (tv (σ 0))) =
          S.X₃.obj.map (homOfLE
            (TopCat.Presheaf.cechOpen_le (X := TopCat.of X) U (fun _ => le_top) σ)).op s
        have hcomm := S.g.hom.naturality (homOfLE hk).op
        rw [← ConcreteCategory.comp_apply, hcomm, ConcreteCategory.comp_apply, (htv (σ 0)).1]
        erw [TopCat.Presheaf.map_homOfLE_map_homOfLE]
    have hz : TopCat.Presheaf.cechD (X := TopCat.of X) U F.obj 1 z = 0 := by
      change TopCat.Presheaf.cechD (X := TopCat.of X) U S.X₁.obj 1 z = 0
      have hmap :=
        TopCat.Presheaf.cechD_cechCochainMap (X := TopCat.of X) (U := U) S.f.hom 1 z
      rw [← hLift.1, TopCat.Presheaf.cechD_cechD (X := TopCat.of X) U S.X₂.obj 0 t0] at hmap
      ext σ
      apply (TopCat.Presheaf.sections_exact (X := TopCat.of X) hS
        (TopCat.Presheaf.cechOpen (X := TopCat.of X) U σ)).1
      simpa [TopCat.Presheaf.cechCochainMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_zero] using
        (congrFun hmap σ).symm
    refine ⟨X, U, hcover, z, hz, ?_⟩
    exact (TopCat.Sheaf.cechToH_eq (X := TopCat.of X) hcover hS hz hLift).trans hsδ
  obtain ⟨ι, U, hU, z, hz, hξ⟩ := hRep
  have hBundle :
      ∃ (Z : VectorBundleCore ℂ X ℂ ι) (hZ : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω),
        letI := hZ
        lineBundleClass d X Z.Fiber =
          TopCat.Sheaf.cechToH (X := TopCat.of X) hU F z hz := by
    have hF :
        F = (Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology (TopCat.of X))).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X) := rfl
    let O := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X
    let pair (i j : ι) : Fin 2 → ι := fun a => if a = 0 then i else j
    let openIJ (i j : ι) : Opens X :=
      TopCat.Presheaf.cechOpen (X := TopCat.of X) U (pair i j)
    have hopen (i j : ι) :
        (openIJ i j : Set X) = (U i : Set X) ∩ (U j : Set X) := by
      have h0 : pair i j 0 = i := by simp [pair]
      have h1 : pair i j 1 = j := by simp [pair]
      have hEq : openIJ i j = U i ⊓ U j := by
        apply le_antisymm
        · refine le_inf ?_ ?_
          · simpa [openIJ, TopCat.Presheaf.cechOpen, h0] using
              iInf_le (fun a : Fin 2 => U (pair i j a)) 0
          · simpa [openIJ, TopCat.Presheaf.cechOpen, h1] using
              iInf_le (fun a : Fin 2 => U (pair i j a)) 1
        · refine le_iInf fun a => ?_
          fin_cases a
          · simpa [h0] using (inf_le_left : U i ⊓ U j ≤ U i)
          · simpa [h1] using (inf_le_right : U i ⊓ U j ≤ U j)
      rw [hEq, Opens.coe_inf]
    let unitOn (i j : ι) :
        ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj (op (openIJ i j)))ˣ :=
      Additive.toMul (z (pair i j) :
        Additive (((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj
          (op (openIJ i j)))ˣ))
    -- Inverse cocycle: frame differences use `(δσ)ᵢⱼ = σⱼ - σᵢ`, while `sᵢ = gᵢⱼ⁻¹ • sⱼ`.
    let scalar (i j : ι) (x : X) : ℂ :=
      if hx : x ∈ (openIJ i j : Set X) then ((unitOn i j)⁻¹).val ⟨x, hx⟩ else 1
    have hscalar_self : ∀ i x, x ∈ (U i : Set X) → scalar i i x = 1 := by
      intro i x hx
      let τ : Fin 3 → ι := fun _ => i
      have hidx (j : Fin 3) : τ ∘ j.succAbove = pair i i := by
        funext a
        fin_cases a <;> fin_cases j <;> simp [τ, pair]
      have hconst2 : (fun a : Fin 2 => U (pair i i a)) = fun _ => U i := by
        funext a
        fin_cases a <;> simp [pair]
      have hconst3 : (fun a : Fin 3 => U (τ a)) = fun _ => U i := by
        funext a
        simp [τ]
      have hW : TopCat.Presheaf.cechOpen (X := TopCat.of X) U τ = openIJ i i := by
        simp only [TopCat.Presheaf.cechOpen, openIJ, hconst3, hconst2, iInf_const]
      set aSec : F.obj.obj (op (TopCat.Presheaf.cechOpen (X := TopCat.of X) U τ)) :=
        F.obj.map (homOfLE (le_of_eq hW)).op (z (pair i i))
      have hface (j : Fin 3) :
          F.obj.map (homOfLE
            (TopCat.Presheaf.cechOpen_le_comp (X := TopCat.of X) U τ j.succAbove)).op
            (z (τ ∘ j.succAbove)) = aSec :=
        TopCat.Presheaf.map_homOfLE_congr (X := TopCat.of X) U F.obj z (hidx j)
          (TopCat.Presheaf.cechOpen_le_comp (X := TopCat.of X) U τ j.succAbove)
          (le_of_eq hW)
      have hsum :
          TopCat.Presheaf.cechD (X := TopCat.of X) U F.obj 1 z τ = aSec := by
        rw [TopCat.Presheaf.cechD_apply, Fin.sum_univ_three]
        simp only [hface, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
          one_zsmul, neg_one_zsmul, neg_one_sq]
        rw [add_neg_cancel, zero_add]
      have hzii : z (pair i i) = 0 := by
        have hzero :
            TopCat.Presheaf.cechD (X := TopCat.of X) U F.obj 1 z τ = 0 := by
          simpa using congrFun hz τ
        rw [hsum] at hzero
        have hcomp :
            F.obj.map (homOfLE (le_of_eq hW.symm)).op aSec = z (pair i i) := by
          change F.obj.map (homOfLE (le_of_eq hW.symm)).op
              (F.obj.map (homOfLE (le_of_eq hW)).op (z (pair i i))) = _
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
          have hop :
              (homOfLE (le_of_eq hW)).op ≫ (homOfLE (le_of_eq hW.symm)).op =
                𝟙 (op (openIJ i i)) :=
            Subsingleton.elim _ _
          rw [hop, F.obj.map_id, AddCommGrpCat.id_apply]
        rw [hzero, map_zero] at hcomp
        exact hcomp.symm
      have hxO : x ∈ (openIJ i i : Set X) := by
        rw [hopen]
        exact ⟨hx, hx⟩
      have hunit : unitOn i i = 1 := by
        simp only [unitOn, hzii]
        rfl
      have hsc : scalar i i x =
          TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) X (op (openIJ i i))
            (↑((unitOn i i)⁻¹)) ⟨x, hxO⟩ := by
        simp only [scalar, dite_eq_left hxO]
      rw [hsc, hunit, inv_one]
      exact TauCeti.holomorphicStructureSheaf.one_apply (x := ⟨x, hxO⟩)
    have hscalar_on (i j : ι) :
        ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
          (fun x => scalar i j x • ContinuousLinearMap.id ℂ ℂ) (openIJ i j : Set X) := by
      intro x hx
      apply ContMDiffAt.contMDiffWithinAt
      rw [← contMDiffAt_subtype_iff (U := openIJ i j) (x := ⟨x, hx⟩)]
      let sSec : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj
          (op (openIJ i j)) := ↑((unitOn i j)⁻¹)
      have hsec := TauCeti.holomorphicStructureSheaf.contMDiff sSec
      have hsmul : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
          (fun y : openIJ i j => sSec y • ContinuousLinearMap.id ℂ ℂ) :=
        hsec.smul (contMDiff_const (I := 𝓘(ℂ, Fin d → ℂ)) (I' := 𝓘(ℂ, ℂ →L[ℂ] ℂ))
          (c := ContinuousLinearMap.id ℂ ℂ))
      have hsmul' : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
          (fun y : openIJ i j => scalar i j (y : X) • ContinuousLinearMap.id ℂ ℂ) :=
        hsmul.congr fun y => by
          have hy : (y : X) ∈ (openIJ i j : Set X) := y.2
          simp only [scalar, dite_eq_left hy, sSec]
      exact hsmul' ⟨x, hx⟩
    have hscalar_comp : ∀ i j k x,
        x ∈ (U i : Set X) ∩ (U j : Set X) ∩ (U k : Set X) →
          scalar j k x * scalar i j x = scalar i k x := by
      intro i j k x hx
      have hxi : x ∈ (U i : Set X) := hx.1.1
      have hxj : x ∈ (U j : Set X) := hx.1.2
      have hxk : x ∈ (U k : Set X) := hx.2
      have hxij : x ∈ (openIJ i j : Set X) := by rw [hopen]; exact ⟨hxi, hxj⟩
      have hxjk : x ∈ (openIJ j k : Set X) := by rw [hopen]; exact ⟨hxj, hxk⟩
      have hxik : x ∈ (openIJ i k : Set X) := by rw [hopen]; exact ⟨hxi, hxk⟩
      let τ : Fin 3 → ι := fun a => if a = 0 then i else if a = 1 then j else k
      have hτ0 : τ 0 = i := by simp [τ]
      have hτ1 : τ 1 = j := by simp [τ]
      have hτ2 : τ 2 = k := by simp [τ]
      let W : Opens X := TopCat.Presheaf.cechOpen (X := TopCat.of X) U τ
      have hWeq : W = U i ⊓ U j ⊓ U k := by
        apply le_antisymm
        · refine le_inf (le_inf ?_ ?_) ?_
          · simpa [W, TopCat.Presheaf.cechOpen, hτ0] using
              iInf_le (fun a : Fin 3 => U (τ a)) 0
          · simpa [W, TopCat.Presheaf.cechOpen, hτ1] using
              iInf_le (fun a : Fin 3 => U (τ a)) 1
          · simpa [W, TopCat.Presheaf.cechOpen, hτ2] using
              iInf_le (fun a : Fin 3 => U (τ a)) 2
        · refine le_iInf fun a => ?_
          fin_cases a
          · simpa [hτ0] using
              (inf_le_left.trans inf_le_left : U i ⊓ U j ⊓ U k ≤ U i)
          · simpa [hτ1] using
              (inf_le_left.trans inf_le_right : U i ⊓ U j ⊓ U k ≤ U j)
          · simpa [hτ2] using (inf_le_right : U i ⊓ U j ⊓ U k ≤ U k)
      have hxW : x ∈ (W : Set X) := by
        rw [hWeq, Opens.coe_inf, Opens.coe_inf, Set.mem_inter_iff, Set.mem_inter_iff]
        exact ⟨⟨hxi, hxj⟩, hxk⟩
      let y : W := ⟨x, hxW⟩
      have hp0 : τ ∘ (0 : Fin 3).succAbove = pair j k := by
        funext a; fin_cases a <;> simp [τ, pair]
      have hp1 : τ ∘ (1 : Fin 3).succAbove = pair i k := by
        funext a; fin_cases a <;> simp [τ, pair, Fin.succAbove]
      have hp2 : τ ∘ (2 : Fin 3).succAbove = pair i j := by
        funext a; fin_cases a <;> simp [τ, pair, Fin.succAbove]
      have hWjk : W ≤ openIJ j k := by
        change TopCat.Presheaf.cechOpen (X := TopCat.of X) U τ ≤
          TopCat.Presheaf.cechOpen (X := TopCat.of X) U (pair j k)
        rw [← hp0]
        exact TopCat.Presheaf.cechOpen_le_comp (X := TopCat.of X) U τ (0 : Fin 3).succAbove
      have hWik : W ≤ openIJ i k := by
        change TopCat.Presheaf.cechOpen (X := TopCat.of X) U τ ≤
          TopCat.Presheaf.cechOpen (X := TopCat.of X) U (pair i k)
        rw [← hp1]
        exact TopCat.Presheaf.cechOpen_le_comp (X := TopCat.of X) U τ (1 : Fin 3).succAbove
      have hWij : W ≤ openIJ i j := by
        change TopCat.Presheaf.cechOpen (X := TopCat.of X) U τ ≤
          TopCat.Presheaf.cechOpen (X := TopCat.of X) U (pair i j)
        rw [← hp2]
        exact TopCat.Presheaf.cechOpen_le_comp (X := TopCat.of X) U τ (2 : Fin 3).succAbove
      let sij := F.obj.map (homOfLE hWij).op (z (pair i j))
      let sjk := F.obj.map (homOfLE hWjk).op (z (pair j k))
      let sik := F.obj.map (homOfLE hWik).op (z (pair i k))
      have hD :
          TopCat.Presheaf.cechD (X := TopCat.of X) U F.obj 1 z τ = sjk + -sik + sij := by
        rw [TopCat.Presheaf.cechD_apply, Fin.sum_univ_three]
        have h0 := TopCat.Presheaf.map_homOfLE_congr (X := TopCat.of X) U F.obj z hp0
          (TopCat.Presheaf.cechOpen_le_comp (X := TopCat.of X) U τ (0 : Fin 3).succAbove) hWjk
        have h1 := TopCat.Presheaf.map_homOfLE_congr (X := TopCat.of X) U F.obj z hp1
          (TopCat.Presheaf.cechOpen_le_comp (X := TopCat.of X) U τ (1 : Fin 3).succAbove) hWik
        have h2 := TopCat.Presheaf.map_homOfLE_congr (X := TopCat.of X) U F.obj z hp2
          (TopCat.Presheaf.cechOpen_le_comp (X := TopCat.of X) U τ (2 : Fin 3).succAbove) hWij
        simp only [h0, h1, h2, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
          one_zsmul, neg_one_zsmul, neg_one_sq, sij, sjk, sik]
        rfl
      have hzero : sjk + -sik + sij = 0 := by
        rw [← hD]
        simpa using congrFun hz τ
      have hadd : sij + sjk = sik := by
        have hneg : sij + sjk + -sik = 0 := by
          rw [← hzero]
          abel
        have h := congrArg (fun t => t + sik) hneg
        rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h
        exact h
      let uij : ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj (op W))ˣ :=
        Additive.toMul (sij : Additive
          (((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj (op W))ˣ))
      let ujk : ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj (op W))ˣ :=
        Additive.toMul (sjk : Additive
          (((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj (op W))ˣ))
      let uik : ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj (op W))ˣ :=
        Additive.toMul (sik : Additive
          (((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj (op W))ˣ))
      have hu : uij * ujk = uik := by
        have hmul : Additive.toMul (sij + sjk) = uij * ujk := rfl
        rw [← hmul, hadd]
        rfl
      let hval (a : ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj (op W))ˣ) :
          ℂ :=
        TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) X (op W) (↑a) y
      have hval_mul (a b : ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj
            (op W))ˣ) : hval (a * b) = hval a * hval b := by
        dsimp only [hval]
        rw [Units.val_mul]
        exact TauCeti.holomorphicStructureSheaf.mul_apply _ _ y
      have hres {V : Opens X} (hVW : W ≤ V)
          (u : ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj (op V))ˣ) :
          hval (Units.map
              ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.map
                (homOfLE hVW).op).hom.toMonoidHom u) =
            TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) X (op V) (↑u)
              ⟨y.1, hVW y.2⟩ := by
        dsimp only [hval]
        rw [Units.coe_map]
        exact TauCeti.holomorphicStructureSheaf.map_apply (homOfLE hVW).op u.val y
      have hvalij :
          hval uij =
            TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) X (op (openIJ i j))
              (↑(unitOn i j)) ⟨x, hxij⟩ := by
        have : uij = Units.map
            ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.map
              (homOfLE hWij).op).hom.toMonoidHom (unitOn i j) := by
          simp only [uij, sij, unitOn]
          rfl
        rw [this]
        exact hres hWij (unitOn i j)
      have hvaljk :
          hval ujk =
            TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) X (op (openIJ j k))
              (↑(unitOn j k)) ⟨x, hxjk⟩ := by
        have : ujk = Units.map
            ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.map
              (homOfLE hWjk).op).hom.toMonoidHom (unitOn j k) := by
          simp only [ujk, sjk, unitOn]
          rfl
        rw [this]
        exact hres hWjk (unitOn j k)
      have hvalik :
          hval uik =
            TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) X (op (openIJ i k))
              (↑(unitOn i k)) ⟨x, hxik⟩ := by
        have : uik = Units.map
            ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.map
              (homOfLE hWik).op).hom.toMonoidHom (unitOn i k) := by
          simp only [uik, sik, unitOn]
          rfl
        rw [this]
        exact hres hWik (unitOn i k)
      have hprod : hval uij * hval ujk = hval uik := by
        rw [← hval_mul, hu]
      have hinv {V : Opens X}
          (u : ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj (op V))ˣ)
          (p : V) :
          TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) X (op V) (↑(u⁻¹)) p =
            (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) X (op V) (↑u) p)⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        rw [← TauCeti.holomorphicStructureSheaf.mul_apply,
          ← TauCeti.holomorphicStructureSheaf.one_apply (I := 𝓘(ℂ, Fin d → ℂ)) (x := p)]
        exact congrArg (fun r =>
          TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) X (op V) r p)
          (Units.mul_inv u)
      have hscij : scalar i j x =
          (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) X (op (openIJ i j))
            (↑(unitOn i j)) ⟨x, hxij⟩)⁻¹ := by
        simp only [scalar, dite_eq_left hxij, hinv]
      have hscjk : scalar j k x =
          (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) X (op (openIJ j k))
            (↑(unitOn j k)) ⟨x, hxjk⟩)⁻¹ := by
        simp only [scalar, dite_eq_left hxjk, hinv]
      have hscik : scalar i k x =
          (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) X (op (openIJ i k))
            (↑(unitOn i k)) ⟨x, hxik⟩)⁻¹ := by
        simp only [scalar, dite_eq_left hxik, hinv]
      rw [hscjk, hscij, hscik, ← hvaljk, ← hvalij, ← hvalik, ← hprod, mul_inv_rev]
    have hscalar_cont : ∀ i j,
        ContinuousOn (fun x => scalar i j x • ContinuousLinearMap.id ℂ ℂ)
          ((U i : Set X) ∩ (U j : Set X)) := by
      intro i j
      rw [← hopen i j]
      exact (hscalar_on i j).continuousOn
    have covers (x : X) : ∃ i, x ∈ (U i : Set X) := by
      have hx : x ∈ (⨆ i, U i : Opens X) := by
        rw [hU]
        simp
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
      exact ⟨i, SetLike.mem_coe.mpr hi⟩
    let Z : VectorBundleCore ℂ X ℂ ι := {
      baseSet := fun i => (U i : Set X)
      isOpen_baseSet := fun i => (U i).isOpen
      indexAt := fun x => Classical.choose (covers x)
      mem_baseSet_at := fun x => Classical.choose_spec (covers x)
      coordChange := fun i j x => scalar i j x • ContinuousLinearMap.id ℂ ℂ
      coordChange_self := fun i x hx v => by
        have h1 : scalar i i x = 1 := hscalar_self i x hx
        simp [h1, ContinuousLinearMap.id_apply, one_smul]
      continuousOn_coordChange := hscalar_cont
      coordChange_comp := fun i j k x hx v => by
        have hmul : scalar j k x * scalar i j x = scalar i k x := hscalar_comp i j k x hx
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        rw [← mul_assoc, hmul]
    }
    have hZ : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := by
      constructor
      intro i j
      have hset : Z.baseSet i ∩ Z.baseSet j = (openIJ i j : Set X) := by
        simpa [Z, hopen] using (hopen i j).symm
      rw [hset]
      simpa [Z] using hscalar_on i j
    letI : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := hZ
    have hclass :
        lineBundleClass d X Z.Fiber =
          TopCat.Sheaf.cechToH (X := TopCat.of X) hU F z hz := by
      let J := Opens.grothendieckTopology (TopCat.of X)
      let FE : FrameExtension d X Z.Fiber :=
        Classical.choice (frameExtension_class_well_defined d X Z.Fiber).1
      let S : ShortComplex (Sheaf J AddCommGrpCat.{0}) :=
        ShortComplex.mk FE.f FE.g FE.zero
      have hS : S.ShortExact := FE.shortExact
      have hLBC : lineBundleClass d X Z.Fiber = hS.extClass :=
        lineBundleClass_eq_extClass d X Z.Fiber FE
      have hframe_mem (i : ι) : MemTrivializationAtlas (Z.localTriv i) := ⟨⟨i, rfl⟩⟩
      let frame (i : ι) : LocalFrame d X Z.Fiber (U i) :=
        ⟨fun x => (Z.localTriv i).symm x.1 (1 : ℂ), by
          haveI : MemTrivializationAtlas (Z.localTriv i) := hframe_mem i
          refine LocalFrame.isLocalFrameOn_of_ne_zero_contMDiff
            (E := Z.Fiber) (fun x : U i => (Z.localTriv i).symm x.1 (1 : ℂ)) ?_ ?_
          · intro x h0
            have hx : x.1 ∈ (Z.localTriv i).baseSet := x.2
            have hsym : (Z.localTriv i).symm x.1 (1 : ℂ) =
                Z.coordChange i (Z.indexAt x.1) x.1 1 :=
              Z.localTriv_symm_apply i hx 1
            have h1 : Z.coordChange (Z.indexAt x.1) i x.1
                (Z.coordChange i (Z.indexAt x.1) x.1 1) = 1 := by
              rw [Z.coordChange_comp i (Z.indexAt x.1) i x.1
                ⟨⟨x.2, Z.mem_baseSet_at x.1⟩, x.2⟩ 1,
                Z.coordChange_self i x.1 x.2 1]
            rw [← hsym, h0, map_zero] at h1
            exact zero_ne_one h1
          · have hsymm := (Z.localTriv i).contMDiffOn_symm (IB := 𝓘(ℂ, Fin d → ℂ)) (n := ω)
            have hpair : ContMDiff 𝓘(ℂ, Fin d → ℂ) ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, ℂ)) ω
                (fun x : U i => (x.1, (1 : ℂ))) :=
              contMDiff_subtypeVal.prodMk contMDiff_const
            have hcomp := hsymm.comp_contMDiff hpair fun x => by
              rw [Z.mem_localTriv_target]
              exact x.2
            refine hcomp.congr fun x => ?_
            have hx : x.1 ∈ (Z.localTriv i).baseSet := x.2
            change ⟨x.1, (Z.localTriv i).symm x.1 1⟩ =
              (Z.localTriv i).toOpenPartialHomeomorph.symm (x.1, 1)
            rw [Z.localTriv_symm_fst, Z.localTriv_symm_apply i hx]⟩
      let restrictFrame : ∀ {V W : Opens X} (_ : W ≤ V),
          LocalFrame d X Z.Fiber V → LocalFrame d X Z.Fiber W :=
        fun {V W} h sf =>
          ⟨fun x => sf.1 (Opens.inclusion h x), by
            let _ : ∀ x, AddCommGroup (Z.Fiber x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
            exact (sf.2.mono h).congr fun _ x hx => by
              have hxW : x ∈ W := hx
              have hxV : x ∈ V := h hxW
              simp only [hxW, hxV, ↓reduceDIte]⟩
      let t : TopCat.Presheaf.CechCochain (X := TopCat.of X) U S.X₂.obj 0 :=
        fun σ => FE.X.obj.map (homOfLE
          (show TopCat.Presheaf.cechOpen (X := TopCat.of X) U σ ≤ U (σ 0) from
            iInf_le _ 0)).op (FE.frameSection (U (σ 0)) (frame (σ 0)))
      let s : S.X₃.obj.obj (op (⊤ : Opens (TopCat.of X))) :=
        (constantSheafAdj J AddCommGrpCat Limits.isTerminalTop).unit.app
          (AddCommGrpCat.of (ULift.{0} ℤ)) (ULift.up (1 : ℤ))
      have hLift : TopCat.Sheaf.IsCechLift (X := TopCat.of X) U S z t s := by
        constructor
        · ext τ
          obtain ⟨i, j, rfl⟩ : ∃ i j, τ = pair i j :=
            ⟨τ 0, τ 1, by funext a; fin_cases a <;> simp [pair]⟩
          have hWi : openIJ i j ≤ U i := by
            rw [← SetLike.coe_subset_coe, hopen]; exact Set.inter_subset_left
          have hWj : openIJ i j ≤ U j := by
            rw [← SetLike.coe_subset_coe, hopen]; exact Set.inter_subset_right
          have hd : TopCat.Presheaf.cechD (X := TopCat.of X) U S.X₂.obj 0 t (pair i j) =
              FE.frameSection (openIJ i j) (restrictFrame hWj (frame j)) -
                FE.frameSection (openIJ i j) (restrictFrame hWi (frame i)) := by
            rw [TopCat.Presheaf.cechD_apply, Fin.sum_univ_two]
            simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul, t,
              sub_eq_add_neg]
            have h0 : (pair i j ∘ (0 : Fin 2).succAbove) 0 = j := by simp [pair]
            have h1 : (pair i j ∘ (1 : Fin 2).succAbove) 0 = i := by simp [pair]
            have hterm0 :
                FE.X.obj.map (homOfLE
                    (TopCat.Presheaf.cechOpen_le_comp (X := TopCat.of X) U (pair i j)
                      (0 : Fin 2).succAbove)).op
                  (FE.X.obj.map (homOfLE
                      (show TopCat.Presheaf.cechOpen (X := TopCat.of X) U
                          (pair i j ∘ (0 : Fin 2).succAbove) ≤
                        U ((pair i j ∘ (0 : Fin 2).succAbove) 0) from iInf_le _ 0)).op
                    (FE.frameSection (U ((pair i j ∘ (0 : Fin 2).succAbove) 0))
                      (frame ((pair i j ∘ (0 : Fin 2).succAbove) 0)))) =
                FE.frameSection (openIJ i j) (restrictFrame hWj (frame j)) := by
              erw [TopCat.Presheaf.map_homOfLE_map_homOfLE]
              refine FE.restrict_frame (U ((pair i j ∘ (0 : Fin 2).succAbove) 0))
                (openIJ i j) _ _ (restrictFrame hWj (frame j)) fun x => ?_
              simp only [restrictFrame, Opens.inclusion, Set.inclusion, frame, h0]
            have hterm1 :
                FE.X.obj.map (homOfLE
                    (TopCat.Presheaf.cechOpen_le_comp (X := TopCat.of X) U (pair i j)
                      (1 : Fin 2).succAbove)).op
                  (FE.X.obj.map (homOfLE
                      (show TopCat.Presheaf.cechOpen (X := TopCat.of X) U
                          (pair i j ∘ (1 : Fin 2).succAbove) ≤
                        U ((pair i j ∘ (1 : Fin 2).succAbove) 0) from iInf_le _ 0)).op
                    (FE.frameSection (U ((pair i j ∘ (1 : Fin 2).succAbove) 0))
                      (frame ((pair i j ∘ (1 : Fin 2).succAbove) 0)))) =
                FE.frameSection (openIJ i j) (restrictFrame hWi (frame i)) := by
              erw [TopCat.Presheaf.map_homOfLE_map_homOfLE]
              refine FE.restrict_frame (U ((pair i j ∘ (1 : Fin 2).succAbove) 0))
                (openIJ i j) _ _ (restrictFrame hWi (frame i)) fun x => ?_
              simp only [restrictFrame, Opens.inclusion, Set.inclusion, frame, h1]
            rw [hterm0, hterm1]
          have hscale : ∀ x : openIJ i j,
              (restrictFrame hWj (frame j)).1 x =
                (((Additive.toMul (z (pair i j) :
                    Additive (((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj
                      (op (openIJ i j)))ˣ)) :
                  ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj
                    (op (openIJ i j)))ˣ) :
                  (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj
                    (op (openIJ i j))) x) •
                (restrictFrame hWi (frame i)).1 x := by
            intro x
            have hxi : x.1 ∈ (Z.localTriv i).baseSet := hWi x.2
            have hxj : x.1 ∈ (Z.localTriv j).baseSet := hWj x.2
            have hfi : (restrictFrame hWi (frame i)).1 x =
                scalar i (Z.indexAt x.1) x.1 := by
              change (Z.localTriv i).symm x.1 (1 : ℂ) = _
              rw [Z.localTriv_symm_apply i hxi 1]
              change (scalar i (Z.indexAt x.1) x.1 • ContinuousLinearMap.id ℂ ℂ) 1 = _
              simp
            have hfj : (restrictFrame hWj (frame j)).1 x =
                scalar j (Z.indexAt x.1) x.1 := by
              change (Z.localTriv j).symm x.1 (1 : ℂ) = _
              rw [Z.localTriv_symm_apply j hxj 1]
              change (scalar j (Z.indexAt x.1) x.1 • ContinuousLinearMap.id ℂ ℂ) 1 = _
              simp
            have hmul : scalar j (Z.indexAt x.1) x.1 * scalar i j x.1 =
                scalar i (Z.indexAt x.1) x.1 :=
              hscalar_comp i j (Z.indexAt x.1) x.1 ⟨⟨hxi, hxj⟩, Z.mem_baseSet_at x.1⟩
            have hunit_mul :
                (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) X (op (openIJ i j))
                  (↑(unitOn i j)) x) * scalar i j x.1 = 1 := by
              have hx2 : (x : X) ∈ (openIJ i j : Set X) := x.2
              have hsc : scalar i j x.1 =
                  TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) X (op (openIJ i j))
                    (↑((unitOn i j)⁻¹)) x := by
                simp only [scalar, dite_eq_left hx2]
              rw [hsc, ← TauCeti.holomorphicStructureSheaf.mul_apply,
                ← TauCeti.holomorphicStructureSheaf.one_apply (I := 𝓘(ℂ, Fin d → ℂ)) (x := x)]
              exact congrArg (fun r =>
                TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) X (op (openIJ i j)) r x)
                (Units.mul_inv (unitOn i j))
            rw [hfj, hfi]
            change scalar j (Z.indexAt x.1) x.1 =
              (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) X (op (openIJ i j))
                (↑(unitOn i j)) x) * scalar i (Z.indexAt x.1) x.1
            rw [← hmul]
            calc
              scalar j (Z.indexAt x.1) x.1
                  = 1 * scalar j (Z.indexAt x.1) x.1 := (one_mul _).symm
              _ = (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) X (op (openIJ i j))
                    (↑(unitOn i j)) x * scalar i j x.1) * scalar j (Z.indexAt x.1) x.1 := by
                  rw [hunit_mul]
              _ = TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) X (op (openIJ i j))
                    (↑(unitOn i j)) x * (scalar j (Z.indexAt x.1) x.1 * scalar i j x.1) := by
                  ring
          have hsf := FE.scale_frame (openIJ i j) (restrictFrame hWi (frame i))
            (restrictFrame hWj (frame j)) (z (pair i j)) hscale
          simp only [TopCat.Presheaf.cechCochainMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          rw [hd, hsf]
          exact add_sub_cancel_right _ _
        · ext σ
          have hσ : TopCat.Presheaf.cechOpen (X := TopCat.of X) U σ ≤ U (σ 0) := iInf_le _ 0
          rw [TopCat.Presheaf.cechAugment_apply]
          change FE.g.hom.app (op (TopCat.Presheaf.cechOpen (X := TopCat.of X) U σ))
              (FE.X.obj.map (homOfLE hσ).op (FE.frameSection (U (σ 0)) (frame (σ 0)))) =
            S.X₃.obj.map (homOfLE
              (TopCat.Presheaf.cechOpen_le (X := TopCat.of X) U (fun _ => le_top) σ)).op s
          rw [FE.restrict_frame (U (σ 0)) (TopCat.Presheaf.cechOpen (X := TopCat.of X) U σ) hσ
            (frame (σ 0)) (restrictFrame hσ (frame (σ 0))) (fun _ => rfl)]
          rw [FE.degree_one]
          let A := AddCommGrpCat.of (ULift.{0} ℤ)
          let Zpre := (Functor.const (Opens (TopCat.of X))ᵒᵖ).obj A
          have hLHS :
              ((constantSheaf J AddCommGrpCat).obj A).obj.map
                (Limits.terminal.from (TopCat.Presheaf.cechOpen (X := TopCat.of X) U σ)).op
                (((constantSheafAdj J AddCommGrpCat Limits.terminalIsTerminal).unit.app A)
                  (ULift.up 1)) =
              (toSheafify J Zpre).app
                (op (TopCat.Presheaf.cechOpen (X := TopCat.of X) U σ)) (ULift.up 1) := by
            dsimp only [constantSheafAdj, constantSheaf]
            rw [Adjunction.comp_unit_app]
            simp only [constantPresheafAdj_unit_app, sheafificationAdjunction_unit_app]
            exact (NatTrans.naturality_apply (toSheafify J Zpre)
              (Limits.terminal.from (TopCat.Presheaf.cechOpen (X := TopCat.of X) U σ)).op
              (ULift.up (1 : ℤ))).symm
          have hRHS :
              S.X₃.obj.map (homOfLE
                (TopCat.Presheaf.cechOpen_le (X := TopCat.of X) U (fun _ => le_top) σ)).op s =
              (toSheafify J Zpre).app
                (op (TopCat.Presheaf.cechOpen (X := TopCat.of X) U σ)) (ULift.up 1) := by
            dsimp only [s, S, constantSheafAdj, constantSheaf]
            rw [Adjunction.comp_unit_app]
            simp only [constantPresheafAdj_unit_app, sheafificationAdjunction_unit_app]
            exact (NatTrans.naturality_apply (toSheafify J Zpre)
              (homOfLE (TopCat.Presheaf.cechOpen_le (X := TopCat.of X) U (fun _ => le_top) σ)).op
              (ULift.up (1 : ℤ))).symm
          exact hLHS.trans hRHS.symm
      have hCech :
          TopCat.Sheaf.cechToH (X := TopCat.of X) hU F z hz =
            TopCat.Sheaf.H.δSections hS s :=
        TopCat.Sheaf.cechToH_eq (X := TopCat.of X) hU hS hz hLift
      have hExt : TopCat.Sheaf.H.δSections hS s = hS.extClass := by
        have haddC : CategoryTheory.Abelian.Ext.addEquiv₀
            (CategoryTheory.Abelian.Ext.mk₀ (𝟙 (TopCat.Sheaf.constZ (TopCat.of X)))) = 𝟙 _ := by
          change CategoryTheory.Abelian.Ext.homEquiv₀
            (CategoryTheory.Abelian.Ext.mk₀ (𝟙 (TopCat.Sheaf.constZ (TopCat.of X)))) = 𝟙 _
          unfold CategoryTheory.Abelian.Ext.homEquiv₀
          simp
        have h_eqC : TopCat.Sheaf.H.equiv₀ (TopCat.Sheaf.constZ (TopCat.of X))
            (CategoryTheory.Abelian.Ext.mk₀ (𝟙 (TopCat.Sheaf.constZ (TopCat.of X)))) = s := by
          have h_homAdd :
              (constantSheafAdj (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat
                Limits.isTerminalTop).homAddEquiv _ _
                (𝟙 (TopCat.Sheaf.constZ (TopCat.of X))) =
              (constantSheafAdj (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat
                Limits.isTerminalTop).unit.app _ := by
            change (constantSheafAdj (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat
              Limits.isTerminalTop).homEquiv _ _
              (𝟙 (TopCat.Sheaf.constZ (TopCat.of X))) = _
            exact CategoryTheory.Adjunction.homEquiv_id
              (constantSheafAdj (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat
                Limits.isTerminalTop)
              (AddCommGrpCat.of (ULift.{0} ℤ))
          unfold TopCat.Sheaf.H.equiv₀ CategoryTheory.Sheaf.H.equiv₀
          simp only [AddEquiv.trans_apply]
          rw [haddC]
          simp only [h_homAdd]
          simp only [AddCommGrpCat.uliftZMultiplesAddEquiv]
          simp
          rfl
        have h_eq : TopCat.Sheaf.H.equiv₀ S.X₃
            (CategoryTheory.Abelian.Ext.mk₀ (𝟙 S.X₃)) = s := h_eqC
        have h_symm : (TopCat.Sheaf.H.equiv₀ S.X₃).symm s =
            CategoryTheory.Abelian.Ext.mk₀ (𝟙 S.X₃) := by
          rw [← h_eq]
          exact AddEquiv.symm_apply_apply _ _
        have h1 : TopCat.Sheaf.H.δSections hS s =
            TopCat.Sheaf.H.δ hS 0 1 rfl ((TopCat.Sheaf.H.equiv₀ S.X₃).symm s) := rfl
        have h2 : TopCat.Sheaf.H.δ hS 0 1 rfl ((TopCat.Sheaf.H.equiv₀ S.X₃).symm s) =
            (CategoryTheory.Abelian.Ext.mk₀ (𝟙 S.X₃)).comp hS.extClass rfl := by
          rw [h_symm]
          rfl
        have h3 : (CategoryTheory.Abelian.Ext.mk₀ (𝟙 S.X₃)).comp hS.extClass rfl =
            hS.extClass := by
          simp
        rw [h1, h2, h3]
      rw [hLBC, hCech, hExt]
    exact ⟨Z, hZ, hclass⟩
  obtain ⟨Z, hZ, hclass⟩ := hBundle
  refine ⟨ι, Z, hZ, ?_⟩
  simpa [hξ] using hclass

end HodgeAtoms
