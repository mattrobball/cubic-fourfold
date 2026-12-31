module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.VectorBundle.MaximalAtlas
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.smooth_line_bundle_transition_class

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Bundle
open TopCat.Presheaf
open scoped ContDiff Manifold

namespace HodgeAtoms

private theorem cechClassEqOfGauge
    {M : Type} [TopologicalSpace M] {ι : Type} (U : ι → Opens M)
    (hU : ∀ x : M, ∃ i, x ∈ U i)
    (F : Sheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0})
    (c c' : ∀ i j, F.obj.obj (op (U i ⊓ U j)))
    (s : ∀ i, F.obj.obj (op (U i)))
    (hrel : ∀ i j,
      F.obj.map (homOfLE (show U i ⊓ U j ≤ U i from inf_le_left)).op (s i) + c i j -
        F.obj.map (homOfLE (show U i ⊓ U j ≤ U j from inf_le_right)).op (s j) = c' i j)
    (hc : cechD U F.obj 1 (-cechCochainOfPairs (U := U) (P := F.obj) c) = 0)
    (hc' : cechD U F.obj 1 (-cechCochainOfPairs (U := U) (P := F.obj) c') = 0) :
    TopCat.Sheaf.cechToH (X := TopCat.of M) (U := U)
        (top_unique fun x _ => Opens.mem_iSup.mpr (hU x)) F
        (-cechCochainOfPairs (U := U) (P := F.obj) c) hc =
      TopCat.Sheaf.cechToH (X := TopCat.of M) (U := U)
        (top_unique fun x _ => Opens.mem_iSup.mpr (hU x)) F
        (-cechCochainOfPairs (U := U) (P := F.obj) c') hc' := by
  let hcover : iSup U = ⊤ := top_unique fun x _ => Opens.mem_iSup.mpr (hU x)
  let z := cechCochainOfPairs (U := U) (P := F.obj) c
  let z' := cechCochainOfPairs (U := U) (P := F.obj) c'
  let b : TopCat.Presheaf.CechCochain (X := TopCat.of M) U F.obj 0 := fun σ =>
    F.obj.map (homOfLE (show cechOpen U σ ≤ U (σ 0) from iInf_le _ 0)).op (s (σ 0))
  have hd : -z' = -z + cechD U F.obj 0 b := by
    apply funext
    intro σ
    change -(z' σ) = -(z σ) + cechD U F.obj 0 b σ
    have hW : cechOpen (X := TopCat.of M) U σ ≤ U (σ 0) ⊓ U (σ 1) :=
      le_inf (iInf_le (fun a : Fin 2 => U (σ a)) 0) (iInf_le (fun a : Fin 2 => U (σ a)) 1)
    let restrict (j : Fin 2) : F.obj.obj (op (U (σ j))) →+ F.obj.obj (op (cechOpen U σ)) :=
      (F.obj.map (homOfLE (show cechOpen U σ ≤ U (σ j) from iInf_le _ j)).op).hom
    have hd₀ : cechD U F.obj 0 b σ = restrict 1 (s (σ 1)) - restrict 0 (s (σ 0)) := by
      rw [cechD_apply, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul, b]
      erw [map_homOfLE_map_homOfLE, map_homOfLE_map_homOfLE]
      rw [sub_eq_add_neg]
      rfl
    have hr := congrArg (F.obj.map (homOfLE hW).op).hom (hrel (σ 0) (σ 1))
    change F.obj.map (homOfLE hW).op _ = F.obj.map (homOfLE hW).op _ at hr
    simp only [map_sub, map_add] at hr
    erw [map_homOfLE_map_homOfLE, map_homOfLE_map_homOfLE] at hr
    change restrict 0 (s (σ 0)) + z σ - restrict 1 (s (σ 1)) = z' σ at hr
    rw [hd₀, ← hr]
    abel
  have hb := cechD_cechD U F.obj 0 b
  symm
  calc
    _ = TopCat.Sheaf.cechToH hcover F (-z + cechD U F.obj 0 b)
        (by rw [map_add, hc, hb, add_zero]) :=
      TopCat.Sheaf.cechToH_congr hcover F hd _ _
    _ = _ := by
      rw [TopCat.Sheaf.cechToH_add hcover F hc hb, TopCat.Sheaf.cechToH_cechD, add_zero]

private theorem cechRestrictionIndex_congr
    {M : Type} [TopologicalSpace M] {ι : Type}
    (U : ι → Opens M) (P : (Opens (TopCat.of M))ᵒᵖ ⥤ AddCommGrpCat.{0})
    {n : ℕ} (c : CechCochain U P n) {σ σ' : Fin (n + 1) → ι} (hσ : σ = σ')
    {W : Opens M} (hW : W ≤ cechOpen (X := TopCat.of M) U σ)
    (hW' : W ≤ cechOpen (X := TopCat.of M) U σ') :
    P.map (homOfLE hW).op (c σ) = P.map (homOfLE hW').op (c σ') :=
  by
    exact @map_homOfLE_congr (TopCat.of M) ι U P n c σ σ' hσ W hW hW'

private theorem cechPair_cechRefine
    {M : Type} [TopologicalSpace M] {ι κ : Type}
    (U : ι → Opens M) (V : κ → Opens M) (τ : κ → ι)
    (hτ : ∀ v, V v ≤ U (τ v))
    (P : (Opens (TopCat.of M))ᵒᵖ ⥤ AddCommGrpCat.{0})
    (c : CechCochain U P 1) (v w : κ) :
    cechPair (cechRefine U hτ P 1 c) v w =
      P.map (homOfLE (show V v ⊓ V w ≤ U (τ v) ⊓ U (τ w) from
        le_inf ((inf_le_left : V v ⊓ V w ≤ V v).trans (hτ v))
          ((inf_le_right : V v ⊓ V w ≤ V w).trans (hτ w)))).op
        (cechPair c (τ v) (τ w)) := by
  have hσ : τ ∘ ![v, w] = ![τ v, τ w] := by
    funext i
    fin_cases i <;> rfl
  have hO' : cechOpen (X := TopCat.of M) U ![τ v, τ w] =
      U (τ v) ⊓ U (τ w) := by
    change (⨅ a : Fin 2, U (![τ v, τ w] a)) = _
    apply le_antisymm
    · exact le_inf (iInf_le _ 0) (iInf_le _ 1)
    · refine le_iInf fun a => ?_
      fin_cases a <;> simp
  have hVopen : cechOpen (X := TopCat.of M) V ![v, w] = V v ⊓ V w := by
    change (⨅ a : Fin 2, V (![v, w] a)) = _
    apply le_antisymm
    · exact le_inf (iInf_le _ 0) (iInf_le _ 1)
    · refine le_iInf fun a => ?_
      fin_cases a <;> simp
  have hW : V v ⊓ V w ≤ cechOpen (X := TopCat.of M) U (τ ∘ ![v, w]) :=
    (show V v ⊓ V w ≤ cechOpen (X := TopCat.of M) V ![v, w] by rw [hVopen])
      |>.trans (cechOpen_le_cechOpen_comp (X := TopCat.of M) (U := U)
        (V := V) (τ := τ) hτ ![v, w])
  have hW' : V v ⊓ V w ≤ cechOpen (X := TopCat.of M) U ![τ v, τ w] :=
    (show V v ⊓ V w ≤ U (τ v) ⊓ U (τ w) from
      le_inf ((inf_le_left : V v ⊓ V w ≤ V v).trans (hτ v))
        ((inf_le_right : V v ⊓ V w ≤ V w).trans (hτ w))).trans (by rw [hO'])
  calc
    cechPair (cechRefine U hτ P 1 c) v w =
        P.map (homOfLE hW).op (c (τ ∘ ![v, w])) := by
      simp only [cechPair, cechRefine_apply]
      erw [map_homOfLE_map_homOfLE]
    _ = P.map (homOfLE hW').op (c ![τ v, τ w]) :=
      cechRestrictionIndex_congr U P c hσ hW hW'
    _ = P.map (homOfLE (show V v ⊓ V w ≤ U (τ v) ⊓ U (τ w) from
        le_inf ((inf_le_left : V v ⊓ V w ≤ V v).trans (hτ v))
          ((inf_le_right : V v ⊓ V w ≤ V w).trans (hτ w)))).op
        (cechPair c (τ v) (τ w)) := by
      simp only [cechPair]
      erw [map_homOfLE_map_homOfLE]

/-- A Čech 1-cochain equals the cochain assembled by `cechCochainOfPairs` from its
pair components `cechPair c i j`. -/
private theorem cechCochain_eq_cechCochainOfPairs
    {M : Type} [TopologicalSpace M] {ι : Type}
    (U : ι → Opens M) (P : (Opens (TopCat.of M))ᵒᵖ ⥤ AddCommGrpCat.{0})
    (c : CechCochain U P 1) :
    c = cechCochainOfPairs (U := U) (P := P) (fun i j => cechPair c i j) := by
  funext σ
  have hσ : ![σ 0, σ 1] = σ := by
    funext i
    fin_cases i <;> simp
  simp only [cechCochainOfPairs, cechPair]
  rw [← ConcreteCategory.comp_apply, ← P.map_comp]
  have hW' : cechOpen (X := TopCat.of M) U σ ≤
      cechOpen (X := TopCat.of M) U ![σ 0, σ 1] :=
    (congrArg (cechOpen (X := TopCat.of M) U) hσ.symm).le
  have hcomp :
      (homOfLE (show U (σ 0) ⊓ U (σ 1) ≤
        cechOpen (X := TopCat.of M) U ![σ 0, σ 1] from
        (by refine le_iInf fun a => ?_; fin_cases a <;> simp))).op ≫
      (homOfLE (show cechOpen (X := TopCat.of M) U σ ≤ U (σ 0) ⊓ U (σ 1) from
        le_inf (iInf_le _ 0) (iInf_le _ 1))).op = (homOfLE hW').op := by
    apply Subsingleton.elim
  rw [hcomp]
  have hrestr := cechRestrictionIndex_congr U P c hσ.symm (le_rfl) hW'
  rw [show (homOfLE (show cechOpen (X := TopCat.of M) U σ ≤
      cechOpen (X := TopCat.of M) U σ from le_rfl)).op = 𝟙 _ from
    Subsingleton.elim _ _, P.map_id] at hrestr
  exact hrestr

private theorem smoothLineBundleTransitionClass_eq_of_trivializations
    (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin d → ℝ)]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1)
    (ι₁ : Type) (U₁ : ι₁ → Opens M) (hU₁ : ∀ x : M, ∃ i, x ∈ U₁ i)
    (e₁ : ι₁ → Trivialization ℂ (Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ E → M))
    [∀ i : ι₁, (e₁ i).IsLinear ℂ]
    (he₁_smooth : ∀ i : ι₁,
      (e₁ i).toOpenPartialHomeomorph ∈
        (contMDiffFiberwiseLinear M ℂ 𝓘(ℝ, Fin d → ℝ) ∞).maximalAtlas
          (TotalSpace ℂ E))
    (_hbase₁ : ∀ i : ι₁, (e₁ i).baseSet = (U₁ i : Set M))
    (cocycle₁ : TopCat.Presheaf.CechCochain (X := TopCat.of M) U₁
        ((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of M))).obj
          (smoothSheafCommRing (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ)).obj 1)
    (_hcocycle₁_val : ∀ (i j : ι₁) (x : ↥(U₁ i ⊓ U₁ j)),
      (((Additive.toMul (cechPair cocycle₁ i j)).val).1 x : ℂ) =
        (e₁ i).coordChangeL ℂ (e₁ j) x.1 1)
    (hcycle₁ : cechD U₁
      ((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ)).obj 1
      (-cocycle₁) = 0) :
    let F := (CategoryTheory.Sheaf.additiveUnitsFunctor
      (Opens.grothendieckTopology (TopCat.of M))).obj
      (smoothSheafCommRing (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ)
    TopCat.Sheaf.cechToH (X := TopCat.of M) (U := U₁)
      (top_unique fun x _ => Opens.mem_iSup.mpr (hU₁ x)) F (-cocycle₁) hcycle₁ =
      smoothLineBundleTransitionClass 𝓘(ℝ, Fin d → ℝ) M ℂ E hline := by
  let G := contMDiffFiberwiseLinear M ℂ 𝓘(ℝ, Fin d → ℝ) ∞
  have hrestrMax (e : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ E → M))
      [e.IsLinear ℂ]
      (s : Opens M) (he : e.toOpenPartialHomeomorph ∈ G.maximalAtlas (TotalSpace ℂ E)) :
      (e.restrOpen (s : Set M) s.2).toOpenPartialHomeomorph ∈ G.maximalAtlas (TotalSpace ℂ E) := by
    letI : e.IsLinear ℝ := {
      linear := fun b hb => by
        refine ⟨?_, ?_⟩
        · intro x y
          exact (Trivialization.IsLinear.linear (e := e) (R := ℂ) b hb).map_add x y
        · intro r x
          rw [← IsScalarTower.algebraMap_smul (R := ℝ) (A := ℂ) (M := E b) r x,
            ← IsScalarTower.algebraMap_smul (R := ℝ) (A := ℂ) (M := ℂ) r ((e ⟨b, x⟩).2)]
          exact (Trivialization.IsLinear.linear (e := e) (R := ℂ) b hb).map_smul
            (algebraMap ℝ ℂ r) x
    }
    letI : (e.restrOpen (s : Set M) s.2).IsLinear ℂ := {
      linear := fun b hb => by
        change IsLinearMap ℂ (fun v : E b => (e ⟨b, v⟩).2)
        exact Trivialization.IsLinear.linear (e := e) (R := ℂ) b hb.1
    }
    letI : (e.restrOpen (s : Set M) s.2).IsLinear ℝ := {
      linear := fun b hb => by
        change IsLinearMap ℝ (fun v : E b => (e ⟨b, v⟩).2)
        exact Trivialization.IsLinear.linear (e := e) (R := ℝ) b hb.1
    }
    apply (Bundle.Trivialization.mem_maximalAtlas_contMDiffFiberwiseLinear_iff
      (𝓘(ℝ, Fin d → ℝ)) ∞ (e.restrOpen (s : Set M) s.2)).2
    intro e' he'
    letI : MemTrivializationAtlas e' := he'
    have he'max := Bundle.Trivialization.mem_maximalAtlas_of_memTrivializationAtlas
      (𝓘(ℝ, Fin d → ℝ)) ∞ e'
    have hforward := Bundle.Trivialization.contMDiffOn_coordChangeL_of_mem_maximalAtlas he he'max
    have hbackward := Bundle.Trivialization.contMDiffOn_coordChangeL_of_mem_maximalAtlas he'max he
    have hsub : ((e.baseSet ∩ (s : Set M)) ∩ e'.baseSet) ⊆ e.baseSet ∩ e'.baseSet :=
      fun _ hx => ⟨hx.1.1, hx.2⟩
    have hsubback : ((e.baseSet ∩ (s : Set M)) ∩ e'.baseSet) ⊆ e'.baseSet ∩ e.baseSet :=
      fun _ hx => ⟨hx.2, hx.1.1⟩
    have hforward_eq : ∀ x ∈ (e.baseSet ∩ (s : Set M)) ∩ e'.baseSet,
        (e.restrOpen (s : Set M) s.2).coordChangeL ℝ e' x = e.coordChangeL ℝ e' x := by
      intro x hx
      ext z
      rw [(e.restrOpen (s : Set M) s.2).coordChangeL_apply' e' ⟨hx.1, hx.2⟩,
        e.coordChangeL_apply' e' ⟨hx.1.1, hx.2⟩]
      rfl
    have hbackward_eq : ∀ x ∈ (e.baseSet ∩ (s : Set M)) ∩ e'.baseSet,
        e'.coordChangeL ℝ (e.restrOpen (s : Set M) s.2) x = e'.coordChangeL ℝ e x := by
      intro x hx
      ext z
      rw [e'.coordChangeL_apply' (e.restrOpen (s : Set M) s.2) ⟨hx.2, hx.1⟩,
        e'.coordChangeL_apply' e ⟨hx.2, hx.1.1⟩]
      rfl
    exact ⟨(hforward.mono hsub).congr (fun x hx =>
        congrArg (fun f : ℂ ≃L[ℝ] ℂ => (f : ℂ →L[ℝ] ℂ)) (hforward_eq x hx)),
      (hbackward.mono hsubback).congr (fun x hx =>
        congrArg (fun f : ℂ ≃L[ℝ] ℂ => (f : ℂ →L[ℝ] ℂ)) (hbackward_eq x hx))⟩
  let S := smoothSheafCommRing 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) M ℂ
  let F := (CategoryTheory.Sheaf.additiveUnitsFunctor
    (Opens.grothendieckTopology (TopCat.of M))).obj S
  let T := Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ E → M)
  have complexToReal (a : T) [a.IsLinear ℂ] : a.IsLinear ℝ := {
    linear := fun x hx => by
      refine ⟨?_, ?_⟩
      · intro v w
        exact (Trivialization.IsLinear.linear (e := a) (R := ℂ) x hx).map_add v w
      · intro r v
        rw [← IsScalarTower.algebraMap_smul (R := ℝ) (A := ℂ) (M := E x) r v,
          ← IsScalarTower.algebraMap_smul (R := ℝ) (A := ℂ) (M := ℂ) r ((a ⟨x, v⟩).2)]
        exact (Trivialization.IsLinear.linear (e := a) (R := ℂ) x hx).map_smul
          (algebraMap ℝ ℂ r) v
  }
  have hcomp (a b c : T) [a.IsLinear ℂ] [b.IsLinear ℂ] [c.IsLinear ℂ]
      (x : M) (ha : x ∈ a.baseSet) (hb : x ∈ b.baseSet) (hc : x ∈ c.baseSet) :
      a.coordChangeL ℂ b x 1 * b.coordChangeL ℂ c x 1 = a.coordChangeL ℂ c x 1 := by
    rw [← smul_eq_mul, ← (b.coordChangeL ℂ c x).map_smul, smul_eq_mul, mul_one]
    rw [a.coordChangeL_apply b ⟨ha, hb⟩,
      b.coordChangeL_apply c ⟨hb, hc⟩,
      a.coordChangeL_apply c ⟨ha, hc⟩, b.symm_apply_apply_mk hb]
  have hself (a : T) [a.IsLinear ℂ] (x : M) (ha : x ∈ a.baseSet) :
      a.coordChangeL ℂ a x 1 = 1 := by
    rw [a.coordChangeL_apply a ⟨ha, ha⟩, a.apply_mk_symm ha]
  let scalar (a b : T) [a.IsLinear ℂ] [b.IsLinear ℂ]
      (W : Opens M) (ha : (W : Set M) ⊆ a.baseSet) (hb : (W : Set M) ⊆ b.baseSet)
      (haMax : a.toOpenPartialHomeomorph ∈ G.maximalAtlas (TotalSpace ℂ E))
      (hbMax : b.toOpenPartialHomeomorph ∈ G.maximalAtlas (TotalSpace ℂ E)) :
      C^∞⟮𝓘(ℝ, Fin d → ℝ), W; 𝓘(ℝ, ℂ), ℂ⟯ := by
    refine ⟨fun x => a.coordChangeL ℂ b x.1 1, ?_⟩
    have hcoord := Bundle.Trivialization.contMDiffOn_coordChangeL_of_mem_maximalAtlas haMax hbMax
    have hR : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) ∞
        (fun x : W => a.coordChangeL ℝ b x.1 (1 : ℂ)) := by
      exact (hcoord.comp_contMDiff contMDiff_subtype_val
        (fun x => ⟨ha x.2, hb x.2⟩)).clm_apply contMDiff_const
    refine hR.congr fun x => ?_
    rw [a.coordChangeL_apply' (R := ℂ) b ⟨ha x.2, hb x.2⟩,
      a.coordChangeL_apply' (R := ℝ) b ⟨ha x.2, hb x.2⟩]
  let changeSection (a b : T) [a.IsLinear ℂ] [b.IsLinear ℂ]
      (W : Opens M) (ha : (W : Set M) ⊆ a.baseSet) (hb : (W : Set M) ⊆ b.baseSet)
      (haMax : a.toOpenPartialHomeomorph ∈ G.maximalAtlas (TotalSpace ℂ E))
      (hbMax : b.toOpenPartialHomeomorph ∈ G.maximalAtlas (TotalSpace ℂ E)) : F.obj.obj (op W) :=
    Additive.ofMul
      { val := scalar a b W ha hb haMax hbMax
        inv := scalar b a W hb ha hbMax haMax
        val_inv := ContMDiffMap.ext fun x => by
          dsimp [scalar]
          change a.coordChangeL ℂ b x.1 1 * b.coordChangeL ℂ a x.1 1 = 1
          exact (hcomp a b a x.1 (ha x.2) (hb x.2) (ha x.2)).trans (hself a x.1 (ha x.2))
        inv_val := ContMDiffMap.ext fun x => by
          dsimp [scalar]
          change b.coordChangeL ℂ a x.1 1 * a.coordChangeL ℂ b x.1 1 = 1
          exact (hcomp b a b x.1 (hb x.2) (ha x.2) (hb x.2)).trans (hself b x.1 (hb x.2)) }
  let Ucan : M → Opens M := fun x =>
    ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩
  have hUcan : ∀ x : M, ∃ i, x ∈ Ucan i := fun x =>
    ⟨x, FiberBundle.mem_baseSet_trivializationAt ℂ E x⟩
  let ecan : M → T := fun x => trivializationAt ℂ E x
  have hecanMax (x : M) : (ecan x).toOpenPartialHomeomorph ∈ G.maximalAtlas (TotalSpace ℂ E) := by
    letI : MemTrivializationAtlas (ecan x) := inferInstance
    exact Bundle.Trivialization.mem_maximalAtlas_of_memTrivializationAtlas
      (𝓘(ℝ, Fin d → ℝ)) ∞ (ecan x)
  let W : ι₁ × M → Opens M := fun v => U₁ v.1 ⊓ Ucan v.2
  have hW : ∀ x : M, ∃ v, x ∈ W v := by
    intro x
    obtain ⟨i, hi⟩ := hU₁ x
    obtain ⟨j, hj⟩ := hUcan x
    exact ⟨(i, j), ⟨hi, hj⟩⟩
  let a : ι₁ × M → ι₁ := fun v => v.1
  let b : ι₁ × M → M := fun v => v.2
  have ha : ∀ v, W v ≤ U₁ (a v) := fun _ => inf_le_left
  have hb : ∀ v, W v ≤ Ucan (b v) := fun _ => inf_le_right
  let eA : ι₁ × M → T := fun v =>
    (e₁ (a v)).restrOpen (Ucan (b v) : Set M) (Ucan (b v)).2
  let eB : ι₁ × M → T := fun v =>
    (ecan (b v)).restrOpen (U₁ (a v) : Set M) (U₁ (a v)).2
  letI : ∀ v, (eA v).IsLinear ℂ := fun v => {
    linear := fun x hx => by
      change IsLinearMap ℂ (fun z : E x => ((e₁ (a v)) ⟨x, z⟩).2)
      exact Trivialization.IsLinear.linear (e := e₁ (a v)) (R := ℂ) x hx.1
  }
  letI : ∀ x, (ecan x).IsLinear ℂ := fun x => inferInstance
  letI : ∀ v, (eB v).IsLinear ℂ := fun v => {
    linear := fun x hx => by
      change IsLinearMap ℂ (fun z : E x => ((ecan (b v)) ⟨x, z⟩).2)
      exact Trivialization.IsLinear.linear (e := ecan (b v)) (R := ℂ) x hx.1
  }
  have hbaseA (v : ι₁ × M) : (eA v).baseSet = (W v : Set M) := by
    simp [eA, W, a, b, _hbase₁, Bundle.Trivialization.restrOpen]
  have hbaseB (v : ι₁ × M) : (eB v).baseSet = (W v : Set M) := by
    simp [eB, W, a, b, Ucan, ecan, Bundle.Trivialization.restrOpen, Set.inter_comm]
  have heA (v : ι₁ × M) : (eA v).toOpenPartialHomeomorph ∈ G.maximalAtlas (TotalSpace ℂ E) :=
    hrestrMax (e₁ (a v)) (Ucan (b v)) (he₁_smooth (a v))
  have heB (v : ι₁ × M) : (eB v).toOpenPartialHomeomorph ∈ G.maximalAtlas (TotalSpace ℂ E) :=
    hrestrMax (ecan (b v)) (U₁ (a v)) (hecanMax (b v))
  have hWtop : iSup W = ⊤ := top_unique fun x _ => Opens.mem_iSup.mpr (hW x)
  letI : ∀ v, (eA v).IsLinear ℝ := fun v => complexToReal (eA v)
  letI : ∀ v, (eB v).IsLinear ℝ := fun v => complexToReal (eB v)
  let pairsA (v w : ι₁ × M) : F.obj.obj (op (W v ⊓ W w)) :=
    changeSection (eA v) (eA w) (W v ⊓ W w)
      (fun _ hx => hbaseA v ▸ hx.1) (fun _ hx => hbaseA w ▸ hx.2) (heA v) (heA w)
  let pairsB (v w : ι₁ × M) : F.obj.obj (op (W v ⊓ W w)) :=
    changeSection (eB v) (eB w) (W v ⊓ W w)
      (fun _ hx => hbaseB v ▸ hx.1) (fun _ hx => hbaseB w ▸ hx.2) (heB v) (heB w)
  let zA : CechCochain (X := TopCat.of M) W F.obj 1 :=
    cechCochainOfPairs (Y := TopCat.of M) (U := W) (P := F.obj) pairsA
  let zB : CechCochain (X := TopCat.of M) W F.obj 1 :=
    cechCochainOfPairs (Y := TopCat.of M) (U := W) (P := F.obj) pairsB
  let canPair (i j : M) : F.obj.obj (op (Ucan i ⊓ Ucan j)) :=
    changeSection (ecan i) (ecan j) (Ucan i ⊓ Ucan j)
      (fun _ hx => by simpa [Ucan, ecan] using hx.1)
      (fun _ hx => by simpa [Ucan, ecan] using hx.2) (hecanMax i) (hecanMax j)
  let canCocycle : CechCochain (X := TopCat.of M) Ucan F.obj 1 :=
    cechCochainOfPairs (Y := TopCat.of M) (U := Ucan) (P := F.obj) canPair
  have hcanTriangle (i j k : M) :
      F.obj.map (homOfLE (show Ucan i ⊓ Ucan j ⊓ Ucan k ≤ Ucan i ⊓ Ucan j from inf_le_left)).op
          (canPair i j) +
        F.obj.map (homOfLE (show Ucan i ⊓ Ucan j ⊓ Ucan k ≤ Ucan j ⊓ Ucan k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (canPair j k) =
        F.obj.map (homOfLE (show Ucan i ⊓ Ucan j ⊓ Ucan k ≤ Ucan i ⊓ Ucan k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (canPair i k) := by
    exact Units.ext (ContMDiffMap.ext fun x => hcomp (ecan i) (ecan j) (ecan k) x.1
      (by simpa [Ucan, ecan] using x.2.1.1)
      (by simpa [Ucan, ecan] using x.2.1.2)
      (by simpa [Ucan, ecan] using x.2.2))
  have htriangleA (v w t : ι₁ × M) :
      F.obj.map (homOfLE (show W v ⊓ W w ⊓ W t ≤ W v ⊓ W w from inf_le_left)).op (pairsA v w) +
      F.obj.map (homOfLE (show W v ⊓ W w ⊓ W t ≤ W w ⊓ W t from
        le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (pairsA w t) =
      F.obj.map (homOfLE (show W v ⊓ W w ⊓ W t ≤ W v ⊓ W t from
        le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (pairsA v t) := by
    simp only [cechPair_cechCochainOfPairs]
    exact Units.ext (ContMDiffMap.ext fun x => hcomp (eA v) (eA w) (eA t) x.1
      ((hbaseA v).symm ▸ x.2.1.1) ((hbaseA w).symm ▸ x.2.1.2) ((hbaseA t).symm ▸ x.2.2))
  have htriangleB (v w t : ι₁ × M) :
      F.obj.map (homOfLE (show W v ⊓ W w ⊓ W t ≤ W v ⊓ W w from inf_le_left)).op (pairsB v w) +
      F.obj.map (homOfLE (show W v ⊓ W w ⊓ W t ≤ W w ⊓ W t from
        le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (pairsB w t) =
      F.obj.map (homOfLE (show W v ⊓ W w ⊓ W t ≤ W v ⊓ W t from
        le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (pairsB v t) := by
    simp only [cechPair_cechCochainOfPairs]
    exact Units.ext (ContMDiffMap.ext fun x => hcomp (eB v) (eB w) (eB t) x.1
      ((hbaseB v).symm ▸ x.2.1.1) ((hbaseB w).symm ▸ x.2.1.2) ((hbaseB t).symm ▸ x.2.2))
  have hzA : cechD W F.obj 1 (-zA) = 0 := by
    apply cechD_neg_eq_zero_of_pairs
    exact htriangleA
  have hzB : cechD W F.obj 1 (-zB) = 0 := by
    apply cechD_neg_eq_zero_of_pairs
    exact htriangleB
  let hAB (v : ι₁ × M) : F.obj.obj (op (W v)) :=
    changeSection (eB v) (eA v) (W v)
      ((hbaseB v).symm ▸ Set.Subset.rfl) ((hbaseA v).symm ▸ Set.Subset.rfl)
      (heB v) (heA v)
  have hchangeAB (v w : ι₁ × M) :
      F.obj.map (homOfLE (show W v ⊓ W w ≤ W v from inf_le_left)).op (hAB v) +
        pairsA v w -
          F.obj.map (homOfLE (show W v ⊓ W w ≤ W w from inf_le_right)).op (hAB w) =
        pairsB v w := by
    refine Units.ext (ContMDiffMap.ext fun x => ?_)
    have hvA : x.1 ∈ (eA v).baseSet := (hbaseA v).symm ▸ x.2.1
    have hvB : x.1 ∈ (eB v).baseSet := (hbaseB v).symm ▸ x.2.1
    have hwA : x.1 ∈ (eA w).baseSet := (hbaseA w).symm ▸ x.2.2
    have hwB : x.1 ∈ (eB w).baseSet := (hbaseB w).symm ▸ x.2.2
    exact congrArg (fun y : ℂ => y * (eA w).coordChangeL ℂ (eB w) x.1 1)
      (hcomp (eB v) (eA v) (eA w) x.1 hvB hvA hwA) |>.trans
        (hcomp (eB v) (eA w) (eB w) x.1 hvB hwA hwB)
  have hclassAB : TopCat.Sheaf.cechToH (X := TopCat.of M) (U := W) hWtop F (-zA) hzA =
      TopCat.Sheaf.cechToH (X := TopCat.of M) (U := W) hWtop F (-zB) hzB :=
    cechClassEqOfGauge W hW F pairsA pairsB hAB hchangeAB hzA hzB
  let hUcanTop : iSup Ucan = ⊤ := top_unique fun x _ => Opens.mem_iSup.mpr (hUcan x)
  let c₁W : CechCochain (X := TopCat.of M) W F.obj 1 :=
    cechRefine U₁ ha F.obj 1 cocycle₁
  let ccanW : CechCochain (X := TopCat.of M) W F.obj 1 :=
    cechRefine Ucan hb F.obj 1 canCocycle
  have hcanCycle : cechD Ucan F.obj 1 (-canCocycle) = 0 := by
    apply cechD_neg_eq_zero_of_pairs
    exact hcanTriangle
  have hcycle₁W : cechD W F.obj 1 (-c₁W) = 0 := by
    calc
      cechD W F.obj 1 (-c₁W) =
          cechD W F.obj 1 (cechRefine U₁ ha F.obj 1 (-cocycle₁)) := by
            congr 1
      _ = cechRefine U₁ ha F.obj 2 (cechD U₁ F.obj 1 (-cocycle₁)) :=
        cechD_cechRefine U₁ ha F.obj 1 (-cocycle₁)
      _ = 0 := by rw [hcycle₁, map_zero]
  have hcycleCanW : cechD W F.obj 1 (-ccanW) = 0 := by
    calc
      cechD W F.obj 1 (-ccanW) =
          cechD W F.obj 1 (cechRefine Ucan hb F.obj 1 (-canCocycle)) := by
            congr 1
      _ = cechRefine Ucan hb F.obj 2 (cechD Ucan F.obj 1 (-canCocycle)) :=
        cechD_cechRefine Ucan hb F.obj 1 (-canCocycle)
      _ = 0 := by rw [hcanCycle, map_zero]
  have hpairRefA (v w : ι₁ × M) :
      cechPair c₁W v w =
        F.obj.map (homOfLE (show W v ⊓ W w ≤ U₁ (a v) ⊓ U₁ (a w) from
          le_inf ((inf_le_left : W v ⊓ W w ≤ W v).trans (ha v))
            ((inf_le_right : W v ⊓ W w ≤ W w).trans (ha w)))).op
          (cechPair cocycle₁ (a v) (a w)) :=
    cechPair_cechRefine U₁ W a ha F.obj cocycle₁ v w
  have hpairA (v w : ι₁ × M) : cechPair c₁W v w = pairsA v w := by
    rw [hpairRefA]
    apply Additive.toMul.injective
    let h : W v ⊓ W w ≤ U₁ (a v) ⊓ U₁ (a w) :=
      le_inf ((inf_le_left : W v ⊓ W w ≤ W v).trans (ha v))
        ((inf_le_right : W v ⊓ W w ≤ W w).trans (ha w))
    have hmap : (F.obj.map (homOfLE h).op).hom (cechPair cocycle₁ (a v) (a w)) =
        Additive.ofMul (Units.map ((S.obj.map (homOfLE h).op).hom.toMonoidHom)
          (Additive.toMul (cechPair cocycle₁ (a v) (a w)))) := by
      exact CategoryTheory.Sheaf.additiveUnitsFunctor_obj_map_apply
        (Opens.grothendieckTopology (TopCat.of M)) S (homOfLE h).op
        (cechPair cocycle₁ (a v) (a w))
    change Additive.toMul ((F.obj.map (homOfLE h).op).hom
      (cechPair cocycle₁ (a v) (a w))) = Additive.toMul (pairsA v w)
    rw [hmap]
    change Units.map ((S.obj.map (homOfLE h).op).hom.toMonoidHom)
      (Additive.toMul (cechPair cocycle₁ (a v) (a w))) = Additive.toMul (pairsA v w)
    apply Units.ext
    apply Subtype.ext
    funext x
    rw [Units.coe_map]
    change ((S.obj.map (homOfLE h).op).hom
        ((Additive.toMul (cechPair cocycle₁ (a v) (a w))).val)).val x =
      ((Additive.toMul (pairsA v w)).val).val x
    have hv' : x.1 ∈ (eA v).baseSet := (hbaseA v).symm ▸ x.2.1
    have hw' : x.1 ∈ (eA w).baseSet := (hbaseA w).symm ▸ x.2.2
    have hv : x.1 ∈ (e₁ (a v)).baseSet := (_hbase₁ (a v)).symm ▸ ha v x.2.1
    have hw : x.1 ∈ (e₁ (a w)).baseSet := (_hbase₁ (a w)).symm ▸ ha w x.2.2
    have hcoord : (e₁ (a v)).coordChangeL ℂ (e₁ (a w)) x.1 =
        (eA v).coordChangeL ℂ (eA w) x.1 := by
      ext z
      rw [(e₁ (a v)).coordChangeL_apply' (e₁ (a w)) ⟨hv, hw⟩ z,
        (eA v).coordChangeL_apply' (eA w) ⟨hv', hw'⟩ z]
      rfl
    calc
      ((S.obj.map (homOfLE h).op).hom
          ((Additive.toMul (cechPair cocycle₁ (a v) (a w))).val)).val x =
        ((Additive.toMul (cechPair cocycle₁ (a v) (a w))).val).val (Opens.inclusion h x) := by rfl
      _ = (Trivialization.coordChangeL ℂ (e₁ (a v)) (e₁ (a w))
          (Opens.inclusion h x).1) 1 := _hcocycle₁_val (a v) (a w) (Opens.inclusion h x)
      _ = (Trivialization.coordChangeL ℂ (e₁ (a v)) (e₁ (a w)) x.1) 1 := by rfl
      _ = (Trivialization.coordChangeL ℂ (eA v) (eA w) x.1) 1 := by rw [hcoord]
      _ = ((Additive.toMul (pairsA v w)).val).val x := by rfl
  have hcanPairVal (i j : M) (y : ↥(Ucan i ⊓ Ucan j)) :
      ((Additive.toMul (canPair i j)).val).val y =
        (Trivialization.coordChangeL ℂ (ecan i) (ecan j) y.1) 1 := by
    dsimp [canPair, changeSection, scalar]
    rfl
  have hpairRefB (v w : ι₁ × M) :
      cechPair ccanW v w =
        F.obj.map (homOfLE (show W v ⊓ W w ≤ Ucan (b v) ⊓ Ucan (b w) from
          le_inf ((inf_le_left : W v ⊓ W w ≤ W v).trans (hb v))
            ((inf_le_right : W v ⊓ W w ≤ W w).trans (hb w)))).op
          (cechPair canCocycle (b v) (b w)) :=
    cechPair_cechRefine Ucan W b hb F.obj canCocycle v w
  have hpairB (v w : ι₁ × M) : cechPair ccanW v w = pairsB v w := by
    rw [hpairRefB]
    apply Additive.toMul.injective
    let h : W v ⊓ W w ≤ Ucan (b v) ⊓ Ucan (b w) :=
      le_inf ((inf_le_left : W v ⊓ W w ≤ W v).trans (hb v))
        ((inf_le_right : W v ⊓ W w ≤ W w).trans (hb w))
    have hmap : (F.obj.map (homOfLE h).op).hom (cechPair canCocycle (b v) (b w)) =
        Additive.ofMul (Units.map ((S.obj.map (homOfLE h).op).hom.toMonoidHom)
          (Additive.toMul (cechPair canCocycle (b v) (b w)))) := by
      exact CategoryTheory.Sheaf.additiveUnitsFunctor_obj_map_apply
        (Opens.grothendieckTopology (TopCat.of M)) S (homOfLE h).op
        (cechPair canCocycle (b v) (b w))
    change Additive.toMul ((F.obj.map (homOfLE h).op).hom
      (cechPair canCocycle (b v) (b w))) = Additive.toMul (pairsB v w)
    rw [hmap]
    change Units.map ((S.obj.map (homOfLE h).op).hom.toMonoidHom)
      (Additive.toMul (cechPair canCocycle (b v) (b w))) = Additive.toMul (pairsB v w)
    apply Units.ext
    apply Subtype.ext
    funext x
    rw [Units.coe_map]
    change ((S.obj.map (homOfLE h).op).hom
        ((Additive.toMul (cechPair canCocycle (b v) (b w))).val)).val x =
      ((Additive.toMul (pairsB v w)).val).val x
    have hv' : x.1 ∈ (eB v).baseSet := (hbaseB v).symm ▸ x.2.1
    have hw' : x.1 ∈ (eB w).baseSet := (hbaseB w).symm ▸ x.2.2
    have hv : x.1 ∈ (ecan (b v)).baseSet := by simpa [Ucan, ecan] using hb v x.2.1
    have hw : x.1 ∈ (ecan (b w)).baseSet := by simpa [Ucan, ecan] using hb w x.2.2
    have hcoord : (ecan (b v)).coordChangeL ℂ (ecan (b w)) x.1 =
        (eB v).coordChangeL ℂ (eB w) x.1 := by
      ext z
      rw [(ecan (b v)).coordChangeL_apply' (ecan (b w)) ⟨hv, hw⟩ z,
        (eB v).coordChangeL_apply' (eB w) ⟨hv', hw'⟩ z]
      rfl
    calc
      ((S.obj.map (homOfLE h).op).hom
          ((Additive.toMul (cechPair canCocycle (b v) (b w))).val)).val x =
        ((Additive.toMul (cechPair canCocycle (b v) (b w))).val).val (Opens.inclusion h x) := by rfl
      _ = (Trivialization.coordChangeL ℂ (ecan (b v)) (ecan (b w))
          (Opens.inclusion h x).1) 1 := by
        simpa only [canCocycle, cechPair_cechCochainOfPairs] using
          hcanPairVal (b v) (b w) (Opens.inclusion h x)
      _ = (Trivialization.coordChangeL ℂ (ecan (b v)) (ecan (b w)) x.1) 1 := by rfl
      _ = (Trivialization.coordChangeL ℂ (eB v) (eB w) x.1) 1 := by rw [hcoord]
      _ = ((Additive.toMul (pairsB v w)).val).val x := by rfl
  have hcochain₁W : c₁W = zA := by
    rw [cechCochain_eq_cechCochainOfPairs W F.obj c₁W]
    change cechCochainOfPairs (fun v w => cechPair c₁W v w) =
      cechCochainOfPairs pairsA
    congr 1
    funext v w
    exact hpairA v w
  have hcochainCanW : ccanW = zB := by
    rw [cechCochain_eq_cechCochainOfPairs W F.obj ccanW]
    change cechCochainOfPairs (fun v w => cechPair ccanW v w) =
      cechCochainOfPairs pairsB
    congr 1
    funext v w
    exact hpairB v w
  let hU₁cover : iSup U₁ = ⊤ :=
    top_unique fun x _ => Opens.mem_iSup.mpr (hU₁ x)
  let hWcover : iSup W = ⊤ :=
    top_unique fun x _ => Opens.mem_iSup.mpr (hW x)
  have hneg₁W : -c₁W = cechRefine U₁ ha F.obj 1 (-cocycle₁) := by
    dsimp [c₁W]
    rw [map_neg]
  have hnegCanW : -ccanW = cechRefine Ucan hb F.obj 1 (-canCocycle) := by
    dsimp [ccanW]
    rw [map_neg]
  have hcycle₁Wref :
      cechD W F.obj 1 (cechRefine U₁ ha F.obj 1 (-cocycle₁)) = 0 := by
    rw [← hneg₁W, hcycle₁W]
  have hcycleCanWref :
      cechD W F.obj 1 (cechRefine Ucan hb F.obj 1 (-canCocycle)) = 0 := by
    rw [← hnegCanW, hcycleCanW]
  have hclassRefine₁ :
      TopCat.Sheaf.cechToH hWcover F (-c₁W) hcycle₁W =
        TopCat.Sheaf.cechToH hU₁cover F (-cocycle₁) hcycle₁ := by
    calc
      _ = TopCat.Sheaf.cechToH hWcover F
          (cechRefine U₁ ha F.obj 1 (-cocycle₁)) hcycle₁Wref :=
        TopCat.Sheaf.cechToH_congr hWcover F hneg₁W hcycle₁W hcycle₁Wref
      _ = _ := TopCat.Sheaf.cechToH_cechRefine hU₁cover hWcover ha F hcycle₁
  have hclassRefineCan :
      TopCat.Sheaf.cechToH hWcover F (-ccanW) hcycleCanW =
        TopCat.Sheaf.cechToH hUcanTop F (-canCocycle) hcanCycle := by
    calc
      _ = TopCat.Sheaf.cechToH hWcover F
          (cechRefine Ucan hb F.obj 1 (-canCocycle)) hcycleCanWref :=
        TopCat.Sheaf.cechToH_congr hWcover F hnegCanW hcycleCanW hcycleCanWref
      _ = _ := TopCat.Sheaf.cechToH_cechRefine hUcanTop hWcover hb F hcanCycle
  have hclassCochain₁W :
      TopCat.Sheaf.cechToH hWcover F (-c₁W) hcycle₁W =
        TopCat.Sheaf.cechToH hWcover F (-zA) hzA := by
    exact TopCat.Sheaf.cechToH_congr hWcover F (by rw [hcochain₁W]) hcycle₁W hzA
  have hclassCochainCanW :
      TopCat.Sheaf.cechToH hWcover F (-ccanW) hcycleCanW =
        TopCat.Sheaf.cechToH hWcover F (-zB) hzB := by
    exact TopCat.Sheaf.cechToH_congr hWcover F (by rw [hcochainCanW]) hcycleCanW hzB
  change TopCat.Sheaf.cechToH hU₁cover F (-cocycle₁) hcycle₁ =
    TopCat.Sheaf.cechToH hUcanTop F (-canCocycle) hcanCycle
  calc
    _ = TopCat.Sheaf.cechToH hWcover F (-c₁W) hcycle₁W := hclassRefine₁.symm
    _ = TopCat.Sheaf.cechToH hWcover F (-zA) hzA := hclassCochain₁W
    _ = TopCat.Sheaf.cechToH hWcover F (-zB) hzB := hclassAB
    _ = TopCat.Sheaf.cechToH hWcover F (-ccanW) hcycleCanW := hclassCochainCanW.symm
    _ = TopCat.Sheaf.cechToH hUcanTop F (-canCocycle) hcanCycle := hclassRefineCan

/-- For a smooth complex line bundle `E` over a `d`-dimensional smooth real manifold `M`, given any
two open covers of `M` equipped with complex-linear trivializations whose base sets are the cover
opens and which are compatible with the maximal smooth vector-bundle atlas, let `g_ij` be the Čech
1-cochain with values in `A_M^*` given on each overlap by the complex-linear coordinate change from
trivialization `i` to `j` evaluated at `1` and satisfying `g_ij g_jk = g_ik` on triple overlaps.
Then the images under the degree-one Čech comparison of the inverse cocycles `(g_ij⁻¹)` (viewed in
the additive sheaf of units) agree in `H¹(M, A_M^*)` and equal
`smoothLineBundleTransitionClass 𝓘(ℝ, Fin d → ℝ) M ℂ E hline`. -/
@[blueprint "def.concept.smooth_exponential_sequence_and_transition_class.child4"]
theorem smoothLineBundleTransitionClass_independent_of_trivializations
    (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin d → ℝ)]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1)
    (ι₁ ι₂ : Type) (U₁ : ι₁ → Opens M) (hU₁ : ∀ x : M, ∃ i, x ∈ U₁ i)
    (e₁ : ι₁ → Trivialization ℂ (Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ E → M))
    [∀ i : ι₁, (e₁ i).IsLinear ℂ]
    (he₁_smooth : ∀ i : ι₁,
      (e₁ i).toOpenPartialHomeomorph ∈
        (contMDiffFiberwiseLinear M ℂ 𝓘(ℝ, Fin d → ℝ) ∞).maximalAtlas
          (TotalSpace ℂ E))
    (_hbase₁ : ∀ i : ι₁, (e₁ i).baseSet = (U₁ i : Set M))
    (cocycle₁ : TopCat.Presheaf.CechCochain (X := TopCat.of M) U₁
        ((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of M))).obj
          (smoothSheafCommRing (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ)).obj 1)
    (_hcocycle₁_val : ∀ (i j : ι₁) (x : ↥(U₁ i ⊓ U₁ j)),
      (((Additive.toMul (cechPair cocycle₁ i j)).val).1 x : ℂ) =
        (e₁ i).coordChangeL ℂ (e₁ j) x.1 1)
    (hcocycle₁ : ∀ i j k : ι₁,
      ((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ)).obj.map
        (homOfLE (show U₁ i ⊓ U₁ j ⊓ U₁ k ≤ U₁ i ⊓ U₁ j from inf_le_left)).op (cechPair cocycle₁ i j) +
      ((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ)).obj.map
        (homOfLE (show U₁ i ⊓ U₁ j ⊓ U₁ k ≤ U₁ j ⊓ U₁ k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair cocycle₁ j k) =
      ((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ)).obj.map
        (homOfLE (show U₁ i ⊓ U₁ j ⊓ U₁ k ≤ U₁ i ⊓ U₁ k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair cocycle₁ i k))
    (U₂ : ι₂ → Opens M) (hU₂ : ∀ x : M, ∃ i, x ∈ U₂ i)
    (e₂ : ι₂ → Trivialization ℂ (Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ E → M))
    [∀ i : ι₂, (e₂ i).IsLinear ℂ]
    (he₂_smooth : ∀ i : ι₂,
      (e₂ i).toOpenPartialHomeomorph ∈
        (contMDiffFiberwiseLinear M ℂ 𝓘(ℝ, Fin d → ℝ) ∞).maximalAtlas
          (TotalSpace ℂ E))
    (_hbase₂ : ∀ i : ι₂, (e₂ i).baseSet = (U₂ i : Set M))
    (cocycle₂ : TopCat.Presheaf.CechCochain (X := TopCat.of M) U₂
        ((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of M))).obj
          (smoothSheafCommRing (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ)).obj 1)
    (_hcocycle₂_val : ∀ (i j : ι₂) (x : ↥(U₂ i ⊓ U₂ j)),
      (((Additive.toMul (cechPair cocycle₂ i j)).val).1 x : ℂ) =
        (e₂ i).coordChangeL ℂ (e₂ j) x.1 1)
    (hcocycle₂ : ∀ i j k : ι₂,
      ((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ)).obj.map
        (homOfLE (show U₂ i ⊓ U₂ j ⊓ U₂ k ≤ U₂ i ⊓ U₂ j from inf_le_left)).op (cechPair cocycle₂ i j) +
      ((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ)).obj.map
        (homOfLE (show U₂ i ⊓ U₂ j ⊓ U₂ k ≤ U₂ j ⊓ U₂ k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair cocycle₂ j k) =
      ((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ)).obj.map
        (homOfLE (show U₂ i ⊓ U₂ j ⊓ U₂ k ≤ U₂ i ⊓ U₂ k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair cocycle₂ i k)) :
    let F := (CategoryTheory.Sheaf.additiveUnitsFunctor
      (Opens.grothendieckTopology (TopCat.of M))).obj
      (smoothSheafCommRing (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ)
    TopCat.Sheaf.cechToH (X := TopCat.of M) (U := U₁) (top_unique fun x _ => Opens.mem_iSup.mpr (hU₁ x)) F (-cocycle₁)
      (cechD_neg_eq_zero_of_pairs (Y := TopCat.of M) U₁ F.obj cocycle₁ hcocycle₁) =
      TopCat.Sheaf.cechToH (X := TopCat.of M) (U := U₂) (top_unique fun x _ => Opens.mem_iSup.mpr (hU₂ x)) F (-cocycle₂)
        (cechD_neg_eq_zero_of_pairs (Y := TopCat.of M) U₂ F.obj cocycle₂ hcocycle₂) ∧
    TopCat.Sheaf.cechToH (X := TopCat.of M) (U := U₁) (top_unique fun x _ => Opens.mem_iSup.mpr (hU₁ x)) F (-cocycle₁)
      (cechD_neg_eq_zero_of_pairs (Y := TopCat.of M) U₁ F.obj cocycle₁ hcocycle₁) =
      smoothLineBundleTransitionClass 𝓘(ℝ, Fin d → ℝ) M ℂ E hline := by
  let V : ι₁ × ι₂ → Opens M := fun p => U₁ p.1 ⊓ U₂ p.2
  have hV : ∀ x : M, ∃ v, x ∈ V v := by
    intro x
    obtain ⟨i, hi⟩ := hU₁ x
    obtain ⟨j, hj⟩ := hU₂ x
    exact ⟨(i, j), ⟨hi, hj⟩⟩
  let p : ι₁ × ι₂ → ι₁ := fun v => v.1
  let q : ι₁ × ι₂ → ι₂ := fun v => v.2
  have hp : ∀ v, V v ≤ U₁ (p v) := fun _ => inf_le_left
  have hq : ∀ v, V v ≤ U₂ (q v) := fun _ => inf_le_right
  let G := contMDiffFiberwiseLinear M ℂ 𝓘(ℝ, Fin d → ℝ) ∞
  have hrestrMax (e : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ E → M))
      [e.IsLinear ℂ]
      (s : Opens M) (he : e.toOpenPartialHomeomorph ∈ G.maximalAtlas (TotalSpace ℂ E)) :
      (e.restrOpen (s : Set M) s.2).toOpenPartialHomeomorph ∈ G.maximalAtlas (TotalSpace ℂ E) := by
    letI : e.IsLinear ℝ := {
      linear := fun b hb => by
        refine ⟨?_, ?_⟩
        · intro x y
          exact (Trivialization.IsLinear.linear (e := e) (R := ℂ) b hb).map_add x y
        · intro r x
          rw [← IsScalarTower.algebraMap_smul (R := ℝ) (A := ℂ) (M := E b) r x,
            ← IsScalarTower.algebraMap_smul (R := ℝ) (A := ℂ) (M := ℂ) r ((e ⟨b, x⟩).2)]
          exact (Trivialization.IsLinear.linear (e := e) (R := ℂ) b hb).map_smul
            (algebraMap ℝ ℂ r) x
    }
    letI : (e.restrOpen (s : Set M) s.2).IsLinear ℂ := {
      linear := fun b hb => by
        change IsLinearMap ℂ (fun v : E b => (e ⟨b, v⟩).2)
        exact Trivialization.IsLinear.linear (e := e) (R := ℂ) b hb.1
    }
    letI : (e.restrOpen (s : Set M) s.2).IsLinear ℝ := {
      linear := fun b hb => by
        change IsLinearMap ℝ (fun v : E b => (e ⟨b, v⟩).2)
        exact Trivialization.IsLinear.linear (e := e) (R := ℝ) b hb.1
    }
    apply (Bundle.Trivialization.mem_maximalAtlas_contMDiffFiberwiseLinear_iff
      (𝓘(ℝ, Fin d → ℝ)) ∞ (e.restrOpen (s : Set M) s.2)).2
    intro e' he'
    letI : MemTrivializationAtlas e' := he'
    have he'max := Bundle.Trivialization.mem_maximalAtlas_of_memTrivializationAtlas
      (𝓘(ℝ, Fin d → ℝ)) ∞ e'
    have hforward := Bundle.Trivialization.contMDiffOn_coordChangeL_of_mem_maximalAtlas he he'max
    have hbackward := Bundle.Trivialization.contMDiffOn_coordChangeL_of_mem_maximalAtlas he'max he
    have hsub : ((e.baseSet ∩ (s : Set M)) ∩ e'.baseSet) ⊆ e.baseSet ∩ e'.baseSet :=
      fun _ hx => ⟨hx.1.1, hx.2⟩
    have hsubback : ((e.baseSet ∩ (s : Set M)) ∩ e'.baseSet) ⊆ e'.baseSet ∩ e.baseSet :=
      fun _ hx => ⟨hx.2, hx.1.1⟩
    have hforward_eq : ∀ x ∈ (e.baseSet ∩ (s : Set M)) ∩ e'.baseSet,
        (e.restrOpen (s : Set M) s.2).coordChangeL ℝ e' x = e.coordChangeL ℝ e' x := by
      intro x hx
      ext z
      rw [(e.restrOpen (s : Set M) s.2).coordChangeL_apply' e' ⟨hx.1, hx.2⟩,
        e.coordChangeL_apply' e' ⟨hx.1.1, hx.2⟩]
      rfl
    have hbackward_eq : ∀ x ∈ (e.baseSet ∩ (s : Set M)) ∩ e'.baseSet,
        e'.coordChangeL ℝ (e.restrOpen (s : Set M) s.2) x = e'.coordChangeL ℝ e x := by
      intro x hx
      ext z
      rw [e'.coordChangeL_apply' (e.restrOpen (s : Set M) s.2) ⟨hx.2, hx.1⟩,
        e'.coordChangeL_apply' e ⟨hx.2, hx.1.1⟩]
      rfl
    exact ⟨(hforward.mono hsub).congr (fun x hx =>
        congrArg (fun f : ℂ ≃L[ℝ] ℂ => (f : ℂ →L[ℝ] ℂ)) (hforward_eq x hx)),
      (hbackward.mono hsubback).congr (fun x hx =>
        congrArg (fun f : ℂ ≃L[ℝ] ℂ => (f : ℂ →L[ℝ] ℂ)) (hbackward_eq x hx))⟩
  let e₁' : ι₁ × ι₂ → Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ E → M) :=
    fun v => (e₁ (p v)).restrOpen (U₂ (q v) : Set M) (U₂ (q v)).2
  let e₂' : ι₁ × ι₂ → Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ E → M) :=
    fun v => (e₂ (q v)).restrOpen (U₁ (p v) : Set M) (U₁ (p v)).2
  letI : ∀ v, (e₁' v).IsLinear ℂ := fun v => {
    linear := fun x hx => by
      change IsLinearMap ℂ (fun z : E x => ((e₁ (p v)) ⟨x, z⟩).2)
      exact Trivialization.IsLinear.linear (e := e₁ (p v)) (R := ℂ) x hx.1
  }
  letI : ∀ v, (e₂' v).IsLinear ℂ := fun v => {
    linear := fun x hx => by
      change IsLinearMap ℂ (fun z : E x => ((e₂ (q v)) ⟨x, z⟩).2)
      exact Trivialization.IsLinear.linear (e := e₂ (q v)) (R := ℂ) x hx.1
  }
  have hbase₁' (v : ι₁ × ι₂) : (e₁' v).baseSet = (V v : Set M) := by
    simp [e₁', V, p, q, _hbase₁, Bundle.Trivialization.restrOpen]
  have hbase₂' (v : ι₁ × ι₂) : (e₂' v).baseSet = (V v : Set M) := by
    simp [e₂', V, p, q, _hbase₂, Bundle.Trivialization.restrOpen, Set.inter_comm]
  have he₁' (v : ι₁ × ι₂) : (e₁' v).toOpenPartialHomeomorph ∈ G.maximalAtlas (TotalSpace ℂ E) :=
    hrestrMax (e₁ (p v)) (U₂ (q v)) (he₁_smooth (p v))
  have he₂' (v : ι₁ × ι₂) : (e₂' v).toOpenPartialHomeomorph ∈ G.maximalAtlas (TotalSpace ℂ E) :=
    hrestrMax (e₂ (q v)) (U₁ (p v)) (he₂_smooth (q v))
  let S := smoothSheafCommRing 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) M ℂ
  let F := (CategoryTheory.Sheaf.additiveUnitsFunctor
    (Opens.grothendieckTopology (TopCat.of M))).obj S
  let T := Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ E → M)
  have complexToReal (a : T) [a.IsLinear ℂ] : a.IsLinear ℝ := {
    linear := fun x hx => by
      refine ⟨?_, ?_⟩
      · intro v w
        exact (Trivialization.IsLinear.linear (e := a) (R := ℂ) x hx).map_add v w
      · intro r v
        rw [← IsScalarTower.algebraMap_smul (R := ℝ) (A := ℂ) (M := E x) r v,
          ← IsScalarTower.algebraMap_smul (R := ℝ) (A := ℂ) (M := ℂ) r ((a ⟨x, v⟩).2)]
        exact (Trivialization.IsLinear.linear (e := a) (R := ℂ) x hx).map_smul
          (algebraMap ℝ ℂ r) v
  }
  letI : ∀ v, (e₁' v).IsLinear ℝ := fun v => complexToReal (e₁' v)
  letI : ∀ v, (e₂' v).IsLinear ℝ := fun v => complexToReal (e₂' v)
  have hcomp (a b c : T) [a.IsLinear ℂ] [b.IsLinear ℂ] [c.IsLinear ℂ]
      (x : M) (ha : x ∈ a.baseSet) (hb : x ∈ b.baseSet) (hc : x ∈ c.baseSet) :
      a.coordChangeL ℂ b x 1 * b.coordChangeL ℂ c x 1 = a.coordChangeL ℂ c x 1 := by
    rw [← smul_eq_mul, ← (b.coordChangeL ℂ c x).map_smul, smul_eq_mul, mul_one]
    rw [a.coordChangeL_apply b ⟨ha, hb⟩,
      b.coordChangeL_apply c ⟨hb, hc⟩,
      a.coordChangeL_apply c ⟨ha, hc⟩, b.symm_apply_apply_mk hb]
  have hself (a : T) [a.IsLinear ℂ] (x : M) (ha : x ∈ a.baseSet) :
      a.coordChangeL ℂ a x 1 = 1 := by
    rw [a.coordChangeL_apply a ⟨ha, ha⟩, a.apply_mk_symm ha]
  let scalar (a b : T) [a.IsLinear ℂ] [b.IsLinear ℂ]
      (W : Opens M) (ha : (W : Set M) ⊆ a.baseSet) (hb : (W : Set M) ⊆ b.baseSet)
      (haMax : a.toOpenPartialHomeomorph ∈ G.maximalAtlas (TotalSpace ℂ E))
      (hbMax : b.toOpenPartialHomeomorph ∈ G.maximalAtlas (TotalSpace ℂ E)) :
      C^∞⟮𝓘(ℝ, Fin d → ℝ), W; 𝓘(ℝ, ℂ), ℂ⟯ := by
    refine ⟨fun x => a.coordChangeL ℂ b x.1 1, ?_⟩
    have hcoord := Bundle.Trivialization.contMDiffOn_coordChangeL_of_mem_maximalAtlas haMax hbMax
    have hR : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) ∞
        (fun x : W => a.coordChangeL ℝ b x.1 (1 : ℂ)) := by
      exact (hcoord.comp_contMDiff contMDiff_subtype_val
        (fun x => ⟨ha x.2, hb x.2⟩)).clm_apply contMDiff_const
    refine hR.congr fun x => ?_
    rw [a.coordChangeL_apply' (R := ℂ) b ⟨ha x.2, hb x.2⟩,
      a.coordChangeL_apply' (R := ℝ) b ⟨ha x.2, hb x.2⟩]
  let changeSection (a b : T) [a.IsLinear ℂ] [b.IsLinear ℂ]
      (W : Opens M) (ha : (W : Set M) ⊆ a.baseSet) (hb : (W : Set M) ⊆ b.baseSet)
      (haMax : a.toOpenPartialHomeomorph ∈ G.maximalAtlas (TotalSpace ℂ E))
      (hbMax : b.toOpenPartialHomeomorph ∈ G.maximalAtlas (TotalSpace ℂ E)) : F.obj.obj (op W) :=
    Additive.ofMul
      { val := scalar a b W ha hb haMax hbMax
        inv := scalar b a W hb ha hbMax haMax
        val_inv := ContMDiffMap.ext fun x => by
          dsimp [scalar]
          change a.coordChangeL ℂ b x.1 1 * b.coordChangeL ℂ a x.1 1 = 1
          exact (hcomp a b a x.1 (ha x.2) (hb x.2) (ha x.2)).trans (hself a x.1 (ha x.2))
        inv_val := ContMDiffMap.ext fun x => by
          dsimp [scalar]
          change b.coordChangeL ℂ a x.1 1 * a.coordChangeL ℂ b x.1 1 = 1
          exact (hcomp b a b x.1 (hb x.2) (ha x.2) (hb x.2)).trans (hself b x.1 (hb x.2)) }
  let pairs₁ (v w : ι₁ × ι₂) : F.obj.obj (op (V v ⊓ V w)) :=
    changeSection (e₁' v) (e₁' w) (V v ⊓ V w)
      (fun _ hx => hbase₁' v ▸ hx.1) (fun _ hx => hbase₁' w ▸ hx.2) (he₁' v) (he₁' w)
  let pairs₂ (v w : ι₁ × ι₂) : F.obj.obj (op (V v ⊓ V w)) :=
    changeSection (e₂' v) (e₂' w) (V v ⊓ V w)
      (fun _ hx => hbase₂' v ▸ hx.1) (fun _ hx => hbase₂' w ▸ hx.2) (he₂' v) (he₂' w)
  let z₁ := cechCochainOfPairs (U := V) (P := F.obj) pairs₁
  let z₂ := cechCochainOfPairs (U := V) (P := F.obj) pairs₂
  have htriangle₁ (v w t : ι₁ × ι₂) :
      F.obj.map (homOfLE (show V v ⊓ V w ⊓ V t ≤ V v ⊓ V w from inf_le_left)).op (pairs₁ v w) +
        F.obj.map (homOfLE (show V v ⊓ V w ⊓ V t ≤ V w ⊓ V t from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (pairs₁ w t) =
      F.obj.map (homOfLE (show V v ⊓ V w ⊓ V t ≤ V v ⊓ V t from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (pairs₁ v t) := by
    simp only [cechPair_cechCochainOfPairs]
    exact Units.ext (ContMDiffMap.ext fun x => hcomp (e₁' v) (e₁' w) (e₁' t) x.1
      ((hbase₁' v).symm ▸ x.2.1.1) ((hbase₁' w).symm ▸ x.2.1.2) ((hbase₁' t).symm ▸ x.2.2))
  have htriangle₂ (v w t : ι₁ × ι₂) :
      F.obj.map (homOfLE (show V v ⊓ V w ⊓ V t ≤ V v ⊓ V w from inf_le_left)).op (pairs₂ v w) +
        F.obj.map (homOfLE (show V v ⊓ V w ⊓ V t ≤ V w ⊓ V t from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (pairs₂ w t) =
      F.obj.map (homOfLE (show V v ⊓ V w ⊓ V t ≤ V v ⊓ V t from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (pairs₂ v t) := by
    simp only [cechPair_cechCochainOfPairs]
    exact Units.ext (ContMDiffMap.ext fun x => hcomp (e₂' v) (e₂' w) (e₂' t) x.1
      ((hbase₂' v).symm ▸ x.2.1.1) ((hbase₂' w).symm ▸ x.2.1.2) ((hbase₂' t).symm ▸ x.2.2))
  have hz₁ : cechD V F.obj 1 (-z₁) = 0 := by
    apply cechD_neg_eq_zero_of_pairs
    exact htriangle₁
  have hz₂ : cechD V F.obj 1 (-z₂) = 0 := by
    apply cechD_neg_eq_zero_of_pairs
    exact htriangle₂
  let h (v : ι₁ × ι₂) : F.obj.obj (op (V v)) :=
    changeSection (e₂' v) (e₁' v) (V v)
      ((hbase₂' v).symm ▸ Set.Subset.rfl) ((hbase₁' v).symm ▸ Set.Subset.rfl)
      (he₂' v) (he₁' v)
  have hchange (v w : ι₁ × ι₂) :
      F.obj.map (homOfLE (show V v ⊓ V w ≤ V v from inf_le_left)).op (h v) +
        pairs₁ v w -
          F.obj.map (homOfLE (show V v ⊓ V w ≤ V w from inf_le_right)).op (h w) = pairs₂ v w := by
    refine Units.ext (ContMDiffMap.ext fun x => ?_)
    have hv₁ : x.1 ∈ (e₁' v).baseSet := (hbase₁' v).symm ▸ x.2.1
    have hv₂ : x.1 ∈ (e₂' v).baseSet := (hbase₂' v).symm ▸ x.2.1
    have hw₁ : x.1 ∈ (e₁' w).baseSet := (hbase₁' w).symm ▸ x.2.2
    have hw₂ : x.1 ∈ (e₂' w).baseSet := (hbase₂' w).symm ▸ x.2.2
    exact congrArg (fun y : ℂ => y * (e₁' w).coordChangeL ℂ (e₂' w) x.1 1)
      (hcomp (e₂' v) (e₁' v) (e₁' w) x.1 hv₂ hv₁ hw₁) |>.trans
        (hcomp (e₂' v) (e₁' w) (e₂' w) x.1 hv₂ hw₁ hw₂)
  have hclass₁₂ : TopCat.Sheaf.cechToH (X := TopCat.of M) (U := V)
      (top_unique fun x _ => Opens.mem_iSup.mpr (hV x)) F (-z₁) hz₁ =
      TopCat.Sheaf.cechToH (X := TopCat.of M) (U := V)
      (top_unique fun x _ => Opens.mem_iSup.mpr (hV x)) F (-z₂) hz₂ :=
    cechClassEqOfGauge V hV F pairs₁ pairs₂ h hchange hz₁ hz₂
  let c₁r := cechRefine U₁ hp F.obj 1 cocycle₁
  let c₂r := cechRefine U₂ hq F.obj 1 cocycle₂
  have hcycle₁ := cechD_neg_eq_zero_of_pairs (Y := TopCat.of M) U₁ F.obj cocycle₁ hcocycle₁
  have hcycle₂ := cechD_neg_eq_zero_of_pairs (Y := TopCat.of M) U₂ F.obj cocycle₂ hcocycle₂
  have hcycle₁r : cechD V F.obj 1 (-c₁r) = 0 := by
    calc
      cechD V F.obj 1 (-c₁r) =
          cechD V F.obj 1 (cechRefine U₁ hp F.obj 1 (-cocycle₁)) := by
            congr 1
      _ = cechRefine U₁ hp F.obj 2 (cechD U₁ F.obj 1 (-cocycle₁)) :=
        cechD_cechRefine U₁ hp F.obj 1 (-cocycle₁)
      _ = 0 := by rw [hcycle₁, map_zero]
  have hcycle₂r : cechD V F.obj 1 (-c₂r) = 0 := by
    calc
      cechD V F.obj 1 (-c₂r) =
          cechD V F.obj 1 (cechRefine U₂ hq F.obj 1 (-cocycle₂)) := by
            congr 1
      _ = cechRefine U₂ hq F.obj 2 (cechD U₂ F.obj 1 (-cocycle₂)) :=
        cechD_cechRefine U₂ hq F.obj 1 (-cocycle₂)
      _ = 0 := by rw [hcycle₂, map_zero]
  have hpairRefine₁ (v w : ι₁ × ι₂) :
      cechPair c₁r v w =
        F.obj.map (homOfLE (show V v ⊓ V w ≤ U₁ (p v) ⊓ U₁ (p w) from
          le_inf ((inf_le_left : V v ⊓ V w ≤ V v).trans (hp v))
            ((inf_le_right : V v ⊓ V w ≤ V w).trans (hp w)))).op
          (cechPair cocycle₁ (p v) (p w)) := by
    exact cechPair_cechRefine U₁ V p hp F.obj cocycle₁ v w
  have hpairRefine₂ (v w : ι₁ × ι₂) :
      cechPair c₂r v w =
        F.obj.map (homOfLE (show V v ⊓ V w ≤ U₂ (q v) ⊓ U₂ (q w) from
          le_inf ((inf_le_left : V v ⊓ V w ≤ V v).trans (hq v))
            ((inf_le_right : V v ⊓ V w ≤ V w).trans (hq w)))).op
          (cechPair cocycle₂ (q v) (q w)) := by
    exact cechPair_cechRefine U₂ V q hq F.obj cocycle₂ v w
  have hpair₁ (v w : ι₁ × ι₂) : cechPair c₁r v w = pairs₁ v w := by
    rw [hpairRefine₁]
    apply Additive.toMul.injective
    let h : V v ⊓ V w ≤ U₁ (p v) ⊓ U₁ (p w) :=
      le_inf ((inf_le_left : V v ⊓ V w ≤ V v).trans (hp v))
        ((inf_le_right : V v ⊓ V w ≤ V w).trans (hp w))
    have hmap : (F.obj.map (homOfLE h).op).hom (cechPair cocycle₁ (p v) (p w)) =
        Additive.ofMul (Units.map ((S.obj.map (homOfLE h).op).hom.toMonoidHom)
          (Additive.toMul (cechPair cocycle₁ (p v) (p w)))) := by
      exact CategoryTheory.Sheaf.additiveUnitsFunctor_obj_map_apply
        (Opens.grothendieckTopology (TopCat.of M)) S (homOfLE h).op
        (cechPair cocycle₁ (p v) (p w))
    change Additive.toMul ((F.obj.map (homOfLE h).op).hom
      (cechPair cocycle₁ (p v) (p w))) = Additive.toMul (pairs₁ v w)
    rw [hmap]
    change Units.map ((S.obj.map (homOfLE h).op).hom.toMonoidHom)
      (Additive.toMul (cechPair cocycle₁ (p v) (p w))) = Additive.toMul (pairs₁ v w)
    apply Units.ext
    apply Subtype.ext
    funext x
    rw [Units.coe_map]
    change ((S.obj.map (homOfLE h).op).hom
        ((Additive.toMul (cechPair cocycle₁ (p v) (p w))).val)).val x =
      ((Additive.toMul (pairs₁ v w)).val).val x
    have hv' : x.1 ∈ (e₁' v).baseSet := (hbase₁' v).symm ▸ x.2.1
    have hw' : x.1 ∈ (e₁' w).baseSet := (hbase₁' w).symm ▸ x.2.2
    have hv : x.1 ∈ (e₁ (p v)).baseSet := (_hbase₁ (p v)).symm ▸ hp v x.2.1
    have hw : x.1 ∈ (e₁ (p w)).baseSet := (_hbase₁ (p w)).symm ▸ hp w x.2.2
    have hcoord : (e₁ (p v)).coordChangeL ℂ (e₁ (p w)) x.1 =
        (e₁' v).coordChangeL ℂ (e₁' w) x.1 := by
      ext z
      rw [(e₁ (p v)).coordChangeL_apply' (e₁ (p w)) ⟨hv, hw⟩ z,
        (e₁' v).coordChangeL_apply' (e₁' w) ⟨hv', hw'⟩ z]
      rfl
    calc
      ((S.obj.map (homOfLE h).op).hom
          ((Additive.toMul (cechPair cocycle₁ (p v) (p w))).val)).val x =
        ((Additive.toMul (cechPair cocycle₁ (p v) (p w))).val).val (Opens.inclusion h x) := by rfl
      _ = (Trivialization.coordChangeL ℂ (e₁ (p v)) (e₁ (p w))
          (Opens.inclusion h x).1) 1 := _hcocycle₁_val (p v) (p w) (Opens.inclusion h x)
      _ = (Trivialization.coordChangeL ℂ (e₁ (p v)) (e₁ (p w)) x.1) 1 := by rfl
      _ = (Trivialization.coordChangeL ℂ (e₁' v) (e₁' w) x.1) 1 := by rw [hcoord]
      _ = ((Additive.toMul (pairs₁ v w)).val).val x := by rfl
  have hpair₂ (v w : ι₁ × ι₂) : cechPair c₂r v w = pairs₂ v w := by
    rw [hpairRefine₂]
    apply Additive.toMul.injective
    let h : V v ⊓ V w ≤ U₂ (q v) ⊓ U₂ (q w) :=
      le_inf ((inf_le_left : V v ⊓ V w ≤ V v).trans (hq v))
        ((inf_le_right : V v ⊓ V w ≤ V w).trans (hq w))
    have hmap : (F.obj.map (homOfLE h).op).hom (cechPair cocycle₂ (q v) (q w)) =
        Additive.ofMul (Units.map ((S.obj.map (homOfLE h).op).hom.toMonoidHom)
          (Additive.toMul (cechPair cocycle₂ (q v) (q w)))) := by
      exact CategoryTheory.Sheaf.additiveUnitsFunctor_obj_map_apply
        (Opens.grothendieckTopology (TopCat.of M)) S (homOfLE h).op
        (cechPair cocycle₂ (q v) (q w))
    change Additive.toMul ((F.obj.map (homOfLE h).op).hom
      (cechPair cocycle₂ (q v) (q w))) = Additive.toMul (pairs₂ v w)
    rw [hmap]
    change Units.map ((S.obj.map (homOfLE h).op).hom.toMonoidHom)
      (Additive.toMul (cechPair cocycle₂ (q v) (q w))) = Additive.toMul (pairs₂ v w)
    apply Units.ext
    apply Subtype.ext
    funext x
    rw [Units.coe_map]
    change ((S.obj.map (homOfLE h).op).hom
        ((Additive.toMul (cechPair cocycle₂ (q v) (q w))).val)).val x =
      ((Additive.toMul (pairs₂ v w)).val).val x
    have hv' : x.1 ∈ (e₂' v).baseSet := (hbase₂' v).symm ▸ x.2.1
    have hw' : x.1 ∈ (e₂' w).baseSet := (hbase₂' w).symm ▸ x.2.2
    have hv : x.1 ∈ (e₂ (q v)).baseSet := (_hbase₂ (q v)).symm ▸ hq v x.2.1
    have hw : x.1 ∈ (e₂ (q w)).baseSet := (_hbase₂ (q w)).symm ▸ hq w x.2.2
    have hcoord : (e₂ (q v)).coordChangeL ℂ (e₂ (q w)) x.1 =
        (e₂' v).coordChangeL ℂ (e₂' w) x.1 := by
      ext z
      rw [(e₂ (q v)).coordChangeL_apply' (e₂ (q w)) ⟨hv, hw⟩ z,
        (e₂' v).coordChangeL_apply' (e₂' w) ⟨hv', hw'⟩ z]
      rfl
    calc
      ((S.obj.map (homOfLE h).op).hom
          ((Additive.toMul (cechPair cocycle₂ (q v) (q w))).val)).val x =
        ((Additive.toMul (cechPair cocycle₂ (q v) (q w))).val).val (Opens.inclusion h x) := by rfl
      _ = (Trivialization.coordChangeL ℂ (e₂ (q v)) (e₂ (q w))
          (Opens.inclusion h x).1) 1 := _hcocycle₂_val (q v) (q w) (Opens.inclusion h x)
      _ = (Trivialization.coordChangeL ℂ (e₂ (q v)) (e₂ (q w)) x.1) 1 := by rfl
      _ = (Trivialization.coordChangeL ℂ (e₂' v) (e₂' w) x.1) 1 := by rw [hcoord]
      _ = ((Additive.toMul (pairs₂ v w)).val).val x := by rfl
  constructor
  ·
    have hcochain₁ : c₁r = z₁ := by
      rw [cechCochain_eq_cechCochainOfPairs V F.obj c₁r]
      change cechCochainOfPairs (fun v w => cechPair c₁r v w) =
        cechCochainOfPairs pairs₁
      congr 1
      funext v w
      exact hpair₁ v w
    have hcochain₂ : c₂r = z₂ := by
      rw [cechCochain_eq_cechCochainOfPairs V F.obj c₂r]
      change cechCochainOfPairs (fun v w => cechPair c₂r v w) =
        cechCochainOfPairs pairs₂
      congr 1
      funext v w
      exact hpair₂ v w
    let hU₁cover : iSup U₁ = ⊤ :=
      top_unique fun x _ => Opens.mem_iSup.mpr (hU₁ x)
    let hU₂cover : iSup U₂ = ⊤ :=
      top_unique fun x _ => Opens.mem_iSup.mpr (hU₂ x)
    let hVcover : iSup V = ⊤ :=
      top_unique fun x _ => Opens.mem_iSup.mpr (hV x)
    have hneg₁ : -c₁r = cechRefine U₁ hp F.obj 1 (-cocycle₁) := by
      dsimp [c₁r]
      rw [map_neg]
    have hneg₂ : -c₂r = cechRefine U₂ hq F.obj 1 (-cocycle₂) := by
      dsimp [c₂r]
      rw [map_neg]
    have hcycle₁ref : cechD V F.obj 1
        (cechRefine U₁ hp F.obj 1 (-cocycle₁)) = 0 := by
      rw [← hneg₁, hcycle₁r]
    have hcycle₂ref : cechD V F.obj 1
        (cechRefine U₂ hq F.obj 1 (-cocycle₂)) = 0 := by
      rw [← hneg₂, hcycle₂r]
    have hclassRefine₁ :
        TopCat.Sheaf.cechToH hVcover F (-c₁r) hcycle₁r =
          TopCat.Sheaf.cechToH hU₁cover F (-cocycle₁) hcycle₁ := by
      calc
        _ = TopCat.Sheaf.cechToH hVcover F
            (cechRefine U₁ hp F.obj 1 (-cocycle₁)) hcycle₁ref :=
          TopCat.Sheaf.cechToH_congr hVcover F hneg₁ hcycle₁r hcycle₁ref
        _ = _ := TopCat.Sheaf.cechToH_cechRefine hU₁cover hVcover hp F hcycle₁
    have hclassRefine₂ :
        TopCat.Sheaf.cechToH hVcover F (-c₂r) hcycle₂r =
          TopCat.Sheaf.cechToH hU₂cover F (-cocycle₂) hcycle₂ := by
      calc
        _ = TopCat.Sheaf.cechToH hVcover F
            (cechRefine U₂ hq F.obj 1 (-cocycle₂)) hcycle₂ref :=
          TopCat.Sheaf.cechToH_congr hVcover F hneg₂ hcycle₂r hcycle₂ref
        _ = _ := TopCat.Sheaf.cechToH_cechRefine hU₂cover hVcover hq F hcycle₂
    have hclassCochain₁ :
        TopCat.Sheaf.cechToH hVcover F (-c₁r) hcycle₁r =
          TopCat.Sheaf.cechToH hVcover F (-z₁) hz₁ := by
      exact TopCat.Sheaf.cechToH_congr hVcover F (by rw [hcochain₁]) hcycle₁r hz₁
    have hclassCochain₂ :
        TopCat.Sheaf.cechToH hVcover F (-c₂r) hcycle₂r =
          TopCat.Sheaf.cechToH hVcover F (-z₂) hz₂ := by
      exact TopCat.Sheaf.cechToH_congr hVcover F (by rw [hcochain₂]) hcycle₂r hz₂
    change TopCat.Sheaf.cechToH hU₁cover F (-cocycle₁) hcycle₁ =
      TopCat.Sheaf.cechToH hU₂cover F (-cocycle₂) hcycle₂
    calc
      _ = TopCat.Sheaf.cechToH hVcover F (-c₁r) hcycle₁r := hclassRefine₁.symm
      _ = TopCat.Sheaf.cechToH hVcover F (-z₁) hz₁ := hclassCochain₁
      _ = TopCat.Sheaf.cechToH hVcover F (-z₂) hz₂ := hclass₁₂
      _ = TopCat.Sheaf.cechToH hVcover F (-c₂r) hcycle₂r := hclassCochain₂.symm
      _ = TopCat.Sheaf.cechToH hU₂cover F (-cocycle₂) hcycle₂ := hclassRefine₂
  · exact smoothLineBundleTransitionClass_eq_of_trivializations
      d M E hline ι₁ U₁ hU₁ e₁ he₁_smooth _hbase₁ cocycle₁ _hcocycle₁_val
      (cechD_neg_eq_zero_of_pairs (Y := TopCat.of M) U₁ F.obj cocycle₁ hcocycle₁)

/-- Comparison of Čech classes on two covers via a common refinement: if the pair
families obtained by restricting two Čech 1-cocycles to a common refinement are
gauge equivalent there, then the Čech classes of the negated cocycles agree. -/
theorem cechToH_eq_of_gauge_refine
    {M : Type} [TopologicalSpace M] {ι₁ ι₂ ι : Type}
    (U₁ : ι₁ → Opens M) (hU₁ : ∀ x : M, ∃ i, x ∈ U₁ i)
    (U₂ : ι₂ → Opens M) (hU₂ : ∀ x : M, ∃ i, x ∈ U₂ i)
    (F : Sheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0})
    (c₁ : CechCochain (X := TopCat.of M) U₁ F.obj 1)
    (c₂ : CechCochain (X := TopCat.of M) U₂ F.obj 1)
    (hc₁ : cechD U₁ F.obj 1 (-c₁) = 0) (hc₂ : cechD U₂ F.obj 1 (-c₂) = 0)
    (V : ι → Opens M) (hV : ∀ x : M, ∃ i, x ∈ V i)
    (τ₁ : ι → ι₁) (τ₂ : ι → ι₂)
    (hτ₁ : ∀ v, V v ≤ U₁ (τ₁ v)) (hτ₂ : ∀ v, V v ≤ U₂ (τ₂ v))
    (p₁ p₂ : ∀ v w, F.obj.obj (op (V v ⊓ V w)))
    (hp₁ : ∀ v w, F.obj.map (homOfLE (show V v ⊓ V w ≤ U₁ (τ₁ v) ⊓ U₁ (τ₁ w) from
        le_inf ((inf_le_left : V v ⊓ V w ≤ V v).trans (hτ₁ v))
          ((inf_le_right : V v ⊓ V w ≤ V w).trans (hτ₁ w)))).op
        (cechPair c₁ (τ₁ v) (τ₁ w)) = p₁ v w)
    (hp₂ : ∀ v w, F.obj.map (homOfLE (show V v ⊓ V w ≤ U₂ (τ₂ v) ⊓ U₂ (τ₂ w) from
        le_inf ((inf_le_left : V v ⊓ V w ≤ V v).trans (hτ₂ v))
          ((inf_le_right : V v ⊓ V w ≤ V w).trans (hτ₂ w)))).op
        (cechPair c₂ (τ₂ v) (τ₂ w)) = p₂ v w)
    (s : ∀ v, F.obj.obj (op (V v)))
    (hrel : ∀ v w,
      F.obj.map (homOfLE (show V v ⊓ V w ≤ V v from inf_le_left)).op (s v) + p₁ v w -
        F.obj.map (homOfLE (show V v ⊓ V w ≤ V w from inf_le_right)).op (s w) = p₂ v w) :
    TopCat.Sheaf.cechToH (X := TopCat.of M) (U := U₁)
        (top_unique fun x _ => Opens.mem_iSup.mpr (hU₁ x)) F (-c₁) hc₁ =
      TopCat.Sheaf.cechToH (X := TopCat.of M) (U := U₂)
        (top_unique fun x _ => Opens.mem_iSup.mpr (hU₂ x)) F (-c₂) hc₂ := by
  let c₁r := cechRefine U₁ hτ₁ F.obj 1 c₁
  let c₂r := cechRefine U₂ hτ₂ F.obj 1 c₂
  have hcycle₁r : cechD V F.obj 1 (-c₁r) = 0 := by
    calc
      cechD V F.obj 1 (-c₁r) =
          cechD V F.obj 1 (cechRefine U₁ hτ₁ F.obj 1 (-c₁)) := by
            show cechD V F.obj 1 (-(cechRefine U₁ hτ₁ F.obj 1 c₁)) =
              cechD V F.obj 1 (cechRefine U₁ hτ₁ F.obj 1 (-c₁))
            congr 1
            exact (map_neg _ _).symm
      _ = cechRefine U₁ hτ₁ F.obj 2 (cechD U₁ F.obj 1 (-c₁)) :=
        cechD_cechRefine U₁ hτ₁ F.obj 1 (-c₁)
      _ = 0 := by rw [hc₁, map_zero]
  have hcycle₂r : cechD V F.obj 1 (-c₂r) = 0 := by
    calc
      cechD V F.obj 1 (-c₂r) =
          cechD V F.obj 1 (cechRefine U₂ hτ₂ F.obj 1 (-c₂)) := by
            show cechD V F.obj 1 (-(cechRefine U₂ hτ₂ F.obj 1 c₂)) =
              cechD V F.obj 1 (cechRefine U₂ hτ₂ F.obj 1 (-c₂))
            congr 1
            exact (map_neg _ _).symm
      _ = cechRefine U₂ hτ₂ F.obj 2 (cechD U₂ F.obj 1 (-c₂)) :=
        cechD_cechRefine U₂ hτ₂ F.obj 1 (-c₂)
      _ = 0 := by rw [hc₂, map_zero]
  have hpair₁ : ∀ v w, cechPair c₁r v w = p₁ v w := fun v w =>
    (cechPair_cechRefine U₁ V τ₁ hτ₁ F.obj c₁ v w).trans (hp₁ v w)
  have hpair₂ : ∀ v w, cechPair c₂r v w = p₂ v w := fun v w =>
    (cechPair_cechRefine U₂ V τ₂ hτ₂ F.obj c₂ v w).trans (hp₂ v w)
  have hcochain₁ : c₁r = cechCochainOfPairs (U := V) (P := F.obj) p₁ := by
    rw [cechCochain_eq_cechCochainOfPairs V F.obj c₁r]
    congr 1
    funext v w
    exact hpair₁ v w
  have hcochain₂ : c₂r = cechCochainOfPairs (U := V) (P := F.obj) p₂ := by
    rw [cechCochain_eq_cechCochainOfPairs V F.obj c₂r]
    congr 1
    funext v w
    exact hpair₂ v w
  have hz₁ : cechD V F.obj 1
      (-cechCochainOfPairs (U := V) (P := F.obj) p₁) = 0 := by
    rw [← hcochain₁]
    exact hcycle₁r
  have hz₂ : cechD V F.obj 1
      (-cechCochainOfPairs (U := V) (P := F.obj) p₂) = 0 := by
    rw [← hcochain₂]
    exact hcycle₂r
  have hclassV :
      TopCat.Sheaf.cechToH (X := TopCat.of M) (U := V)
          (top_unique fun x _ => Opens.mem_iSup.mpr (hV x)) F
          (-cechCochainOfPairs (U := V) (P := F.obj) p₁) hz₁ =
        TopCat.Sheaf.cechToH (X := TopCat.of M) (U := V)
          (top_unique fun x _ => Opens.mem_iSup.mpr (hV x)) F
          (-cechCochainOfPairs (U := V) (P := F.obj) p₂) hz₂ :=
    cechClassEqOfGauge V hV F p₁ p₂ s hrel hz₁ hz₂
  let hU₁cover : iSup U₁ = ⊤ :=
    top_unique fun x _ => Opens.mem_iSup.mpr (hU₁ x)
  let hU₂cover : iSup U₂ = ⊤ :=
    top_unique fun x _ => Opens.mem_iSup.mpr (hU₂ x)
  let hVcover : iSup V = ⊤ :=
    top_unique fun x _ => Opens.mem_iSup.mpr (hV x)
  have hneg₁ : -c₁r = cechRefine U₁ hτ₁ F.obj 1 (-c₁) := by
    show -(cechRefine U₁ hτ₁ F.obj 1 c₁) = cechRefine U₁ hτ₁ F.obj 1 (-c₁)
    rw [map_neg]
  have hneg₂ : -c₂r = cechRefine U₂ hτ₂ F.obj 1 (-c₂) := by
    show -(cechRefine U₂ hτ₂ F.obj 1 c₂) = cechRefine U₂ hτ₂ F.obj 1 (-c₂)
    rw [map_neg]
  have hcycle₁ref : cechD V F.obj 1
      (cechRefine U₁ hτ₁ F.obj 1 (-c₁)) = 0 := by
    rw [← hneg₁, hcycle₁r]
  have hcycle₂ref : cechD V F.obj 1
      (cechRefine U₂ hτ₂ F.obj 1 (-c₂)) = 0 := by
    rw [← hneg₂, hcycle₂r]
  have hclassRefine₁ :
      TopCat.Sheaf.cechToH hVcover F (-c₁r) hcycle₁r =
        TopCat.Sheaf.cechToH hU₁cover F (-c₁) hc₁ := by
    calc
      _ = TopCat.Sheaf.cechToH hVcover F
          (cechRefine U₁ hτ₁ F.obj 1 (-c₁)) hcycle₁ref :=
        TopCat.Sheaf.cechToH_congr hVcover F hneg₁ hcycle₁r hcycle₁ref
      _ = _ := TopCat.Sheaf.cechToH_cechRefine hU₁cover hVcover hτ₁ F hc₁
  have hclassRefine₂ :
      TopCat.Sheaf.cechToH hVcover F (-c₂r) hcycle₂r =
        TopCat.Sheaf.cechToH hU₂cover F (-c₂) hc₂ := by
    calc
      _ = TopCat.Sheaf.cechToH hVcover F
          (cechRefine U₂ hτ₂ F.obj 1 (-c₂)) hcycle₂ref :=
        TopCat.Sheaf.cechToH_congr hVcover F hneg₂ hcycle₂r hcycle₂ref
      _ = _ := TopCat.Sheaf.cechToH_cechRefine hU₂cover hVcover hτ₂ F hc₂
  have hclassCochain₁ :
      TopCat.Sheaf.cechToH hVcover F (-c₁r) hcycle₁r =
        TopCat.Sheaf.cechToH hVcover F
          (-cechCochainOfPairs (U := V) (P := F.obj) p₁) hz₁ := by
    exact TopCat.Sheaf.cechToH_congr hVcover F (by rw [hcochain₁]) hcycle₁r hz₁
  have hclassCochain₂ :
      TopCat.Sheaf.cechToH hVcover F (-c₂r) hcycle₂r =
        TopCat.Sheaf.cechToH hVcover F
          (-cechCochainOfPairs (U := V) (P := F.obj) p₂) hz₂ := by
    exact TopCat.Sheaf.cechToH_congr hVcover F (by rw [hcochain₂]) hcycle₂r hz₂
  calc
    _ = TopCat.Sheaf.cechToH hVcover F (-c₁r) hcycle₁r := hclassRefine₁.symm
    _ = TopCat.Sheaf.cechToH hVcover F
        (-cechCochainOfPairs (U := V) (P := F.obj) p₁) hz₁ := hclassCochain₁
    _ = TopCat.Sheaf.cechToH hVcover F
        (-cechCochainOfPairs (U := V) (P := F.obj) p₂) hz₂ := hclassV
    _ = TopCat.Sheaf.cechToH hVcover F (-c₂r) hcycle₂r := hclassCochain₂.symm
    _ = TopCat.Sheaf.cechToH hU₂cover F (-c₂) hc₂ := hclassRefine₂

end HodgeAtoms
