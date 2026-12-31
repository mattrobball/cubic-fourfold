module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_to
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain_public.FactorChain
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_to.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.blowup_chain_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.blowup_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.rational_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment.torified_piece_chain.toroidal_chain.rational
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment.torified_piece_chain.toroidal_chain.step_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment.torified_piece_chain.toroidal_chain.step_down
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment.torified_piece_chain.toroidal_chain.step_up
import TauCeti.AlgebraicGeometry.Birational.PartialIso
import TauCeti.AlgebraicGeometry.Birational.Composition
import TauCeti.AlgebraicGeometry.Noetherian
import Hironaka.Scheme.ProjectiveBundle.Proper

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Across a torified piece: the toroidal factorization of `ψ' : Z₁ ⇢ Z₂` gives a factor chain from
the stage `Z₁` marked by `r₁⁻¹ g₁⁻¹(UB)` (map from the base with `p⁻¹φ = τ ∘ g₁ ∘ r₁`) to the stage
`Z₂` marked by `r₂⁻¹ g₂⁻¹(UB)`, all stages projective over `T`, ending with
`p'⁻¹φ = τ ∘ g₂ ∘ r₂`. -/
theorem projectiveSegment_toroidalChain
    {Xb T B : Over 𝐒} [IsIntegral Xb.left] [IsIntegral T.left] [IsProper T.hom] [Smooth T.hom]
    (φ : Xb.left.PartialIso T.left) (τ : B.left ⟶ T.left) (hτ : IsGrothendieckProjective τ)
    (hτover : τ ≫ T.hom = B.hom) (UB : B.left.Opens)
    {Y₁ Z₁ : Over 𝐒}
    (hY₁ : IsIntegral Y₁.left ∧ IsProper Y₁.hom ∧ Smooth Y₁.hom ∧
      Scheme.IsSeparated Y₁.left ∧ FiniteType Y₁.hom)
    (hZ₁ : IsIntegral Z₁.left ∧ IsProper Z₁.hom ∧ Smooth Z₁.hom ∧
      Scheme.IsSeparated Z₁.left ∧ FiniteType Z₁.hom)
    (g₁ : Y₁.left ⟶ B.left) (hg₁ : g₁ ≫ B.hom = Y₁.hom) (hg₁proj : IsGrothendieckProjective g₁)
    (r₁ : Z₁.left ⟶ Y₁.left) (hr₁ : Z₁.hom = r₁ ≫ Y₁.hom)
    (c₁ : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
      Y₁.left Z₁.left Y₁.hom Z₁.hom hY₁.1 hY₁.2.2.2.1 hY₁.2.2.2.2 hY₁.2.2.1
      hZ₁.1 hZ₁.2.2.2.1 hZ₁.2.2.2.2 hZ₁.2.2.1 r₁ hr₁ (g₁ ⁻¹ᵁ UB))
    {Y₂ Z₂ : Over 𝐒}
    (hY₂ : IsIntegral Y₂.left ∧ IsProper Y₂.hom ∧ Smooth Y₂.hom ∧
      Scheme.IsSeparated Y₂.left ∧ FiniteType Y₂.hom)
    (hZ₂ : IsIntegral Z₂.left ∧ IsProper Z₂.hom ∧ Smooth Z₂.hom ∧
      Scheme.IsSeparated Z₂.left ∧ FiniteType Z₂.hom)
    (g₂ : Y₂.left ⟶ B.left) (hg₂ : g₂ ≫ B.hom = Y₂.hom) (hg₂proj : IsGrothendieckProjective g₂)
    (r₂ : Z₂.left ⟶ Y₂.left) (hr₂ : Z₂.hom = r₂ ≫ Y₂.hom)
    (c₂ : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
      Y₂.left Z₂.left Y₂.hom Z₂.hom hY₂.1 hY₂.2.2.2.1 hY₂.2.2.2.2 hY₂.2.2.1
      hZ₂.1 hZ₂.2.2.2.1 hZ₂.2.2.2.2 hZ₂.2.2.1 r₂ hr₂ (g₂ ⁻¹ᵁ UB))
    (UZ₁ : Z₁.left.Opens) (UZ₂ : Z₂.left.Opens) (ψ' : Z₁.left.RationalMap Z₂.left)
    (hdom : ψ'.IsDominant)
    (hψ' : letI := hZ₁.1; letI := hZ₁.2.1; letI := hZ₂.1; letI := hZ₂.2.1;
      IsToroidalBirationalMap UZ₁ UZ₂ ψ')
    (hUZ₁ : (r₁ ≫ g₁) ⁻¹ᵁ UB ≤ UZ₁) (hUZ₂ : (r₂ ≫ g₂) ⁻¹ᵁ UB ≤ UZ₂)
    (hcompat : letI := hZ₁.1; letI := hZ₂.1; haveI := hdom;
      ψ'.comp (r₂ ≫ g₂).toRationalMap = (r₁ ≫ g₁).toRationalMap)
    (pZ₁ : Xb.left.PartialIso Z₁.left)
    (hpZ₁ : (pZ₁.symm.trans φ).toRationalMap = ((r₁ ≫ g₁) ≫ τ).toRationalMap) :
    ∃ pZ₂ : Xb.left.PartialIso Z₂.left,
      (pZ₂.symm.trans φ).toRationalMap = ((r₂ ≫ g₂) ≫ τ).toRationalMap ∧
      FactorChain (fun s : FactorStage 𝐒 Xb =>
          StageProjectiveTo s.obj T (s.fromBase.symm.trans φ).toRationalMap)
        ⟨Z₁, hZ₁.1, hZ₁.2.1, hZ₁.2.2.1, r₁ ⁻¹ᵁ g₁ ⁻¹ᵁ UB, pZ₁⟩
        ⟨Z₂, hZ₂.1, hZ₂.2.1, hZ₂.2.2.1, r₂ ⁻¹ᵁ g₂ ⁻¹ᵁ UB, pZ₂⟩ := by
  have := hZ₁.1
  have := hZ₁.2.1
  have := hZ₁.2.2.1
  have := hZ₂.1
  have := hZ₂.2.1
  have := hZ₂.2.2.1
  have hemb₁ : IsToroidalEmbedding Z₁ UZ₁ := by
    obtain ⟨-, -, -, _, _, _, _, _, -, _, _, _, ht₁, -, -⟩ := hψ'
    exact ht₁.2.1
  have hemb₂ : IsToroidalEmbedding Z₂ UZ₂ := by
    obtain ⟨-, -, -, _, _, _, _, _, -, _, _, _, -, ht₂, -⟩ := hψ'
    exact ht₂.2.1
  obtain ⟨m, hm, V, hVint, hVprop, hVsm, U, e₀, eLast, φs, p, hUemb, hU0, hUlast, hp0, hplast,
    hpstep, hsteps, q, hqlast, hqstep, j₀, hpre, hpost⟩ :=
    toroidalFactorization (W₁ := Z₁) (W₂ := Z₂) UZ₁ UZ₂ hemb₁ hemb₂ ⟨ψ', hψ'⟩
  subst e₀
  subst eLast
  have : ∀ j, IsIntegral (V j).left := hVint
  have : ∀ j, IsProper (V j).hom := hVprop
  have : ∀ j, Smooth (V j).hom := hVsm
  have hV : ∀ j, IsIntegral (V j).left ∧ IsProper (V j).hom ∧ Smooth (V j).hom ∧
      Scheme.IsSeparated (V j).left ∧ FiniteType (V j).hom := by
    intro j
    refine ⟨hVint j, hVprop j, hVsm j, ⟨?_⟩,
      { toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }⟩
    rw [← Limits.terminal.comp_from (V j).hom]
    infer_instance
  have : IsNoetherian T.left := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType T.hom
  have := hτ
  have := hg₁proj
  have := hg₂proj
  have := hdom
  have hτp : IsProper τ := IsGrothendieckProjective.isProper τ
  have hBp : IsProper B.hom := by
    rw [← hτover]
    infer_instance
  have : IsSeparated B.hom := hBp.toIsSeparated
  have hpc : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ T.left) [IsGrothendieckProjective f]
      [IsGrothendieckProjective g], IsGrothendieckProjective (f ≫ g) := fun f g _ _ =>
    «ROOT.nonempty.general_nonrational.weak_factorization.projective_composition».2 f g
  -- The composites `Z_i ⟶ B ⟶ T` are projective.
  have hproj₁ : IsGrothendieckProjective (r₁ ≫ g₁ ≫ τ) := by
    have := blowupChain_projective Y₁.hom (V 0).hom hY₁.1 hY₁.2.2.2.1 hY₁.2.2.2.2 hY₁.2.2.1
      hY₁.2.1 hZ₁.1 hZ₁.2.2.2.1 hZ₁.2.2.2.2 hZ₁.2.2.1 r₁ hr₁ _ c₁
    have : IsGrothendieckProjective (g₁ ≫ τ) := hpc g₁ τ
    exact hpc r₁ (g₁ ≫ τ)
  have := hproj₁
  have hproj₂ : IsGrothendieckProjective (r₂ ≫ g₂ ≫ τ) := by
    have := blowupChain_projective Y₂.hom (V (Fin.last m)).hom hY₂.1 hY₂.2.2.2.1 hY₂.2.2.2.2
      hY₂.2.2.1 hY₂.2.1 hZ₂.1 hZ₂.2.2.2.1 hZ₂.2.2.2.2 hZ₂.2.2.1 r₂ hr₂ _ c₂
    have : IsGrothendieckProjective (g₂ ≫ τ) := hpc g₂ τ
    exact hpc r₂ (g₂ ≫ τ)
  have := hproj₂
  -- `p j` followed by `q j` is `ψ'` for every `j`.
  have hlast : (p (Fin.last m)).toRationalMap.comp (q (Fin.last m)).toRationalMap = ψ' := by
    rw [hqlast, ← partialIso_trans_toRationalMap (p (Fin.last m)) _ _ rfl]
    exact hplast
  have hK : ∀ j, (p j).toRationalMap.comp (q j).toRationalMap = ψ' :=
    partialIso_chain_comp_eq (fun j => (V j).left) φs p q ψ' hpstep hqstep hlast
  have hψG : ψ'.compHom (r₂ ≫ g₂) = (r₁ ≫ g₁).toRationalMap := by
    rw [← Scheme.RationalMap.comp_toRationalMap]
    exact hcompat
  -- A morphism `H j : V j ⟶ B` over `ℂ` with `p j` followed by `H j` equal to `r₁ ≫ g₁`.
  have hHex : ∀ j, ∃ H : (V j).left ⟶ B.left, H ≫ B.hom = (V j).hom ∧
      IsGrothendieckProjective (H ≫ τ) ∧
      (p j).toRationalMap.compHom H = (r₁ ≫ g₁).toRationalMap := by
    intro j
    by_cases hj : j ≤ j₀
    · obtain ⟨f, hfproj, hf⟩ := hpre j hj
      have := hfproj
      refine ⟨f.left ≫ r₁ ≫ g₁, ?_, ?_, partialIso_compHom_of_symm_eq_hom (p j) f.left hf _⟩
      · rw [Category.assoc, Category.assoc, hg₁, ← hr₁, Over.w f]
      · rw [Category.assoc, Category.assoc]
        exact hpc f.left (r₁ ≫ g₁ ≫ τ)
    · obtain ⟨f, hfproj, hf⟩ := hpost j (le_of_lt (not_le.mp hj))
      have := hfproj
      refine ⟨f.left ≫ r₂ ≫ g₂, ?_, ?_,
        partialIso_compHom_of_comp_eq (p j) (q j) ψ' (hK j) f.left hf _ _ hψG⟩
      · rw [Category.assoc, Category.assoc, hg₂, ← hr₂, Over.w f]
      · rw [Category.assoc, Category.assoc]
        exact hpc f.left (r₂ ≫ g₂ ≫ τ)
  choose H hHover hHproj hHrat using hHex
  have huniq : ∀ j (H₁ H₂ : (V j).left ⟶ B.left), H₁ ≫ B.hom = (V j).hom →
      H₂ ≫ B.hom = (V j).hom → (p j).toRationalMap.compHom H₁ = (r₁ ≫ g₁).toRationalMap →
      (p j).toRationalMap.compHom H₂ = (r₁ ≫ g₁).toRationalMap → H₁ = H₂ :=
    fun j H₁ H₂ o₁ o₂ e₁ e₂ => hom_eq_of_toRationalMap_eq (V j).hom B.hom o₁ o₂
      ((partialIso_symm_compHom_of_compHom_eq (p j) H₁ _ e₁).symm.trans
        (partialIso_symm_compHom_of_compHom_eq (p j) H₂ _ e₂))
  -- At the two ends, `H` is `r₁ ≫ g₁` and `r₂ ≫ g₂`.
  have hH0 : H 0 = r₁ ≫ g₁ := by
    have hsymm0 : (p 0).symm.toRationalMap = Scheme.Hom.toRationalMap (𝟙 (V 0).left) := by
      rw [hp0]
      refine (Scheme.PartialIso.eq_symm_toRationalMap_of_comp_eq_id _ _ ?_).symm
      simp [partialIso_ofIso_toRationalMap, Scheme.RationalMap.comp_toRationalMap,
        hom_toRationalMap_compHom]
    have e1 := partialIso_compHom_of_symm_eq_hom (p 0) (𝟙 _) hsymm0 (r₁ ≫ g₁)
    rw [Category.id_comp] at e1
    exact huniq 0 _ _ (hHover 0) (by rw [Category.assoc, hg₁, ← hr₁]) (hHrat 0) e1
  have hHlast : H (Fin.last m) = r₂ ≫ g₂ := by
    have hq1 : (q (Fin.last m)).toRationalMap =
        Scheme.Hom.toRationalMap (𝟙 (V (Fin.last m)).left) := by
      rw [hqlast]
      simp [partialIso_ofIso_toRationalMap]
    have e1 := partialIso_compHom_of_comp_eq (p (Fin.last m)) (q (Fin.last m)) ψ'
      (hK (Fin.last m)) (𝟙 _) hq1 (r₂ ≫ g₂) _ hψG
    rw [Category.id_comp] at e1
    exact huniq _ _ _ (hHover _) (by rw [Category.assoc, hg₂, ← hr₂]) (hHrat _) e1
  -- Marks: the preimage of `UB` inside the toroidal open of each model.
  obtain ⟨M, hMdef⟩ : ∃ M : ∀ j, (V j).left.Opens, ∀ j, M j = U j ⊓ H j ⁻¹ᵁ UB :=
    ⟨_, fun _ => rfl⟩
  have hM0 : M 0 = r₁ ⁻¹ᵁ g₁ ⁻¹ᵁ UB := by
    have hU0' : U 0 = UZ₁ := by
      rw [hU0]
      simp
    rw [hMdef, hU0', hH0, ← Scheme.Hom.comp_preimage]
    exact inf_eq_right.mpr hUZ₁
  have hMlast : M (Fin.last m) = r₂ ⁻¹ᵁ g₂ ⁻¹ᵁ UB := by
    have hUl' : U (Fin.last m) = UZ₂ := by
      rw [hUlast]
      simp
    rw [hMdef, hUl', hHlast, ← Scheme.Hom.comp_preimage]
    exact inf_eq_right.mpr hUZ₂
  let st : ∀ j, Xb.left.PartialIso (V j).left → FactorStage 𝐒 Xb := fun j P =>
    ⟨V j, hVint j, hVprop j, hVsm j, M j, P⟩
  let Pr : FactorStage 𝐒 Xb → Prop := fun s =>
    StageProjectiveTo s.obj T (s.fromBase.symm.trans φ).toRationalMap
  -- One toroidal step at a time.
  have hstep : ∀ (j : Fin m) (P : Xb.left.PartialIso (V j.castSucc).left),
      (P.symm.trans φ).toRationalMap = (H j.castSucc ≫ τ).toRationalMap →
      ∃ P' : Xb.left.PartialIso (V j.succ).left,
        (P'.symm.trans φ).toRationalMap = (H j.succ ≫ τ).toRationalMap ∧
        FactorChain Pr (st j.castSucc P) (st j.succ P') := by
    intro j P hP
    have hrel := partialIso_step_compHom (p j.castSucc) (p j.succ) (φs j) (hpstep j) (r₁ ≫ g₁)
      (H j.castSucc) (H j.succ) (hHrat _) (hHrat _)
    obtain ⟨hover, hsrc, htgt, hk⟩ := hsteps j
    have key : ∃ P' : Xb.left.PartialIso (V j.succ).left,
        (P'.symm.trans φ).toRationalMap = (H j.succ ≫ τ).toRationalMap ∧
        FactorChain Pr
          ⟨V j.castSucc, (hV _).1, (hV _).2.1, (hV _).2.2.1,
            U j.castSucc ⊓ H j.castSucc ⁻¹ᵁ UB, P⟩
          ⟨V j.succ, (hV _).1, (hV _).2.1, (hV _).2.2.1, U j.succ ⊓ H j.succ ⁻¹ᵁ UB, P'⟩ := by
      rcases hk with ⟨e, he⟩ | ⟨C, b, hC, hCsm, hCU, hb, e, he⟩ |
          ⟨C, b, hC, hCsm, hCU, hb, e, he⟩
      · exact toroidalStep_iso φ τ hτover UB (hV _) (hV _) (U _) (U _) (φs j) hover hsrc htgt
          (H _) (H _) (hHover _) (hHover _) (hHproj _) (hHproj _) hrel P hP
          ((Over.forget 𝐒).mapIso e) (Over.w e.hom) he
      · exact toroidalStep_down φ τ hτover UB (hV _) (hV _) (U _) (U _) (φs j) hover hsrc htgt
          (H _) (H _) (hHover _) (hHover _) (hHproj _) (hHproj _) hrel P hP C b hC hCsm hCU hb
          e he
      · exact toroidalStep_up φ τ hτover UB (hV _) (hV _) (U _) (U _) (φs j) hover hsrc htgt
          (H _) (H _) (hHover _) (hHover _) (hHproj _) (hHproj _) hrel P hP C b hC hCsm hCU hb
          e he
    obtain ⟨P', hP', hc⟩ := key
    refine ⟨P', hP', ?_⟩
    simp only [st, hMdef]
    exact hc
  have hinit : (pZ₁.symm.trans φ).toRationalMap = (H 0 ≫ τ).toRationalMap := by
    rw [hH0]
    exact hpZ₁
  have hPr0 : Pr (st 0 pZ₁) :=
    StageProjectiveTo.of_morphism (H 0 ≫ τ) (hHproj 0)
      (by rw [Category.assoc, hτover, hHover]) hinit
  have hiter : ∀ k (hk : k < m + 1), ∃ P : Xb.left.PartialIso (V ⟨k, hk⟩).left,
      (P.symm.trans φ).toRationalMap = (H ⟨k, hk⟩ ≫ τ).toRationalMap ∧
      FactorChain Pr (st 0 pZ₁) (st ⟨k, hk⟩ P) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : (⟨0, hk⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp)
      rw [h0]
      exact ⟨pZ₁, hinit, FactorChain.refl hPr0⟩
    | succ k ih =>
      intro hk
      obtain ⟨P, hP, hc⟩ := ih (by omega)
      obtain ⟨P', hP', hc'⟩ := hstep ⟨k, by omega⟩ P hP
      exact ⟨P', hP', FactorChain.trans hc hc'⟩
  obtain ⟨Pm, hPm, hcm⟩ := hiter m (Nat.lt_succ_self m)
  refine ⟨Pm, ?_, ?_⟩
  · have hHl : H ⟨m, Nat.lt_succ_self m⟩ = r₂ ≫ g₂ := hHlast
    rw [hPm, hHl, Category.assoc]
  · have e1 : st 0 pZ₁ = ⟨V 0, hZ₁.1, hZ₁.2.1, hZ₁.2.2.1, r₁ ⁻¹ᵁ g₁ ⁻¹ᵁ UB, pZ₁⟩ := by
      simp only [st, hM0]
    have e2 : st ⟨m, Nat.lt_succ_self m⟩ Pm =
        ⟨V (Fin.last m), hZ₂.1, hZ₂.2.1, hZ₂.2.2.1, r₂ ⁻¹ᵁ g₂ ⁻¹ᵁ UB, Pm⟩ := by
      simp only [st]
      rw [← hMlast]
      rfl
    rw [e1, e2] at hcm
    exact hcm

end HodgeAtoms
