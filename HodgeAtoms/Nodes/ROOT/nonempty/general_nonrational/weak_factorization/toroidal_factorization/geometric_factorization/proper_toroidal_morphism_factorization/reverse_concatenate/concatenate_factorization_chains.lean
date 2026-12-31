module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.reverse_concatenate.reverse_factorization_chain
public import Hironaka.Scheme.BlowUp.Defs

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

variable {W₁ W₂ : Over 𝐒}
  [IsIntegral W₁.left] [IsProper W₁.hom] [Smooth W₁.hom]
  [IsIntegral W₂.left] [IsProper W₂.hom]


/-- Cancellation of the rational map of a birational morphism by its given
partial inverse, also after a further morphism. This is a Prop lemma, not
additional birational data or an assumption of a factorization. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.reverse_concatenate.concatenate_factorization_chains.concatenated_chain_rational_map"]
theorem concatenatedChainRationalMap
    {X Y : Over 𝐒} [IsIntegral X.left] [IsIntegral Y.left]
    (q : X ⟶ Y) (i : X.left.PartialIso Y.left)
    (hi : q.left.toRationalMap = i.toRationalMap) :
    ∃ hd : i.symm.toRationalMap.IsDominant,
      letI := hd
      ∀ (T : Over 𝐒) (r : Y ⟶ T),
        i.symm.toRationalMap.comp (q ≫ r).left.toRationalMap = r.left.toRationalMap := by
  have hdom : i.symm.toRationalMap.IsDominant := by
    apply (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr
    change IsDominant (i.symm.iso.hom ≫ i.symm.target.ι)
    have : IsDominant i.symm.target.ι :=
      Opens.isDominant_ι i.symm.dense_target
    infer_instance
  refine ⟨hdom, ?_⟩
  let := hdom
  have hidom : i.toRationalMap.IsDominant := by
    apply (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr
    change IsDominant (i.iso.hom ≫ i.target.ι)
    have : IsDominant i.target.ι := Opens.isDominant_ι i.dense_target
    infer_instance
  let := hidom
  have hpartialdom : IsDominant i.symm.toPartialMap.hom :=
    (Scheme.PartialMap.isDominant_toRationalMap_iff _).mp hdom
  let := hpartialdom
  have hinv : i.symm.toRationalMap.comp i.toRationalMap = Scheme.RationalMap.id Y.left := by
    rw [Scheme.RationalMap.toRationalMap_comp]
    have hpartial : i.symm.toPartialMap.comp i.toPartialMap =
        (Scheme.PartialMap.id Y.left).restrict i.target i.dense_target (by simp [Scheme.PartialMap.id]) := by
      ext1
      · simp [Scheme.PartialMap.comp_domain, Scheme.PartialIso.toPartialMap,
          Scheme.PartialIso.symm, Scheme.PartialMap.restrict_domain]
      · simp only [Scheme.PartialIso.toPartialMap,
          Scheme.PartialIso.symm, Scheme.PartialMap.restrict_hom,
          Scheme.PartialMap.id, Scheme.Hom.toPartialMap_hom,
          Category.comp_id]
        dsimp only [Scheme.PartialMap.comp, Scheme.PartialIso.symm]
        change (i.target.ι.isoImage ((i.iso.inv ≫ i.source.ι) ⁻¹ᵁ i.source)).inv ≫
          (i.iso.inv ≫ i.source.ι) ∣_ i.source ≫ i.iso.hom ≫ i.target.ι = _
        have hrestr : (i.iso.inv ≫ i.source.ι) ∣_ i.source =
            ((i.iso.inv ≫ i.source.ι) ⁻¹ᵁ i.source).ι ≫ i.iso.inv := by
          rw [← cancel_mono i.source.ι]
          simp only [morphismRestrict_ι, Category.assoc]
        rw [hrestr]
        simp only [Category.assoc, Iso.inv_hom_id_assoc,
          Scheme.Opens.isoImage_ι_inv_ι_assoc, Scheme.topIso_hom,
          Scheme.homOfLE_ι]
        have hD : i.target.ι ''ᵁ (i.iso.inv ≫ i.source.ι) ⁻¹ᵁ i.source = i.target := by
          simp
        change _ = (Y.left.isoOfEq hD).hom ≫
          Y.left.homOfLE (show i.target ≤ ⊤ from le_top) ≫ (⊤ : Y.left.Opens).ι
        rw [Scheme.homOfLE_ι, Scheme.isoOfEq_hom_ι]
    rw [hpartial]
    exact Scheme.PartialMap.restrict_toRationalMap _ _ _ _
  intro T r
  have hqdom : q.left.toRationalMap.IsDominant := by rwa [hi]
  let := hqdom
  change i.symm.toRationalMap.comp (q.left ≫ r.left).toRationalMap = r.left.toRationalMap
  have hrat : (q.left ≫ r.left).toRationalMap =
      q.left.toRationalMap.comp r.left.toRationalMap := by
    rw [Scheme.RationalMap.comp_toRationalMap]
    rfl
  rw [hrat, ← Scheme.RationalMap.comp_assoc]
  simp only [hi, hinv, Scheme.RationalMap.id_comp]

/-- Reverse a factorization of a toroidal morphism `g : Z ⟶ W₁`, then concatenate a
factorization of a second morphism `h₂ : Z ⟶ W₂`. The last cumulative map is the
rational map `ψ : W₁ ⇢ W₂` with `ψ ∘ g = h₂`. -/
theorem concatenateFactorizationChainsRational
    [Smooth W₂.hom]
    {Z : Over 𝐒} [IsIntegral Z.left] [IsProper Z.hom] [Smooth Z.hom]
    (U_Z : Z.left.Opens) (U₁ : W₁.left.Opens) (U₂ : W₂.left.Opens)
    (g : Z ⟶ W₁) (h₂ : Z ⟶ W₂)
    (hg : IsToroidalMorphism U_Z U₁ g)
    (ψ : W₁.left.RationalMap W₂.left) [ψ.IsDominant] [g.left.toRationalMap.IsDominant]
    (hψ : g.left.toRationalMap.comp ψ = h₂.left.toRationalMap)
    (hFirst : ∃ (ℓ : ℕ), 1 ≤ ℓ ∧
      ∃ (V : Fin (ℓ + 1) → Over 𝐒)
        (hIntegral : ∀ j, IsIntegral (V j).left)
        (hProper : ∀ j, IsProper (V j).hom)
        (hSmooth : ∀ j, Smooth (V j).hom),
        letI : ∀ j, IsIntegral (V j).left := hIntegral
        letI : ∀ j, IsProper (V j).hom := hProper
        letI : ∀ j, Smooth (V j).hom := hSmooth
        ∃ (U : ∀ j, (V j).left.Opens)
          (e₀ : V 0 = Z) (eℓ : V (Fin.last ℓ) = W₁)
          (φ : ∀ j : Fin ℓ, (V j.castSucc).left.PartialIso (V j.succ).left)
          (p : ∀ j, Z.left.RationalMap (V j).left)
          (hDominant : ∀ j, (p j).IsDominant),
          letI : ∀ j, (p j).IsDominant := hDominant
          (∀ j, IsToroidalEmbedding (V j) (U j)) ∧
          U 0 = (eqToHom e₀).left ⁻¹ᵁ U_Z ∧
          U (Fin.last ℓ) = (eqToHom eℓ).left ⁻¹ᵁ U₁ ∧
          p 0 = (eqToHom e₀.symm).left.toRationalMap ∧
          p (Fin.last ℓ) = (g ≫ eqToHom eℓ.symm).left.toRationalMap ∧
          (∀ j : Fin ℓ,
            p j.succ = (p j.castSucc).comp (φ j).toRationalMap) ∧
          (∀ j : Fin ℓ,
            (φ j).IsOver (V j.castSucc).hom (V j.succ).hom ∧
            (φ j).source = U j.castSucc ∧
            (φ j).target = U j.succ ∧
            IsToroidalBirationalMap (U j.castSucc) (U j.succ) (φ j).toRationalMap ∧
            ((∃ e : V j.castSucc ≅ V j.succ,
                (φ j).toRationalMap = e.hom.left.toRationalMap) ∨
              (∃ (C : (V j.succ).left.IdealSheafData)
                  (b : V j.castSucc ⟶ V j.succ),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (V j.succ).hom) ∧
                Disjoint (C.support : Set (V j.succ).left)
                  (U j.succ : Set (V j.succ).left) ∧
                (φ j).toRationalMap = b.left.toRationalMap ∧
                ∃ e : (V j.castSucc).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = b.left) ∨
              (∃ (C : (V j.castSucc).left.IdealSheafData)
                  (b : V j.succ ⟶ V j.castSucc),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (V j.castSucc).hom) ∧
                Disjoint (C.support : Set (V j.castSucc).left)
                  (U j.castSucc : Set (V j.castSucc).left) ∧
                (φ j).symm.toRationalMap = b.left.toRationalMap ∧
                ∃ e : (V j.succ).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = b.left))))
    (hSecond : ∃ (ℓ : ℕ), 1 ≤ ℓ ∧
      ∃ (V : Fin (ℓ + 1) → Over 𝐒)
        (hIntegral : ∀ j, IsIntegral (V j).left)
        (hProper : ∀ j, IsProper (V j).hom)
        (hSmooth : ∀ j, Smooth (V j).hom),
        letI : ∀ j, IsIntegral (V j).left := hIntegral
        letI : ∀ j, IsProper (V j).hom := hProper
        letI : ∀ j, Smooth (V j).hom := hSmooth
        ∃ (U : ∀ j, (V j).left.Opens)
          (e₀ : V 0 = Z) (eℓ : V (Fin.last ℓ) = W₂)
          (φ : ∀ j : Fin ℓ, (V j.castSucc).left.PartialIso (V j.succ).left)
          (p : ∀ j, Z.left.RationalMap (V j).left)
          (hDominant : ∀ j, (p j).IsDominant),
          letI : ∀ j, (p j).IsDominant := hDominant
          (∀ j, IsToroidalEmbedding (V j) (U j)) ∧
          U 0 = (eqToHom e₀).left ⁻¹ᵁ U_Z ∧
          U (Fin.last ℓ) = (eqToHom eℓ).left ⁻¹ᵁ U₂ ∧
          p 0 = (eqToHom e₀.symm).left.toRationalMap ∧
          p (Fin.last ℓ) = (h₂ ≫ eqToHom eℓ.symm).left.toRationalMap ∧
          (∀ j : Fin ℓ,
            p j.succ = (p j.castSucc).comp (φ j).toRationalMap) ∧
          (∀ j : Fin ℓ,
            (φ j).IsOver (V j.castSucc).hom (V j.succ).hom ∧
            (φ j).source = U j.castSucc ∧
            (φ j).target = U j.succ ∧
            IsToroidalBirationalMap (U j.castSucc) (U j.succ) (φ j).toRationalMap ∧
            ((∃ e : V j.castSucc ≅ V j.succ,
                (φ j).toRationalMap = e.hom.left.toRationalMap) ∨
              (∃ (C : (V j.succ).left.IdealSheafData)
                  (b : V j.castSucc ⟶ V j.succ),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (V j.succ).hom) ∧
                Disjoint (C.support : Set (V j.succ).left)
                  (U j.succ : Set (V j.succ).left) ∧
                (φ j).toRationalMap = b.left.toRationalMap ∧
                ∃ e : (V j.castSucc).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = b.left) ∨
              (∃ (C : (V j.castSucc).left.IdealSheafData)
                  (b : V j.succ ⟶ V j.castSucc),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (V j.castSucc).hom) ∧
                Disjoint (C.support : Set (V j.castSucc).left)
                  (U j.castSucc : Set (V j.castSucc).left) ∧
                (φ j).symm.toRationalMap = b.left.toRationalMap ∧
                ∃ e : (V j.succ).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = b.left)))) :
    ∃ (ℓ : ℕ), 1 ≤ ℓ ∧
      ∃ (V : Fin (ℓ + 1) → Over 𝐒)
        (hIntegral : ∀ j, IsIntegral (V j).left)
        (hProper : ∀ j, IsProper (V j).hom)
        (hSmooth : ∀ j, Smooth (V j).hom),
        letI : ∀ j, IsIntegral (V j).left := hIntegral
        letI : ∀ j, IsProper (V j).hom := hProper
        letI : ∀ j, Smooth (V j).hom := hSmooth
        ∃ (U : ∀ j, (V j).left.Opens)
          (e₀ : V 0 = W₁) (eℓ : V (Fin.last ℓ) = W₂)
          (φ : ∀ j : Fin ℓ, (V j.castSucc).left.PartialIso (V j.succ).left)
          (p : ∀ j, W₁.left.RationalMap (V j).left)
          (hDominant : ∀ j, (p j).IsDominant),
          letI : ∀ j, (p j).IsDominant := hDominant
          (∀ j, IsToroidalEmbedding (V j) (U j)) ∧
          U 0 = (eqToHom e₀).left ⁻¹ᵁ U₁ ∧
          U (Fin.last ℓ) = (eqToHom eℓ).left ⁻¹ᵁ U₂ ∧
          p 0 = (eqToHom e₀.symm).left.toRationalMap ∧
          p (Fin.last ℓ) = ψ.comp (eqToHom eℓ.symm).left.toRationalMap ∧
          (∀ j : Fin ℓ,
            p j.succ = (p j.castSucc).comp (φ j).toRationalMap) ∧
          (∀ j : Fin ℓ,
            (φ j).IsOver (V j.castSucc).hom (V j.succ).hom ∧
            (φ j).source = U j.castSucc ∧
            (φ j).target = U j.succ ∧
            IsToroidalBirationalMap (U j.castSucc) (U j.succ) (φ j).toRationalMap ∧
            ((∃ e : V j.castSucc ≅ V j.succ,
                (φ j).toRationalMap = e.hom.left.toRationalMap) ∨
              (∃ (C : (V j.succ).left.IdealSheafData)
                  (b : V j.castSucc ⟶ V j.succ),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (V j.succ).hom) ∧
                Disjoint (C.support : Set (V j.succ).left)
                  (U j.succ : Set (V j.succ).left) ∧
                (φ j).toRationalMap = b.left.toRationalMap ∧
                ∃ e : (V j.castSucc).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = b.left) ∨
              (∃ (C : (V j.castSucc).left.IdealSheafData)
                  (b : V j.succ ⟶ V j.castSucc),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (V j.castSucc).hom) ∧
                Disjoint (C.support : Set (V j.castSucc).left)
                  (U j.castSucc : Set (V j.castSucc).left) ∧
                (φ j).symm.toRationalMap = b.left.toRationalMap ∧
                ∃ e : (V j.succ).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = b.left))) := by

  classical
  obtain ⟨n, hn, A, hIA, hPA, hSA, UA, a₀, aₙ, α, pA, hdA,
    hEA, hUA₀, hUAₙ, hpA₀, hpAₙ, hcA, hsA⟩ := hFirst
  let := hIA
  let := hPA
  let := hSA
  let := hdA
  obtain ⟨B, hBA, hIB, hPB, hSB, UB, b₀, bₙ, β, pB, hdB,
    hUB, hβ, hEB, hUB₀, hUBₙ, hpB₀, hpBₙ, hcB, hsB⟩ :=
    reverseFactorizationChain U_Z U₁ g hg hn A UA a₀ aₙ α pA
      hEA hUA₀ hUAₙ hpA₀ hpAₙ hcA hsA
  let := hIB
  let := hPB
  let := hSB
  let := hdB
  obtain ⟨m, hm, C, hIC, hPC, hSC, UC, c₀, cₘ, γ, pC, hdC,
    hEC, hUC₀, hUCₘ, hpC₀, hpCₘ, hcC, hsC⟩ := hSecond
  let := hIC
  let := hPC
  let := hSC
  let := hdC
  obtain ⟨i, hiOver, hi, _⟩ := hg.2.2.2
  obtain ⟨hdi, hcancel⟩ := concatenatedChainRationalMap g i hi
  let := hdi
  let qC := fun j => i.symm.toRationalMap.comp (pC j)
  have hdqC : ∀ j, (qC j).IsDominant := fun j => inferInstance
  let := hdqC
  have hcqC (j : Fin m) :
      qC j.succ = (qC j.castSucc).comp (γ j).toRationalMap := by
    dsimp [qC]
    rw [hcC, Scheme.RationalMap.comp_assoc]
  have hpqCₘ : qC (Fin.last m) = ψ.comp (eqToHom cₘ.symm).left.toRationalMap := by
    have hgi : i.symm.toRationalMap.comp g.left.toRationalMap = Scheme.RationalMap.id W₁.left := by
      simpa only [Category.comp_id, Over.id_left] using hcancel W₁ (𝟙 W₁)
    have hh₂ : (h₂ ≫ eqToHom cₘ.symm).left.toRationalMap =
        (g.left.toRationalMap.comp ψ).comp (eqToHom cₘ.symm).left.toRationalMap := by
      rw [Scheme.RationalMap.comp_toRationalMap, hψ]
      rfl
    dsimp [qC]
    rw [hpCₘ, hh₂, ← Scheme.RationalMap.comp_assoc]
    simp only [← Scheme.RationalMap.comp_assoc, hgi, Scheme.RationalMap.id_comp]
  have comp_transport {X Y : Over 𝐒} [IsIntegral X.left] [IsIntegral Y.left] (e : X = Y)
      (r : W₁.left.RationalMap Y.left) [r.IsDominant] :
      r.comp (eqToHom e.symm).left.toRationalMap = e.symm ▸ r := by
    subst Y
    simp
  have transport_coherence {D : Type 1} (F : D → Type) {X Y Z : D}
      (h : X = Y) (k : Z = Y) (v : F Y) :
      h.symm ▸ v = (h.trans k.symm).symm ▸ (k.symm ▸ v) := by
    subst Y
    subst Z
    rfl
  have preimage_transport {X Y : Over 𝐒} (e : X = Y) (U : Y.left.Opens) :
      (eqToHom e).left ⁻¹ᵁ U = e.symm ▸ U := by
    subst Y
    simp
  have hpqC₀ : qC 0 = c₀.symm ▸ i.symm.toRationalMap := by
    dsimp [qC]
    rw [hpC₀]
    exact comp_transport c₀ _
  -- Standard dependent tuples package the existing stage data only locally.
  let Base := {X : Over 𝐒 // IsIntegral X.left ∧ IsProper X.hom ∧ Smooth X.hom}
  let instI : ∀ X : Base, IsIntegral X.val.left := fun X => X.property.1
  let instP : ∀ X : Base, IsProper X.val.hom := fun X => X.property.2.1
  let instS : ∀ X : Base, Smooth X.val.hom := fun X => X.property.2.2
  let := instI
  let := instP
  let := instS
  let Stage := Σ X : Base,
    {up : X.val.left.Opens × W₁.left.RationalMap X.val.left //
      IsToroidalEmbedding X.val up.1 ∧ up.2.IsDominant}
  let pack := fun (X : Over 𝐒) (hI : IsIntegral X.left) (hP : IsProper X.hom)
      (hS : Smooth X.hom) (U : X.left.Opens) (p : W₁.left.RationalMap X.left)
      (hE : @IsToroidalEmbedding X hI inferInstance inferInstance inferInstance U)
      (hd : p.IsDominant) =>
    (⟨⟨X, hI, hP, hS⟩, ⟨(U, p), hE, hd⟩⟩ : Stage)
  let d := fun j => pack (B j) (hIB j) (hPB j) (hSB j) (UB j) (pB j) (hEB j) (hdB j)
  let e := fun j => pack (C j) (hIC j) (hPC j) (hSC j) (UC j) (qC j) (hEC j) (hdqC j)
  have pack_eq (X Y : Over 𝐒) (hIX : IsIntegral X.left) (hPX : IsProper X.hom)
      (hSX : Smooth X.hom) (hIY : IsIntegral Y.left) (hPY : IsProper Y.hom)
      (hSY : Smooth Y.hom) (U : X.left.Opens) (V : Y.left.Opens)
      (p : W₁.left.RationalMap X.left) (q : W₁.left.RationalMap Y.left)
      (hEU : @IsToroidalEmbedding X hIX inferInstance inferInstance inferInstance U)
      (hEV : @IsToroidalEmbedding Y hIY inferInstance inferInstance inferInstance V)
      (hdp : p.IsDominant) (hdq : q.IsDominant) (h : X = Y)
      (hU : U = h.symm ▸ V) (hp : p = h.symm ▸ q) :
      pack X hIX hPX hSX U p hEU hdp = pack Y hIY hPY hSY V q hEV hdq := by
    subst Y
    cases hU
    cases hp
    rfl
  have hjoin : d (Fin.last n) = e 0 := by
    refine pack_eq (B (Fin.last n)) (C 0) (hIB _) (hPB _) (hSB _)
      (hIC _) (hPC _) (hSC _) (UB _) (UC _) (pB _) (qC _)
      (hEB _) (hEC _) (hdB _) (hdqC _) (bₙ.trans c₀.symm) ?_ ?_
    · rw [hUBₙ, hUC₀, preimage_transport, preimage_transport]
      exact transport_coherence (fun X : Over 𝐒 => X.left.Opens) bₙ c₀ U_Z
    · rw [hpBₙ i hiOver hi, hpqC₀]
      exact transport_coherence (fun X : Over 𝐒 => W₁.left.RationalMap X.left)
        bₙ c₀ i.symm.toRationalMap
  let edge : Stage → Stage → Prop := fun a b =>
    let := a.2.property.2
    ∃ φ : a.1.val.left.PartialIso b.1.val.left,
      b.2.val.2 = a.2.val.2.comp φ.toRationalMap ∧
            φ.IsOver (a.1.val).hom (b.1.val).hom ∧
            φ.source = a.2.val.1 ∧
            φ.target = b.2.val.1 ∧
            IsToroidalBirationalMap (a.2.val.1) (b.2.val.1) φ.toRationalMap ∧
            ((∃ e : a.1.val ≅ b.1.val,
                φ.toRationalMap = e.hom.left.toRationalMap) ∨
              (∃ (C : (b.1.val).left.IdealSheafData)
                  (k : a.1.val ⟶ b.1.val),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (b.1.val).hom) ∧
                Disjoint (C.support : Set (b.1.val).left)
                  (b.2.val.1 : Set (b.1.val).left) ∧
                φ.toRationalMap = k.left.toRationalMap ∧
                ∃ e : (a.1.val).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = k.left) ∨
              (∃ (C : (a.1.val).left.IdealSheafData)
                  (k : b.1.val ⟶ a.1.val),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (a.1.val).hom) ∧
                Disjoint (C.support : Set (a.1.val).left)
                  (a.2.val.1 : Set (a.1.val).left) ∧
                φ.symm.toRationalMap = k.left.toRationalMap ∧
                ∃ e : (b.1.val).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = k.left))
  have hedged (j : Fin n) : edge (d j.castSucc) (d j.succ) :=
    ⟨β j, hcB j, hsB j⟩
  have hedgee (j : Fin m) : edge (e j.castSucc) (e j.succ) :=
    ⟨γ j, hcqC j, hsC j⟩
  have splice : ∀ (n m : ℕ) (a : Fin (n + 1) → Stage) (b : Fin (m + 1) → Stage),
      a (Fin.last n) = b 0 →
      (∀ j : Fin n, edge (a j.castSucc) (a j.succ)) →
      (∀ j : Fin m, edge (b j.castSucc) (b j.succ)) →
      ∃ c : Fin (n + m + 1) → Stage,
        c 0 = a 0 ∧ c (Fin.last (n + m)) = b (Fin.last m) ∧
        ∀ j : Fin (n + m), edge (c j.castSucc) (c j.succ) := by
    intro n
    induction n with
    | zero =>
      intro m a b hab ha hb
      rw [Nat.zero_add]
      exact ⟨b, hab.symm, rfl, hb⟩
    | succ n ih =>
      intro m a b hab ha hb
      obtain ⟨c, hc₀, hcLast, hc⟩ := ih m (fun j => a j.succ) b hab
        (fun j => ha j.succ) hb
      have hfirst : edge (a 0) (c 0) := by
        rw [hc₀]
        exact ha 0
      have hresult : ∃ c' : Fin ((n + m) + 1 + 1) → Stage,
          c' 0 = a 0 ∧ c' (Fin.last ((n + m) + 1)) = b (Fin.last m) ∧
          ∀ j : Fin ((n + m) + 1), edge (c' j.castSucc) (c' j.succ) := by
        refine ⟨Fin.cons (a 0) c, by simp, ?_, ?_⟩
        · simpa using hcLast
        · intro j
          refine Fin.cases ?_ (fun k => ?_) j
          · simpa using hfirst
          · simpa using hc k
      have hnm : n + 1 + m = n + m + 1 := by omega
      rw [hnm]
      exact hresult
  obtain ⟨t, ht₀, htLast, ht⟩ := splice n m d e hjoin hedged hedgee
  let V := fun j => (t j).1.val
  let hI : ∀ j, IsIntegral (V j).left := fun j => (t j).1.property.1
  let hP : ∀ j, IsProper (V j).hom := fun j => (t j).1.property.2.1
  let hS : ∀ j, Smooth (V j).hom := fun j => (t j).1.property.2.2
  let := hI
  let := hP
  let := hS
  let U := fun j => (t j).2.val.1
  let p := fun j => (t j).2.val.2
  let hd : ∀ j, (p j).IsDominant := fun j => (t j).2.property.2
  let := hd
  choose φ hc hs using ht
  have e₀ : V 0 = W₁ := (congrArg (fun s : Stage => s.1.val) ht₀).trans b₀
  have eLast : V (Fin.last (n + m)) = W₂ :=
    (congrArg (fun s : Stage => s.1.val) htLast).trans cₘ
  refine ⟨n + m, by omega, V, hI, hP, hS, U, e₀, eLast, φ, p, hd,
    (fun j => (t j).2.property.1), ?_, ?_, ?_, ?_, hc, hs⟩
  · have move_open (s t : Stage) (h : s = t) (Y : Over 𝐒)
        (e : t.1.val = Y) (A : Y.left.Opens)
        (hu : t.2.val.1 = (eqToHom e).left ⁻¹ᵁ A) :
        s.2.val.1 = (eqToHom ((congrArg (fun s : Stage => s.1.val) h).trans e)).left ⁻¹ᵁ A := by
      subst t
      exact hu
    exact move_open _ _ ht₀ W₁ b₀ U₁ hUB₀
  · have move_open (s t : Stage) (h : s = t) (Y : Over 𝐒)
        (e : t.1.val = Y) (A : Y.left.Opens)
        (hu : t.2.val.1 = (eqToHom e).left ⁻¹ᵁ A) :
        s.2.val.1 = (eqToHom ((congrArg (fun s : Stage => s.1.val) h).trans e)).left ⁻¹ᵁ A := by
      subst t
      exact hu
    exact move_open _ _ htLast W₂ cₘ U₂ hUCₘ
  · have move_map (s t : Stage) (h : s = t) (Y : Over 𝐒)
        (e : t.1.val = Y) (r : W₁ ⟶ Y)
        (hp : t.2.val.2 = (r ≫ eqToHom e.symm).left.toRationalMap) :
        s.2.val.2 = (r ≫ eqToHom ((congrArg (fun s : Stage => s.1.val) h).trans e).symm).left.toRationalMap := by
      subst t
      exact hp
    simpa using move_map _ _ ht₀ W₁ b₀ (𝟙 W₁) (by simpa using hpB₀)
  · have move_map (s t : Stage) (h : s = t)
        (e : t.1.val = W₂)
        (hp : t.2.val.2 = ψ.comp (eqToHom e.symm).left.toRationalMap) :
        s.2.val.2 = ψ.comp (eqToHom ((congrArg (fun s : Stage => s.1.val) h).trans e).symm).left.toRationalMap := by
      subst t
      exact hp
    exact move_map _ _ htLast cₘ hpqCₘ

/-- Reverse a factorization of `g`, then concatenate a factorization of `g ≫ f`.
All hypotheses and the conclusion concern the actual geometric chains. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.reverse_concatenate.concatenate_factorization_chains"]
theorem concatenateFactorizationChains
    [Smooth W₂.hom]
    {Z : Over 𝐒} [IsIntegral Z.left] [IsProper Z.hom] [Smooth Z.hom]
    (U_Z : Z.left.Opens) (U₁ : W₁.left.Opens) (U₂ : W₂.left.Opens)
    (g : Z ⟶ W₁) (f : W₁ ⟶ W₂)
    (hg : IsToroidalMorphism U_Z U₁ g) (_hf : IsToroidalMorphism U₁ U₂ f)
    (hFirst : ∃ (ℓ : ℕ), 1 ≤ ℓ ∧
      ∃ (V : Fin (ℓ + 1) → Over 𝐒)
        (hIntegral : ∀ j, IsIntegral (V j).left)
        (hProper : ∀ j, IsProper (V j).hom)
        (hSmooth : ∀ j, Smooth (V j).hom),
        letI : ∀ j, IsIntegral (V j).left := hIntegral
        letI : ∀ j, IsProper (V j).hom := hProper
        letI : ∀ j, Smooth (V j).hom := hSmooth
        ∃ (U : ∀ j, (V j).left.Opens)
          (e₀ : V 0 = Z) (eℓ : V (Fin.last ℓ) = W₁)
          (φ : ∀ j : Fin ℓ, (V j.castSucc).left.PartialIso (V j.succ).left)
          (p : ∀ j, Z.left.RationalMap (V j).left)
          (hDominant : ∀ j, (p j).IsDominant),
          letI : ∀ j, (p j).IsDominant := hDominant
          (∀ j, IsToroidalEmbedding (V j) (U j)) ∧
          U 0 = (eqToHom e₀).left ⁻¹ᵁ U_Z ∧
          U (Fin.last ℓ) = (eqToHom eℓ).left ⁻¹ᵁ U₁ ∧
          p 0 = (eqToHom e₀.symm).left.toRationalMap ∧
          p (Fin.last ℓ) = (g ≫ eqToHom eℓ.symm).left.toRationalMap ∧
          (∀ j : Fin ℓ,
            p j.succ = (p j.castSucc).comp (φ j).toRationalMap) ∧
          (∀ j : Fin ℓ,
            (φ j).IsOver (V j.castSucc).hom (V j.succ).hom ∧
            (φ j).source = U j.castSucc ∧
            (φ j).target = U j.succ ∧
            IsToroidalBirationalMap (U j.castSucc) (U j.succ) (φ j).toRationalMap ∧
            ((∃ e : V j.castSucc ≅ V j.succ,
                (φ j).toRationalMap = e.hom.left.toRationalMap) ∨
              (∃ (C : (V j.succ).left.IdealSheafData)
                  (b : V j.castSucc ⟶ V j.succ),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (V j.succ).hom) ∧
                Disjoint (C.support : Set (V j.succ).left)
                  (U j.succ : Set (V j.succ).left) ∧
                (φ j).toRationalMap = b.left.toRationalMap ∧
                ∃ e : (V j.castSucc).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = b.left) ∨
              (∃ (C : (V j.castSucc).left.IdealSheafData)
                  (b : V j.succ ⟶ V j.castSucc),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (V j.castSucc).hom) ∧
                Disjoint (C.support : Set (V j.castSucc).left)
                  (U j.castSucc : Set (V j.castSucc).left) ∧
                (φ j).symm.toRationalMap = b.left.toRationalMap ∧
                ∃ e : (V j.succ).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = b.left))))
    (hSecond : ∃ (ℓ : ℕ), 1 ≤ ℓ ∧
      ∃ (V : Fin (ℓ + 1) → Over 𝐒)
        (hIntegral : ∀ j, IsIntegral (V j).left)
        (hProper : ∀ j, IsProper (V j).hom)
        (hSmooth : ∀ j, Smooth (V j).hom),
        letI : ∀ j, IsIntegral (V j).left := hIntegral
        letI : ∀ j, IsProper (V j).hom := hProper
        letI : ∀ j, Smooth (V j).hom := hSmooth
        ∃ (U : ∀ j, (V j).left.Opens)
          (e₀ : V 0 = Z) (eℓ : V (Fin.last ℓ) = W₂)
          (φ : ∀ j : Fin ℓ, (V j.castSucc).left.PartialIso (V j.succ).left)
          (p : ∀ j, Z.left.RationalMap (V j).left)
          (hDominant : ∀ j, (p j).IsDominant),
          letI : ∀ j, (p j).IsDominant := hDominant
          (∀ j, IsToroidalEmbedding (V j) (U j)) ∧
          U 0 = (eqToHom e₀).left ⁻¹ᵁ U_Z ∧
          U (Fin.last ℓ) = (eqToHom eℓ).left ⁻¹ᵁ U₂ ∧
          p 0 = (eqToHom e₀.symm).left.toRationalMap ∧
          p (Fin.last ℓ) = ((g ≫ f) ≫ eqToHom eℓ.symm).left.toRationalMap ∧
          (∀ j : Fin ℓ,
            p j.succ = (p j.castSucc).comp (φ j).toRationalMap) ∧
          (∀ j : Fin ℓ,
            (φ j).IsOver (V j.castSucc).hom (V j.succ).hom ∧
            (φ j).source = U j.castSucc ∧
            (φ j).target = U j.succ ∧
            IsToroidalBirationalMap (U j.castSucc) (U j.succ) (φ j).toRationalMap ∧
            ((∃ e : V j.castSucc ≅ V j.succ,
                (φ j).toRationalMap = e.hom.left.toRationalMap) ∨
              (∃ (C : (V j.succ).left.IdealSheafData)
                  (b : V j.castSucc ⟶ V j.succ),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (V j.succ).hom) ∧
                Disjoint (C.support : Set (V j.succ).left)
                  (U j.succ : Set (V j.succ).left) ∧
                (φ j).toRationalMap = b.left.toRationalMap ∧
                ∃ e : (V j.castSucc).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = b.left) ∨
              (∃ (C : (V j.castSucc).left.IdealSheafData)
                  (b : V j.succ ⟶ V j.castSucc),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (V j.castSucc).hom) ∧
                Disjoint (C.support : Set (V j.castSucc).left)
                  (U j.castSucc : Set (V j.castSucc).left) ∧
                (φ j).symm.toRationalMap = b.left.toRationalMap ∧
                ∃ e : (V j.succ).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = b.left)))) :
    ∃ (ℓ : ℕ), 1 ≤ ℓ ∧
      ∃ (V : Fin (ℓ + 1) → Over 𝐒)
        (hIntegral : ∀ j, IsIntegral (V j).left)
        (hProper : ∀ j, IsProper (V j).hom)
        (hSmooth : ∀ j, Smooth (V j).hom),
        letI : ∀ j, IsIntegral (V j).left := hIntegral
        letI : ∀ j, IsProper (V j).hom := hProper
        letI : ∀ j, Smooth (V j).hom := hSmooth
        ∃ (U : ∀ j, (V j).left.Opens)
          (e₀ : V 0 = W₁) (eℓ : V (Fin.last ℓ) = W₂)
          (φ : ∀ j : Fin ℓ, (V j.castSucc).left.PartialIso (V j.succ).left)
          (p : ∀ j, W₁.left.RationalMap (V j).left)
          (hDominant : ∀ j, (p j).IsDominant),
          letI : ∀ j, (p j).IsDominant := hDominant
          (∀ j, IsToroidalEmbedding (V j) (U j)) ∧
          U 0 = (eqToHom e₀).left ⁻¹ᵁ U₁ ∧
          U (Fin.last ℓ) = (eqToHom eℓ).left ⁻¹ᵁ U₂ ∧
          p 0 = (eqToHom e₀.symm).left.toRationalMap ∧
          p (Fin.last ℓ) = (f ≫ eqToHom eℓ.symm).left.toRationalMap ∧
          (∀ j : Fin ℓ,
            p j.succ = (p j.castSucc).comp (φ j).toRationalMap) ∧
          (∀ j : Fin ℓ,
            (φ j).IsOver (V j.castSucc).hom (V j.succ).hom ∧
            (φ j).source = U j.castSucc ∧
            (φ j).target = U j.succ ∧
            IsToroidalBirationalMap (U j.castSucc) (U j.succ) (φ j).toRationalMap ∧
            ((∃ e : V j.castSucc ≅ V j.succ,
                (φ j).toRationalMap = e.hom.left.toRationalMap) ∨
              (∃ (C : (V j.succ).left.IdealSheafData)
                  (b : V j.castSucc ⟶ V j.succ),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (V j.succ).hom) ∧
                Disjoint (C.support : Set (V j.succ).left)
                  (U j.succ : Set (V j.succ).left) ∧
                (φ j).toRationalMap = b.left.toRationalMap ∧
                ∃ e : (V j.castSucc).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = b.left) ∨
              (∃ (C : (V j.castSucc).left.IdealSheafData)
                  (b : V j.succ ⟶ V j.castSucc),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (V j.castSucc).hom) ∧
                Disjoint (C.support : Set (V j.castSucc).left)
                  (U j.castSucc : Set (V j.castSucc).left) ∧
                (φ j).symm.toRationalMap = b.left.toRationalMap ∧
                ∃ e : (V j.succ).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = b.left))) := by
  obtain ⟨i, _, hi, _⟩ := hg.2.2.2
  obtain ⟨i', _, hi', _⟩ := _hf.2.2.2
  have hgd : g.left.toRationalMap.IsDominant := by
    rw [hi]
    apply (i.toPartialMap.isDominant_toRationalMap_iff).2
    change IsDominant (i.iso.hom ≫ i.target.ι)
    have : IsDominant i.target.ι := Opens.isDominant_ι i.dense_target
    infer_instance
  have hfd : f.left.toRationalMap.IsDominant := by
    rw [hi']
    apply (i'.toPartialMap.isDominant_toRationalMap_iff).2
    change IsDominant (i'.iso.hom ≫ i'.target.ι)
    have : IsDominant i'.target.ι := Opens.isDominant_ι i'.dense_target
    infer_instance
  have hψ : g.left.toRationalMap.comp f.left.toRationalMap = (g ≫ f).left.toRationalMap := by
    rw [Scheme.RationalMap.comp_toRationalMap]
    rfl
  obtain ⟨ℓ, hℓ, V, hI, hP, hS, U, e₀, eℓ, φ, p, hd, hE, hU₀, hUℓ, hp₀, hpℓ, hc, hs⟩ :=
    concatenateFactorizationChainsRational U_Z U₁ U₂ g (g ≫ f) hg f.left.toRationalMap hψ
      hFirst hSecond
  refine ⟨ℓ, hℓ, V, hI, hP, hS, U, e₀, eℓ, φ, p, hd, hE, hU₀, hUℓ, hp₀, ?_, hc, hs⟩
  rw [hpℓ, Scheme.RationalMap.comp_toRationalMap]
  rfl

end HodgeAtoms
