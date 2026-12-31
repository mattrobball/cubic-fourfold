module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Scheme.BlowUp.Defs

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

private theorem reverseFactorizationChain_dominant {X Y : Scheme}
    (i : X.PartialIso Y) : i.toRationalMap.IsDominant := by
  apply (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr
  change IsDominant (i.iso.hom ≫ i.target.ι)
  have : IsDominant i.target.ι := Opens.isDominant_ι i.dense_target
  infer_instance

private theorem reverseFactorizationChain_inverse {X Y : Scheme}
    [IsIntegral X] [IsIntegral Y] (i : X.PartialIso Y)
    [i.symm.toRationalMap.IsDominant] :
    i.symm.toRationalMap.comp i.toRationalMap = Scheme.RationalMap.id Y := by
  have : IsDominant i.symm.toPartialMap.hom :=
    (Scheme.PartialMap.isDominant_toRationalMap_iff _).mp inferInstance
  rw [Scheme.RationalMap.toRationalMap_comp]
  have hpartial : i.symm.toPartialMap.comp i.toPartialMap =
      (Scheme.PartialMap.id Y).restrict i.target i.dense_target (by simp [Scheme.PartialMap.id]) := by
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
      change _ = (Y.isoOfEq hD).hom ≫
        Y.homOfLE (show i.target ≤ ⊤ from le_top) ≫ (⊤ : Y.Opens).ι
      rw [Scheme.homOfLE_ι, Scheme.isoOfEq_hom_ι]
  rw [hpartial]
  exact Scheme.PartialMap.restrict_toRationalMap _ _ _ _

private theorem reverseFactorizationChain_forwardInverse {X Y : Scheme}
    [IsIntegral X] [IsIntegral Y] (i : X.PartialIso Y)
    [i.toRationalMap.IsDominant] :
    i.toRationalMap.comp i.symm.toRationalMap = Scheme.RationalMap.id X := by
  have h : i.symm.symm = i := by cases i; rfl
  have : i.symm.symm.toRationalMap.IsDominant := reverseFactorizationChain_dominant _
  simpa only [h] using reverseFactorizationChain_inverse i.symm

private theorem reverseFactorizationChain_toroidalSymm
    {X Y : Over 𝐒} [IsIntegral X.left] [IsProper X.hom] [Smooth X.hom]
    [IsIntegral Y.left] [IsProper Y.hom] [Smooth Y.hom]
    {A : X.left.Opens} {B : Y.left.Opens} (i : X.left.PartialIso Y.left)
    (hi : i.IsOver X.hom Y.hom)
    (h : IsToroidalBirationalMap A B i.toRationalMap) :
    IsToroidalBirationalMap B A i.symm.toRationalMap := by
  let {X Y : Scheme} (i : X.PartialIso Y) : i.toRationalMap.IsDominant :=
    reverseFactorizationChain_dominant i
  rcases h with ⟨hX, hY, _, Z, hZi, hZs, hZf, hZq, hZp, UZ, z₁, z₂, hz₁, hz₂, he⟩
  let := hZi
  let := hZs
  let := hZf
  let := hZq
  have hz₁d : z₁.left.toRationalMap.IsDominant := by
    rcases hz₁.2.2.2 with ⟨k, _, hk, _⟩
    rw [hk]
    infer_instance
  have hz₂d : z₂.left.toRationalMap.IsDominant := by
    rcases hz₂.2.2.2 with ⟨k, _, hk, _⟩
    rw [hk]
    infer_instance
  let := hz₁d
  let := hz₂d
  refine ⟨hY, hX, ⟨i.symm, hi.symm, rfl⟩, Z, hZi, hZs, hZf, hZq, hZp,
    UZ, z₂, z₁, hz₂, hz₁, ?_⟩
  simp only [← he, Scheme.RationalMap.comp_assoc,
    reverseFactorizationChain_forwardInverse i, Scheme.RationalMap.comp_id]

/-- The two adjacent indices of a reversed finite chain are the reversed endpoints
of the corresponding original edge. These equalities are the index transports needed
when reversing the source and target of each partial isomorphism. -/
private theorem reverseFactorizationChain_edgeIndices {ℓ : ℕ} (j : Fin ℓ) :
    (j.castSucc).rev = j.rev.succ ∧ (j.succ).rev = j.rev.castSucc := by
  exact ⟨Fin.rev_castSucc j, Fin.rev_succ j⟩

/-- One edge of a reversed factorization chain: for an edge `j` of the reversed chain,
the inverse of the original edge `j.rev` is a step of the same kind (an isomorphism, or a
blowup and blowdown exchanged), and the cumulative rational maps `p (rev ·) ∘ i⁻¹` of the
reversed chain compose along it. -/
theorem reverseFactorizationChain_edge
    {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    {ℓ : ℕ} (V : Fin (ℓ + 1) → Over 𝐒)
    [∀ j, IsIntegral (V j).left] [∀ j, IsProper (V j).hom] [∀ j, Smooth (V j).hom]
    (U : ∀ j, (V j).left.Opens)
    (φ : ∀ j : Fin ℓ, (V j.castSucc).left.PartialIso (V j.succ).left)
    (p : ∀ j, X.RationalMap (V j).left)
    [∀ j, (p j).IsDominant]
    (i : X.PartialIso Y)
    (hCompose : ∀ j : Fin ℓ,
      p j.succ = (p j.castSucc).comp (φ j).toRationalMap)
    (hStep : ∀ j : Fin ℓ,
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
            e.hom ≫ C.blowUpπ = b.left)))
    (j : Fin ℓ) :
    ∃ ψ : (V j.castSucc.rev).left.PartialIso (V j.succ.rev).left,
      HEq ψ (φ j.rev).symm ∧
      i.symm.toRationalMap.comp (p j.succ.rev) =
        (i.symm.toRationalMap.comp (p j.castSucc.rev)).comp ψ.toRationalMap ∧
      ψ.IsOver (V j.castSucc.rev).hom (V j.succ.rev).hom ∧
      ψ.source = U j.castSucc.rev ∧ ψ.target = U j.succ.rev ∧
      IsToroidalBirationalMap (U j.castSucc.rev) (U j.succ.rev) ψ.toRationalMap ∧
      ((∃ e : V j.castSucc.rev ≅ V j.succ.rev,
          ψ.toRationalMap = e.hom.left.toRationalMap) ∨
        (∃ (C : (V j.succ.rev).left.IdealSheafData)
            (b : V j.castSucc.rev ⟶ V j.succ.rev),
          C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ (V j.succ.rev).hom) ∧
          Disjoint (C.support : Set (V j.succ.rev).left) (U j.succ.rev : Set _) ∧
          ψ.toRationalMap = b.left.toRationalMap ∧
          ∃ e : (V j.castSucc.rev).left ≅ C.blowUp,
            e.hom ≫ C.blowUpπ = b.left) ∨
        (∃ (C : (V j.castSucc.rev).left.IdealSheafData)
            (b : V j.succ.rev ⟶ V j.castSucc.rev),
          C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ (V j.castSucc.rev).hom) ∧
          Disjoint (C.support : Set (V j.castSucc.rev).left) (U j.castSucc.rev : Set _) ∧
          ψ.symm.toRationalMap = b.left.toRationalMap ∧
          ∃ e : (V j.succ.rev).left ≅ C.blowUp,
            e.hom ≫ C.blowUpπ = b.left)) := by
  let {X Y : Scheme} (i : X.PartialIso Y) : i.toRationalMap.IsDominant :=
    reverseFactorizationChain_dominant i
  rw [Fin.rev_castSucc, Fin.rev_succ]
  refine ⟨(φ j.rev).symm, HEq.rfl, ?_, (hStep j.rev).1.symm,
    (hStep j.rev).2.2.1, (hStep j.rev).2.1,
    reverseFactorizationChain_toroidalSymm _ (hStep j.rev).1 (hStep j.rev).2.2.2.1, ?_⟩
  · have hcl : ∀ (a b : X ⤏ (V j.rev.succ).left) [a.IsDominant] [b.IsDominant]
        (g : (V j.rev.succ).left ⤏ (V j.rev.castSucc).left), a = b → a.comp g = b.comp g := by
      intro a b _ _ g h
      subst h
      rfl
    have key : (p j.rev.succ).comp (φ j.rev).symm.toRationalMap = p j.rev.castSucc := by
      rw [hcl _ _ _ (hCompose j.rev), Scheme.RationalMap.comp_assoc,
        reverseFactorizationChain_forwardInverse (φ j.rev), Scheme.RationalMap.comp_id]
    rw [Scheme.RationalMap.comp_assoc]
    simp only [key]
  · rcases (hStep j.rev).2.2.2.2 with ⟨e, he⟩ | hb | hb
    · left
      refine ⟨e.symm, ?_⟩
      have ecomp : e.hom.left.toRationalMap.comp e.inv.left.toRationalMap =
          Scheme.RationalMap.id (V j.rev.castSucc).left := by
        rw [Scheme.RationalMap.comp_toRationalMap]
        change (e.hom.left ≫ e.inv.left).toRationalMap = _
        simp [← Over.comp_left]
      calc
        (φ j.rev).symm.toRationalMap =
            (φ j.rev).symm.toRationalMap.comp
              (e.hom.left.toRationalMap.comp e.inv.left.toRationalMap) := by
          rw [ecomp, Scheme.RationalMap.comp_id]
        _ = e.inv.left.toRationalMap := by
          simp only [← he, ← Scheme.RationalMap.comp_assoc,
            reverseFactorizationChain_inverse (φ j.rev), Scheme.RationalMap.id_comp]
    · exact Or.inr (Or.inr hb)
    · exact Or.inr (Or.inl hb)

variable {W₁ W₂ : Over 𝐒}
  [IsIntegral W₁.left] [IsProper W₁.hom] [Smooth W₁.hom]
  [IsIntegral W₂.left] [IsProper W₂.hom] [Smooth W₂.hom]

/-- Reverse a nonempty geometric factorization chain for a proper toroidal morphism `q`.
The given chain is the explicit data `V`, `U`, `φ`, `p`. The reversed chain has stages
`V' j = V (Fin.rev j)`, opens `U' j = U (Fin.rev j)` and adjacent maps
`φ' j = (φ (Fin.rev j)).symm` (heterogeneous equalities, since the stage types agree only
propositionally), so a blowup step becomes a blowdown step and conversely. Its cumulative
rational maps start at the identity of `W₂`, and its last one is the inverse of the
birational map induced by `q`: it equals `i.symm.toRationalMap` for every partial
isomorphism `i` over `Spec ℂ` whose rational map is that of `q`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.reverse_concatenate.reverse_factorization_chain"]
theorem reverseFactorizationChain
    (U₁ : W₁.left.Opens) (U₂ : W₂.left.Opens)
    (q : W₁ ⟶ W₂) (hq : IsToroidalMorphism U₁ U₂ q)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (V : Fin (ℓ + 1) → Over 𝐒)
    [∀ j, IsIntegral (V j).left] [∀ j, IsProper (V j).hom] [∀ j, Smooth (V j).hom]
    (U : ∀ j, (V j).left.Opens)
    (e₀ : V 0 = W₁) (eℓ : V (Fin.last ℓ) = W₂)
    (φ : ∀ j : Fin ℓ, (V j.castSucc).left.PartialIso (V j.succ).left)
    (p : ∀ j, W₁.left.RationalMap (V j).left)
    [∀ j, (p j).IsDominant]
    (hEmbedding : ∀ j, IsToroidalEmbedding (V j) (U j))
    (hU₀ : U 0 = (eqToHom e₀).left ⁻¹ᵁ U₁)
    (hUℓ : U (Fin.last ℓ) = (eqToHom eℓ).left ⁻¹ᵁ U₂)
    (hp₀ : p 0 = (eqToHom e₀.symm).left.toRationalMap)
    (hpℓ : p (Fin.last ℓ) = (q ≫ eqToHom eℓ.symm).left.toRationalMap)
    (hCompose : ∀ j : Fin ℓ,
      p j.succ = (p j.castSucc).comp (φ j).toRationalMap)
    (hStep : ∀ j : Fin ℓ,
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
                  e.hom ≫ C.blowUpπ = b.left))) :
    ∃ (V' : Fin (ℓ + 1) → Over 𝐒) (_hV' : ∀ j, V' j = V j.rev)
      (hIntegral : ∀ j, IsIntegral (V' j).left)
      (hProper : ∀ j, IsProper (V' j).hom)
      (hSmooth : ∀ j, Smooth (V' j).hom),
      letI : ∀ j, IsIntegral (V' j).left := hIntegral
      letI : ∀ j, IsProper (V' j).hom := hProper
      letI : ∀ j, Smooth (V' j).hom := hSmooth
      ∃ (U' : ∀ j, (V' j).left.Opens)
        (e₀' : V' 0 = W₂) (eℓ' : V' (Fin.last ℓ) = W₁)
        (φ' : ∀ j : Fin ℓ, (V' j.castSucc).left.PartialIso (V' j.succ).left)
        (p' : ∀ j, W₂.left.RationalMap (V' j).left)
        (hDominant : ∀ j, (p' j).IsDominant),
        letI : ∀ j, (p' j).IsDominant := hDominant
        (∀ j, HEq (U' j) (U j.rev)) ∧
        (∀ j : Fin ℓ, HEq (φ' j) (φ j.rev).symm) ∧
        (∀ j, IsToroidalEmbedding (V' j) (U' j)) ∧
        U' 0 = (eqToHom e₀').left ⁻¹ᵁ U₂ ∧
        U' (Fin.last ℓ) = (eqToHom eℓ').left ⁻¹ᵁ U₁ ∧
        p' 0 = (eqToHom e₀'.symm).left.toRationalMap ∧
        (∀ i : W₁.left.PartialIso W₂.left, i.IsOver W₁.hom W₂.hom →
          q.left.toRationalMap = i.toRationalMap →
          p' (Fin.last ℓ) = eℓ'.symm ▸ i.symm.toRationalMap) ∧
        (∀ j : Fin ℓ,
          p' j.succ = (p' j.castSucc).comp (φ' j).toRationalMap) ∧
        (∀ j : Fin ℓ,
            (φ' j).IsOver (V' j.castSucc).hom (V' j.succ).hom ∧
            (φ' j).source = U' j.castSucc ∧
            (φ' j).target = U' j.succ ∧
            IsToroidalBirationalMap (U' j.castSucc) (U' j.succ) (φ' j).toRationalMap ∧
            ((∃ e : V' j.castSucc ≅ V' j.succ,
                (φ' j).toRationalMap = e.hom.left.toRationalMap) ∨
              (∃ (C : (V' j.succ).left.IdealSheafData)
                  (b : V' j.castSucc ⟶ V' j.succ),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (V' j.succ).hom) ∧
                Disjoint (C.support : Set (V' j.succ).left)
                  (U' j.succ : Set (V' j.succ).left) ∧
                (φ' j).toRationalMap = b.left.toRationalMap ∧
                ∃ e : (V' j.castSucc).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = b.left) ∨
              (∃ (C : (V' j.castSucc).left.IdealSheafData)
                  (b : V' j.succ ⟶ V' j.castSucc),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (V' j.castSucc).hom) ∧
                Disjoint (C.support : Set (V' j.castSucc).left)
                  (U' j.castSucc : Set (V' j.castSucc).left) ∧
                (φ' j).symm.toRationalMap = b.left.toRationalMap ∧
                ∃ e : (V' j.succ).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = b.left))) := by
  classical
  have _hℓ_pos : 0 < ℓ := lt_of_lt_of_le (by decide : 0 < 1) hℓ
  subst W₁
  subst W₂
  let {X Y : Scheme} (i : X.PartialIso Y) : i.toRationalMap.IsDominant :=
    reverseFactorizationChain_dominant i
  obtain ⟨i, hi, hqi, _⟩ := hq.2.2.2
  let V' (j : Fin (ℓ + 1)) := V j.rev
  let U' (j : Fin (ℓ + 1)) := U j.rev
  let p' (j : Fin (ℓ + 1)) := i.symm.toRationalMap.comp (p j.rev)
  have edge (j : Fin ℓ) :
      ∃ ψ : (V j.castSucc.rev).left.PartialIso (V j.succ.rev).left,
        HEq ψ (φ j.rev).symm ∧
        p' j.succ = (p' j.castSucc).comp ψ.toRationalMap ∧
        ψ.IsOver (V j.castSucc.rev).hom (V j.succ.rev).hom ∧
        ψ.source = U j.castSucc.rev ∧ ψ.target = U j.succ.rev ∧
        IsToroidalBirationalMap (U j.castSucc.rev) (U j.succ.rev) ψ.toRationalMap ∧
        ((∃ e : V j.castSucc.rev ≅ V j.succ.rev,
            ψ.toRationalMap = e.hom.left.toRationalMap) ∨
          (∃ (C : (V j.succ.rev).left.IdealSheafData)
              (b : V j.castSucc.rev ⟶ V j.succ.rev),
            C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ (V j.succ.rev).hom) ∧
            Disjoint (C.support : Set (V j.succ.rev).left) (U j.succ.rev : Set _) ∧
            ψ.toRationalMap = b.left.toRationalMap ∧
            ∃ e : (V j.castSucc.rev).left ≅ C.blowUp,
              e.hom ≫ C.blowUpπ = b.left) ∨
          (∃ (C : (V j.castSucc.rev).left.IdealSheafData)
              (b : V j.succ.rev ⟶ V j.castSucc.rev),
            C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ (V j.castSucc.rev).hom) ∧
            Disjoint (C.support : Set (V j.castSucc.rev).left) (U j.castSucc.rev : Set _) ∧
            ψ.symm.toRationalMap = b.left.toRationalMap ∧
            ∃ e : (V j.succ.rev).left ≅ C.blowUp,
              e.hom ≫ C.blowUpπ = b.left)) := by
    exact reverseFactorizationChain_edge V U φ p i hCompose hStep j
  choose φ' hφ' hc hs using edge
  have hd (j : Fin (ℓ + 1)) : (p' j).IsDominant := by
    dsimp [p']
    infer_instance
  have e₀' : V' 0 = V (Fin.last ℓ) := by simp [V']
  have eℓ' : V' (Fin.last ℓ) = V 0 := by simp [V']
  refine ⟨V', fun _ => rfl, (fun j => inferInstance), (fun j => inferInstance),
    (fun j => inferInstance), U', e₀', eℓ', φ', p', hd,
    (fun _ => HEq.rfl), hφ', (fun j => hEmbedding j.rev), ?_, ?_, ?_, ?_, hc, hs⟩
  · have h (j : Fin (ℓ + 1)) (e : j = Fin.last ℓ) :
        U j = (eqToHom (congrArg V e)).left ⁻¹ᵁ U₂ := by
      subst j
      simpa using hUℓ
    exact h _ (Fin.rev_zero ℓ)
  · have h (j : Fin (ℓ + 1)) (e : j = 0) :
        U j = (eqToHom (congrArg V e)).left ⁻¹ᵁ U₁ := by
      subst j
      simpa using hU₀
    exact h _ (Fin.rev_last ℓ)
  · have h (j : Fin (ℓ + 1)) (e : j = Fin.last ℓ) :
        i.symm.toRationalMap.comp (p j) =
          (eqToHom (congrArg V e).symm).left.toRationalMap := by
      subst j
      simpa [hpℓ, hqi, Scheme.RationalMap.id] using reverseFactorizationChain_inverse i
    exact h _ (Fin.rev_zero ℓ)
  · intro k hk hqk
    have hinv : i.symm.toRationalMap = k.symm.toRationalMap := by
      calc
        i.symm.toRationalMap = i.symm.toRationalMap.comp
            (k.toRationalMap.comp k.symm.toRationalMap) := by
          rw [reverseFactorizationChain_forwardInverse k, Scheme.RationalMap.comp_id]
        _ = k.symm.toRationalMap := by
          simp only [← hqk, hqi, ← Scheme.RationalMap.comp_assoc,
            reverseFactorizationChain_inverse i, Scheme.RationalMap.id_comp]
    have h (j : Fin (ℓ + 1)) (e : j = 0) :
        i.symm.toRationalMap.comp (p j) = (congrArg V e).symm ▸ k.symm.toRationalMap := by
      subst j
      have hp : p 0 = Scheme.RationalMap.id (V 0).left := by simpa using hp₀
      simpa only [hp, Scheme.RationalMap.comp_id] using hinv
    exact h _ (Fin.rev_last ℓ)

end HodgeAtoms
