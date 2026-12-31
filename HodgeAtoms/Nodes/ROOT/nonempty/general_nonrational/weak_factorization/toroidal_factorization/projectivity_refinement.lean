module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map
public import Hironaka.Scheme.BlowUp.Glue.Global
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_stage_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.reverse_concatenate.reverse_factorization_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.reverse_concatenate.concatenate_factorization_chains
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.rational_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map.api
import TauCeti.AlgebraicGeometry.Birational.PartialIso

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- The partial isomorphism of a scheme isomorphism has the rational map of the
isomorphism. -/
theorem partialIso_ofIso_toRationalMap {X Y : Scheme} (f : X ≅ Y) :
    (Scheme.PartialIso.ofIso f).toRationalMap = f.hom.toRationalMap := by
  have h : (Scheme.PartialIso.ofIso f).toPartialMap = f.hom.toPartialMap := by
    refine Scheme.PartialMap.ext (Scheme.PartialIso.ofIso f).toPartialMap
      f.hom.toPartialMap rfl ?_
    show (X.topIso ≪≫ f ≪≫ Y.topIso.symm).hom ≫ (⊤ : Y.Opens).ι =
      (X.isoOfEq (rfl : (⊤ : X.Opens) = ⊤)).hom ≫ (X.topIso.hom ≫ f.hom)
    simp
  change (Scheme.PartialIso.ofIso f).toPartialMap.toRationalMap = f.hom.toPartialMap.toRationalMap
  rw [h]

/-- Equal dominant rational maps have equal composites with a further rational map. -/
private theorem projectivityRefinement_comp_congr_left {X Y Z : Scheme}
    [IsIntegral X] [IsIntegral Y] {a b : X.RationalMap Y} [a.IsDominant] [b.IsDominant]
    (h : a = b) (c : Y.RationalMap Z) : a.comp c = b.comp c := by
  subst h
  rfl

/-- Splice two chains whose junction stages agree, keeping a predicate on the first part
and another on the second part. -/
private theorem projectivityRefinement_splice {α : Type*} (edge : α → α → Prop)
    (Pa Pb : α → Prop) :
    ∀ (n m : ℕ) (a : Fin (n + 1) → α) (b : Fin (m + 1) → α),
      a (Fin.last n) = b 0 →
      (∀ j : Fin n, edge (a j.castSucc) (a j.succ)) →
      (∀ j : Fin m, edge (b j.castSucc) (b j.succ)) →
      (∀ j, Pa (a j)) → (∀ j, Pb (b j)) →
      ∃ c : Fin (n + m + 1) → α,
        c 0 = a 0 ∧ c (Fin.last (n + m)) = b (Fin.last m) ∧
        (∀ j : Fin (n + m), edge (c j.castSucc) (c j.succ)) ∧
        ∃ j₀ : Fin (n + m + 1), (∀ j, j ≤ j₀ → Pa (c j)) ∧ (∀ j, j₀ ≤ j → Pb (c j)) := by
  intro n
  induction n with
  | zero =>
    intro m a b hab _ hb hPa hPb
    rw [Nat.zero_add]
    refine ⟨b, hab.symm, rfl, hb, 0, ?_, fun j _ => hPb j⟩
    intro j hj
    have hj0 : j = 0 := le_antisymm hj (Fin.zero_le _)
    subst hj0
    rw [← hab]
    exact hPa _
  | succ n ih =>
    intro m a b hab ha hb hPa hPb
    obtain ⟨c, hc₀, hcLast, hc, j₀, hc₁, hc₂⟩ := ih m (fun j => a j.succ) b hab
      (fun j => ha j.succ) hb (fun j => hPa j.succ) hPb
    have hfirst : edge (a 0) (c 0) := by
      rw [hc₀]
      exact ha 0
    have hresult : ∃ c' : Fin ((n + m) + 1 + 1) → α,
        c' 0 = a 0 ∧ c' (Fin.last ((n + m) + 1)) = b (Fin.last m) ∧
        (∀ j : Fin ((n + m) + 1), edge (c' j.castSucc) (c' j.succ)) ∧
        ∃ j₀ : Fin ((n + m) + 1 + 1), (∀ j, j ≤ j₀ → Pa (c' j)) ∧
          (∀ j, j₀ ≤ j → Pb (c' j)) := by
      refine ⟨Fin.cons (a 0) c, by simp, ?_, ?_, j₀.succ, ?_, ?_⟩
      · simpa using hcLast
      · intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · simpa using hfirst
        · simpa using hc k
      · intro j hj
        refine Fin.cases (fun _ => ?_) (fun k hk => ?_) j hj
        · simpa using hPa 0
        · simpa using hc₁ k (Fin.succ_le_succ_iff.mp hk)
      · intro j hj
        refine Fin.cases (fun h0 => ?_) (fun k hk => ?_) j hj
        · exact absurd h0 (by simp [Fin.le_def])
        · simpa using hc₂ k (Fin.succ_le_succ_iff.mp hk)
    have hnm : n + 1 + m = n + m + 1 := by omega
    rw [hnm]
    exact hresult

/-- A factorization chain from `W₁` to `W₂` with cumulative rational maps from `W₁`,
whose stages up to `j₀` map projectively to `W₁` (inverting the cumulative map) and from
`j₀` on map projectively to `W₂` (completing it to `ψ`), gives the partial-isomorphism
form of the refined factorization. -/
private theorem projectivityRefinement_partialIsoChain
    {W₁ W₂ : Over 𝐒}
    [IsIntegral W₁.left] [IsProper W₁.hom] [Smooth W₁.hom]
    [IsIntegral W₂.left] [IsProper W₂.hom] [Smooth W₂.hom]
    (U₁ : W₁.left.Opens) (U₂ : W₂.left.Opens)
    (ψ : W₁.left.RationalMap W₂.left) [ψ.IsDominant]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (V : Fin (ℓ + 1) → Over 𝐒)
    [hIntegral : ∀ j, IsIntegral (V j).left] [hProper : ∀ j, IsProper (V j).hom]
    [hSmooth : ∀ j, Smooth (V j).hom]
    (U : ∀ j, (V j).left.Opens) (e₀ : V 0 = W₁) (eℓ : V (Fin.last ℓ) = W₂)
    (φ : ∀ j : Fin ℓ, (V j.castSucc).left.PartialIso (V j.succ).left)
    (p : ∀ j, W₁.left.RationalMap (V j).left) [hd : ∀ j, (p j).IsDominant]
    (hE : ∀ j, IsToroidalEmbedding (V j) (U j))
    (hU₀ : U 0 = (eqToHom e₀).left ⁻¹ᵁ U₁)
    (hUℓ : U (Fin.last ℓ) = (eqToHom eℓ).left ⁻¹ᵁ U₂)
    (hp₀ : p 0 = (eqToHom e₀.symm).left.toRationalMap)
    (hpℓ : p (Fin.last ℓ) = ψ.comp (eqToHom eℓ.symm).left.toRationalMap)
    (hc : ∀ j : Fin ℓ, p j.succ = (p j.castSucc).comp (φ j).toRationalMap)
    (hs : ∀ j : Fin ℓ,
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
    (j₀ : Fin (ℓ + 1))
    (h₁ : ∀ j, j ≤ j₀ → ∃ r : V j ⟶ W₁, IsGrothendieckProjective r.left ∧
      (p j).comp r.left.toRationalMap = Scheme.RationalMap.id W₁.left)
    (h₂ : ∀ j, j₀ ≤ j → ∃ r : V j ⟶ W₂, IsGrothendieckProjective r.left ∧
      (p j).comp r.left.toRationalMap = ψ) :
    ∃ (P : ∀ j, W₁.left.PartialIso (V j).left)
      (q : ∀ j, (V j).left.PartialIso W₂.left),
      (∀ j, IsToroidalEmbedding (V j) (U j)) ∧
      U 0 = (eqToHom e₀).left ⁻¹ᵁ U₁ ∧
      U (Fin.last ℓ) = (eqToHom eℓ).left ⁻¹ᵁ U₂ ∧
      P 0 = Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left e₀.symm)) ∧
      ((P (Fin.last ℓ)).trans
        (Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left eℓ)))).toRationalMap = ψ ∧
      (∀ j : Fin ℓ, P j.succ = (P j.castSucc).trans (φ j)) ∧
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
                  e.hom ≫ C.blowUpπ = b.left))) ∧
      q (Fin.last ℓ) =
        Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left eℓ)) ∧
      (∀ j : Fin ℓ, q j.castSucc = (φ j).trans (q j.succ)) ∧
      (∀ j : Fin (ℓ + 1), j ≤ j₀ →
        ∃ f : V j ⟶ W₁,
          IsGrothendieckProjective f.left ∧
          (P j).symm.toRationalMap = f.left.toRationalMap) ∧
      (∀ j : Fin (ℓ + 1), j₀ ≤ j →
        ∃ f : V j ⟶ W₂,
          IsGrothendieckProjective f.left ∧
          (q j).toRationalMap = f.left.toRationalMap) := by
  classical
  -- Cumulative partial isomorphisms from `W₁`.
  let P : ∀ j : Fin (ℓ + 1), W₁.left.PartialIso (V j).left :=
    fun j => Fin.induction (motive := fun j => W₁.left.PartialIso (V j).left)
      (Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left e₀.symm)))
      (fun k r => r.trans (φ k)) j
  have hP0 : P 0 = Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left e₀.symm)) :=
    Fin.induction_zero _ _
  have hPs : ∀ j : Fin ℓ, P j.succ = (P j.castSucc).trans (φ j) := fun j =>
    Fin.induction_succ _ _ j
  -- Cumulative partial isomorphisms to `W₂`.
  let q : ∀ j : Fin (ℓ + 1), (V j).left.PartialIso W₂.left :=
    fun j => Fin.reverseInduction (motive := fun j => (V j).left.PartialIso W₂.left)
      (Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left eℓ)))
      (fun k r => (φ k).trans r) j
  have hqL : q (Fin.last ℓ) = Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left eℓ)) :=
    Fin.reverseInduction_last
  have hqc : ∀ j : Fin ℓ, q j.castSucc = (φ j).trans (q j.succ) := fun j =>
    Fin.reverseInduction_castSucc j
  have hgen : ∀ (X Y : Over 𝐒) (h : X = Y),
      (Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left h))).toRationalMap =
        (eqToHom h).left.toRationalMap := by
    intro X Y h
    subst h
    simp [partialIso_ofIso_toRationalMap]
  have hPr : ∀ j, (P j).toRationalMap = p j := by
    intro j
    induction j using Fin.induction with
    | zero => rw [hP0, hgen, hp₀]
    | succ j ih =>
      rw [hPs, partialIso_trans_toRationalMap _ _ (p j.castSucc) ih, hc]
  have hend : ∀ (Y : Over 𝐒) [IsIntegral Y.left] (h : Y = W₂)
      (r : W₁.left.RationalMap Y.left) [r.IsDominant],
      r = ψ.comp (eqToHom h.symm).left.toRationalMap →
        r.comp (Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left h))).toRationalMap =
          ψ := by
    intro Y _ h r _ hr
    subst h
    subst hr
    simp [partialIso_ofIso_toRationalMap]
  have hlast : ((P (Fin.last ℓ)).trans
      (Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left eℓ)))).toRationalMap = ψ := by
    rw [partialIso_trans_toRationalMap _ _ (p (Fin.last ℓ)) (hPr _)]
    exact hend _ eℓ _ hpℓ
  have hpq : ∀ j, (p j).comp (q j).toRationalMap = ψ := by
    intro j
    induction j using Fin.reverseInduction with
    | last =>
      rw [hqL]
      exact hend _ eℓ _ hpℓ
    | cast j ih =>
      calc (p j.castSucc).comp (q j.castSucc).toRationalMap
          = (p j.castSucc).comp ((φ j).toRationalMap.comp (q j.succ).toRationalMap) := by
            rw [hqc, partialIso_trans_toRationalMap _ _ (φ j).toRationalMap rfl]
        _ = ((p j.castSucc).comp (φ j).toRationalMap).comp (q j.succ).toRationalMap :=
            (Scheme.RationalMap.comp_assoc _ _ _).symm
        _ = (p j.succ).comp (q j.succ).toRationalMap :=
            projectivityRefinement_comp_congr_left (hc j).symm _
        _ = ψ := ih
  -- Left cancellation of the cumulative birational maps.
  have hcancel : ∀ j (a : (V j).left.RationalMap W₂.left),
      a = (P j).symm.toRationalMap.comp ((p j).comp a) := by
    intro j a
    rw [← projectivityRefinement_comp_congr_left (hPr j) a, ← Scheme.RationalMap.comp_assoc,
      projectivityRefinement_comp_congr_left
        (Scheme.PartialIso.toRationalMap_symm_comp (P j)) a,
      Scheme.RationalMap.id_comp]
  refine ⟨P, q, hE, hU₀, hUℓ, hP0, hlast, hPs, hs, hqL, hqc, ?_, ?_⟩
  · intro j hj
    obtain ⟨r, hr, hrp⟩ := h₁ j hj
    refine ⟨r, hr, ?_⟩
    have h : (P j).toRationalMap.comp r.left.toRationalMap = Scheme.RationalMap.id W₁.left := by
      rw [projectivityRefinement_comp_congr_left (hPr j)]
      exact hrp
    exact (Scheme.PartialIso.eq_symm_toRationalMap_of_comp_eq_id (P j) _ h).symm
  · intro j hj
    obtain ⟨r, hr, hrp⟩ := h₂ j hj
    refine ⟨r, hr, ?_⟩
    rw [hcancel j (q j).toRationalMap, hcancel j r.left.toRationalMap, hpq j, hrp]

/-- Reverse a stage-projective factorization of `y₁ : Z ⟶ W₁` and follow it by a
stage-projective factorization of `y₂ : Z ⟶ W₂`, where `ψ ∘ y₁ = y₂`; this gives a
refined factorization of `ψ`. Only existence of such a chain is asserted. -/
private theorem projectivityRefinement_assemble
    {W₁ W₂ Z : Over 𝐒}
    [IsIntegral W₁.left] [IsProper W₁.hom] [Smooth W₁.hom]
    [IsIntegral W₂.left] [IsProper W₂.hom] [Smooth W₂.hom]
    [IsIntegral Z.left] [IsProper Z.hom] [Smooth Z.hom]
    (U_Z : Z.left.Opens) (U₁ : W₁.left.Opens) (U₂ : W₂.left.Opens)
    (ψ : W₁.left.RationalMap W₂.left) [ψ.IsDominant]
    (y₁ : Z ⟶ W₁) (y₂ : Z ⟶ W₂) (hy₁ : IsToroidalMorphism U_Z U₁ y₁)
    [y₁.left.toRationalMap.IsDominant]
    (hψ : y₁.left.toRationalMap.comp ψ = y₂.left.toRationalMap)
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
          (φX : ∀ j : Fin ℓ, (V j.castSucc).left.PartialIso (V j.succ).left)
          (p : ∀ j, Z.left.RationalMap (V j).left)
          (hDominant : ∀ j, (p j).IsDominant),
          letI : ∀ j, (p j).IsDominant := hDominant
          (∀ j, IsToroidalEmbedding (V j) (U j)) ∧
          U 0 = (eqToHom e₀).left ⁻¹ᵁ U_Z ∧
          U (Fin.last ℓ) = (eqToHom eℓ).left ⁻¹ᵁ U₁ ∧
          p 0 = (eqToHom e₀.symm).left.toRationalMap ∧
          p (Fin.last ℓ) = (y₁ ≫ eqToHom eℓ.symm).left.toRationalMap ∧
          (∀ j : Fin ℓ,
            p j.succ = (p j.castSucc).comp (φX j).toRationalMap) ∧
          (∀ j : Fin ℓ,
            (φX j).IsOver (V j.castSucc).hom (V j.succ).hom ∧
            (φX j).source = U j.castSucc ∧
            (φX j).target = U j.succ ∧
            IsToroidalBirationalMap (U j.castSucc) (U j.succ) (φX j).toRationalMap ∧
            ((∃ e : V j.castSucc ≅ V j.succ,
                (φX j).toRationalMap = e.hom.left.toRationalMap) ∨
              (∃ (C : (V j.succ).left.IdealSheafData)
                  (b : V j.castSucc ⟶ V j.succ),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (V j.succ).hom) ∧
                Disjoint (C.support : Set (V j.succ).left)
                  (U j.succ : Set (V j.succ).left) ∧
                (φX j).toRationalMap = b.left.toRationalMap ∧
                ∃ e : (V j.castSucc).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = b.left) ∨
              (∃ (C : (V j.castSucc).left.IdealSheafData)
                  (b : V j.succ ⟶ V j.castSucc),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (V j.castSucc).hom) ∧
                Disjoint (C.support : Set (V j.castSucc).left)
                  (U j.castSucc : Set (V j.castSucc).left) ∧
                (φX j).symm.toRationalMap = b.left.toRationalMap ∧
                ∃ e : (V j.succ).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = b.left))) ∧
          ∃ r : ∀ j, V j ⟶ W₁,
            (∀ j, IsGrothendieckProjective (r j).left) ∧
            ∀ j, (p j).comp (r j).left.toRationalMap = y₁.left.toRationalMap)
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
          (φX : ∀ j : Fin ℓ, (V j.castSucc).left.PartialIso (V j.succ).left)
          (p : ∀ j, Z.left.RationalMap (V j).left)
          (hDominant : ∀ j, (p j).IsDominant),
          letI : ∀ j, (p j).IsDominant := hDominant
          (∀ j, IsToroidalEmbedding (V j) (U j)) ∧
          U 0 = (eqToHom e₀).left ⁻¹ᵁ U_Z ∧
          U (Fin.last ℓ) = (eqToHom eℓ).left ⁻¹ᵁ U₂ ∧
          p 0 = (eqToHom e₀.symm).left.toRationalMap ∧
          p (Fin.last ℓ) = (y₂ ≫ eqToHom eℓ.symm).left.toRationalMap ∧
          (∀ j : Fin ℓ,
            p j.succ = (p j.castSucc).comp (φX j).toRationalMap) ∧
          (∀ j : Fin ℓ,
            (φX j).IsOver (V j.castSucc).hom (V j.succ).hom ∧
            (φX j).source = U j.castSucc ∧
            (φX j).target = U j.succ ∧
            IsToroidalBirationalMap (U j.castSucc) (U j.succ) (φX j).toRationalMap ∧
            ((∃ e : V j.castSucc ≅ V j.succ,
                (φX j).toRationalMap = e.hom.left.toRationalMap) ∨
              (∃ (C : (V j.succ).left.IdealSheafData)
                  (b : V j.castSucc ⟶ V j.succ),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (V j.succ).hom) ∧
                Disjoint (C.support : Set (V j.succ).left)
                  (U j.succ : Set (V j.succ).left) ∧
                (φX j).toRationalMap = b.left.toRationalMap ∧
                ∃ e : (V j.castSucc).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = b.left) ∨
              (∃ (C : (V j.castSucc).left.IdealSheafData)
                  (b : V j.succ ⟶ V j.castSucc),
                C.support ≠ ⊤ ∧
                Smooth (C.subschemeι ≫ (V j.castSucc).hom) ∧
                Disjoint (C.support : Set (V j.castSucc).left)
                  (U j.castSucc : Set (V j.castSucc).left) ∧
                (φX j).symm.toRationalMap = b.left.toRationalMap ∧
                ∃ e : (V j.succ).left ≅ C.blowUp,
                  e.hom ≫ C.blowUpπ = b.left))) ∧
          ∃ r : ∀ j, V j ⟶ W₂,
            (∀ j, IsGrothendieckProjective (r j).left) ∧
            ∀ j, (p j).comp (r j).left.toRationalMap = y₂.left.toRationalMap) :
    ∃ (m : ℕ), 1 ≤ m ∧
      ∃ (V : Fin (m + 1) → Over 𝐒)
        (hIntegral : ∀ j, IsIntegral (V j).left)
        (hProper : ∀ j, IsProper (V j).hom)
        (hSmooth : ∀ j, Smooth (V j).hom),
        letI : ∀ j, IsIntegral (V j).left := hIntegral
        letI : ∀ j, IsProper (V j).hom := hProper
        letI : ∀ j, Smooth (V j).hom := hSmooth
        ∃ (U : ∀ j, (V j).left.Opens)
          (e₀ : V 0 = W₁) (eLast : V (Fin.last m) = W₂)
          (φ : ∀ j : Fin m, (V j.castSucc).left.PartialIso (V j.succ).left)
          (p : ∀ j, W₁.left.PartialIso (V j).left),
          (∀ j, IsToroidalEmbedding (V j) (U j)) ∧
          U 0 = (eqToHom e₀).left ⁻¹ᵁ U₁ ∧
          U (Fin.last m) = (eqToHom eLast).left ⁻¹ᵁ U₂ ∧
          p 0 = Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left e₀.symm)) ∧
          ((p (Fin.last m)).trans
            (Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left eLast)))).toRationalMap = ψ ∧
          (∀ j : Fin m, (p j.succ).toRationalMap =
            ((p j.castSucc).trans (φ j)).toRationalMap) ∧
          (∀ j : Fin m,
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
                  e.hom ≫ C.blowUpπ = b.left))) ∧
          ∃ (q : ∀ j, (V j).left.PartialIso W₂.left),
            q (Fin.last m) =
              Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left eLast)) ∧
            (∀ j : Fin m, (q j.castSucc).toRationalMap =
              ((φ j).trans (q j.succ)).toRationalMap) ∧
            ∃ j₀ : Fin (m + 1),
              (∀ j : Fin (m + 1), j ≤ j₀ →
                ∃ f : V j ⟶ W₁,
                  IsGrothendieckProjective f.left ∧
                  (p j).symm.toRationalMap = f.left.toRationalMap) ∧
              (∀ j : Fin (m + 1), j₀ ≤ j →
                ∃ f : V j ⟶ W₂,
                  IsGrothendieckProjective f.left ∧
                  (q j).toRationalMap = f.left.toRationalMap) := by
  classical
  obtain ⟨n, hn, A, hIA, hPA, hSA, UA, a₀, aₙ, α, pA, hdA,
    hEA, hUA₀, hUAₙ, hpA₀, hpAₙ, hcA, hsA, rA, hrAp, hrA⟩ := hFirst
  let := hIA
  let := hPA
  let := hSA
  let := hdA
  obtain ⟨m, hm, B, hIB, hPB, hSB, UB, b₀, bₘ, β, pB, hdB,
    hEB, hUB₀, hUBₘ, hpB₀, hpBₘ, hcB, hsB, rB, hrBp, hrB⟩ := hSecond
  let := hIB
  let := hPB
  let := hSB
  let := hdB
  obtain ⟨i, _, hi, _⟩ := hy₁.2.2.2
  obtain ⟨hdi, hcancel⟩ := concatenatedChainRationalMap y₁ i hi
  let := hdi
  have hgi : i.symm.toRationalMap.comp y₁.left.toRationalMap =
      Scheme.RationalMap.id W₁.left := by
    simpa only [Category.comp_id, Over.id_left] using hcancel W₁ (𝟙 W₁)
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
  -- Stages: a variety with its toroidal open and its cumulative rational map from `W₁`.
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
  -- The reversed first chain and the second chain, as stages over `W₁`.
  let qA := fun j : Fin (n + 1) => i.symm.toRationalMap.comp (pA j)
  let qB := fun j : Fin (m + 1) => i.symm.toRationalMap.comp (pB j)
  have hdqA : ∀ j, (qA j).IsDominant := fun j => by
    dsimp [qA]
    infer_instance
  have hdqB : ∀ j, (qB j).IsDominant := fun j => by
    dsimp [qB]
    infer_instance
  let d := fun j : Fin (n + 1) => pack (A j.rev) (hIA _) (hPA _) (hSA _) (UA j.rev)
    (qA j.rev) (hEA _) (hdqA _)
  let e := fun j : Fin (m + 1) => pack (B j) (hIB j) (hPB j) (hSB j) (UB j) (qB j)
    (hEB j) (hdqB j)
  have hd_at : ∀ k k' : Fin (n + 1), k = k' →
      pack (A k) (hIA k) (hPA k) (hSA k) (UA k) (qA k) (hEA k) (hdqA k) =
        pack (A k') (hIA k') (hPA k') (hSA k') (UA k') (qA k') (hEA k') (hdqA k') := by
    rintro k _ rfl
    rfl
  have hd0 : d 0 = pack (A (Fin.last n)) (hIA _) (hPA _) (hSA _) (UA (Fin.last n))
      (qA (Fin.last n)) (hEA _) (hdqA _) := hd_at _ _ (Fin.rev_zero n)
  have hdn : d (Fin.last n) = pack (A 0) (hIA _) (hPA _) (hSA _) (UA 0)
      (qA 0) (hEA _) (hdqA _) := hd_at _ _ (Fin.rev_last n)
  have hjoin : d (Fin.last n) = e 0 := by
    rw [hdn]
    refine pack_eq (A 0) (B 0) (hIA _) (hPA _) (hSA _) (hIB _) (hPB _) (hSB _)
      (UA 0) (UB 0) (qA 0) (qB 0) (hEA _) (hEB _) (hdqA _) (hdqB _) (a₀.trans b₀.symm) ?_ ?_
    · rw [hUA₀, hUB₀, preimage_transport, preimage_transport]
      exact transport_coherence (fun X : Over 𝐒 => X.left.Opens) a₀ b₀ U_Z
    · have hqA0 : qA 0 = a₀.symm ▸ i.symm.toRationalMap := by
        dsimp [qA]
        rw [hpA₀]
        exact comp_transport a₀ _
      have hqB0 : qB 0 = b₀.symm ▸ i.symm.toRationalMap := by
        dsimp [qB]
        rw [hpB₀]
        exact comp_transport b₀ _
      rw [hqA0, hqB0]
      exact transport_coherence (fun X : Over 𝐒 => W₁.left.RationalMap X.left) a₀ b₀
        i.symm.toRationalMap
  have hedged : ∀ j : Fin n, edge (d j.castSucc) (d j.succ) := by
    intro j
    obtain ⟨ψ', -, hcomp', hrest⟩ := reverseFactorizationChain_edge A UA α pA i hcA hsA j
    exact ⟨ψ', hcomp', hrest⟩
  have hedgee : ∀ j : Fin m, edge (e j.castSucc) (e j.succ) := by
    intro j
    refine ⟨β j, ?_, hsB j⟩
    show i.symm.toRationalMap.comp (pB j.succ) =
      (i.symm.toRationalMap.comp (pB j.castSucc)).comp (β j).toRationalMap
    rw [hcB, Scheme.RationalMap.comp_assoc]
  -- Projectivity of the stages over the two ends.
  let Pa : Stage → Prop := fun s =>
    letI := s.2.property.2
    ∃ r : s.1.val ⟶ W₁, IsGrothendieckProjective r.left ∧
      s.2.val.2.comp r.left.toRationalMap = Scheme.RationalMap.id W₁.left
  let Pb : Stage → Prop := fun s =>
    letI := s.2.property.2
    ∃ r : s.1.val ⟶ W₂, IsGrothendieckProjective r.left ∧
      s.2.val.2.comp r.left.toRationalMap = ψ
  have hPa : ∀ j, Pa (d j) := by
    intro j
    refine ⟨rA j.rev, hrAp _, ?_⟩
    show (i.symm.toRationalMap.comp (pA j.rev)).comp (rA j.rev).left.toRationalMap = _
    rw [Scheme.RationalMap.comp_assoc, hrA, hgi]
  have hPb : ∀ j, Pb (e j) := by
    intro j
    refine ⟨rB j, hrBp j, ?_⟩
    show (i.symm.toRationalMap.comp (pB j)).comp (rB j).left.toRationalMap = ψ
    rw [Scheme.RationalMap.comp_assoc, hrB, ← hψ, ← Scheme.RationalMap.comp_assoc,
      projectivityRefinement_comp_congr_left hgi, Scheme.RationalMap.id_comp]
  obtain ⟨t, ht₀, htLast, ht, j₀, hA, hB⟩ :=
    projectivityRefinement_splice edge Pa Pb n m d e hjoin hedged hedgee hPa hPb
  have ht₀' := ht₀.trans hd0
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
  have e₀ : V 0 = W₁ := (congrArg (fun s : Stage => s.1.val) ht₀').trans aₙ
  have eLast : V (Fin.last (n + m)) = W₂ :=
    (congrArg (fun s : Stage => s.1.val) htLast).trans bₘ
  have move_open (s t : Stage) (h : s = t) (Y : Over 𝐒)
      (e : t.1.val = Y) (A : Y.left.Opens)
      (hu : t.2.val.1 = (eqToHom e).left ⁻¹ᵁ A) :
      s.2.val.1 = (eqToHom ((congrArg (fun s : Stage => s.1.val) h).trans e)).left ⁻¹ᵁ A := by
    subst t
    exact hu
  have move_map₁ (s t : Stage) (h : s = t) (e : t.1.val = W₁)
      (hp : t.2.val.2 = (eqToHom e.symm).left.toRationalMap) :
      s.2.val.2 = (eqToHom ((congrArg (fun s : Stage => s.1.val) h).trans e).symm).left.toRationalMap := by
    subst t
    exact hp
  have move_map₂ (s t : Stage) (h : s = t) (e : t.1.val = W₂)
      (hp : t.2.val.2 = ψ.comp (eqToHom e.symm).left.toRationalMap) :
      s.2.val.2 = ψ.comp (eqToHom ((congrArg (fun s : Stage => s.1.val) h).trans e).symm).left.toRationalMap := by
    subst t
    exact hp
  have hU₀ : U 0 = (eqToHom e₀).left ⁻¹ᵁ U₁ := move_open _ _ ht₀' W₁ aₙ U₁ hUAₙ
  have hUL : U (Fin.last (n + m)) = (eqToHom eLast).left ⁻¹ᵁ U₂ :=
    move_open _ _ htLast W₂ bₘ U₂ hUBₘ
  have hp₀ : p 0 = (eqToHom e₀.symm).left.toRationalMap := by
    refine move_map₁ _ _ ht₀' aₙ ?_
    show i.symm.toRationalMap.comp (pA (Fin.last n)) = _
    rw [hpAₙ]
    exact hcancel _ _
  have hpL : p (Fin.last (n + m)) = ψ.comp (eqToHom eLast.symm).left.toRationalMap := by
    refine move_map₂ _ _ htLast bₘ ?_
    show i.symm.toRationalMap.comp (pB (Fin.last m)) = _
    have hh₂ : (y₂ ≫ eqToHom bₘ.symm).left.toRationalMap =
        (y₁.left.toRationalMap.comp ψ).comp (eqToHom bₘ.symm).left.toRationalMap := by
      rw [Scheme.RationalMap.comp_toRationalMap, hψ]
      rfl
    rw [hpBₘ, hh₂, ← Scheme.RationalMap.comp_assoc]
    simp only [← Scheme.RationalMap.comp_assoc, hgi, Scheme.RationalMap.id_comp]
  obtain ⟨P, q, hE', hU₀', hUL', hP₀, hlast, hPs, hs', hqL, hqc, h₁', h₂'⟩ :=
    projectivityRefinement_partialIsoChain U₁ U₂ ψ (by omega) V U e₀ eLast φ p
      (fun j => (t j).2.property.1) hU₀ hUL hp₀ hpL hc hs j₀ hA hB
  exact ⟨n + m, by omega, V, hI, hP, hS, U, e₀, eLast, φ, P, hE', hU₀', hUL', hP₀, hlast,
    fun j => by rw [hPs j], hs', q, hqL, fun j => by rw [hqc j], j₀, h₁', h₂'⟩

end HodgeAtoms

/-- A smooth-center toroidal factorization admits a refinement with projective maps
to the first endpoint before a pivot and to the second endpoint after it.
The partial isomorphisms `p` record prefixes and `q` records suffixes by recurrence.
Smooth centers are not required to be irreducible. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement"]
theorem HodgeAtoms.toroidalFactorizationProjectivityRefinement
    {W₁ W₂ : Over (Spec (CommRingCat.of ℂ))}
    [IsIntegral W₁.left] [IsProper W₁.hom] [Smooth W₁.hom]
    [IsIntegral W₂.left] [IsProper W₂.hom] [Smooth W₂.hom]
    (U₁ : W₁.left.Opens) (U₂ : W₂.left.Opens)
    (hU₁ : HodgeAtoms.IsToroidalEmbedding W₁ U₁)
    (hU₂ : HodgeAtoms.IsToroidalEmbedding W₂ U₂)
    (ψ : {ψ : W₁.left.RationalMap W₂.left // HodgeAtoms.IsToroidalBirationalMap U₁ U₂ ψ})
    (hFactorization :
      ∃ (ℓ : ℕ), 1 ≤ ℓ ∧
      ∃ (V : Fin (ℓ + 1) → Over (Spec (CommRingCat.of ℂ)))
        (hIntegral : ∀ j, IsIntegral (V j).left)
        (hProper : ∀ j, IsProper (V j).hom)
        (hSmooth : ∀ j, Smooth (V j).hom)
        (U : ∀ j, (V j).left.Opens)
        (e₀ : V 0 = W₁) (eLast : V (Fin.last ℓ) = W₂)
        (φ : ∀ j : Fin ℓ, (V j.castSucc).left.PartialIso (V j.succ).left)
        (p : ∀ j, W₁.left.PartialIso (V j).left),
        (∀ j, @HodgeAtoms.IsToroidalEmbedding (V j)
          (hIntegral j) (hProper j).toIsSeparated (hProper j).toLocallyOfFiniteType (@AlgebraicGeometry.instQuasiCompactOfUniversallyClosed _ _ _ (hProper j).toUniversallyClosed) (U j)) ∧
        U 0 = (eqToHom e₀).left ⁻¹ᵁ U₁ ∧
        U (Fin.last ℓ) = (eqToHom eLast).left ⁻¹ᵁ U₂ ∧
        p 0 = Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left e₀.symm)) ∧
        ((p (Fin.last ℓ)).trans
          (Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left eLast)))).toRationalMap = ψ.val ∧
        (∀ j : Fin ℓ, (p j.succ).toRationalMap =
          ((p j.castSucc).trans (φ j)).toRationalMap) ∧
        (∀ j : Fin ℓ,
          (φ j).IsOver (V j.castSucc).hom (V j.succ).hom ∧
          (φ j).source = U j.castSucc ∧
          (φ j).target = U j.succ ∧
          @HodgeAtoms.IsToroidalBirationalMap (V j.castSucc) (V j.succ)
            (hIntegral j.castSucc) (hProper j.castSucc).toIsSeparated (hProper j.castSucc).toLocallyOfFiniteType (@AlgebraicGeometry.instQuasiCompactOfUniversallyClosed _ _ _ (hProper j.castSucc).toUniversallyClosed)
            (hIntegral j.succ) (hProper j.succ).toIsSeparated (hProper j.succ).toLocallyOfFiniteType (@AlgebraicGeometry.instQuasiCompactOfUniversallyClosed _ _ _ (hProper j.succ).toUniversallyClosed)
            (U j.castSucc) (U j.succ) (φ j).toRationalMap ∧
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
    ∃ (m : ℕ), 1 ≤ m ∧
      ∃ (V : Fin (m + 1) → Over (Spec (CommRingCat.of ℂ)))
        (hIntegral : ∀ j, IsIntegral (V j).left)
        (hProper : ∀ j, IsProper (V j).hom)
        (hSmooth : ∀ j, Smooth (V j).hom)
        (U : ∀ j, (V j).left.Opens)
        (e₀ : V 0 = W₁) (eLast : V (Fin.last m) = W₂)
        (φ : ∀ j : Fin m, (V j.castSucc).left.PartialIso (V j.succ).left)
        (p : ∀ j, W₁.left.PartialIso (V j).left),
        (∀ j, @HodgeAtoms.IsToroidalEmbedding (V j)
          (hIntegral j) (hProper j).toIsSeparated (hProper j).toLocallyOfFiniteType (@AlgebraicGeometry.instQuasiCompactOfUniversallyClosed _ _ _ (hProper j).toUniversallyClosed) (U j)) ∧
        U 0 = (eqToHom e₀).left ⁻¹ᵁ U₁ ∧
        U (Fin.last m) = (eqToHom eLast).left ⁻¹ᵁ U₂ ∧
        p 0 = Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left e₀.symm)) ∧
        ((p (Fin.last m)).trans
          (Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left eLast)))).toRationalMap = ψ.val ∧
        (∀ j : Fin m, (p j.succ).toRationalMap =
          ((p j.castSucc).trans (φ j)).toRationalMap) ∧
        (∀ j : Fin m,
          (φ j).IsOver (V j.castSucc).hom (V j.succ).hom ∧
          (φ j).source = U j.castSucc ∧
          (φ j).target = U j.succ ∧
          @HodgeAtoms.IsToroidalBirationalMap (V j.castSucc) (V j.succ)
            (hIntegral j.castSucc) (hProper j.castSucc).toIsSeparated (hProper j.castSucc).toLocallyOfFiniteType (@AlgebraicGeometry.instQuasiCompactOfUniversallyClosed _ _ _ (hProper j.castSucc).toUniversallyClosed)
            (hIntegral j.succ) (hProper j.succ).toIsSeparated (hProper j.succ).toLocallyOfFiniteType (@AlgebraicGeometry.instQuasiCompactOfUniversallyClosed _ _ _ (hProper j.succ).toUniversallyClosed)
            (U j.castSucc) (U j.succ) (φ j).toRationalMap ∧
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
                e.hom ≫ C.blowUpπ = b.left))) ∧
        ∃ (q : ∀ j, (V j).left.PartialIso W₂.left),
          q (Fin.last m) =
            Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left eLast)) ∧
          (∀ j : Fin m, (q j.castSucc).toRationalMap =
            ((φ j).trans (q j.succ)).toRationalMap) ∧
          ∃ j₀ : Fin (m + 1),
            (∀ j : Fin (m + 1), j ≤ j₀ →
              ∃ f : V j ⟶ W₁,
                IsGrothendieckProjective f.left ∧
                (p j).symm.toRationalMap = f.left.toRationalMap) ∧
            (∀ j : Fin (m + 1), j₀ ≤ j →
              ∃ f : V j ⟶ W₂,
                IsGrothendieckProjective f.left ∧
                (q j).toRationalMap = f.left.toRationalMap) := by
  classical
  -- A common toroidal resolution, made projective over both ends.
  obtain ⟨Z₀, hZP, hZS, hZI, _hZsep, _hZft, _hZqc, U₀, _hE0, z₁, z₂, hd₁, hz₁, hz₂,
    -, -, -, -, hcomp⟩ :=
    HodgeAtoms.smoothCommonToroidalResolution U₁ U₂ ‹Smooth W₁.hom› ‹Smooth W₂.hom› ψ
  have : IsIntegral Z₀.left := hZI
  have : IsProper Z₀.hom := hZP
  have : Smooth Z₀.hom := hZS
  obtain ⟨Z, hI, hP, hS, U_Z, g, hg, hy₁, hy₂, hpr₁, hpr₂⟩ :=
    HodgeAtoms.projectiveToroidalDominationPair U₀ U₁ U₂ z₁ z₂ hz₁ hz₂
  have : IsIntegral Z.left := hI
  have : IsProper Z.hom := hP
  have : Smooth Z.hom := hS
  have : ψ.val.IsDominant := HodgeAtoms.IsToroidalBirationalMap.isDominant ψ.property
  have hgd : g.left.toRationalMap.IsDominant := by
    obtain ⟨k, _, hk, _⟩ := hg.2.2.2
    rw [hk]
    infer_instance
  have hy₁d : (g ≫ z₁).left.toRationalMap.IsDominant := by
    obtain ⟨k, _, hk, _⟩ := hy₁.2.2.2
    rw [hk]
    infer_instance
  have e₁ : (g ≫ z₁).left.toRationalMap = g.left.toRationalMap.comp z₁.left.toRationalMap := by
    rw [Scheme.RationalMap.comp_toRationalMap]
    rfl
  have e₂ : (g ≫ z₂).left.toRationalMap = g.left.toRationalMap.comp z₂.left.toRationalMap := by
    rw [Scheme.RationalMap.comp_toRationalMap]
    rfl
  have hψ' : (g ≫ z₁).left.toRationalMap.comp ψ.val = (g ≫ z₂).left.toRationalMap := by
    rw [HodgeAtoms.projectivityRefinement_comp_congr_left e₁, Scheme.RationalMap.comp_assoc,
      hcomp, e₂]
  -- Stage-projective factorizations of both composites; reverse the first and concatenate.
  have hFirst := HodgeAtoms.projectiveStageFactorization U_Z U₁ (g ≫ z₁) hy₁ hpr₁
  have hSecond := HodgeAtoms.projectiveStageFactorization U_Z U₂ (g ≫ z₂) hy₂ hpr₂
  exact HodgeAtoms.projectivityRefinement_assemble U_Z U₁ U₂ ψ.val (g ≫ z₁) (g ≫ z₂) hy₁ hψ'
    hFirst hSecond
