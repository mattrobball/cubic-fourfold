module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Defs
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.rational_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map.api

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- Every toroidal birational map between complete nonsingular complex varieties
admits a toroidal factorization into isomorphisms and smooth-center blowups or
blowdowns, with the initial and terminal portions projective over their respective
endpoints. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization"]
theorem HodgeAtoms.toroidalFactorization
    {W₁ W₂ : Over 𝐒}
    [IsIntegral W₁.left] [IsProper W₁.hom] [Smooth W₁.hom]
    [IsIntegral W₂.left] [IsProper W₂.hom] [Smooth W₂.hom]
    (U₁ : W₁.left.Opens) (U₂ : W₂.left.Opens)
    (hU₁ : HodgeAtoms.IsToroidalEmbedding W₁ U₁)
    (hU₂ : HodgeAtoms.IsToroidalEmbedding W₂ U₂)
    (ψ : {ψ : W₁.left.RationalMap W₂.left // HodgeAtoms.IsToroidalBirationalMap U₁ U₂ ψ}) :
    ∃ (m : ℕ), 1 ≤ m ∧
      ∃ (V : Fin (m + 1) → Over 𝐒)
        (hIntegral : ∀ j, IsIntegral (V j).left)
        (hProper : ∀ j, IsProper (V j).hom)
        (hSmooth : ∀ j, Smooth (V j).hom)
        (U : ∀ j, (V j).left.Opens)
        (e₀ : V 0 = W₁) (eLast : V (Fin.last m) = W₂)
        (φ : ∀ j : Fin m, (V j.castSucc).left.PartialIso (V j.succ).left)
        (p : ∀ j, W₁.left.PartialIso (V j).left),
        (∀ j, @HodgeAtoms.IsToroidalEmbedding (V j)
          (hIntegral j) (hProper j).toIsSeparated (hProper j).toLocallyOfFiniteType
          (@AlgebraicGeometry.instQuasiCompactOfUniversallyClosed _ _ _
            (hProper j).toUniversallyClosed) (U j)) ∧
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
  -- The full geometric toroidal factorization, with cumulative rational maps.
  obtain ⟨ℓ, hℓ, V, hI, hP, hS, U, e₀, eℓ, φ, p, hd, hE, hU₀, hUℓ, hp₀, hpℓ, hc, hs⟩ :=
    HodgeAtoms.geometricToroidalFactorization U₁ U₂ ψ
  let := hI
  let := hP
  let := hS
  let := hd
  have : ψ.val.IsDominant := HodgeAtoms.IsToroidalBirationalMap.isDominant ψ.property
  -- Cumulative partial isomorphisms along the chain.
  let P : ∀ j : Fin (ℓ + 1), W₁.left.PartialIso (V j).left :=
    Fin.induction (Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left e₀.symm)))
      (fun j q => q.trans (φ j))
  have hP0 : P 0 = Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left e₀.symm)) :=
    Fin.induction_zero _ _
  have hPs : ∀ j : Fin ℓ, P j.succ = (P j.castSucc).trans (φ j) := fun j =>
    Fin.induction_succ _ _ j
  have hgen : ∀ (X Y : Over 𝐒) (h : X = Y),
      (Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left h))).toRationalMap =
        (eqToHom h).left.toRationalMap := by
    intro X Y h
    subst h
    simp [HodgeAtoms.partialIso_ofIso_toRationalMap]
  have hPr : ∀ j, (P j).toRationalMap = p j := by
    intro j
    induction j using Fin.induction with
    | zero => rw [hP0, hgen, hp₀]
    | succ j ih =>
      rw [hPs, HodgeAtoms.partialIso_trans_toRationalMap _ _ (p j.castSucc) ih, hc]
  have hend : ∀ (Y : Over 𝐒) [IsIntegral Y.left] (h : Y = W₂)
      (r : W₁.left.RationalMap Y.left) [r.IsDominant],
      r = ψ.val.comp (eqToHom h.symm).left.toRationalMap →
        r.comp (Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left h))).toRationalMap =
          ψ.val := by
    intro Y _ h r _ hr
    subst h
    subst hr
    simp [HodgeAtoms.partialIso_ofIso_toRationalMap]
  have hlast : ((P (Fin.last ℓ)).trans
      (Scheme.PartialIso.ofIso (eqToIso (congrArg Over.left eℓ)))).toRationalMap = ψ.val := by
    rw [HodgeAtoms.partialIso_trans_toRationalMap _ _ (p (Fin.last ℓ)) (hPr _)]
    exact hend _ eℓ _ hpℓ
  -- Projectivity of the two end portions.
  obtain ⟨m, hm, V', hI', hP', hS', U', e₀', eL', φ', p', hE', hU₀', hUL', hp₀', hpL', hc',
    hs', q, hq⟩ :=
    HodgeAtoms.toroidalFactorizationProjectivityRefinement U₁ U₂ hU₁ hU₂ ψ
      ⟨ℓ, hℓ, V, hI, hP, hS, U, e₀, eℓ, φ, P, hE, hU₀, hUℓ, hP0, hlast,
        fun j => by rw [hPs], hs⟩
  exact ⟨m, hm, V', hI', hP', hS', U', e₀', eL', φ', p', hE', hU₀', hUL', hp₀', hpL', hc',
    fun j => ⟨(hs' j).1, (hs' j).2.1, (hs' j).2.2.1, (hs' j).2.2.2.2⟩, q, hq⟩
