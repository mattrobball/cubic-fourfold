module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals
public section

namespace HodgeAtoms

section
variable {K : Type} [Field K] [_root_.IsAlgClosed K] [_root_.CharZero K]
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐆ₘ" => Grp.X (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K)

/-- Enlarging a finite family of integer characters by the negative of its sum
preserves its coverage, makes the total sum zero, and retains nonvanishing of
the corresponding character ideal. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.torification.balanced_canonical_descent.leaf1"]
theorem balancedCanonicalDescent_leaf1
    {B : Scheme} (b : B ⟶ 𝐒)
    [IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b]
    [Smooth b] (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk b)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (cob : BirationalCobordism b normal x₁ x₂ φ hφ)
    (hQE :
      let (_, _, _, _, _, _, _, _, _, _, precedes) :=
        (OrbitLimits.construction b normal).val
      letI := ClosedPointAction.action b
      ∀ F₁ F₂ : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints B)),
        ¬ precedes F₁ F₂)
    (Q : Over 𝐒)
    [IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom]
    (pi : Over.mk b ⟶ Q)
    (hpi :
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      actB.smul ≫ pi = snd 𝐆ₘ (Over.mk b) ≫ pi)
    (hpi_good :
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      affineGoodQuotient 𝐆ₘ (Over.mk b) Q actB pi hpi)
    (hloc :
      letI : IsIntegral (Over.mk b).left := ‹_›
      letI : IsSeparated (Over.mk b).hom := ‹_›
      letI : LocallyOfFiniteType (Over.mk b).hom := ‹_›
      letI : QuasiCompact (Over.mk b).hom := ‹_›
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      locallyToricGmAction K (Over.mk b) actB Q pi hpi hpi_good)
    (μ : ℕ) (c : Fin μ → ℤ)
    (hcoverage : (torificIdeals K).2.2.1 B b μ c) :
    let c' : Fin (μ + 1) → ℤ := Fin.lastCases (-(∑ j, c j)) c
    ((torificIdeals K).2.2.1 B b (μ + 1) c') ∧
      (∑ j, c' j = 0) ∧
      ((torificIdeals K).2.1 B b normal X₁ X₂ x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc
        (c' (Fin.last μ))) ≠ ⊥ := by
  let c' : Fin (μ + 1) → ℤ := Fin.lastCases (-(∑ j, c j)) c
  change ((torificIdeals K).2.2.1 B b (μ + 1) c') ∧
    (∑ j, c' j = 0) ∧
    ((torificIdeals K).2.1 B b normal X₁ X₂ x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc
      (c' (Fin.last μ))) ≠ ⊥
  refine ⟨?_, ?_, ?_⟩
  · intro p χ hchars
    obtain ⟨j, hj⟩ := hcoverage p χ hchars
    exact ⟨Fin.castSucc j, by simpa [c', Fin.lastCases_castSucc] using hj⟩
  · simp [c', Fin.sum_univ_castSucc]
  · exact c_torific_ideal_nonzero b normal x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc
      (c' (Fin.last μ))

end

end HodgeAtoms
