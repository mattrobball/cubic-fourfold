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

/-- Transport the endpoint opens and cumulative rational maps of a geometric
factorization along identifications of its first and last stages. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.reverse_concatenate.transport_factorization_endpoints"]
theorem transportFactorizationEndpoints
    {n : ℕ} (_hn : 1 ≤ n) (V : Fin (n + 1) → Over 𝐒)
    [∀ j, IsIntegral (V j).left]
    [∀ j, IsProper (V j).hom]
    [∀ j, Smooth (V j).hom]
    {X Y : Over 𝐒}
    [IsIntegral X.left] [IsProper X.hom] [Smooth X.hom]
    [IsIntegral Y.left] [IsProper Y.hom] [Smooth Y.hom]
    (e₀ : V 0 = X) (eₙ : V (Fin.last n) = Y)
    (U : ∀ j, (V j).left.Opens)
    (φ : ∀ j : Fin n, (V j.castSucc).left.PartialIso (V j.succ).left)
    (p : ∀ j, X.left.RationalMap (V j).left)
    (hDominant : ∀ j, (p j).IsDominant)
    (hEmbedding : ∀ j, IsToroidalEmbedding (V j) (U j))
    (hCompose : ∀ j : Fin n,
      p j.succ = (p j.castSucc).comp (φ j).toRationalMap)
    (_hStep : ∀ j : Fin n,
      (φ j).IsOver (V j.castSucc).hom (V j.succ).hom ∧
      (φ j).source = U j.castSucc ∧
      (φ j).target = U j.succ ∧
      IsToroidalBirationalMap (U j.castSucc) (U j.succ)
        (φ j).toRationalMap ∧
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
    (Uₓ : X.left.Opens) (Uᵧ : Y.left.Opens)
    (hOpen₀ : U 0 = (eqToHom e₀).left ⁻¹ᵁ Uₓ)
    (hOpenₙ : U (Fin.last n) = (eqToHom eₙ).left ⁻¹ᵁ Uᵧ)
    (hMap₀ : p 0 = (eqToHom e₀.symm).left.toRationalMap)
    (f : X ⟶ Y)
    (hMapₙ : p (Fin.last n) =
      (f ≫ eqToHom eₙ.symm).left.toRationalMap) :
    ∃ (U' : ∀ j, (V j).left.Opens)
      (p' : ∀ j, X.left.RationalMap (V j).left)
      (_hDominant' : ∀ j, (p' j).IsDominant),
      (∀ j, IsToroidalEmbedding (V j) (U' j)) ∧
      U' = U ∧
      p' = p ∧
      (∀ j, (p' j).IsDominant) ∧
      U' 0 = (eqToHom e₀).left ⁻¹ᵁ Uₓ ∧
      U' (Fin.last n) = (eqToHom eₙ).left ⁻¹ᵁ Uᵧ ∧
      p' 0 = (eqToHom e₀.symm).left.toRationalMap ∧
      p' (Fin.last n) = (f ≫ eqToHom eₙ.symm).left.toRationalMap ∧
      (∀ j : Fin n,
        p' j.succ = (p' j.castSucc).comp (φ j).toRationalMap) := by
  exact ⟨U, p, hDominant, hEmbedding, rfl, rfl, hDominant, hOpen₀, hOpenₙ,
    hMap₀, hMapₙ, hCompose⟩

end HodgeAtoms

