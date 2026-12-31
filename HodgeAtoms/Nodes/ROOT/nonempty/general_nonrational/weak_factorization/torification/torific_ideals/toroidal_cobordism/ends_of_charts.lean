module

public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.toric_target_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.toroidal_end

/-!
# The ends of a birational cobordism with monomial charts over its good quotient
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1) ψ₁
local notation "read" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of ℂ))

variable {V : Scheme} {v : V ⟶ 𝐒} [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
  [QuasiCompact v] {normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x)}
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))) (Over.mk v)]
  {X₁ X₂ : Scheme} {x₁ : X₁ ⟶ 𝐒} {x₂ : X₂ ⟶ 𝐒} [IsIntegral X₁] [IsSeparated x₁]
  [LocallyOfFiniteType x₁] [QuasiCompact x₁] [IsIntegral X₂] [IsSeparated x₂]
  [LocallyOfFiniteType x₂] [QuasiCompact x₂] {φ : X₁.PartialIso X₂} {hφ : φ.IsOver x₁ x₂}
  [actV : ModObj (Grp.X (multiplicativeGroupScheme ℂ)) (Over.mk v)]
  (hactV : actV = Mod.scalarRestriction (gmHom).hom.hom (Over.mk v))
  (cob : BirationalCobordism v normal x₁ x₂ φ hφ)

include hactV in
/-- Let `Q` be the affine good quotient of a birational cobordism `V` and let `T` be a nonempty open
subset of `V`. Suppose that every closed point of `V` lies in a chart over an open subscheme of `Q`
on which the morphism to `Q` is the base change along an étale morphism of the spectrum of the
algebra of a finitely generated saturated monoid of integral vectors over that of its submonoid of
weight zero, and on which `T` is the locus where all monomials are invertible. Suppose that the
nonvanishing loci in the source end of semi-invariant functions of negative weight on the
preimages of affine opens of `Q` are preimages of affine opens of the quotient of the source end.
Then `T` is the preimage of its image in `Q`, this image is open, and the quotient of the source
end is toroidal over `Q` for this image and its preimage. -/
theorem BirationalCobordism.isToroidalMorphism_sourceEnd
    (Q : Over (Spec (CommRingCat.of ℂ))) [IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom] (p : Over.mk v ⟶ Q) [IsAffineHom p.left]
    [Surjective p.left] (hp : γ[𝐆, Over.mk v] ≫ p = snd 𝐆 (Over.mk v) ≫ p)
    (r : Over.mk cob.qminus ⟶ Q) [IsSeparated r.left]
    (hr : cob.piMinus ≫ r =
      (Over.homMk cob.sourceOpen.ι rfl : Over.mk (cob.sourceOpen.ι ≫ v) ⟶ Over.mk v) ≫ p)
    (hact : ∃ (act' : ModObj 𝔾 (Over.mk (cob.sourceOpen.ι ≫ v)))
      (hp' : act'.smul ≫ cob.piMinus = snd 𝔾 (Over.mk (cob.sourceOpen.ι ≫ v)) ≫ cob.piMinus),
      affineGoodQuotient 𝔾 (Over.mk (cob.sourceOpen.ι ≫ v)) (Over.mk cob.qminus) act'
        cob.piMinus hp' ∧
      IsModHom 𝔾 (Over.homMk cob.sourceOpen.ι rfl : Over.mk (cob.sourceOpen.ι ≫ v) ⟶ Over.mk v))
    (hloc : ∀ (O : Q.left.Opens), IsAffineOpen O → ∀ (d : ℤ) (h : Γ(V, p.left ⁻¹ᵁ O)), d < 0 →
      (∀ (u : ℂˣ) (hle : p.left ⁻¹ᵁ O ≤ (translation v u).hom.left ⁻¹ᵁ p.left ⁻¹ᵁ O),
        (translation v u).hom.left.appLE _ _ hle h =
          V.presheaf.map (homOfLE le_top).op (v.appTop (read ((u ^ d : ℂˣ) : ℂ))) * h) →
      V.basicOpen h ≤ cob.sourceOpen →
        ∃ D, IsAffineOpen D ∧ cob.piMinus.left ⁻¹ᵁ D = cob.sourceOpen.ι ⁻¹ᵁ V.basicOpen h)
    (T : V.Opens) (hT : (T : Set V).Nonempty)
    (H : ∀ y : V, IsClosed ({y} : Set V) →
      ∃ (C QC : Over 𝐒) (_ : IsAffine C.left) (_ : IsAffine QC.left) (_ : ModObj 𝔾 C)
        (i : C ⟶ Over.mk v) (_ : IsModHom 𝔾 i) (_ : IsOpenImmersion i.left) (j : QC ⟶ Q)
        (_ : IsOpenImmersion j.left) (π : C ⟶ QC) (_ : IsPullback i.left π.left p.left j.left)
        (_ : y ∈ Set.range i.left) (n : ℕ) (w : Fin n → ℤ) (S S₀ : AddSubmonoid (Fin n → ℤ))
        (L : Finset (Fin n → ℤ)) (h₀ : S₀ ≤ S)
        (χ : C.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)))
        (κ₀ : QC.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S₀))),
        (∀ t : ℂˣ, (∀ k, t ^ w k = 1) → t = 1) ∧ (∀ x, x ∈ S ↔ ∀ l ∈ L, 0 ≤ ∑ i, l i * x i) ∧
        (∀ x, ∃ a ∈ S, a + x ∈ S) ∧ (∀ x ∈ S, x ∈ S₀ ↔ ∑ k, x k * w k = 0) ∧ Etale κ₀ ∧
        κ₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S₀))) = QC.hom ∧
        χ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) = C.hom ∧
        IsPullback χ π.left (Spec.map (CommRingCat.ofHom
          (AddMonoidAlgebra.mapDomainRingHom ℂ (AddSubmonoid.inclusion h₀)))) κ₀ ∧
        (∀ x : S, IsWeightFunction ℂ C (∑ k, (x : Fin n → ℤ) k * w k)
          (weightedSpecPullback χ (AddMonoidAlgebra.single x 1))) ∧
        ∀ z, i.left z ∈ T ↔
          ∀ x : S, z ∈ C.left.basicOpen (weightedSpecPullback χ (AddMonoidAlgebra.single x 1))) :
    (∀ y, p.left y ∈ p.left '' (T : Set V) ↔ y ∈ T) ∧
      ∃ hQ : IsOpen (p.left '' (T : Set V)),
        have : IsIntegral (Over.mk cob.qminus).left := cob.geometricMinus.1
        have : IsSeparated (Over.mk cob.qminus).hom := cob.geometricMinus.2.1
        have : LocallyOfFiniteType (Over.mk cob.qminus).hom := cob.geometricMinus.2.2.1
        have : QuasiCompact (Over.mk cob.qminus).hom := cob.geometricMinus.2.2.2.1
        IsToroidalMorphism (r.left ⁻¹ᵁ ⟨_, hQ⟩) ⟨_, hQ⟩ r := by
  obtain ⟨act₁, hp₁, hgood₁, hact₁⟩ := hact
  have k₁ : IsIntegral (Over.mk cob.qminus).left := cob.geometricMinus.1
  have k₂ : IsSeparated (Over.mk cob.qminus).hom := cob.geometricMinus.2.1
  have k₃ : LocallyOfFiniteType (Over.mk cob.qminus).hom := cob.geometricMinus.2.2.1
  have k₄ : QuasiCompact (Over.mk cob.qminus).hom := cob.geometricMinus.2.2.2.1
  let i : Over.mk (cob.sourceOpen.ι ≫ v) ⟶ Over.mk v := Over.homMk cob.sourceOpen.ι rfl
  have hi : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion cob.sourceOpen.ι)
  have hact₂ : IsModHom 𝔾 i := hact₁
  exact isToroidalMorphism_of_end v normal Q p hactV hp false
    cob.sourceOpen_represents_no_limit cob.targetOpen_represents_no_limit cob.sourceOpen_nonempty
    cob.targetOpen_nonempty _ (Over.mk cob.qminus) i cob.sourceOpen.opensRange_ι cob.piMinus hp₁
    hgood₁ r hr (fun O hO d h hd => hloc O hO d h (by simpa using hd)) T hT H

include hactV in
/-- Let `Q` be the affine good quotient of a birational cobordism `V` and let `T` be a nonempty open
subset of `V`. Suppose that every closed point of `V` lies in a chart over an open subscheme of `Q`
on which the morphism to `Q` is the base change along an étale morphism of the spectrum of the
algebra of a finitely generated saturated monoid of integral vectors over that of its submonoid of
weight zero, and on which `T` is the locus where all monomials are invertible. Suppose that the
nonvanishing loci in the target end of semi-invariant functions of positive weight on the
preimages of affine opens of `Q` are preimages of affine opens of the quotient of the target end.
Then `T` is the preimage of its image in `Q`, this image is open, and the quotient of the target
end is toroidal over `Q` for this image and its preimage. -/
theorem BirationalCobordism.isToroidalMorphism_targetEnd
    (Q : Over (Spec (CommRingCat.of ℂ))) [IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom] (p : Over.mk v ⟶ Q) [IsAffineHom p.left]
    [Surjective p.left] (hp : γ[𝐆, Over.mk v] ≫ p = snd 𝐆 (Over.mk v) ≫ p)
    (r : Over.mk cob.qplus ⟶ Q) [IsSeparated r.left]
    (hr : cob.piPlus ≫ r =
      (Over.homMk cob.targetOpen.ι rfl : Over.mk (cob.targetOpen.ι ≫ v) ⟶ Over.mk v) ≫ p)
    (hact : ∃ (act' : ModObj 𝔾 (Over.mk (cob.targetOpen.ι ≫ v)))
      (hp' : act'.smul ≫ cob.piPlus = snd 𝔾 (Over.mk (cob.targetOpen.ι ≫ v)) ≫ cob.piPlus),
      affineGoodQuotient 𝔾 (Over.mk (cob.targetOpen.ι ≫ v)) (Over.mk cob.qplus) act'
        cob.piPlus hp' ∧
      IsModHom 𝔾 (Over.homMk cob.targetOpen.ι rfl : Over.mk (cob.targetOpen.ι ≫ v) ⟶ Over.mk v))
    (hloc : ∀ (O : Q.left.Opens), IsAffineOpen O → ∀ (d : ℤ) (h : Γ(V, p.left ⁻¹ᵁ O)), 0 < d →
      (∀ (u : ℂˣ) (hle : p.left ⁻¹ᵁ O ≤ (translation v u).hom.left ⁻¹ᵁ p.left ⁻¹ᵁ O),
        (translation v u).hom.left.appLE _ _ hle h =
          V.presheaf.map (homOfLE le_top).op (v.appTop (read ((u ^ d : ℂˣ) : ℂ))) * h) →
      V.basicOpen h ≤ cob.targetOpen →
        ∃ D, IsAffineOpen D ∧ cob.piPlus.left ⁻¹ᵁ D = cob.targetOpen.ι ⁻¹ᵁ V.basicOpen h)
    (T : V.Opens) (hT : (T : Set V).Nonempty)
    (H : ∀ y : V, IsClosed ({y} : Set V) →
      ∃ (C QC : Over 𝐒) (_ : IsAffine C.left) (_ : IsAffine QC.left) (_ : ModObj 𝔾 C)
        (i : C ⟶ Over.mk v) (_ : IsModHom 𝔾 i) (_ : IsOpenImmersion i.left) (j : QC ⟶ Q)
        (_ : IsOpenImmersion j.left) (π : C ⟶ QC) (_ : IsPullback i.left π.left p.left j.left)
        (_ : y ∈ Set.range i.left) (n : ℕ) (w : Fin n → ℤ) (S S₀ : AddSubmonoid (Fin n → ℤ))
        (L : Finset (Fin n → ℤ)) (h₀ : S₀ ≤ S)
        (χ : C.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)))
        (κ₀ : QC.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S₀))),
        (∀ t : ℂˣ, (∀ k, t ^ w k = 1) → t = 1) ∧ (∀ x, x ∈ S ↔ ∀ l ∈ L, 0 ≤ ∑ i, l i * x i) ∧
        (∀ x, ∃ a ∈ S, a + x ∈ S) ∧ (∀ x ∈ S, x ∈ S₀ ↔ ∑ k, x k * w k = 0) ∧ Etale κ₀ ∧
        κ₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S₀))) = QC.hom ∧
        χ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) = C.hom ∧
        IsPullback χ π.left (Spec.map (CommRingCat.ofHom
          (AddMonoidAlgebra.mapDomainRingHom ℂ (AddSubmonoid.inclusion h₀)))) κ₀ ∧
        (∀ x : S, IsWeightFunction ℂ C (∑ k, (x : Fin n → ℤ) k * w k)
          (weightedSpecPullback χ (AddMonoidAlgebra.single x 1))) ∧
        ∀ z, i.left z ∈ T ↔
          ∀ x : S, z ∈ C.left.basicOpen (weightedSpecPullback χ (AddMonoidAlgebra.single x 1))) :
    (∀ y, p.left y ∈ p.left '' (T : Set V) ↔ y ∈ T) ∧
      ∃ hQ : IsOpen (p.left '' (T : Set V)),
        have : IsIntegral (Over.mk cob.qplus).left := cob.geometricPlus.1
        have : IsSeparated (Over.mk cob.qplus).hom := cob.geometricPlus.2.1
        have : LocallyOfFiniteType (Over.mk cob.qplus).hom := cob.geometricPlus.2.2.1
        have : QuasiCompact (Over.mk cob.qplus).hom := cob.geometricPlus.2.2.2.1
        IsToroidalMorphism (r.left ⁻¹ᵁ ⟨_, hQ⟩) ⟨_, hQ⟩ r := by
  obtain ⟨act₁, hp₁, hgood₁, hact₁⟩ := hact
  have k₁ : IsIntegral (Over.mk cob.qplus).left := cob.geometricPlus.1
  have k₂ : IsSeparated (Over.mk cob.qplus).hom := cob.geometricPlus.2.1
  have k₃ : LocallyOfFiniteType (Over.mk cob.qplus).hom := cob.geometricPlus.2.2.1
  have k₄ : QuasiCompact (Over.mk cob.qplus).hom := cob.geometricPlus.2.2.2.1
  let i : Over.mk (cob.targetOpen.ι ≫ v) ⟶ Over.mk v := Over.homMk cob.targetOpen.ι rfl
  have hi : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion cob.targetOpen.ι)
  have hact₂ : IsModHom 𝔾 i := hact₁
  exact isToroidalMorphism_of_end v normal Q p hactV hp true
    cob.targetOpen_represents_no_limit cob.sourceOpen_represents_no_limit cob.targetOpen_nonempty
    cob.sourceOpen_nonempty _ (Over.mk cob.qplus) i cob.targetOpen.opensRange_ι cob.piPlus hp₁
    hgood₁ r hr (fun O hO d h hd => hloc O hO d h (by simpa using hd)) T hT H

end HodgeAtoms
