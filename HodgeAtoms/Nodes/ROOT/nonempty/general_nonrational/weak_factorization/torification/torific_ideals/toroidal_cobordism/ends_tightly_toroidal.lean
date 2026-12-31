module

public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.toric_target_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_birational_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.is_toroidal_embedding
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_cobordism.ends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_cobordism.ends_of_charts

/-!
# The birational map between the ends of a birational cobordism with monomial charts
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
weight zero, and on which `T` is the locus where all monomials are invertible. Suppose also that
nonvanishing loci in the two ends of semi-invariant functions of negative, respectively positive,
weight are preimages of affine opens of the end quotients. Then the images of `T` in the two end
quotients are toroidal embeddings, and the birational map between them is tightly toroidal. -/
theorem BirationalCobordism.exists_toroidal_ends_of_charts
    (Q : Over (Spec (CommRingCat.of ℂ))) [IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom] (p : Over.mk v ⟶ Q) [IsAffineHom p.left]
    [Surjective p.left] (hp : γ[𝐆, Over.mk v] ≫ p = snd 𝐆 (Over.mk v) ≫ p)
    (r₁ : Over.mk cob.qminus ⟶ Q) [IsSeparated r₁.left]
    (hr₁ : cob.piMinus ≫ r₁ =
      (Over.homMk cob.sourceOpen.ι rfl : Over.mk (cob.sourceOpen.ι ≫ v) ⟶ Over.mk v) ≫ p)
    (hact₁ : ∃ (act' : ModObj 𝔾 (Over.mk (cob.sourceOpen.ι ≫ v)))
      (hp' : act'.smul ≫ cob.piMinus = snd 𝔾 (Over.mk (cob.sourceOpen.ι ≫ v)) ≫ cob.piMinus),
      affineGoodQuotient 𝔾 (Over.mk (cob.sourceOpen.ι ≫ v)) (Over.mk cob.qminus) act'
        cob.piMinus hp' ∧
      IsModHom 𝔾 (Over.homMk cob.sourceOpen.ι rfl : Over.mk (cob.sourceOpen.ι ≫ v) ⟶ Over.mk v))
    (hloc₁ : ∀ (O : Q.left.Opens), IsAffineOpen O → ∀ (d : ℤ) (h : Γ(V, p.left ⁻¹ᵁ O)), d < 0 →
      (∀ (u : ℂˣ) (hle : p.left ⁻¹ᵁ O ≤ (translation v u).hom.left ⁻¹ᵁ p.left ⁻¹ᵁ O),
        (translation v u).hom.left.appLE _ _ hle h =
          V.presheaf.map (homOfLE le_top).op (v.appTop (read ((u ^ d : ℂˣ) : ℂ))) * h) →
      V.basicOpen h ≤ cob.sourceOpen →
        ∃ D, IsAffineOpen D ∧ cob.piMinus.left ⁻¹ᵁ D = cob.sourceOpen.ι ⁻¹ᵁ V.basicOpen h)
    (r₂ : Over.mk cob.qplus ⟶ Q) [IsSeparated r₂.left]
    (hr₂ : cob.piPlus ≫ r₂ =
      (Over.homMk cob.targetOpen.ι rfl : Over.mk (cob.targetOpen.ι ≫ v) ⟶ Over.mk v) ≫ p)
    (hact₂ : ∃ (act' : ModObj 𝔾 (Over.mk (cob.targetOpen.ι ≫ v)))
      (hp' : act'.smul ≫ cob.piPlus = snd 𝔾 (Over.mk (cob.targetOpen.ι ≫ v)) ≫ cob.piPlus),
      affineGoodQuotient 𝔾 (Over.mk (cob.targetOpen.ι ≫ v)) (Over.mk cob.qplus) act'
        cob.piPlus hp' ∧
      IsModHom 𝔾 (Over.homMk cob.targetOpen.ι rfl : Over.mk (cob.targetOpen.ι ≫ v) ⟶ Over.mk v))
    (hloc₂ : ∀ (O : Q.left.Opens), IsAffineOpen O → ∀ (d : ℤ) (h : Γ(V, p.left ⁻¹ᵁ O)), 0 < d →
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
    ∃ (k₁ : IsOpen (cob.piMinus.left '' {x : cob.sourceOpen.toScheme | x.val ∈ T}))
      (k₂ : IsOpen (cob.piPlus.left '' {x : cob.targetOpen.toScheme | x.val ∈ T})),
      have : IsIntegral (Over.mk cob.qminus).left := cob.geometricMinus.1
      have : IsSeparated (Over.mk cob.qminus).hom := cob.geometricMinus.2.1
      have : LocallyOfFiniteType (Over.mk cob.qminus).hom := cob.geometricMinus.2.2.1
      have : QuasiCompact (Over.mk cob.qminus).hom := cob.geometricMinus.2.2.2.1
      have : IsIntegral (Over.mk cob.qplus).left := cob.geometricPlus.1
      have : IsSeparated (Over.mk cob.qplus).hom := cob.geometricPlus.2.1
      have : LocallyOfFiniteType (Over.mk cob.qplus).hom := cob.geometricPlus.2.2.1
      have : QuasiCompact (Over.mk cob.qplus).hom := cob.geometricPlus.2.2.2.1
      let overlap := (quotients v normal).2.2.2 cob.sourceOpen cob.targetOpen
        cob.sourceOpen_nonempty cob.targetOpen_nonempty cob.sourceOpen_invariant
        cob.targetOpen_invariant cob.qminus cob.qplus cob.piMinus cob.piPlus cob.geometricMinus
        cob.geometricPlus cob.overlapOpenMinus cob.overlapOpenPlus cob.theta cob.theta_compatible
      IsToroidalEmbedding (Over.mk cob.qminus) ⟨_, k₁⟩ ∧
        IsToroidalEmbedding (Over.mk cob.qplus) ⟨_, k₂⟩ ∧
        IsTightlyToroidalBirationalMap (W₁ := Over.mk cob.qminus) (W₂ := Over.mk cob.qplus)
          ⟨_, k₁⟩ ⟨_, k₂⟩ overlap.1.toRationalMap := by
  have h₁ := BirationalCobordism.isToroidalMorphism_sourceEnd hactV cob Q p hp r₁ hr₁ hact₁ hloc₁ T
    hT H
  have h₂ := BirationalCobordism.isToroidalMorphism_targetEnd hactV cob Q p hp r₂ hr₂ hact₂ hloc₂ T
    hT H
  have hs₁ : Surjective cob.piMinus.left := hact₁.elim fun _ h => h.elim fun _ h => h.1.2.1
  have hs₂ : Surjective cob.piPlus.left := hact₂.elim fun _ h => h.elim fun _ h => h.1.2.1
  have : IsIntegral (Over.mk cob.qminus).left := cob.geometricMinus.1
  have : IsSeparated (Over.mk cob.qminus).hom := cob.geometricMinus.2.1
  have : LocallyOfFiniteType (Over.mk cob.qminus).hom := cob.geometricMinus.2.2.1
  have : QuasiCompact (Over.mk cob.qminus).hom := cob.geometricMinus.2.2.2.1
  have : IsIntegral (Over.mk cob.qplus).left := cob.geometricPlus.1
  have : IsSeparated (Over.mk cob.qplus).hom := cob.geometricPlus.2.1
  have : LocallyOfFiniteType (Over.mk cob.qplus).hom := cob.geometricPlus.2.2.1
  have : QuasiCompact (Over.mk cob.qplus).hom := cob.geometricPlus.2.2.2.1
  exact cob.exists_toroidal_ends Q p r₁ r₂ (congrArg CommaMorphism.left hr₁)
    (congrArg CommaMorphism.left hr₂) hs₁ hs₂ T h₁.1 h₁.2.1 h₁.2.2 h₂.2.2

end HodgeAtoms
