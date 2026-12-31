module

public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.«def».normalized_blow_up.generator_locus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import Hironaka.Scheme.IdealSheaf.Defs
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.«def».normalized_blow_up.complement_nonempty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.end_lift_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_end_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.toroidal_of_local_squares
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# The lifted end of a cobordism is toroidal over the good quotient of the lifted cobordism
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

variable {X : Scheme} (x : X ⟶ Spec (CommRingCat.of ℂ)) [IsIntegral X] [IsSeparated x]
  [LocallyOfFiniteType x] [QuasiCompact x]
  (normal : ∀ z : X, IsIntegrallyClosed (X.presheaf.stalk z))
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))) (Over.mk x)]
  [actX : ModObj (Grp.X (multiplicativeGroupScheme ℂ)) (Over.mk x)]
  (Q : Over (Spec (CommRingCat.of ℂ))) [IsSeparated Q.hom] (q : Over.mk x ⟶ Q)
  [IsAffineHom q.left]

/-- In the situation of `IsNormalizedBlowUp.exists_end_square`, let `rQ : Q' ⟶ Q` be the normalized
blow-up along `J`, let `fe : P' ⟶ P` be the normalized blow-up along the pullback of `J`, and let
`h : Z ⟶ P'` be a morphism with the toric charts of the canonical toroidal lift. Then the points of
`W'` outside the support of `J` are the preimage of an open subset of `Q'`, and `Z` over `Q'` is a
toroidal morphism for this open subset and its preimage. -/
theorem IsNormalizedBlowUp.isToroidalMorphism_of_end_lift [Smooth x] [IsIntegral Q.left]
    [LocallyOfFiniteType Q.hom] (hpi : actX.smul ≫ q = snd 𝔾 (Over.mk x) ≫ q)
    (hgoodX : affineGoodQuotient 𝔾 (Over.mk x) Q actX q hpi)
    (heff : ∀ t : 𝟙_ (Over 𝐒) ⟶ 𝔾, (TauCeti.translation (Over.mk x) t).hom = 𝟙 (Over.mk x) → t = 1)
    (hactX : actX = Mod.scalarRestriction (gmHom).hom.hom (Over.mk x))
    (hq : γ[𝐆, Over.mk x] ≫ q = snd 𝐆 (Over.mk x) ≫ q) (e : Bool) {U U' : X.Opens}
    (hU : (OrbitLimits.construction x normal).val.2.2.2.2.2.2.2.1 e U)
    (hU' : (OrbitLimits.construction x normal).val.2.2.2.2.2.2.2.1 (!e) U')
    (hne : (U : Set X).Nonempty) (hne' : (U' : Set X).Nonempty)
    (E P : Over 𝐒) [IsIntegral P.left] [actE : ModObj 𝔾 E] (iE : E ⟶ Over.mk x) [IsModHom 𝔾 iE]
    [IsOpenImmersion iE.left] (hE : iE.left.opensRange = U) (p : E ⟶ P)
    (hp : actE.smul ≫ p = snd 𝔾 E ≫ p) (hgood : affineGoodQuotient 𝔾 E P actE p hp)
    (r : P ⟶ Q) [IsSeparated r.left] (hr : p ≫ r = iE ≫ q)
    (hloc : ∀ (O : Q.left.Opens), IsAffineOpen O → ∀ (d : ℤ) (h : Γ(X, q.left ⁻¹ᵁ O)),
      (if e then 0 < d else d < 0) →
      (∀ (u : ℂˣ) (hle : q.left ⁻¹ᵁ O ≤ (translation x u).hom.left ⁻¹ᵁ q.left ⁻¹ᵁ O),
        (translation x u).hom.left.appLE _ _ hle h =
          X.presheaf.map (homOfLE le_top).op (x.appTop (read ((u ^ d : ℂˣ) : ℂ))) * h) →
      X.basicOpen h ≤ U →
        ∃ D : P.left.Opens, IsAffineOpen D ∧ p.left ⁻¹ᵁ D = iE.left ⁻¹ᵁ X.basicOpen h)
    {N : ℕ} (c : Fin N → ℤ) (J : Q.left.IdealSheafData) (W' Q' : Over 𝐒) [IsIntegral W'.left]
    [LocallyOfFiniteType W'.hom] [IsIntegral Q'.left] [LocallyOfFiniteType Q'.hom]
    [actW' : ModObj 𝔾 W'] (pi' : W' ⟶ Q') (hpi' : actW'.smul ≫ pi' = snd 𝔾 W' ≫ pi')
    (hgood' : affineGoodQuotient 𝔾 W' Q' actW' pi' hpi') (f : W' ⟶ Over.mk x) [IsModHom 𝔾 f]
    (hf : IsNormalizedBlowUp (J.comap q.left) f.left)
    (hideal : ∀ (T : Q.left.Opens) (hT : IsAffineOpen T) (V : Over 𝐒) [IsAffine V.left]
      [ModObj 𝔾 V] (i : V ⟶ Over.mk x) [IsModHom 𝔾 i] [IsOpenImmersion i.left]
      (_ : i.left ''ᵁ ⊤ = q.left ⁻¹ᵁ T) (h : ⊤ ≤ i.left ⁻¹ᵁ q.left ⁻¹ᵁ T),
      ((J.comap q.left).ideal ⟨q.left ⁻¹ᵁ T, hT.preimage q.left⟩).map (i.left.appLE _ ⊤ h).hom =
        ∏ j, Ideal.span {a | IsWeightFunction ℂ V (c j) a})
    (hsat : ∀ (T : Q.left.Opens) (hT : IsAffineOpen T) (V : Over 𝐒) [IsAffine V.left]
      [ModObj 𝔾 V] (i : V ⟶ Over.mk x) [IsModHom 𝔾 i] [IsOpenImmersion i.left]
      (_ : i.left ''ᵁ ⊤ = q.left ⁻¹ᵁ T) (h : ⊤ ≤ i.left ⁻¹ᵁ q.left ⁻¹ᵁ T),
      ∀ m ∈ (J.comap q.left).ideal ⟨q.left ⁻¹ᵁ T, hT.preimage q.left⟩,
        IsWeightFunction ℂ V (∑ j, c j) (i.left.appLE _ ⊤ h m) →
          ∃ D : Q'.left.Opens, IsAffineOpen D ∧ pi'.left.base ⁻¹' (D : Set Q'.left) =
            generatorLocus (J.comap q.left) f.left ⟨q.left ⁻¹ᵁ T, hT.preimage q.left⟩ m)
    (hchar : ∀ (V : Over 𝐒) [IsAffine V.left] [ModObj 𝔾 V] (i : V ⟶ Over.mk x) [IsModHom 𝔾 i]
      [IsOpenImmersion i.left] {n : ℕ} (z : Fin n → Γ(V.left, ⊤)) (w : Fin n → ℤ)
      (_ : ∀ k, IsWeightFunction ℂ V (w k) (z k))
      (h : V.left ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ))) [Etale h]
      (_ : h ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ))) = V.hom)
      (_ : ∀ k, h.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X k)) = z k)
      (z₀ : 𝟙_ (Over 𝐒) ⟶ V) (k : Fin n),
      ∃ j, ∀ t : ℂˣ, (∀ s : 𝟙_ (Over 𝐒) ⟶ 𝔾,
        multiplicativeGroupSchemePointsMulEquiv (R := ℂ) (A := ℂ)
          (toUnit (Scheme.asOver (Spec (CommRingCat.of ℂ)) 𝐒) ≫ s) = t →
        z₀ ≫ (TauCeti.translation V s).hom = z₀) → t ^ w k = t ^ c j)
    [Stacks.AlgebraicGeometry.IsNormal Q.left] [TauCeti.AlgebraicGeometry.IsNormalScheme P.left]
    [QuasiCompact W'.hom] [IsSeparated Q'.hom] [QuasiCompact Q'.hom] [Surjective pi'.left]
    (rQ : Q' ⟶ Q) (hrQ : IsNormalizedBlowUp J rQ.left) (hpiQ : pi' ≫ rQ = f ≫ q) (P' Z : Over 𝐒)
    [IsIntegral P'.left] [IsIntegral Z.left] [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom]
    [QuasiCompact Z.hom] (fe : P' ⟶ P) (hfe : IsNormalizedBlowUp (J.comap r.left) fe.left)
    (r' : P' ⟶ Q') (hr' : r' ≫ rQ = fe ≫ r) (h : Z ⟶ P')
    (H : ∀ (V : P.left.Opens) (_ : (V : Set P.left).Nonempty) (X : ToricVarietyOver 𝐒)
        (ηV : V.toScheme ⟶ X.X.left) (_ : Etale ηV) (_ : ηV ≫ X.X.hom = V.ι ≫ P.hom)
        (JX : X.X.left.IdealSheafData)
        (_ : JX.comap X.action.smul.left =
          JX.comap (snd (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X X.X).left)
        (_ : ∀ x ∈ Set.range X.embedding.left, x ∉ JX.support)
        (_ : JX.comap ηV = (J.comap r.left).comap V.ι),
        ∃ (Z₁ W₁ : ToricVarietyOver 𝐒) (τ : Z₁.X ⟶ W₁.X) (σ : W₁.X ⟶ X.X)
          (ηVW : (fe.left ⁻¹ᵁ V).toScheme ⟶ W₁.X.left)
          (ηVZ : (h.left ⁻¹ᵁ fe.left ⁻¹ᵁ V).toScheme ⟶ Z₁.X.left), Etale ηVW ∧
          @IsToricMorphism Z₁.toComplex W₁.toComplex τ ∧
          IsPullback ηVZ (h.left ∣_ fe.left ⁻¹ᵁ V) τ.left ηVW ∧
          @IsToricMorphism W₁.toComplex X.toComplex σ ∧
          IsPullback ηVW (fe.left ∣_ V) σ.left ηV ∧ (JX.comap σ.left).IsInvertible ∧
          IsProper (τ ≫ σ).left ∧ (∀ O : X.X.left.Opens,
            (O : Set X.X.left) = Set.range X.embedding.left → IsIso ((τ ≫ σ).left ∣_ O)) ∧
          ∀ z, (τ ≫ σ).left z ∈ Set.range X.embedding.left ↔ z ∈ Set.range Z₁.embedding.left)
    (T : W'.left.Opens) (hT : ∀ y, y ∈ T ↔ f.left y ∉ (J.comap q.left).support) :
    (∀ y, pi'.left y ∈ pi'.left '' (T : Set W'.left) ↔ y ∈ T) ∧
      ∃ hQ : IsOpen (pi'.left '' (T : Set W'.left)),
        IsToroidalMorphism ((h ≫ r').left ⁻¹ᵁ ⟨_, hQ⟩) ⟨_, hQ⟩ (h ≫ r') := by
  have hX : IsIntegral (Over.mk x).left := ‹IsIntegral X›
  have hTne : (T : Set W'.left).Nonempty := by
    obtain ⟨y, hy⟩ := hf.exists_notMem_support
    exact ⟨y, (hT y).mpr hy⟩
  refine isToroidalMorphism_of_local_squares (h ≫ r') pi'.left T hTne fun y hy => ?_
  -- a closed point over `y`
  have hW'c : CompactSpace W'.left := QuasiCompact.compactSpace_of_compactSpace W'.hom
  obtain ⟨y₀, hy₀, hy₀c⟩ := IsClosed.exists_closed_singleton (hy.preimage pi'.left.continuous)
    ((Set.singleton_nonempty y).preimage pi'.left.surjective)
  obtain ⟨D, hD, QV, P₁, _, j, _, a, k, Y₁, Y₂, τ, O, θ, κ, J₂, hk, hτ, hO, _, hpre, _, hθ, _, hκS,
    hinv, hT₂, hJ₂, ⟨s, hs⟩, hpts⟩ := hf.exists_end_square x normal Q q hpi hgoodX heff hactX hq e
      hU hU' hne hne' E P iE hE p hp hgood r hr hloc c J W' Q' pi' hpi' hgood' f hideal hsat hchar
      y₀ hy₀c
  obtain ⟨Z₂, NV, b, kZ, kN, hkN, Z₁, N₁, m, O', θ', κ', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11⟩ := IsNormalizedBlowUp.exists_lift_end_square r rQ hrQ fe hfe r' hr' h H D j a k Y₁ Y₂ τ O θ
      κ J₂ hk hτ hO hpre hθ hκS hinv hT₂ hJ₂ ⟨_, hs⟩
  have hpq : ∀ y, rQ.left (pi'.left y) = q.left (f.left y) := fun y =>
    congrArg (fun g : W' ⟶ Q => g.left y) hpiQ
  have hy₁ : pi'.left y₀ = y := hy₀
  refine ⟨Z₂, NV, b, kZ, kN, hkN, ?_, Z₁, N₁, m, O', θ', κ', h2, h3, h4, h5, h6, h7, h8, h9, h10,
    fun y' z hz => ?_⟩
  · obtain ⟨w, hw, -⟩ := hpts y₀ hD
    rw [← hy₁]
    exact h1 _ hD ⟨w, hw.trans (hpq y₀).symm⟩
  · obtain ⟨hzD, w, hw, hwO⟩ := h11 z
    rw [hz] at hzD hw
    obtain ⟨w', hw', hw'O⟩ := hpts y' hzD
    have h12 : w = w' := j.left.isOpenEmbedding.injective (by rw [hw, hpq, hw'])
    rw [hwO, h12, hw'O, hT]

end HodgeAtoms
