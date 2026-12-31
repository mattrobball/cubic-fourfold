module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.toric_target_points
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.end_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.toroidal_of_local_squares
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# The quotient of the points without a limit is toroidal over the good quotient
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup TauCeti.Toric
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

/-- Let `X` be a normal variety over `ℂ` with an action of `𝔾ₘ` and an invariant affine surjective
morphism to a variety `Q`, and let `U` be the open set of points without a limit at the end `e`,
with good quotient `P` over `Q`, such that the nonvanishing loci in `U` of semi-invariant functions
of the right sign on the preimages of affine opens of `Q` are preimages of affine opens of `P`. Let
`T` be a nonempty open subset of `X`. Suppose every closed point of `X` lies in a chart over an open
subscheme of `Q` on which the morphism to `Q` is the base change along an étale morphism of the
spectrum of the algebra of a finitely generated saturated monoid `S` of integral vectors over that
of its submonoid of weight zero, and on which `T` is the locus where all monomials are invertible.
Then `T` is the preimage of its image in `Q`, this image is open, and `P` over `Q` is a toroidal
morphism for this image and its preimage. -/
theorem isToroidalMorphism_of_end [IsIntegral Q.left] [LocallyOfFiniteType Q.hom]
    [QuasiCompact Q.hom] [Surjective q.left]
    (hactX : actX = Mod.scalarRestriction (gmHom).hom.hom (Over.mk x))
    (hq : γ[𝐆, Over.mk x] ≫ q = snd 𝐆 (Over.mk x) ≫ q) (e : Bool) {U U' : X.Opens}
    (hU : (OrbitLimits.construction x normal).val.2.2.2.2.2.2.2.1 e U)
    (hU' : (OrbitLimits.construction x normal).val.2.2.2.2.2.2.2.1 (!e) U')
    (hne : (U : Set X).Nonempty) (hne' : (U' : Set X).Nonempty)
    (E P : Over 𝐒) [IsIntegral P.left] [IsSeparated P.hom]
    [LocallyOfFiniteType P.hom] [QuasiCompact P.hom] [actE : ModObj 𝔾 E] (iE : E ⟶ Over.mk x)
    [IsModHom 𝔾 iE] [IsOpenImmersion iE.left] (hE : iE.left.opensRange = U) (p : E ⟶ P)
    (hp' : actE.smul ≫ p = snd 𝔾 E ≫ p) (hgood : affineGoodQuotient 𝔾 E P actE p hp')
    (r : P ⟶ Q) [IsSeparated r.left] (hr : p ≫ r = iE ≫ q)
    (hloc : ∀ (O : Q.left.Opens), IsAffineOpen O → ∀ (d : ℤ) (h : Γ(X, q.left ⁻¹ᵁ O)),
      (if e then 0 < d else d < 0) →
      (∀ (u : ℂˣ) (hle : q.left ⁻¹ᵁ O ≤ (translation x u).hom.left ⁻¹ᵁ q.left ⁻¹ᵁ O),
        (translation x u).hom.left.appLE _ _ hle h =
          X.presheaf.map (homOfLE le_top).op (x.appTop (read ((u ^ d : ℂˣ) : ℂ))) * h) →
      X.basicOpen h ≤ U →
        ∃ D : P.left.Opens, IsAffineOpen D ∧ p.left ⁻¹ᵁ D = iE.left ⁻¹ᵁ X.basicOpen h)
    (T : X.Opens) (hT : (T : Set X).Nonempty)
    (H : ∀ y : X, IsClosed ({y} : Set X) →
      ∃ (V QV : Over 𝐒) (_ : IsAffine V.left) (_ : IsAffine QV.left) (_ : ModObj 𝔾 V)
        (i : V ⟶ Over.mk x) (_ : IsModHom 𝔾 i) (_ : IsOpenImmersion i.left) (j : QV ⟶ Q)
        (_ : IsOpenImmersion j.left) (π : V ⟶ QV) (_ : IsPullback i.left π.left q.left j.left)
        (_ : y ∈ Set.range i.left) (n : ℕ) (w : Fin n → ℤ) (S S₀ : AddSubmonoid (Fin n → ℤ))
        (L : Finset (Fin n → ℤ)) (h₀ : S₀ ≤ S)
        (χ : V.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)))
        (κ₀ : QV.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S₀))),
        (∀ t : ℂˣ, (∀ k, t ^ w k = 1) → t = 1) ∧ (∀ x, x ∈ S ↔ ∀ l ∈ L, 0 ≤ ∑ i, l i * x i) ∧
        (∀ x, ∃ a ∈ S, a + x ∈ S) ∧ (∀ x ∈ S, x ∈ S₀ ↔ ∑ k, x k * w k = 0) ∧ Etale κ₀ ∧
        κ₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S₀))) = QV.hom ∧
        χ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) = V.hom ∧
        IsPullback χ π.left (Spec.map (CommRingCat.ofHom
          (AddMonoidAlgebra.mapDomainRingHom ℂ (AddSubmonoid.inclusion h₀)))) κ₀ ∧
        (∀ x : S, IsWeightFunction ℂ V (∑ k, (x : Fin n → ℤ) k * w k)
          (weightedSpecPullback χ (AddMonoidAlgebra.single x 1))) ∧
        ∀ v, i.left v ∈ T ↔
          ∀ x : S, v ∈ V.left.basicOpen (weightedSpecPullback χ (AddMonoidAlgebra.single x 1))) :
    (∀ y, q.left y ∈ q.left '' (T : Set X) ↔ y ∈ T) ∧
      ∃ hQ : IsOpen (q.left '' (T : Set X)),
        IsToroidalMorphism (r.left ⁻¹ᵁ ⟨_, hQ⟩) ⟨_, hQ⟩ r := by
  refine isToroidalMorphism_of_local_squares r q.left T hT fun y hy => ?_
  -- a closed point over `y`
  have hX : CompactSpace (Over.mk x).left := QuasiCompact.compactSpace_of_compactSpace x
  obtain ⟨y', hpy, hy'⟩ := IsClosed.exists_closed_singleton (hy.preimage q.left.continuous)
    ((Set.singleton_nonempty y).preimage q.left.surjective)
  obtain ⟨V, QV, _, _, _, i, _, _, j, _, π, hsq, ⟨z, hz⟩, n, w, S, S₀, L, h₀, χ, κ₀, hw, hL, hgen,
    hS₀, hκ₀, hκ₀S, hχS, hχsq, hχ, hTV⟩ := H y' hy'
  have : Nonempty V.left := ⟨z⟩
  obtain ⟨P', a, k, Y₁, Y₂, τ, O, θ, κ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ :=
    exists_toric_square_of_end x normal Q q hactX hq e hU hU' hne hne' E P iE hE p hp' hgood r hr
      hloc V QV i j π hsq w hw L hL hgen h₀ hS₀ χ κ₀ hκ₀S hχS hχsq hχ
  refine ⟨P', QV, a, k, j, inferInstance, ⟨π.left z, ?_⟩, Y₁, Y₂, τ, O, θ, κ, h1, h2, h3, h4, h5,
    h6, h7, h8, h9, fun x' z' hz' => ?_⟩
  · have h11 : q.left (i.left z) = j.left (π.left z) :=
      congrArg (fun f : V.left ⟶ Q.left => f z) hsq.w
    rw [← h11, hz]
    exact hpy
  · obtain ⟨v, rfl, rfl⟩ := Scheme.exists_preimage_of_isPullback hsq x' z' hz'.symm
    exact (h10 v).trans (hTV v).symm

end HodgeAtoms
