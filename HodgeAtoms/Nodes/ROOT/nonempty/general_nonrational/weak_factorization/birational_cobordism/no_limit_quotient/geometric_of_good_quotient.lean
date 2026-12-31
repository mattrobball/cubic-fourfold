module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.geometric_of_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.good_quotient_gm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.api

/-!
# Good quotients of stable opens with a unit of nonzero weight are geometric
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝔾" => Grp.X (multiplicativeGroupScheme K)
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁
local notation "read" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of K))

variable [IsAlgClosed K]

/-- Let the rank-one split torus act on a normal variety `V` over an algebraically closed field of
characteristic zero, let `U` be a stable open and let `p : U ⟶ X` be an affine good quotient onto a
variety. If every point of `X` lies in an affine open over which there is an invertible function
that every translation by `u` multiplies by `u ^ d`, with `d ≠ 0`, then `p` is a geometric
quotient. -/
theorem geometricQuotient_of_affineGoodQuotient_of_isUnit [CharZero K] {V : Scheme}
    (v : V ⟶ Spec (CommRingCat.of K)) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]
    (U : V.Opens) [IsIntegral U.toScheme]
    (stable : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U)
    {X : Scheme} (x : X ⟶ Spec (CommRingCat.of K)) [IsIntegral X] [IsSeparated x]
    [LocallyOfFiniteType x] [QuasiCompact x] (p : Over.mk (U.ι ≫ v) ⟶ Over.mk x)
    (hp : (openAction v U stable).smul ≫ p = snd 𝐆 (Over.mk (U.ι ≫ v)) ≫ p)
    (hgood : affineGoodQuotient 𝐆 (Over.mk (U.ι ≫ v)) (Over.mk x) (openAction v U stable) p hp)
    (H : letI := openAction v U stable
      ∀ y : X, ∃ (A : X.Opens) (d : ℤ) (h : Γ(U, p.left ⁻¹ᵁ A)), y ∈ A ∧
      IsAffineOpen A ∧ d ≠ 0 ∧ p.left ⁻¹ᵁ A ≤ U.toScheme.basicOpen h ∧
      ∀ (u : Kˣ) (hle : p.left ⁻¹ᵁ A ≤ (translation (U.ι ≫ v) u).hom.left ⁻¹ᵁ p.left ⁻¹ᵁ A),
        (translation (U.ι ≫ v) u).hom.left.appLE _ _ hle h =
          (U.toScheme.presheaf.map (homOfLE (le_top : p.left ⁻¹ᵁ A ≤ ⊤)).op
            ((U.ι ≫ v).appTop (read ((u ^ d : Kˣ) : K))) : Γ(U, p.left ⁻¹ᵁ A)) * h) :
    (quotients v normal).2.2.1 U stable x p := by
  let actU := openAction v U stable
  have hleft := congrArg Over.Hom.left hp
  have hsurj : Function.Surjective p.left :=
    (affineGoodQuotient_surjective 𝐆 _ _ p hleft hgood).surj
  obtain ⟨hq, hg⟩ := affineGoodQuotient_gm_of_isIso p hp hgood.1 hsurj
    fun O => ⟨(affineGoodQuotient_sectionwise 𝐆 _ _ p hleft hgood O).1, fun s hs => by
      refine (affineGoodQuotient_sectionwise 𝐆 _ _ p hleft hgood O).2 s ?_
      have h1 := (sectionsAgree_iff _ _ s).mp hs _ le_rfl
        (le_of_eq (congrArg (fun h : (𝐆 ⊗ Over.mk (U.ι ≫ v)).left ⟶ X => h ⁻¹ᵁ O) hleft))
      rwa [Scheme.Hom.appLE_eq_app] at h1⟩
  have : IsIntegral (Over.mk x).left := ‹IsIntegral X›
  have : IsSeparated (Over.mk x).hom := ‹IsSeparated x›
  have : LocallyOfFiniteType (Over.mk x).hom := ‹LocallyOfFiniteType x›
  have : QuasiCompact (Over.mk x).hom := ‹QuasiCompact x›
  obtain ⟨hquot, hfib⟩ := isQuotientMap_and_fibre_eq_orbit_of_isUnit (U.ι ≫ v) (Over.mk x) p hq hg H
  rw [quotients_geometric_iff]
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, hp, hquot, hfib, hgood.2.2⟩

end HodgeAtoms
