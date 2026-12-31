module

public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.separated
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.sectionwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.good_quotient_gm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.geometric_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.semi_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_good_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.weight_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.overlap_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.blowup_quotient.translation

/-!
# Geometric quotients of the set without a limit

Let the rank-one torus act on a normal variety with an affine good quotient. Every geometric
quotient of the open set of points without a limit at a given end is an affine good quotient, and
the nonvanishing loci of semi-invariant functions are the preimages of affine opens.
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

/-- Let the rank-one torus act on a normal variety `V` over an algebraically closed field of
characteristic zero, let `q : V ⟶ Q` be an affine invariant morphism to a separated scheme, and let
`p : U ⟶ Y` be a geometric quotient of the open set of points without a limit at the end `e`. Then
`p` is a good quotient, and if the nonvanishing locus of a semi-invariant function on the preimage
of an affine open of `Q` lies in `U`, then it is the preimage of an affine open of `Y`. -/
theorem affineGoodQuotient_of_geometricQuotient_of_no_limit [CharZero K] {V : Scheme}
    (v : V ⟶ Spec (CommRingCat.of K)) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]
    (Q : Over (Spec (CommRingCat.of K))) [IsSeparated Q.hom] (q : Over.mk v ⟶ Q)
    [IsAffineHom q.left] (hinv : γ[𝐆, Over.mk v] ≫ q = snd 𝐆 (Over.mk v) ≫ q) (e : Bool)
    {U : V.Opens}
    (hU : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.1 e U)
    (stable : let := action v
      ∀ (u : Kˣ) (y : closedPoints V), y.val ∈ U → (u • y).val ∈ U)
    {Y : Scheme} (y : Y ⟶ Spec (CommRingCat.of K)) (p : Over.mk (U.ι ≫ v) ⟶ Over.mk y)
    (geometric : (quotients v normal).2.2.1 U stable y p) :
    (∃ (actU : ModObj 𝔾 (Over.mk (U.ι ≫ v)))
      (hp : actU.smul ≫ p = snd 𝔾 (Over.mk (U.ι ≫ v)) ≫ p),
      affineGoodQuotient 𝔾 (Over.mk (U.ι ≫ v)) (Over.mk y) actU p hp ∧
      let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
      IsModHom 𝔾 (Over.homMk U.ι rfl : Over.mk (U.ι ≫ v) ⟶ Over.mk v)) ∧
    ∀ (O : Q.left.Opens), IsAffineOpen O → ∀ (d : ℤ) (h : Γ(V, q.left ⁻¹ᵁ O)),
      (∀ (u : Kˣ) (hle : q.left ⁻¹ᵁ O ≤ (translation v u).hom.left ⁻¹ᵁ q.left ⁻¹ᵁ O),
        (translation v u).hom.left.appLE _ _ hle h =
          V.presheaf.map (homOfLE le_top).op (v.appTop (read ((u ^ d : Kˣ) : K))) * h) →
      V.basicOpen h ≤ U →
        ∃ D : Y.Opens, IsAffineOpen D ∧ p.left ⁻¹ᵁ D = U.ι ⁻¹ᵁ V.basicOpen h := by
  have hqτ : ∀ u z, q.left ((translation v u).hom.left z) = q.left z := fun u z =>
    congrArg (fun g : V ⟶ Q.left => g z)
      (congrArg Over.Hom.left (translation_comp_of_invariant v q hinv u))
  have hVτ : ∀ (O : Q.left.Opens) (u : Kˣ),
      q.left ⁻¹ᵁ O ≤ (translation v u).hom.left ⁻¹ᵁ q.left ⁻¹ᵁ O := by
    intro O u z hz
    change q.left ((translation v u).hom.left z) ∈ O
    rw [hqτ]
    exact hz
  have hbasic : ∀ (O : Q.left.Opens) (d : ℤ) (h : Γ(V, q.left ⁻¹ᵁ O)),
      (∀ (u : Kˣ) (hle : q.left ⁻¹ᵁ O ≤ (translation v u).hom.left ⁻¹ᵁ q.left ⁻¹ᵁ O),
        (translation v u).hom.left.appLE _ _ hle h =
          V.presheaf.map (homOfLE le_top).op (v.appTop (read ((u ^ d : Kˣ) : K))) * h) →
      let := action v
      ∀ (u : Kˣ) (z : closedPoints V), z.val ∈ V.basicOpen h → (u • z).val ∈ V.basicOpen h := by
    intro O d h hh _ u z hz
    rw [translation_apply]
    exact basicOpen_le_preimage_translation v (hVτ O) (fun u => hh u _) u hz
  have hloc : ∀ (O : Q.left.Opens), IsAffineOpen O → ∀ (d : ℤ) (h : Γ(V, q.left ⁻¹ᵁ O)),
      (∀ (u : Kˣ) (hle : q.left ⁻¹ᵁ O ≤ (translation v u).hom.left ⁻¹ᵁ q.left ⁻¹ᵁ O),
        (translation v u).hom.left.appLE _ _ hle h =
          V.presheaf.map (homOfLE le_top).op (v.appTop (read ((u ^ d : Kˣ) : K))) * h) →
      V.basicOpen h ≤ U →
        ∃ D : Y.Opens, IsAffineOpen D ∧ p.left ⁻¹ᵁ D = U.ι ⁻¹ᵁ V.basicOpen h :=
    fun O hO d h hh hle => exists_isAffineOpen_stable_image v normal U (V.basicOpen h) hle stable
      (hbasic O d h hh) ((hO.preimage q.left).basicOpen h) y p geometric
  refine ⟨?_, hloc⟩
  have haff : IsAffineHom p.left := by
    refine isAffineHom_of_stable_cover v normal U stable y p geometric fun z hz => ?_
    obtain ⟨O, hO, hzO, -⟩ := exists_isAffineOpen_mem_and_subset
      (show q.left z ∈ (⊤ : Q.left.Opens) from trivial)
    obtain ⟨d, h, -, hh, hzh, hle⟩ := exists_semiInvariant_of_no_limit v normal e hU
      (hO.preimage q.left)
      (by
        intro _ u w hw
        rw [translation_apply]
        exact hVτ O u hw)
      (by
        intro a b hab ha
        change q.left b.val ∈ O
        rw [OrbitLimits.map_eq_of_limit v normal q hinv e hab]
        exact ha) hzO hz
    exact ⟨V.basicOpen h, hzh, hle, (hO.preimage q.left).basicOpen h, hbasic O d h hh⟩
  let actU := openAction v U stable
  have hmod := openAction_equivariant v U stable
  have hgeo := (quotients_geometric_iff v normal U stable y p).1 geometric
  have hinvY := hgeo.2.2.2.2.choose
  have hrest := hgeo.2.2.2.2.choose_spec
  have hsec := invariantFunctions_sectionwise 𝐆 (Over.mk (U.ι ≫ v)) (Over.mk y) p
    (congrArg Over.Hom.left hinvY) hrest.2.2
  obtain ⟨hp, hgood⟩ := affineGoodQuotient_gm_of_sections p hinvY haff hrest.1.surjective fun O =>
    ⟨(hsec O).1, fun s hs => (hsec O).2 s (by
      rw [Scheme.Hom.app_eq_appLE]
      exact (sectionsAgree_iff _ _ s).1 hs _ _ _)⟩
  exact ⟨_, hp, hgood, Mod.scalarRestriction_hom (gmHom).hom.hom _ _ _⟩

end HodgeAtoms
