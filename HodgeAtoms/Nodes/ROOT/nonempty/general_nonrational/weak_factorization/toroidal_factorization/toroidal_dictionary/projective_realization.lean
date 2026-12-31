module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.blowup_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.exponents
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.glued_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.toric_monomial_blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.good_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity.relative_projectivity

/-!
# Projective realizations of a subdivision

Let `U ⊆ W` be a nonsingular toroidal embedding of a complex variety and `f : W' ⟶ W` a proper
birational morphism realizing a projective subdivision `Δ` of `K(W, U)`. Then `f` is projective
in the sense of EGA II 5.5.2 (KKMS, Theorem 9*).
-/

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A proper birational morphism `f : W' ⟶ W` realizing a projective subdivision `Δ` of the
boundary complex of a nonsingular toroidal embedding `U ⊆ W` is projective in the sense of
EGA II 5.5.2. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization"]
theorem projectiveRealization {W W' : Over 𝐒}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral W'.left] [IsSeparated W'.hom] [LocallyOfFiniteType W'.hom] [QuasiCompact W'.hom]
    {U : W.left.Opens}
    {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {f : W' ⟶ W}
    (_hf : RealizesSubdivision W W' U hK Δ f) (_hΔ : Δ.IsProjective) :
    IsGrothendieckProjective f.left := by
  have := hK.finite_ray
  let _ : ∀ c : (ConeComplex.mk _ hK).Cell, Fintype ((ConeComplex.mk _ hK).rays c) :=
    fun c => Fintype.ofFinite _
  have : IsLocallyNoetherian W.left := LocallyOfFiniteType.isLocallyNoetherian W.hom
  obtain ⟨A, hA, hAΔ⟩ := _hΔ.exists_exponents
  choose c hc using fun x : W.left =>
    toroidalBoundaryComplex.exists_mem_carrier (U := (U : Set W.left)) x
  choose O hxO b hbs hO hb hcoord q hq using fun x : W.left => _hf.exists_coordinates (hc x)
  obtain ⟨I, hI⟩ := exists_glued_monomialIdealSheaf hK A hA
    fun x => ⟨c x, O x, hxO x, b x, hbs x, hO x, hcoord x⟩
  refine relative_rees_blowup_isGrothendieckProjective I f.left ?_
  exact isBlowUp_of_isPullback I f.left O (fun x => ⟨x, hxO x⟩) (fun x => monomialIdealSheaf (A (c x)))
    (fun x => (Δ.toricMap (c x)).left) (fun x => isBlowUp_toricMap Δ (c x) (A (c x)) (hAΔ (c x))) b
    (fun x => hI (c x) (O x) (b x) (hbs x) (hO x) (hcoord x)) q hq

end HodgeAtoms
