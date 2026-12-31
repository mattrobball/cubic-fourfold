module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_splitting_neighbourhood_etale_neighbourhood
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_splitting_neighbourhood_transport_splitting

/-!
# A splitting etale neighbourhood of an affine scheme groupoid

Step of `finite_inertia_slice_splitting` (Stacks Project, More on Groupoids in Spaces,
Lemma 79.15.12 (Tag 0DTE) and Definition 79.15.1 (Tag 04RK), in Situation 79.15.3
(Tag 0DTB)): for a groupoid `R => U` in schemes with `U` affine, source and target flat,
locally of finite presentation, separated and locally quasi-finite, whose scheme-theoretic stabilizer (the equalizer of source and target) is finite over
the field point `uy`, with quasi-finite source at those equalizer points, there is an elementary
etale neighbourhood `(U', uy')` of `(U, uy)` over which the restricted relation is split:
for every representing scheme `R'` of the restricted relation (the pullback of `R` along
`U' -> U` on both sides) carrying the restricted groupoid structure transported from `R`,
there is an open subgroupoid `P` of `R'` with finite source and target containing the
stabilizer at `uy'`.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- In Situation 0DTB at the field point `uy` (finitely many points of the equalizer of
source and target over that point, and quasi-finite source there), there is an affine
elementary etale neighbourhood `U'` of `U`
at `uy` such that, for every scheme `R'` representing the restricted relation with its
transported groupoid structure, the restricted relation is split over the lifted point:
an open subgroupoid `P ⊆ R'` with finite, flat, locally finitely presented source and
target containing every arrow at `uy'` (Stacks Project, Tags 0DTE and 04RK). -/
@[blueprint "finite_inertia_slice_splitting_neighbourhood"]
theorem finiteInertia_sliceSplittingNeighbourhood
    (U : Scheme.{u}) (hU : IsAffine U)
    (R : Scheme.{u}) (s t : R ⟶ U)
    (hsflat : Flat s) (htflat : Flat t)
    (hslfp : LocallyOfFinitePresentation s) (htlfp : LocallyOfFinitePresentation t)
    (hssep : IsSeparated s) (htsep : IsSeparated t)
    (hslqf : LocallyQuasiFinite s) (htlqf : LocallyQuasiFinite t)
    (G : AffineSchemeGroupoid U R) (hGs : G.source = s) (hGt : G.target = t)
    (Sy : Scheme.{u}) (hSy : IsSpecOfField Sy) (uy : Sy ⟶ U)
    (hstabfin : ∀ pt : ↥Sy,
      Set.Finite {r : ↥(equalizer s t) |
        (equalizer.ι s t ≫ t).base r = uy.base pt})
    (hqf : ∀ (pt : ↥Sy) (r : ↥(equalizer s t)),
      (equalizer.ι s t ≫ t).base r = uy.base pt →
      Scheme.Hom.QuasiFiniteAt s ((equalizer.ι s t).base r)) :
    ∃ (U' : Scheme.{u}) (_ : IsAffine U') (g : U' ⟶ U) (_ : Etale g)
      (uy' : Sy ⟶ U') (_ : uy' ≫ g = uy),
      ∀ (R' : Scheme.{u}) (s' t' : R' ⟶ U') (jR : R' ⟶ R)
        (hjS : jR ≫ s = s' ≫ g) (hjT : jR ≫ t = t' ≫ g)
        (GR' : AffineSchemeGroupoid U' R') (hGRs : GR'.source = s')
        (hGRt : GR'.target = t')
        (hunitT : GR'.unit ≫ jR = g ≫ G.unit)
        (hinvT : GR'.inverse ≫ jR = jR ≫ G.inverse)
        (hcompT : ∀ {T : Scheme.{u}} (p q : T ⟶ R')
          (h : p ≫ GR'.target = q ≫ GR'.source),
          pullback.lift (p ≫ jR) (q ≫ jR)
              (by simpa only [Category.assoc, hGt, hGs, hjT, hjS, ← hGRt, ← hGRs] using
                congrArg (· ≫ g) h) ≫ G.composition =
            pullback.lift p q h ≫ GR'.composition ≫ jR)
        (hpull : ∀ {T : Scheme.{u}} (a : T ⟶ U') (b : T ⟶ R) (c : T ⟶ U')
          (hab : a ≫ g = b ≫ s) (hbc : b ≫ t = c ≫ g),
          ∃! m : T ⟶ R', m ≫ s' = a ∧ m ≫ t' = c ∧ m ≫ jR = b)
        (hs'flat : Flat s') (ht'flat : Flat t')
        (hs'lfp : LocallyOfFinitePresentation s')
        (ht'lfp : LocallyOfFinitePresentation t'),
      ∃ (P : Scheme.{u}) (ι : P ⟶ R') (_ : IsOpenImmersion ι)
        (GP : AffineSchemeGroupoid U' P)
        (hGPs : ι ≫ s' = GP.source) (hGPt : ι ≫ t' = GP.target),
        GP.unit ≫ ι = GR'.unit ∧
        GP.inverse ≫ ι = ι ≫ GR'.inverse ∧
        (∀ {T : Scheme.{u}} (p q : T ⟶ P) (h : p ≫ GP.target = q ≫ GP.source),
          pullback.lift (p ≫ ι) (q ≫ ι)
              (by simpa only [Category.assoc, hGRt, hGRs, hGPt, hGPs] using h) ≫
              GR'.composition =
            pullback.lift p q h ≫ GP.composition ≫ ι) ∧
        IsFinite GP.source ∧ Flat GP.source ∧ LocallyOfFinitePresentation GP.source ∧
        IsFinite GP.target ∧ Flat GP.target ∧ LocallyOfFinitePresentation GP.target ∧
        (∀ {T : Scheme.{u}} (v : T ⟶ Sy) (r : T ⟶ R'),
          r ≫ s' = v ≫ uy' → r ≫ t' = v ≫ uy' → ∃ p : T ⟶ P, p ≫ ι = r) := by
  obtain ⟨U', hU', g, hg, uy', huy', _pt0, GS, ho, ha, hs, ht, hunit, hinv, hcomp,
    _uGS, _hubase, Uo', hUo', gO, u'', hgO, _hgbase, hu'', hsplit⟩ :=
    finiteInertia_sliceSplittingNeighbourhood_etaleNeighbourhood U hU R s t hsflat htflat
      hslfp htlfp hssep htsep hslqf htlqf G hGs hGt Sy hSy uy hstabfin
  refine ⟨U', hU', g, hg, uy', huy', ?_⟩
  intro R' s' t' jR hjS hjT GR' hGRs hGRt hunitT hinvT hcompT hpull _hs'flat _ht'flat
    _hs'lfp _ht'lfp
  obtain ⟨P, ι, hι, GP, hGPs, hGPt, hunitP, hinvP, hcompP, hpsfin, hpsflat, hpslfp,
    hptfin, hptflat, hptlfp, hcont⟩ :=
    finiteInertia_sliceSplittingNeighbourhood_transportSplitting U' R' U R s' t' s t g GR'
      hGRs hGRt G GS ho ha hs ht hunit hinv hcomp Uo' hUo' gO u'' hgO jR hjS hjT hGs hGt
      hunitT hinvT (fun p q h => ⟨_, hcompT p q h⟩) hpull hsplit
  refine ⟨P, ι, hι, GP, hGPs, hGPt, hunitP, hinvP, hcompP, hpsfin, hpsflat, hpslfp,
    hptfin, hptflat, hptlfp, ?_⟩
  intro T v r hrs hrt
  exact hcont (v ≫ uy') r (fun w => by rw [Scheme.Hom.comp_apply, hu'' (v.base w)]) hrs hrt

end HodgeAtoms.Stack
