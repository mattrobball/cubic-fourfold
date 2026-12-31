module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.SpaceRepGroupoidMatch
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_splitting_composite
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_splitting_neighbourhood
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_splitting_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_splitting_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_splitting_stabilizer

/-!
# Splitting the atlas relation after an elementary etale neighbourhood

Step of `finite_inertia_slice_etale_chart` (Stacks Project, More on Groupoids in Spaces,
Lemma 79.15.12 (Tag 0DTE), applied in the proof of Morphisms of Stacks Lemma 101.32.4
(Tag 0DU4)): for the groupoid `R ⇒ U` of the locally quasi-finite atlas of
`finite_inertia_slice_atlas`, the stabilizer at the lifted point `uy` is finite (the
automorphism group at `x` is finite, by finite inertia), so Situation 79.15.3 (Tag 0DTB)
holds and, `U` being affine, there is an elementary etale neighbourhood `(U', uy') → (U, uy)`
over which the restricted relation `R' = U' ×_X U'` is split over `uy'`: an open subgroupoid
`P ⊆ R'` with finite, flat, locally finitely presented source and target containing the
stabilizer at `uy'` (Stacks, Definition 79.15.1 (Tag 04RK), clause (2)).
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Given the affine locally quasi-finite atlas `a : h_U ⟶ X` of a point `x` of a stack `X`
with finite inertia from `finiteInertia_sliceAtlas`, with relation scheme `R` and its
canonical groupoid structure, there is an affine elementary etale neighbourhood
`g : U' ⟶ U` at the lift of `x` such that the restricted relation `R' = U' ×_X U'` has a
splitting over the lifted point: an open subgroupoid `P ⊆ R'` whose source and target are
finite, flat and locally of finite presentation and which contains the stabilizer at the
lifted field point (Stacks Project, Tags 0DTE and 04RK). -/
@[blueprint "finite_inertia_slice_splitting"]
theorem finiteInertia_sliceSplitting (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    (hI : ∀ (S : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack S) X)
      (R : SpaceRep a a), MorphismProperty.presheaf @IsFinite R.isomToBase)
    (x : dmFiniteTypeProperStacks.points X)
    (U : Scheme.{u}) (hU : IsAffine U)
    (a : StackInGroupoids.Hom (schemeStack U) X)
    (ha : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite)) a)
    (Sy : Scheme.{u}) (hSy : IsSpecOfField Sy) (uy : Sy ⟶ U)
    (hoy : (Classical.choose (stackPoints_map_continuous a))
      (show dmFiniteTypeProperStacks.points (schemeStack U) from
        (Quot.mk _ ⟨Sy, hSy, ⟨⟨uy⟩⟩⟩ : StackPoints (schemeStack U))) = x)
    (Rrep : SpaceRep a a) (R : Scheme.{u}) (ε : yoneda.obj R ≅ Rrep.space)
    (s t : R ⟶ U)
    (hεs : ε.hom ≫ Rrep.toSource = yoneda.map s)
    (hεt : ε.hom ≫ Rrep.toBase = yoneda.map t)
    (hsflat : Flat s) (htflat : Flat t)
    (hslfp : LocallyOfFinitePresentation s) (htlfp : LocallyOfFinitePresentation t)
    (hssep : IsSeparated s) (htsep : IsSeparated t)
    (hslqf : LocallyQuasiFinite s) (htlqf : LocallyQuasiFinite t)
    (G : AffineSchemeGroupoid U R) (hGs : G.source = s) (hGt : G.target = t)
    (hmatchG : SpaceRepGroupoidMatch Rrep ε G) :
    ∃ (U' : Scheme.{u}) (_ : IsAffine U') (g : U' ⟶ U) (_ : Etale g)
      (uy' : Sy ⟶ U') (_ : uy' ≫ g = uy)
      (R'rep : SpaceRep ((schemeStackMap g).vcomp a) ((schemeStackMap g).vcomp a))
      (R' : Scheme.{u}) (ε' : yoneda.obj R' ≅ R'rep.space) (s' t' : R' ⟶ U')
      (jR : R' ⟶ R) (hjS : jR ≫ s = s' ≫ g) (hjT : jR ≫ t = t' ≫ g)
      (GR' : AffineSchemeGroupoid U' R')
      (hGRs : GR'.source = s') (hGRt : GR'.target = t')
      (P : Scheme.{u}) (ι : P ⟶ R') (_ : IsOpenImmersion ι)
      (GP : AffineSchemeGroupoid U' P)
      (hGPs : ι ≫ s' = GP.source) (hGPt : ι ≫ t' = GP.target),
      IsRepresentableWith
          (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite))
          ((schemeStackMap g).vcomp a) ∧
        ε'.hom ≫ R'rep.toSource = yoneda.map s' ∧
        ε'.hom ≫ R'rep.toBase = yoneda.map t' ∧
        SpaceRepGroupoidMatch R'rep ε' GR' ∧
        Flat s' ∧ Flat t' ∧ LocallyOfFinitePresentation s' ∧ LocallyOfFinitePresentation t' ∧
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
          r ≫ s' = v ≫ uy' → r ≫ t' = v ≫ uy' → ∃ p : T ⟶ P, p ≫ ι = r) ∧
        (Classical.choose (stackPoints_map_continuous ((schemeStackMap g).vcomp a)))
          (show dmFiniteTypeProperStacks.points (schemeStack U') from
            (Quot.mk _ ⟨Sy, hSy, ⟨⟨uy'⟩⟩⟩ : StackPoints (schemeStack U'))) = x := by
  obtain ⟨hstabfin, hqf⟩ := finiteInertia_sliceSplittingStabilizer X hI U a
    Rrep R ε s t hεs hεt hslqf Sy uy
  obtain ⟨U', hU', g, hg, uy', huy', hsplit⟩ :=
    finiteInertia_sliceSplittingNeighbourhood U hU R s t hsflat htflat hslfp htlfp hssep
      htsep hslqf htlqf G hGs hGt Sy hSy uy hstabfin hqf
  have hgflat : Flat g := (Etale.iff_flat_and_formallyUnramified.mp hg).1
  have hglfp : LocallyOfFinitePresentation g :=
    (Etale.iff_flat_and_formallyUnramified.mp hg).2.2
  obtain ⟨R'rep, R', ε', s', t', jR, hjS, hjT, GR', hGRs, hGRt, hε's, hε't, hmatch',
    hs'flat, ht'flat, hs'lfp, ht'lfp, hunitT, hinvT, hcompT, hpull⟩ :=
    finiteInertia_sliceSplittingRestrict X U a Rrep R ε s t hεs hεt hsflat htflat hslfp
      htlfp G hGs hGt hmatchG U' g hgflat hglfp
  obtain ⟨P, ι, hι, GP, hGPs, hGPt, hunit, hinv, hcomp, hGPsfin, hGPsflat, hGPslfp,
    hGPtfin, hGPtflat, hGPtlfp, hstab⟩ :=
    hsplit R' s' t' jR hjS hjT GR' hGRs hGRt hunitT hinvT hcompT hpull hs'flat ht'flat
      hs'lfp ht'lfp
  have hrepr := finiteInertia_sliceSplittingComposite X U a ha U' g hg
  have hpt := finiteInertia_sliceSplittingPoint X U a Sy hSy uy x hoy U' g uy' huy'
  exact ⟨U', hU', g, hg, uy', huy', R'rep, R', ε', s', t', jR, hjS, hjT, GR', hGRs, hGRt,
    P, ι, hι, GP, hGPs, hGPt, hrepr, hε's, hε't, hmatch', hs'flat, ht'flat, hs'lfp, ht'lfp,
    hunit, hinv, hcomp, hGPsfin, hGPsflat, hGPslfp, hGPtfin, hGPtflat, hGPtlfp, hstab,
    hpt⟩

end HodgeAtoms.Stack
