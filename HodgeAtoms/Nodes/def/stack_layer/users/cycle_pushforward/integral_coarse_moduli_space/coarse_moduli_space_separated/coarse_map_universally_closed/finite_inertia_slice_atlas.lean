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
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_relation_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_groupoid_laws

/-!
# A locally quasi-finite affine atlas at a point of a stack with finite inertia

Step of `finite_inertia_slice_etale_chart` (Stacks Project, Morphisms of Stacks, Lemma
101.32.3 (Tag 0DU3), first part, applied in the proof of Lemma 101.32.4 (Tag 0DU4)): finite
inertia makes the inertia locally quasi-finite and separated, so the diagonal is separated
(Stacks 0CL0) and `X` is quasi-Deligne-Mumford. By Stacks 06MF there is then an affine scheme
`U` with a flat, locally finitely presented, locally quasi-finite morphism `a : h_U ⟶ X`
through which the point `x` lifts. The self 2-fibre product is represented by a scheme `R`
(Stacks 03XX, since the diagonal is separated) whose projections `s, t : R ⟶ U` are flat,
locally of finite presentation, separated and locally quasi-finite, and `R ⇒ U` carries its
canonical groupoid structure.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- A point `x` of an algebraic stack `X` with finite inertia lifts to an affine scheme `U`
through a flat, locally finitely presented, locally quasi-finite atlas `a : h_U ⟶ X`, whose
self 2-fibre product is represented by a scheme `R` with projections `s, t : R ⟶ U` flat,
locally of finite presentation, separated and locally quasi-finite, the groupoid structure
of `R ⇒ U` being the canonical one from the groupoid fibres of `X` (Stacks Project, Tags
06MF, 0DU3 and 0CL0). -/
@[blueprint "finite_inertia_slice_atlas"]
theorem finiteInertia_sliceAtlas (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    (hI : ∀ (S : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack S) X)
      (R : SpaceRep a a), MorphismProperty.presheaf @IsFinite R.isomToBase)
    (x : dmFiniteTypeProperStacks.points X) :
    ∃ (U : Scheme.{u}) (_ : IsAffine U)
      (a : StackInGroupoids.Hom (schemeStack U) X)
      (Sy : Scheme.{u}) (hSy : IsSpecOfField Sy) (uy : Sy ⟶ U)
      (Rrep : SpaceRep a a) (R : Scheme.{u}) (ε : yoneda.obj R ≅ Rrep.space)
      (s t : R ⟶ U),
      IsRepresentableWith
          (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite)) a ∧
        ε.hom ≫ Rrep.toSource = yoneda.map s ∧
        ε.hom ≫ Rrep.toBase = yoneda.map t ∧
        Flat s ∧ Flat t ∧
        LocallyOfFinitePresentation s ∧ LocallyOfFinitePresentation t ∧
        IsSeparated s ∧ IsSeparated t ∧
        LocallyQuasiFinite s ∧ LocallyQuasiFinite t ∧
        (∃ G : AffineSchemeGroupoid U R, G.source = s ∧ G.target = t ∧
          SpaceRepGroupoidMatch Rrep ε G) ∧
        (Classical.choose (stackPoints_map_continuous a))
          (show dmFiniteTypeProperStacks.points (schemeStack U) from
            (Quot.mk _ ⟨Sy, hSy, ⟨⟨uy⟩⟩⟩ : StackPoints (schemeStack U))) = x := by
  have hI' : ∀ (S₀ : Scheme.{u}) (a₀ : StackInGroupoids.Hom (schemeStack S₀) X)
      (R₀ : SpaceRep a₀ a₀), HoldsViaSome @LocallyQuasiFinite R₀.isomToBase := by
    intro S₀ a₀ R₀
    have hfin := hI S₀ a₀ R₀
    have hpb := hfin.rep.isPullback (𝟙 (yoneda.obj S₀))
    haveI : IsIso (hfin.rep.fst (𝟙 (yoneda.obj S₀))) := hpb.isIso_fst_of_isIso
    haveI : IsFinite (hfin.rep.snd (𝟙 (yoneda.obj S₀))) := hfin.property_snd _
    have hw : hfin.rep.fst (𝟙 (yoneda.obj S₀)) ≫ R₀.isomToBase =
        yoneda.map (hfin.rep.snd (𝟙 (yoneda.obj S₀))) := by
      simpa using hpb.w
    show ∃ π : EtalePresentation R₀.isomSpace,
      LocallyQuasiFinite (yoneda.preimage (π.a ≫ R₀.isomToBase))
    refine ⟨⟨hfin.rep.pullback (𝟙 (yoneda.obj S₀)), hfin.rep.fst _,
      Spaces.EtaleAtlas.of_isIso _⟩, ?_⟩
    simpa [hw] using
      (AlgebraicGeometry.instLocallyQuasiFiniteOfIsFinite
        (hfin.rep.snd (𝟙 (yoneda.obj S₀))))
  have hIsep : ∀ (S : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack S) X)
      (R : SpaceRep a a), MorphismProperty.presheaf @IsSeparated R.isomToBase := by
    intro S a₀ R₀
    have hle : (@IsFinite : MorphismProperty Scheme.{u}) ≤ @IsSeparated := by
      intro X Y f hf
      haveI : IsFinite f := hf
      exact IsSeparated.of_isAffineHom f
    exact MorphismProperty.relative_monotone hle R₀.isomToBase (hI S a₀ R₀)
  obtain ⟨U, hU, a, Sy, hSy, uy, ha, hpt⟩ := finiteInertia_atlas_lift X hX hI' x
  obtain ⟨Rrep, R, ε, s, t, hεs, hεt, hsflat, htflat, hslfp, htlfp, hssep, htsep,
    hslqf, htlqf⟩ := finiteInertia_sliceRelationScheme X hX hIsep U hU a ha
  obtain ⟨G, hGs, hGt, -, hmatch⟩ := wellNighAffine_groupoid_laws X U a Rrep R ε s t hεs hεt
  exact ⟨U, hU, a, Sy, hSy, uy, Rrep, R, ε, s, t, ha, hεs, hεt, hsflat, htflat, hslfp,
    htlfp, hssep, htsep, hslqf, htlqf, ⟨G, hGs, hGt, hmatch⟩, hpt⟩

end HodgeAtoms.Stack
