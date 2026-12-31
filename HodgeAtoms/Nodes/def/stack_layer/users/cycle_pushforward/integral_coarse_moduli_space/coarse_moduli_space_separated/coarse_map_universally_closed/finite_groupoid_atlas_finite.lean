module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.alg_space_scheme_rep_descends_fppf
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_groupoid_atlas_cover_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_groupoid_lift_pullback_scheme

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The atlas `a0 : h_U0 ⟶ W0` of a stack presented by a finite groupoid `R0 ⇒ U0` is
representable by schemes that are finite, flat, locally of finite presentation and surjective:
the representing scheme over any `T` is the total space of the torsor of lifts of a `T`-point of
`W0` to `U0`, which is finite, flat and locally of finite presentation over `T` because the
source and target of the groupoid are, and surjective because `a0` is surjective on points
(Stacks Project, Tag 0DUE, middle part of the proof). -/
@[blueprint "finite_groupoid_atlas_finite"]
theorem finiteGroupoid_atlas_finite (W0 : StackInGroupoids.{u})
    (hW0 : IsAlgebraicStack W0)
    (U0 : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
    (ha0flat : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (R0rep : SpaceRep a0 a0) (R0 : Scheme.{u})
    (ε : yoneda.obj R0 ≅ R0rep.space) (s t : R0 ⟶ U0)
    (hs : ε.hom ≫ R0rep.toSource = yoneda.map s)
    (ht : ε.hom ≫ R0rep.toBase = yoneda.map t)
    (hsfin : IsFinite s) (htfin : IsFinite t)
    (hsflat : Flat s) (htflat : Flat t)
    (hslfp : LocallyOfFinitePresentation s) (htlfp : LocallyOfFinitePresentation t)
    (ha0surj : ∀ y : dmFiniteTypeProperStacks.points W0,
      y ∈ Set.range (Classical.choose (stackPoints_map_continuous a0))) :
    IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack U0).toSchPseudofunctor) (G := W0.toSchPseudofunctor) a0 := by
  obtain ⟨hF, hG, hRep⟩ := ha0flat
  refine ⟨hF, hG, ?_⟩
  intro T tt
  obtain ⟨R, π, hπ⟩ := hRep T tt
  obtain ⟨hpflat, hplfp⟩ := hπ
  have hp_eq : yoneda.map (yoneda.preimage (π.a ≫ R.toBase)) = π.a ≫ R.toBase :=
    yoneda.map_preimage _
  have hv_eq : yoneda.map (yoneda.preimage (π.a ≫ R.toSource)) = π.a ≫ R.toSource :=
    yoneda.map_preimage _
  have hpsurj := finiteGroupoid_atlas_cover_surjective W0 U0 a0 ha0surj tt R π
    (yoneda.preimage (π.a ≫ R.toBase)) hp_eq
  obtain ⟨eV, heV, hfinV, hflatV, hlfpV, hsurjV⟩ :=
    finiteGroupoid_lift_pullback_scheme W0 U0 a0 R0rep R0 ε s t hs ht htfin htflat htlfp tt R π
      (yoneda.preimage (π.a ≫ R.toBase)) hp_eq
      (yoneda.preimage (π.a ≫ R.toSource)) hv_eq
  obtain ⟨Z, e, pT, heq, hfinZ, hflatZ, hlfpZ, hsurjZ⟩ :=
    algSpace_schemeRep_descends_fppf (yoneda.preimage (π.a ≫ R.toBase)) hpflat hplfp hpsurj
      R.isAlgebraicSpace R.toBase
      ⟨Limits.pullback (yoneda.preimage (π.a ≫ R.toSource)) t,
        eV, Limits.pullback.fst (yoneda.preimage (π.a ≫ R.toSource)) t, heV, hfinV, hflatV, hlfpV, hsurjV⟩
  exact ⟨R, Z, e, pT, heq, hfinZ, hflatZ, hlfpZ, hsurjZ⟩

end HodgeAtoms.Stack
