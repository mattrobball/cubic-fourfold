module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_chart_pullback_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict

/-!
# The pullback of the descended map along a scheme point is a representation of `a0`
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The fibre product of `φ : B.space ⟶ R.space` along a scheme point `g` of `R.space`
is an algebraic space flat, locally of finite presentation and surjective over the
point's scheme on some étale presentation: it is the representation of `a0` along the
point of `W0` given by the first component of `g`. -/
@[blueprint "finite_inertia_slice_quotient_map_etale_property_phi_pullback_rep"]
theorem finiteInertia_sliceQuotientMapEtalePropertyPhiPullbackRep
    (X W0 : StackInGroupoids.{u}) (U' : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (ha0 : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : IsRepresentableWith (HoldsViaSome @Surjective) a0)
    (f0 : StackInGroupoids.Hom W0 X)
    (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (B : SpaceRep (a0.vcomp f0) t) (R : SpaceRep f0 t) (φ : B.space ⟶ R.space)
    (hpts : ∀ (b : Scheme.{u}ᵒᵖ) (x : B.space.obj b),
      φ.app b x = R.pointOf ⟨(a0.app ⟨b⟩).toFunctor.obj (B.objOf x).fst,
        (B.objOf x).snd, (B.objOf x).iso⟩ ∧
      (R.objOf (φ.app b x)).snd = (B.objOf x).snd) :
    ∀ (S : Scheme.{u}) (g : yoneda.obj S ⟶ R.space),
      IsAlgebraicSpace (pullback φ g) ∧
        HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) (pullback.snd φ g) ∧
        HoldsViaSome @Surjective (pullback.snd φ g) := by
  have hthin : ∀ b : Scheme.{u}ᵒᵖ, Quiver.IsThin
      (CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) := by
    intro b c d
    exact R.subsingleton_hom b c d
  obtain ⟨cm, hcm, hg⟩ := finiteInertia_sliceQuotientMapEtaleChartPullbackRep
    X W0 U' a0 ha0 ha0surj f0 T t B hthin R.space (fun _ c => R.pointOf c)
    (fun _ y => ⟨R.objOf y, R.pointOf_objOf y⟩)
    (fun _ _ _ => R.pointOf_eq_iff)
    (fun _ c => (R.pointOf_restrict _ c).symm)
  have hcmφ : cm = φ := by
    ext b x
    exact (hcm b x).trans (hpts b x).1.symm
  rw [hcmφ] at hg
  intro S g
  obtain ⟨c, Srep, e, _hc, he, hflat, hsurj⟩ := hg S g
  have htransport : ∀ {P : MorphismProperty Scheme.{u}},
      HoldsViaSome P Srep.toBase → HoldsViaSome P (pullback.snd φ g) := by
    intro P hP
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists Srep.toBase).mp hP
    refine (holdsViaSome_iff_exists (pullback.snd φ g)).mpr
      ⟨⟨π.U, π.a ≫ e.hom, π.isEtaleAtlas.comp_iso e⟩, ?_⟩
    have hcomp : (π.a ≫ e.hom) ≫ pullback.snd φ g = π.a ≫ Srep.toBase := by
      rw [Category.assoc, he]
    change P (yoneda.preimage ((π.a ≫ e.hom) ≫ pullback.snd φ g))
    rw [hcomp]
    exact hπ
  exact ⟨TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.of_iso e
    Srep.isAlgebraicSpace, htransport hflat, htransport hsurj⟩

end HodgeAtoms.Stack
