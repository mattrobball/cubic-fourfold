module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique

/-!
# Flat and surjective transfer to the fibre products of `a0`

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport`: a single
representing algebraic space for `U' x_{W0} Ua` (and likewise for `U' x_{W0} U'`) whose
projection to the second factor is flat, locally finitely presented and surjective on some
etale presentation, obtained from the corresponding hypotheses on `a0` by uniqueness of
representations.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- One representing space for `a0 x_{W0} p` and one for `a0 x_{W0} a0`, each with flat,
locally finitely presented and surjective projection to the second factor on some etale
presentation. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_comparison"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_comparison
    (U' : Scheme.{u}) (W0 : StackInGroupoids.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (ha0 : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : IsRepresentableWith (HoldsViaSome @Surjective) a0)
    (Ua : Scheme.{u})
    (p : (schemeStack Ua).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor) :
    ∃ (R : SpaceRep a0 p) (R0 : SpaceRep a0 a0),
      HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) R.toBase ∧
      HoldsViaSome @Surjective R.toBase ∧
      HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) R0.toBase ∧
      HoldsViaSome @Surjective R0.toBase := by
  have ha0' := (isRepresentableWith_iff a0).1 ha0
  have ha0s' := (isRepresentableWith_iff a0).1 ha0surj
  have key : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor),
      ∃ S : SpaceRep a0 t,
        HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) S.toBase ∧
        HoldsViaSome @Surjective S.toBase := by
    intro T t
    obtain ⟨S, hSflat⟩ := ha0'.2.2 T t
    refine ⟨S, hSflat, ?_⟩
    obtain ⟨Ssurj, hSsurj0⟩ := ha0s'.2.2 T t
    obtain ⟨φ, hφ⟩ := spaceRep_space_iso S Ssurj
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists Ssurj.toBase).1 hSsurj0
    let π' : EtalePresentation S.space :=
      ⟨π.U, π.a ≫ φ.inv, π.isEtaleAtlas.comp_iso φ.symm⟩
    refine (holdsViaSome_iff_exists S.toBase).2 ⟨π', ?_⟩
    have hinv : φ.inv ≫ S.toBase = Ssurj.toBase := by
      rw [← hφ, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hπ' : π'.a ≫ S.toBase = π.a ≫ Ssurj.toBase := by
      show (π.a ≫ φ.inv) ≫ S.toBase = π.a ≫ Ssurj.toBase
      rw [Category.assoc, hinv]
    rw [hπ']
    exact hπ
  obtain ⟨R, hRflat, hRsurj⟩ := key Ua p
  obtain ⟨R0, hR0flat, hR0surj⟩ := key U' a0
  exact ⟨R, R0, hRflat, hRsurj, hR0flat, hR0surj⟩

end HodgeAtoms.Stack
