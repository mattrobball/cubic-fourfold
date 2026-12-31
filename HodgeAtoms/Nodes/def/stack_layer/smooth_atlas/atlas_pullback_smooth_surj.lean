module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Pulling a smooth atlas `V` back along a scheme point `t : h_T ⟶ F` yields a representation
whose étale presentation is smooth and surjective over `T` (Stacks Project, Tag 05UL). -/
@[blueprint "def.stack_layer.smooth_atlas.atlas_pullback_smooth_surj"]
theorem SmoothAtlas.atlasPullback_smooth_surj_etale_presentation (F : StackInGroupoids.{u})
    (V : SmoothAtlas F.toSchPseudofunctor) {T : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) F) :
    ∃ (R : SpaceRep V.map t) (π : EtalePresentation R.space),
      Smooth (yoneda.preimage (π.a ≫ R.toBase)) ∧
        Surjective (yoneda.preimage (π.a ≫ R.toBase)) := by
  obtain ⟨Rs, hRs⟩ := ((isRepresentableWith_iff V.map).mp V.isSmooth).2.2 T t
  obtain ⟨Rj, hRj⟩ := ((isRepresentableWith_iff V.map).mp V.isSurjective).2.2 T t
  obtain ⟨φ, hφ⟩ := spaceRep_space_iso Rs Rj
  obtain ⟨πj, hπj⟩ := (holdsViaSome_iff_exists Rj.toBase).mp hRj
  refine ⟨Rs, ⟨πj.U, πj.a ≫ φ.inv, πj.isEtaleAtlas.comp_iso φ.symm⟩, ?_, ?_⟩
  · have hEvery : HoldsViaEvery @Smooth Rs.toBase :=
      (holdsViaSome_iff_holdsViaEvery (Or.inl rfl) Rs.isAlgebraicSpace Rs.toBase).mp hRs
    exact (holdsViaEvery_iff_forall Rs.toBase).mp hEvery _
  · have hcomp : φ.inv ≫ Rs.toBase = Rj.toBase := by
      rw [← hφ, ← CategoryTheory.Category.assoc, Iso.inv_hom_id, CategoryTheory.Category.id_comp]
    have heq : (πj.a ≫ φ.inv) ≫ Rs.toBase = πj.a ≫ Rj.toBase := by
      rw [CategoryTheory.Category.assoc, hcomp]
    show Surjective (yoneda.preimage ((πj.a ≫ φ.inv) ≫ Rs.toBase))
    rw [heq]
    exact hπj

end HodgeAtoms.Stack
