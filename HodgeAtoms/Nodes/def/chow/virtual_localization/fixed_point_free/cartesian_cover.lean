module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_scheme_quasi_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a separated DM target, to check a scheme cover it suffices to verify finite
surjectivity on every square already represented by schemes. -/
theorem finiteSurjectiveCover_of_cartesian {B : Scheme.{u}} {X : StackOver B}
    (hX : IsSeparatedDMFiniteType X) (N : Over B) [IsSeparated N.hom] [LocallyOfFiniteType N.hom] [QuasiCompact N.hom]
    (p : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))) X)
    (tests : ∀ (T Z : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X.X)
      (f : Z ⟶ T) (g : StackInGroupoids.Hom (schemeStack Z) (schemeStack N.left)),
      IsTwoCartesian g (schemeStackMap f) p.left t → IsFinite f ∧ Surjective f) :
    IsFiniteSurjectiveSchemeCoverDMStack X N p := by
  have rep := hX.1.isAlgebraicStack.diagonal N.left p.left
  have qc : QuasiCompact (X.str ((p.left.app ⟨op N.left⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (N.left ⟶ N.left)) from ⟨⟨𝟙 N.left⟩⟩))) := by
    refine (congrArg (fun l => QuasiCompact l) (p.str_app N.left ⟨⟨𝟙 N.left⟩⟩)).mpr ?_
    change QuasiCompact (𝟙 N.left ≫ N.hom)
    infer_instance
  have aux (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X.X) :
      ∃ (R : SpaceRep p.left t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space),
        IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) ∧
        Surjective (yoneda.preimage (e.hom ≫ R.toBase)) := by
    obtain ⟨R, -⟩ := rep.2.2 T t
    obtain ⟨Z, _, e, -, -⟩ :=
      spaceRep_scheme_quasiCompact_of_separated_dm X hX.1 hX.2.1 p.left t qc R
    exact ⟨R, Z, e, tests T Z t _ _ (spaceRep_isTwoCartesian p.left t R e)⟩
  refine ⟨hX.1, hX.2.1, hX.2.2, inferInstance, inferInstance, inferInstance,
    ⟨rep.1, rep.2.1, fun T t => ?_⟩, ⟨rep.1, rep.2.1, fun T t => ?_⟩⟩
  · obtain ⟨R, Z, e, hf, -⟩ := aux T t
    exact ⟨R, Functor.IsRepresentable.mk' e, Z, e, hf⟩
  · obtain ⟨R, Z, e, -, hs⟩ := aux T t
    exact ⟨R, ⟨Z, e.hom, EtaleAtlas.of_isIso e.hom⟩, hs⟩

end HodgeAtoms.Stack
