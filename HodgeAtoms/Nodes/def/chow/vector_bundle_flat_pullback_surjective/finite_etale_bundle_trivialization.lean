module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeOfRank
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A finite étale scheme cover of positive constant degree with a frame of the
pullback of the given module. The degree is measured on all scheme base changes. -/
@[blueprint "finite_etale_bundle_trivialization"]
structure FiniteEtaleBundleTrivialization {B : Scheme.{u}} (Y : StackOver B)
    (r : ℕ) (E : StackFiniteLocallyFreeModule Y.X) where
  T : Over B
  f : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom))) Y
  cover : IsFiniteSurjectiveSchemeCoverDMStack Y T f
  degree : ℕ
  positive : 0 < degree
  etale_degree : IsRepresentableWith (fun A _ q =>
    ∃ (S : Scheme.{u}) (e : yoneda.obj S ≅ A),
      Etale (yoneda.preimage (e.hom ≫ q)) ∧
      Stacks.Morphisms.IsFiniteLocallyFreeOfRank (yoneda.preimage (e.hom ≫ q)) degree) f.left
  frame :
    let Z := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom))
    (stackFiniteLocallyFree_pullback f.left E).carrier ≅
      Limits.limit (Discrete.functor
        (fun _ : ULift.{u} (Fin r) => _root_.SheafOfModules.unit
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf Z.X.toSchPseudofunctor Z.X.isGroupoid))))

end HodgeAtoms.Stack
