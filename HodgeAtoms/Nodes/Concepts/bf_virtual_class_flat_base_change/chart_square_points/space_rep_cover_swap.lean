module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.space_rep_cover
public section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- An object of the swapped fibre product lifts étale locally through the presentation
followed by the representing equivalence and the interchange of factors. -/
theorem exists_cover_lift_spaceRep_swap
    {F G : SchPseudofunctor.{u}} {T₀ T : Scheme.{u}}
    {f : F ⟶ G} {t : (schemeStack T₀).toSchPseudofunctor ⟶ G}
    (R : SpaceRep f t) (π : EtalePresentation R.space)
    (c : (TauCeti.Stack.twoFiberProduct.{u + 1, u} t f).obj ⟨op T⟩) :
    ∃ (V : Scheme.{u}) (q : V ⟶ T) (v : V ⟶ π.U),
      Etale q ∧ Surjective q ∧
      Nonempty ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t f q.op).obj c ≅
        ((((HodgeAtoms.Stack.ofPresheafHom π.a).vcomp R.bicategoricalEquivalence.hom).vcomp
          (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} f t)).app ⟨op V⟩).toFunctor.obj
            (schemePt v)) := by
  let σ := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} f t
  let E := (σ.app ⟨op T⟩).toFunctor
  let d := E.objPreimage c
  obtain ⟨V, q, v, hq, hs, ⟨e⟩⟩ := exists_cover_lift_spaceRep R π d
  refine ⟨V, q, v, hq, hs, ⟨?_⟩⟩
  let a := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t f q.op).mapIso
    (E.objObjPreimageIso c).symm
  let b := ((Cat.Hom.toNatIso (σ.naturality q.op.toLoc)).app d).symm
  let i := (σ.app ⟨op V⟩).toFunctor.mapIso e
  exact a.trans (b.trans i)

end HodgeAtoms.Stack
