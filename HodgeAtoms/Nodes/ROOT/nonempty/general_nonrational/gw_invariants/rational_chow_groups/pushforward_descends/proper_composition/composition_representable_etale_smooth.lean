module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_projection_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation

/-! # Composites of representable étale and smooth morphisms are smooth -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If `f` is representable by algebraic spaces with étale projections and `g` is representable by
algebraic spaces with smooth projections, then the composite `f ≫ g` is representable by algebraic
spaces with smooth projections. An étale morphism is smooth, and smooth is stable under
composition, so the composite is smooth (Stacks Project Tag 03ZD); representability of the composite
is Tag 0301, and stability of the property under composition is Tag 045B. -/
@[blueprint "composition_representable_etale_smooth"]
theorem compositionRepresentableEtaleSmooth {A B C : SchPseudofunctor.{u}}
    (f : A.StrongTrans B) (g : B.StrongTrans C)
    (hf : IsRepresentableWith (HoldsViaSome @Etale) f)
    (hg : IsRepresentableWith (HoldsViaSome @Smooth) g) :
    IsRepresentableWith (HoldsViaSome @Smooth) (f.vcomp g) := by
  refine ⟨hf.1, hg.2.1, ?_⟩
  intro T t
  obtain ⟨R, hR⟩ := hg.2.2 T t
  obtain ⟨Q⟩ := compositeRepresentation f g hf T t R
  exact ⟨Q, compositeProjectionSmooth f g hf T t R hR Q⟩

end HodgeAtoms.Stack
