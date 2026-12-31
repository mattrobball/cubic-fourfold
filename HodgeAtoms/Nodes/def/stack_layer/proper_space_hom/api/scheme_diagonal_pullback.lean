module

public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
import Mathlib.AlgebraicGeometry.Morphisms.Proper

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

/-- For a separated morphism of schemes `φ : U ⟶ S` and any `t' : T ⟶ U ×_S U`, the second
projection of the pullback of `φ`'s diagonal along `t'` is proper over `T`. -/
theorem isProperHom_pullback_diagonal_snd {U S T : Scheme.{u}} (φ : U ⟶ S)
    (t' : T ⟶ pullback φ φ) [IsSeparated φ] :
    IsProperHom (yoneda.map (pullback.snd (pullback.diagonal φ) t')) := by
  have hCI : IsClosedImmersion (pullback.snd (pullback.diagonal φ) t') := inferInstance
  have hPr : IsProper (pullback.snd (pullback.diagonal φ) t') := inferInstance
  exact (scheme_agreement (pullback.snd (pullback.diagonal φ) t')).2.2.2.2.2.2.2.2.2 hPr

end HodgeAtoms.Stack
