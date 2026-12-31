module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# The identity étale scheme is terminal in the scheme-object site of a scheme

New-layer restatement (over all schemes of a universe `u`, no base) of the old node
`…etale_site_cohomology.scheme_global_sections` (stated there for `ℂ`-schemes at universe 0;
nothing in it uses the complex numbers).
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For a scheme `S`, the scheme object `id : S → S` of the small étale site of `S` (the image of
the identity étale `S`-scheme under the comparison functor) is a terminal object. Hence, by
Mathlib's `Sheaf.H.equiv₀`, the global sections `Γ(S,F) = Hom(ℤ_S, F) = H⁰(S,F)` of an abelian
sheaf `F` are `F(S)`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.scheme_global_sections"]
theorem schemeObjectSite_scheme_isTerminal (S : Scheme.{u}) :
    Nonempty (IsTerminal ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S)))) := by
  have hsub : ∀ (C : Scheme.{u}ᵒᵖ) (M N : (schemeStack S).toSchPseudofunctor.obj ⟨C⟩),
      Subsingleton (M ⟶ N) := fun _ M N => inferInstanceAs
    (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  let T := (schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))
  have hT : ∀ (C : Scheme.{u}ᵒᵖ) (y : C.unop ⟶ S),
      pt (yoneda.obj S) (T := C.unop)
        ((T.object.v.app ⟨C⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (C.unop ⟶ S)) from ⟨⟨y⟩⟩)) =
        y := by
    intro C y
    change y ≫ 𝟙 S = y
    exact Category.comp_id y
  let isoOf : ∀ {C : Scheme.{u}ᵒᵖ} {M N : (schemeStack S).toSchPseudofunctor.obj ⟨C⟩},
      pt (yoneda.obj S) (T := C.unop) M = pt (yoneda.obj S) (T := C.unop) N → (M ≅ N) :=
    fun h => ⟨homOfEq _ h, homOfEq _ h.symm, (hsub _ _ _).elim _ _, (hsub _ _ _).elim _ _⟩
  refine ⟨IsTerminal.ofUniqueHom (fun A => InducedCategory.homMk
    (EtaleSiteHom.ofComponents ⟨homOfStrongTrans A.object.v⟩
      (fun C x => isoOf (hT C _).symm)
      (fun _ _ => (hsub _ _ _).elim _ _))) ?_⟩
  intro A f
  apply InducedCategory.hom_ext
  have hφ : f.hom.φ = ⟨homOfStrongTrans A.object.v⟩ := by
    apply ObjectProperty.hom_ext
    ext C x
    exact ((hom_eq (yoneda.obj S) (T := C.unop) (f.hom.α C x).hom).trans (hT C _)).symm
  exact EtaleSiteHom.ext_α hφ (fun C x => by
    rcases f with ⟨⟨φ, iso⟩⟩
    dsimp at hφ
    subst hφ
    exact heq_of_eq ((hsub _ _ _).elim _ _))

end HodgeAtoms.Stack
