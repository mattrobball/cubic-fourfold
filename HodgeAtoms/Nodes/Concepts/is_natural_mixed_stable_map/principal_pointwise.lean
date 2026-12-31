module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.StackActionQuotientTotal
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.evaluation_aligned
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.witness_section
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Transport the comparison between normalized witnesses through the chosen evaluations
to compare the original families over the identity of their common test. -/
theorem mixedPrincipalPointwise {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ V, IsGroupoid (F.obj ⟨op V⟩))
    {x y : StackActionQuotientTotal G A} (i : x ≅ y)
    {t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (ρ : x.base ⟶ t) (σ : y.base ⟶ t) (hm : i.hom.base ≫ σ = ρ)
    (s : x.base.base ⟶ x.base.fiber.E) (s' : y.base.base ⟶ y.base.fiber.E)
    (hs : s ≫ x.base.fiber.π = 𝟙 _) (hs' : s' ≫ y.base.fiber.π = 𝟙 _)
    {V : Scheme.{u}} (a : x.base.base.left ⟶ V) (b : y.base.base.left ⟶ V)
    (u₀ : V ⟶ t.fiber.E.left) (hb : i.hom.base.base.left ≫ b = a)
    (hu : (s ≫ ((torsorTotalSpace G).map ρ).hom).left = a ≫ u₀)
    (hu' : (s' ≫ ((torsorTotalSpace G).map σ).hom).left = b ≫ u₀)
    {X Y : F.CoGrothendieck} (hX : X.base.left = V) (hY : Y.base.left = V) :
    let x₀ : F.CoGrothendieck := ⟨x.base.base, coherentEquivariantMap_at G A
      ((torsorTotalSpace G).obj x.base) x.base.base s x.fiber⟩
    let y₀ : F.CoGrothendieck := ⟨y.base.base, coherentEquivariantMap_at G A
      ((torsorTotalSpace G).obj y.base) y.base.base s' y.fiber⟩
    (∃ e : x₀ ≅ X, e.hom.base.left = a ≫ eqToHom hX.symm) →
    (∃ e : y₀ ≅ Y, e.hom.base.left = b ≫ eqToHom hY.symm) →
    ∃ e : X ≅ Y, e.hom.base.left = eqToHom (hX.trans hY.symm) := by
  intro x₀ y₀
  rintro ⟨e, he⟩ ⟨e', he'⟩
  have h := mixedWitnessSection G i.hom.base ρ σ hm s s' hs hs' a b u₀ hb hu hu'
  obtain ⟨j⟩ := coherentEquivariantMap_at_aligned G A ((torsorTotalSpace G).map i.hom.base)
    x.fiber y.fiber i.hom.fiber i.hom.base.base s s' h (hF _)
  let f : x₀ ⟶ y₀ := ⟨i.hom.base.base, j.hom⟩
  have : IsIso f.fiber := inferInstanceAs (IsIso j.hom)
  have : IsIso f.base := by
    let l := (Pseudofunctor.CoGrothendieck.forget _).mapIso i
    let r := (Pseudofunctor.CoGrothendieck.forget _).mapIso l
    exact inferInstanceAs (IsIso r.hom)
  have := Pseudofunctor.CoGrothendieck.isStronglyCartesian_of_isIso_fiber f
  have := Functor.IsStronglyCartesian.isIso_of_base_isIso
    (Pseudofunctor.CoGrothendieck.forget F) f.base f
  let p := Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S
  refine ⟨e.symm ≪≫ asIso f ≪≫ e', ?_⟩
  change (p.mapIso e).inv ≫ i.hom.base.base.left ≫ e'.hom.base.left = _
  rw [Iso.inv_comp_eq, he', ← Category.assoc, hb]
  change _ = e.hom.base.left ≫ _
  rw [he, Category.assoc, eqToHom_trans]

end HodgeAtoms.Stack
