module

public import HodgeAtoms.Nodes.«def».chow.coherent_action_fibre_projection
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
import all HodgeAtoms.Nodes.«def».chow.coherent_action_fibre_projection
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.maps
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.transport

/-! Quotient stacks and the first projection of an equivariant 2-fibre product. -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Two strong transformations with the same components and the same naturality isomorphisms are
equal. -/
private theorem strongTrans_ext_of_naturality {C : Type*} [Category* C]
    {F K : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}} {α β : F ⟶ K} (happ : ∀ V, α.app V = β.app V)
    (hnat : ∀ {a b} (m : a ⟶ b) (x : F.obj a),
      HEq ((α.naturality m).hom.toNatTrans.app x) ((β.naturality m).hom.toNatTrans.app x)) :
    α = β := by
  cases α with | mk app₁ nat₁ nn₁ ni₁ nc₁ =>
  cases β with | mk app₂ nat₂ nn₂ ni₂ nc₂ =>
  have happ' : app₁ = app₂ := funext happ
  subst happ'
  congr 1
  funext a b m
  apply Iso.ext
  apply Cat.Hom₂.ext
  ext x
  exact eq_of_heq (hnat m x)

/-- The library's comparison of a pseudofunctor with its restriction along the double opposite is the
one used for the projections of the equivariant 2-fibre product. -/
private theorem coherentActionDoubleUnitor_eq {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) :
    ((CategoryTheory.Pseudofunctor.precompCompInv Cat.{u, u + 1}
        (CategoryTheory.opOp (Grothendieck
          ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)))
        (CategoryTheory.unopUnop (Grothendieck
          ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)))).app A.action) ≫
      ((CategoryTheory.Pseudofunctor.precompIdHom Cat.{u, u + 1} (Grothendieck
        ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).app A.action) =
      coherentActionDoubleUnitor G A := by
  refine strongTrans_ext_of_naturality (fun V => rfl) fun {a b} m x => ?_
  apply heq_of_eq
  refine (Pseudofunctor.StrongTrans.comp_naturality_hom_app _ _ _ _).trans ?_
  have h : ∀ {D : Type (u + 1)} [Category.{u} D] (z : D), (𝟙 z ≫ 𝟙 z) ≫ 𝟙 z ≫ 𝟙 z = 𝟙 z :=
    fun z => by simp only [Category.comp_id]
  exact h ((A.action.map m).toFunctor.obj x)

/-- Let `X₁ ⟶ X₀` and `X₂ ⟶ X₀` be equivariant maps of stacks with an action of `G` and let `W` be
equivalent to their equivariant 2-fibre product. Then `[W/G]` is the 2-fibre product of `[X₂/G]` and
`[X₁/G]` over `[X₀/G]`, and its map to `[X₁/G]` is induced by the first projection. -/
theorem exists_isTwoCartesian_coherentActionFibreProjection {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X₀ X₁ X₂ W : FppfSliceStack S)
    (A₀ : CoherentGroupPresheafAction (yonedaGrp.obj G) X₀.val)
    (A₁ : CoherentGroupPresheafAction (yonedaGrp.obj G) X₁.val)
    (A₂ : CoherentGroupPresheafAction (yonedaGrp.obj G) X₂.val)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) W.val)
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action)
    (α : A.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj G) f g)
    (hα : ∀ x, (α.app x).toFunctor.IsEquivalence) :
    ∃ q : StackInGroupoids.Hom (stackActionQuotient G W A).X (stackActionQuotient G X₂ A₂).X,
      IsTwoCartesian q
        (stackActionQuotientMap G W X₁ A A₁
          (coherentActionFibreProjection (yonedaGrp.obj G) f g α)).left
        (stackActionQuotientMap G X₂ X₀ A₂ A₀ g).left
        (stackActionQuotientMap G X₁ X₀ A₁ A₀ f).left := by
  let α' : A.action ⟶ (coherentActionTwoFibreProductAction G f g).action := α
  have h : coherentActionFibreProjection (yonedaGrp.obj G) f g α =
      α' ≫ coherentActionTwoFibreProductFst G f g := by
    unfold coherentActionFibreProjection coherentActionTwoFibreProductFst
    rw [← coherentActionDoubleUnitor_eq G A₁]
    rfl
  rw [h]
  exact ⟨_, isTwoCartesian_swap
    (stackActionQuotient_twoFibreProduct_isTwoCartesian G X₀ X₁ X₂ W A₀ A₁ A₂ A f g α' hα)⟩

end HodgeAtoms.Stack
