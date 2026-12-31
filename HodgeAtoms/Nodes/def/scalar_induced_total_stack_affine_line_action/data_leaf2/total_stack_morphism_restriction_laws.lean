module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_composition
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_identity
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_naturality

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι)

namespace HodgeAtoms.Stack

universe vc uc v u

variable {C : Type uc} [Category.{vc} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u}}
  (α : P ⟶ Q)

local notation "p" => totalStack P
local notation "q" => totalStack Q
local notation "induced(" T ")" =>
  Pseudofunctor.CoGrothendieck.map
    (Pseudofunctor.whiskerLeft (Functor.toPseudofunctor (Functor.op (ι X T))) α)

set_option backward.isDefEq.respectTransparency false in
/-- The fibre functors and cartesian-lift comparisons form a strong transformation. -/
@[blueprint "total_stack_morphism_restriction_laws"]
theorem totalStackMorphism_restriction_laws :
    let app (T : LocallyDiscrete Cᵒᵖ) : (p).obj T ⟶ (q).obj T :=
      induced(T.as.unop).toCatHom
    let n {T U : LocallyDiscrete Cᵒᵖ} (f : T ⟶ U) : (p).map f ≫ app U ≅ app T ≫ (q).map f :=
      Cat.Hom.isoMk (NatIso.ofComponents (totalStackMorphismRestrictionApp α f.as.unop)
        (fun k => totalStackMorphism_restriction_naturality α f.as.unop k))
    ∃ τ : Pseudofunctor.StrongTrans p q, τ.app = app ∧ HEq (@τ.naturality) (@n) := by
  intro app n
  refine ⟨{
    app := app
    naturality := @n
    naturality_naturality := Pseudofunctor.naturality_naturality_of_locallyDiscrete p q app (@n)
    naturality_id := ?_
    naturality_comp := ?_ }, rfl, HEq.rfl⟩
  · intro T
    ext : 2
    funext e
    change (totalStackMorphismRestrictionApp α (𝟙 T.as.unop) e).hom ≫
        totalStackMapIdHom Q T.as.unop (induced(T.as.unop).obj e) =
      induced(T.as.unop).map (totalStackMapIdHom P T.as.unop e) ≫ 𝟙 _ ≫ 𝟙 _
    simpa only [Category.comp_id] using totalStackMorphism_restriction_id_app α e
  · intro T U V f g
    ext : 2
    funext e
    change (totalStackMorphismRestrictionApp α (g.as.unop ≫ f.as.unop) e).hom ≫
        totalStackMapCompHom Q f.as.unop g.as.unop (induced(T.as.unop).obj e) =
      induced(V.as.unop).map (totalStackMapCompHom P f.as.unop g.as.unop e) ≫ 𝟙 _ ≫
        (totalStackMorphismRestrictionApp α g.as.unop ((totalStackMap P f.as.unop).obj e)).hom ≫
          𝟙 _ ≫ (totalStackMap Q g.as.unop).map (totalStackMorphismRestrictionApp α f.as.unop e).hom ≫ 𝟙 _
    simpa only [Category.comp_id, Category.id_comp] using
      totalStackMorphism_restriction_comp_app α f.as.unop g.as.unop e

set_option backward.isDefEq.respectTransparency false in
def totalStackMorphism : totalStack P ⟶ totalStack Q := by
  refine {
    app T := induced(T.as.unop).toCatHom
    naturality f := Cat.Hom.isoMk (NatIso.ofComponents
      (totalStackMorphismRestrictionApp α f.as.unop)
      (fun k => totalStackMorphism_restriction_naturality α f.as.unop k))
    naturality_naturality := ?_
    naturality_id := ?_
    naturality_comp := ?_ }
  · intro T U f g θ
    obtain rfl := LocallyDiscrete.eq_of_hom θ
    obtain rfl : θ = 𝟙 _ := Subsingleton.elim _ _
    simp
  all_goals
    obtain ⟨⟨app, n, _, hid, hcomp⟩, happ, hn⟩ := totalStackMorphism_restriction_laws α
    dsimp only at happ hn
    subst app
    have hn' := eq_of_heq hn
    subst n
    assumption

end HodgeAtoms.Stack
