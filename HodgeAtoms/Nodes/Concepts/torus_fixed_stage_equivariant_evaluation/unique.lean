module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z r

variable {C : Type u} [Category.{v} C] (H : Cᵒᵖ ⥤ GrpCat.{r})

/-- An arrow between identity-section objects of a delooped presheaf is its base arrow
followed by the loop with its label. -/
private theorem deloopedArrow_factor {U V : Cᵒᵖ}
    (m : H.singleObjSection.toFunctor.obj U ⟶ H.singleObjSection.toFunctor.obj V) :
    m = H.singleObjSection.toFunctor.map m.base ≫
      (⟨𝟙 V, m.fiber⟩ : H.singleObjSection.toFunctor.obj V ⟶
        H.singleObjSection.toFunctor.obj V) := by
  refine Grothendieck.ext _ _ (Category.comp_id _).symm ?_
  change (show H.obj V from m.fiber) * 1 =
    ((show H.obj V from m.fiber) * (H.map (𝟙 V)).hom 1) * 1
  rw [map_one, mul_one, mul_one]

/-- Strong transformations of pseudofunctors on a delooped group presheaf agree when their
components agree and their naturality isomorphisms agree on identity-section arrows and on
loops. -/
@[blueprint "HodgeAtoms.deloopedStrongTrans_ext"]
theorem deloopedStrongTrans_ext
    {P Q : LocallyDiscrete (Grothendieck (deloopedPresheaf H)) ⥤ᵖ Cat.{w, z}} (α γ : P ⟶ Q)
    (happ : ∀ a, α.app a = γ.app a)
    (hbase : ∀ {U V : Cᵒᵖ} (f : U ⟶ V)
      (x : P.obj ⟨H.singleObjSection.toFunctor.obj U⟩),
      HEq ((α.naturality (H.singleObjSection.toFunctor.map f).toLoc).hom.toNatTrans.app x)
        ((γ.naturality (H.singleObjSection.toFunctor.map f).toLoc).hom.toNatTrans.app x))
    (hloop : ∀ (U : Cᵒᵖ) (t : H.obj U) (x : P.obj ⟨H.singleObjSection.toFunctor.obj U⟩),
      HEq ((α.naturality (Quiver.Hom.toLoc (⟨𝟙 U, t⟩ : H.singleObjSection.toFunctor.obj U ⟶
          H.singleObjSection.toFunctor.obj U))).hom.toNatTrans.app x)
        ((γ.naturality (Quiver.Hom.toLoc (⟨𝟙 U, t⟩ : H.singleObjSection.toFunctor.obj U ⟶
          H.singleObjSection.toFunctor.obj U))).hom.toNatTrans.app x)) :
    α = γ := by
  obtain ⟨app, nat, nn, ni, nc⟩ := α
  obtain ⟨app', nat', nn', ni', nc'⟩ := γ
  have h : app = app' := funext happ
  subst h
  have hiso : ∀ {a b} (g : a ⟶ b),
      (∀ x, HEq ((nat g).hom.toNatTrans.app x) ((nat' g).hom.toNatTrans.app x)) →
      nat g = nat' g := by
    intro a b g hg
    apply Iso.ext
    apply Cat.Hom₂.ext
    ext x
    exact eq_of_heq (hg x)
  congr 1
  funext a b g
  have hcomp : ∀ {a b c} (f : a ⟶ b) (g : b ⟶ c), nat f = nat' f → nat g = nat' g →
      nat (f ≫ g) = nat' (f ≫ g) := by
    intro a b c f g hf hg
    apply Iso.ext
    apply Cat.Hom₂.ext
    ext x
    have h₁ := (⟨app, nat, nn, ni, nc⟩ : P ⟶ Q).naturality_comp_hom_app f g x
    have h₂ := (⟨app, nat', nn', ni', nc'⟩ : P ⟶ Q).naturality_comp_hom_app f g x
    change (nat (f ≫ g)).hom.toNatTrans.app x = _ at h₁
    change (nat' (f ≫ g)).hom.toNatTrans.app x = _ at h₂
    rw [h₁, h₂]
    dsimp only
    rw [hf, hg]
  obtain ⟨⟨U, s⟩⟩ := a
  obtain ⟨⟨V, s'⟩⟩ := b
  obtain ⟨m⟩ := g
  have key := deloopedArrow_factor H (U := U) (V := V) m
  have e : Quiver.Hom.toLoc m =
      Quiver.Hom.toLoc (H.singleObjSection.toFunctor.map m.base) ≫
        Quiver.Hom.toLoc (⟨𝟙 V, m.fiber⟩ : H.singleObjSection.toFunctor.obj V ⟶
          H.singleObjSection.toFunctor.obj V) :=
    congrArg (fun k : H.singleObjSection.toFunctor.obj U ⟶
      H.singleObjSection.toFunctor.obj V => Quiver.Hom.toLoc k) key
  change nat (Quiver.Hom.toLoc m) = nat' (Quiver.Hom.toLoc m)
  rw [e]
  exact hcomp _ _ (hiso _ (hbase m.base)) (hiso _ (hloop V m.fiber))

end HodgeAtoms
