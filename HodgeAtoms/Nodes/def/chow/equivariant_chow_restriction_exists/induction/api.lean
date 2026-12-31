module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action
import all HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w z l
variable {k : Type u} [Field k] {r s : ℕ}
local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))
set_option quotPrecheck false in
local notation "Act" A:max => (A).action.action
local notation "R" ρ:max f:max => AffineEquivariantDMStack.restrictGroupHom ρ f

set_option backward.isDefEq.respectTransparency false in
theorem coherentGroupPresheafAction_restrictGroupHom_comp_iso
    {C : Type u} [Category.{v} C] {G H : Cᵒᵖ ⥤ GrpCat.{l}} (ρ : H ⟶ G)
    {F F' F'' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    {A : CoherentGroupPresheafAction G F}
    {A' : CoherentGroupPresheafAction G F'}
    {A'' : CoherentGroupPresheafAction G F''}
    (f : A.action ⟶ A'.action) (g : A'.action ⟶ A''.action) :
    Nonempty (CoherentGroupPresheafAction.restrictGroupHom ρ (f ≫ g) ≅
      CoherentGroupPresheafAction.restrictGroupHom ρ f ≫
        CoherentGroupPresheafAction.restrictGroupHom ρ g) :=
  ⟨CategoryTheory.Pseudofunctor.whiskerLeftComp
    (Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor
    f g⟩

/-- Restriction of equivariant maps preserves composition up to isomorphism. -/
theorem affineEquivariantDMStack_restrictGroupHom_comp_iso (ρ : Torus s ⟶ Torus r)
    {X Y Z : AffineEquivariantDMStack k r}
    (f : Z.action.action ⟶ Y.action.action) (g : Y.action.action ⟶ X.action.action) :
    Nonempty (AffineEquivariantDMStack.restrictGroupHom ρ (f ≫ g) ≅
      AffineEquivariantDMStack.restrictGroupHom ρ f ≫
        AffineEquivariantDMStack.restrictGroupHom ρ g) :=
  coherentGroupPresheafAction_restrictGroupHom_comp_iso (yonedaGrp.map ρ)
    (A := Z.action) (A' := Y.action) (A'' := X.action) f g

/-- A triangle after restriction and precomposition with an induction unit
determines a triangle on the induced stacks. -/
theorem IsTorusInductionUnit.triangle (ρ : Torus s ⟶ Torus r)
    {E : AffineEquivariantDMStack k s} {W Y X : AffineEquivariantDMStack k r}
    {i : Act E ⟶ Act (W.restrictGroup ρ)} (hi : IsTorusInductionUnit ρ E W i)
    (f : Act W ⟶ Act Y) (g : Act Y ⟶ Act X) (h : Act W ⟶ Act X)
    (H : Nonempty (((i ≫ R ρ f) ≫ R ρ g) ≅ i ≫ R ρ h)) :
    Nonempty (f ≫ g ≅ h) := by
  obtain ⟨a, _, hu⟩ := hi X (i ≫ R ρ h)
  have hc : R ρ (f ≫ g) ≅ R ρ f ≫ R ρ g :=
    (affineEquivariantDMStack_restrictGroupHom_comp_iso ρ f g).some
  have e := hu (f ≫ g) ⟨(Bicategory.whiskerLeftIso i hc).trans
    ((Bicategory.associator i (R ρ f) (R ρ g)).symm.trans H.some)⟩
  exact ⟨e.some.symm.trans (hu h ⟨Iso.refl _⟩).some⟩

/-- Lifting a map compatible with the tests preserves that compatibility. -/
theorem IsTorusInductionUnit.lift_over (ρ : Torus s ⟶ Torus r)
    {E E' : AffineEquivariantDMStack k s} {W W' X : AffineEquivariantDMStack k r}
    {i : Act E ⟶ Act (W.restrictGroup ρ)} (hi : IsTorusInductionUnit ρ E W i)
    (i' : Act E' ⟶ Act (W'.restrictGroup ρ))
    (α : Act E ⟶ Act E') (g : Act W ⟶ Act X) (g' : Act W' ⟶ Act X)
    (h : Nonempty (α ≫ i' ≫ R ρ g' ≅ i ≫ R ρ g)) :
    ∃ f : Act W ⟶ Act W', Nonempty (i ≫ R ρ f ≅ α ≫ i') ∧ Nonempty (f ≫ g' ≅ g) := by
  obtain ⟨f, hf, _⟩ := hi W' (α ≫ i')
  refine ⟨f, hf, hi.triangle ρ f g' g ?_⟩
  exact ⟨(Bicategory.whiskerRightIso hf.some (R ρ g')).trans
    ((Bicategory.associator α i' (R ρ g')).trans h.some)⟩

/-- A one-sided inverse before induction yields a one-sided inverse of the lifts. -/
theorem IsTorusInductionUnit.lift_inverse (ρ : Torus s ⟶ Torus r)
    {E E' : AffineEquivariantDMStack k s} {W W' : AffineEquivariantDMStack k r}
    {i : Act E ⟶ Act (W.restrictGroup ρ)} (hi : IsTorusInductionUnit ρ E W i)
    (i' : Act E' ⟶ Act (W'.restrictGroup ρ))
    (α : Act E ⟶ Act E') (β : Act E' ⟶ Act E) (hα : Nonempty (α ≫ β ≅ 𝟙 (Act E)))
    (f : Act W ⟶ Act W') (g : Act W' ⟶ Act W)
    (hf : Nonempty (i ≫ R ρ f ≅ α ≫ i')) (hg : Nonempty (i' ≫ R ρ g ≅ β ≫ i)) :
    Nonempty (f ≫ g ≅ 𝟙 (Act W)) := by
  apply hi.triangle ρ f g (𝟙 (Act W))
  rw [AffineEquivariantDMStack.restrictGroupHom_id]
  exact ⟨Bicategory.whiskerRightIso hf.some (R ρ g) ≪≫ Bicategory.associator α i' (R ρ g) ≪≫
    Bicategory.whiskerLeftIso α hg.some ≪≫ (Bicategory.associator α β i).symm ≪≫
    Bicategory.whiskerRightIso hα.some i ≪≫ Bicategory.leftUnitor i ≪≫
    (Bicategory.rightUnitor i).symm⟩

end HodgeAtoms.Stack
