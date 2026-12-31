module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fiber_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.composition_monoidality
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_pushforward_compositor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.isMonoidal_eqToHom_conj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_pushforward_compositor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardSymmetric
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Step of the joint monoidal assignment: the composition modification

For fibre-compatible monoidal stack-morphism data `F₁`, `F₂`, `F₃` along `d → d'`, `d' → d''` and
`d → d''`, composable chain maps have a fibrewise invertible monoidal modification from the
transformation of the composite to the composite of the transformations, with components given by
the canonical compositor `c` from `QuotientObject.pushforward_coherence` on each slice.
-/
public noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- For a single slice chain map, the selected push-forward braided structure sends the
product of the images of local sections `[p, 0]` and `[q, 0]` to the image of their
contracted product, for the selected section maps. -/
@[blueprint "def.stack_layer.users.normal_cone.joint_monoidal_assignment.composition_modification_monoidality.pushforward_generator"]
theorem QuotientObject.pushforward_generator
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
    (U : C) (φ₀ : A.over U ⟶ A'.over U) (φ₁ : B.over U ⟶ B'.over U)
    (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d')) :
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
    ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _
        (Classical.choose (QuotientObject.pushforward_local_additive
          (d := d) (d' := d') U φ₀ 0 φ₁ 0 comm
          ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1).toLaxMonoidal x y).toIso.hom.hom.hom.app
          (op W)
          ((quotientPicardSection J A' B' d' U) _ _ W
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
            ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) q)) =
        ((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W)
          ((quotientPicardSection J A B d U) x y W p q) := by
  intro x y W p q
  have gen := (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
    φ₀ 0 φ₁ 0 comm ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1.choose_spec x y W p q 0 0
  have hz : Multiplicative.ofAdd (0 : (A'.over U).obj.obj (op W)) = 1 := rfl
  simpa only [zero_add, hz, map_one, one_smul] using gen


end HodgeAtoms.Stack

end
