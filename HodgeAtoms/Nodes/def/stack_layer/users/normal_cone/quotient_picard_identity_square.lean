module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardSymmetric
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.sliceContractedSection
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.sliceContractedSymmetric
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_picard_slice_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.local_ext

/-!
# Squares of identity functors between two tensor products

A functor which is monoidal for two pairs of tensor products, compared through identity functors,
gives a monoidal square as soon as the tensor comparisons agree. For quotient objects of a
morphism of abelian sheaves this is checked on contracted sections.
-/

public section

universe w v u v₁ u₁ v₂ u₂ t t'

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

/-- Let two categories each carry two tensor products, compared by monoidal structures on the
identity functors, and let a functor be monoidal for both pairs. If its tensor comparisons agree
through the comparisons of tensor products, then the identity square is a monoidal
transformation. -/
theorem isMonoidal_identity_square {E : Type u₁} [Category.{v₁} E] {E' : Type u₂}
    [Category.{v₂} E'] (M N : MonoidalCategory E) (M' N' : MonoidalCategory E')
    (F : @Functor.Monoidal E _ M E _ N (𝟭 E)) (F' : @Functor.Monoidal E' _ M' E' _ N' (𝟭 E'))
    (T : E ⥤ E') (t : @Functor.Monoidal E _ M E' _ M' T) (t' : @Functor.Monoidal E _ N E' _ N' T)
    (τ : T ⋙ 𝟭 E' ⟶ 𝟭 E ⋙ T) (hτ : ∀ x, τ.app x = 𝟙 (T.obj x))
    (h : ∀ x y : E,
      (@Functor.LaxMonoidal.μ E' _ M' E' _ N' (𝟭 E') F'.toLaxMonoidal (T.obj x) (T.obj y) ≫
          @Functor.LaxMonoidal.μ E _ M E' _ M' T t.toLaxMonoidal x y :
        N'.tensorObj (T.obj x) (T.obj y) ⟶ T.obj (M.tensorObj x y)) =
        @Functor.LaxMonoidal.μ E _ N E' _ N' T t'.toLaxMonoidal x y ≫
          T.map (@Functor.LaxMonoidal.μ E _ M E _ N (𝟭 E) F.toLaxMonoidal x y)) :
    @NatTrans.IsMonoidal E _ M E' _ N' (T ⋙ 𝟭 E') (𝟭 E ⋙ T) τ
      (@Functor.LaxMonoidal.comp E _ M E' _ M' E' _ N' T (𝟭 E') t.toLaxMonoidal F'.toLaxMonoidal)
      (@Functor.LaxMonoidal.comp E _ M E _ N E' _ N' (𝟭 E) T F.toLaxMonoidal t'.toLaxMonoidal) := by
  let l₁ := @Functor.LaxMonoidal.comp E _ M E' _ M' E' _ N' T (𝟭 E') t.toLaxMonoidal
    F'.toLaxMonoidal
  let l₂ := @Functor.LaxMonoidal.comp E _ M E _ N E' _ N' (𝟭 E) T F.toLaxMonoidal t'.toLaxMonoidal
  have he : @Epi E' _ _ _ (τ.app M.tensorUnit) := by rw [hτ]; exact inferInstanceAs (Epi (𝟙 _))
  refine @NatTrans.IsMonoidal.of_tensor E _ M E' _ N' _ _ l₁ l₂ τ he fun x y => ?_
  have hxy : N'.tensorHom (τ.app x) (τ.app y) = 𝟙 (N'.tensorObj (T.obj x) (T.obj y)) := by
    rw [hτ, hτ]
    exact @MonoidalCategory.id_tensorHom_id E' _ N' _ _
  refine (congrArg (fun k => (@Functor.LaxMonoidal.μ E' _ M' E' _ N' (𝟭 E') F'.toLaxMonoidal
      (T.obj x) (T.obj y) ≫ @Functor.LaxMonoidal.μ E _ M E' _ M' T t.toLaxMonoidal x y) ≫ k)
    (hτ (M.tensorObj x y))).trans ?_
  refine (Category.comp_id _).trans ((h x y).trans ?_)
  exact ((congrArg (fun k => k ≫ (@Functor.LaxMonoidal.μ E _ N E' _ N' T t'.toLaxMonoidal x y ≫
    T.map (@Functor.LaxMonoidal.μ E _ M E _ N (𝟭 E) F.toLaxMonoidal x y))) hxy).trans
    (Category.id_comp _)).symm

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]

/-- Two morphisms out of a contracted product over a slice agree when they agree on the
contracted sections of two families of sections which exist locally. -/
theorem sliceContracted_hom_ext_of_local {A B : Sheaf J AddCommGrpCat.{w}} {δ : A ⟶ B} {U : C}
    {a b z : sliceQuotientObjects J A B δ U}
    {φ ψ : (sliceContractedMonoidal J A B δ U).tensorObj a b ⟶ z}
    (T : Over U → Type t) (T' : Over U → Type t')
    (hT : ∀ X : Over U, ∃ S ∈ (J.over U) X,
      ∀ (Z : Over U) (k : Z ⟶ X), S k → Nonempty (T Z))
    (hT' : ∀ X : Over U, ∃ S ∈ (J.over U) X,
      ∀ (Z : Over U) (k : Z ⟶ X), S k → Nonempty (T' Z))
    (G : ∀ W : Over U, T W → a.torsor.sheaf.obj.obj (op W))
    (G' : ∀ W : Over U, T' W → b.torsor.sheaf.obj.obj (op W))
    (h : ∀ (W : Over U) (p : T W) (q : T' W),
      φ.toIso.hom.hom.hom.app (op W)
          (sliceContractedSection J A B δ U a b W (G W p) (G' W q)) =
        ψ.toIso.hom.hom.hom.app (op W)
          (sliceContractedSection J A B δ U a b W (G W p) (G' W q))) :
    φ = ψ := by
  refine sliceQuotient_hom_ext_of_local J A B δ U (fun W => T W × T' W) (fun X => ?_)
    (fun W p => sliceContractedSection J A B δ U a b W (G W p.1) (G' W p.2))
    (fun W p => h W p.1 p.2)
  obtain ⟨S, hS, hne⟩ := hT X
  obtain ⟨S', hS', hne'⟩ := hT' X
  exact ⟨S ⊓ S', (J.over U).intersection_covering hS hS', fun Z k hk =>
    ⟨((hne Z k hk.1).some, (hne' Z k hk.2).some)⟩⟩

/-- The braided structure of the identity functor of a fibre of the quotient stack, from the
chosen Picard structure to the contracted product. -/
noncomputable def quotientPicardIdentityBraided (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)
    (U : C) :
    @Functor.Braided (sliceQuotientObjects J A B d U) _
      (Classical.choose (abelianQuotientStack_picardStructure J A B d) U)
      (Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J A B d)) U).toBraidedCategory
      (sliceQuotientObjects J A B d U) _ (sliceContractedMonoidal J A B d U)
      (sliceContractedSymmetric J A B d U).toBraidedCategory (𝟭 _) :=
  Classical.choose (quotientPicard_identity_braided A B d U)

/-- The tensor comparison of the identity functor sends contracted sections to the chosen
sections. -/
theorem quotientPicardIdentityBraided_section (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)
    (U : C) (x y : sliceQuotientObjects J A B d U) (W : Over U)
    (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)) :
    (@Functor.LaxMonoidal.μ (sliceQuotientObjects J A B d U) _
        (Classical.choose (abelianQuotientStack_picardStructure J A B d) U)
        (sliceQuotientObjects J A B d U) _ (sliceContractedMonoidal J A B d U) (𝟭 _)
        (quotientPicardIdentityBraided A B d U).toMonoidal.toLaxMonoidal
        x y).toIso.hom.hom.hom.app (op W) (sliceContractedSection J A B d U x y W p q) =
      quotientPicardSection J A B d U x y W p q :=
  Classical.choose_spec (quotientPicard_identity_braided A B d U) x y W p q

end HodgeAtoms.Stack
