module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.IsEquivalence

@[expose] public section

open CategoryTheory

namespace HodgeAtoms.Stack.PicardStackDiagram

/-- Localization laws for additive representatives over an arbitrary base `B`.
`chainRepresentative` assigns maps to arrows of `X`, and `localizedRepresentative`
assigns maps to arrows between the images of objects under `Q`. The comparison,
identity, composition, equivalence and roof laws use modifications over `B`. -/
@[blueprint "scalar_picard_localization"]
def IsLocalizedAssignment {B X D : Type*} [Category* B] [Category* X] [Category* D]
    (H : X → PicardStackDiagram B) (h : ∀ K, (H K).Transition) (Q : X ⥤ D)
    (localizedRepresentative : LocalizedMaps H h Q.obj)
    (chainRepresentative : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)) : Prop :=
  (∀ {K L} (f : K ⟶ L),
    (@localizedRepresentative K L (Q.map f)).IsIsomorphic (chainRepresentative f)) ∧
  (∀ K, (@localizedRepresentative K K (𝟙 (Q.obj K))).IsIsomorphic
    PicardStackMorphism.id) ∧
  (∀ {K L M} (f : Q.obj K ⟶ Q.obj L) (g : Q.obj L ⟶ Q.obj M),
    (@localizedRepresentative K M (f ≫ g)).IsIsomorphic
      ((@localizedRepresentative K L f).comp (@localizedRepresentative L M g))) ∧
  (∀ {K L} (f : Q.obj K ⟶ Q.obj L), IsIso f →
    IsEquivalence (@localizedRepresentative K L f)) ∧
  (∀ {K P} (α : P ⟶ K), IsIso (Q.map α) →
    IsEquivalence (chainRepresentative α)) ∧
  (∀ {K L P} (α : P ⟶ K) (ψ : P ⟶ L) (f : Q.obj K ⟶ Q.obj L),
    IsIso (Q.map α) → Q.map α ≫ f = Q.map ψ →
    ∀ inv : (H K).Hom (H P) (h K) (h P),
      (inv.comp (chainRepresentative α)).IsIsomorphic PicardStackMorphism.id →
      ((chainRepresentative α).comp inv).IsIsomorphic PicardStackMorphism.id →
      (@localizedRepresentative K L f).IsIsomorphic
        (inv.comp (chainRepresentative ψ)))

end HodgeAtoms.Stack.PicardStackDiagram
