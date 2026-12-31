module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.presentation_compatible_closed_subcone_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.collapse

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v₁ v₂ u₁ u₂ w

/-- The underlying morphism of an equivalence of pseudofunctors is an equivalence on every fibre. -/
@[blueprint "bicategory_equivalence_app_is_equivalence"]
theorem bicategoryEquivalence_app_isEquivalence {B : Type u₁} [Bicategory.{w, v₁} B]
    {F G : Pseudofunctor B Cat.{v₂, u₂}} (e : Bicategory.Equivalence F G) (T : B) :
    (e.hom.app T).toFunctor.IsEquivalence := by
  have h1 : ((e.hom.app T).toFunctor ⋙ (e.inv.app T).toFunctor).IsEquivalence :=
    strongTrans_app_isEquivalence_of_iso (g := e.hom ≫ e.inv) e.unit T
      (inferInstanceAs (Functor.IsEquivalence (𝟭 (F.obj T))))
  have h2 : ((e.inv.app T).toFunctor ⋙ (e.hom.app T).toFunctor).IsEquivalence :=
    strongTrans_app_isEquivalence_of_iso (g := e.inv ≫ e.hom) e.counit.symm T
      (inferInstanceAs (Functor.IsEquivalence (𝟭 (G.obj T))))
  have hff : ((e.hom.app T).toFunctor).Faithful := Functor.Faithful.of_comp _ (e.inv.app T).toFunctor
  have hes : ((e.hom.app T).toFunctor).EssSurj := ⟨fun y =>
    ⟨(e.inv.app T).toFunctor.obj (h2.essSurj.mem_essImage y).choose,
      (h2.essSurj.mem_essImage y).choose_spec⟩⟩
  have hfi : ((e.inv.app T).toFunctor).Faithful := Functor.Faithful.of_comp _ (e.hom.app T).toFunctor
  have hfu : ((e.hom.app T).toFunctor).Full := Functor.Full.of_comp_faithful _ (e.inv.app T).toFunctor
  exact {}

/-- Suppose a cone stack `Ecal` projects to its base `X` by a fibrewise equivalence, and a cone `Z`
over `X` is identified with the closed subcone. Then every map between `X`, `Z`, the subcone and
`Ecal` in sight is a fibrewise equivalence, the subcone consists of the objects on the zero section,
and the embedding is the identity of `X` under the identifications. -/
@[blueprint "cone_collapse_of_projection_equivalence"]
theorem coneCollapse_of_projection_isEquivalence {S : Scheme.{u}} (X : StackOver S)
    {cone : StackInGroupoids.{u}} {coneProjection : StackInGroupoids.Hom cone X.X}
    (coneAction : HodgeAtoms.Cones.PointedContractingA1Action X.X cone coneProjection X.toBase)
    {Ecal : StackInGroupoids.{u}} (image : PresentationCompatibleClosedSubconeStack X Ecal)
    (embedding : HodgeAtoms.Cones.EquivariantMorphism coneAction image.contractionAction)
    (e : Bicategory.Equivalence cone.toSchPseudofunctor
      image.subcone.toStack.toSchPseudofunctor)
    (hp : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (image.p.app T).toFunctor.IsEquivalence) :
    let ambientOver : StackOver S := ⟨Ecal, image.p.vcomp X.toBase⟩
    let incl := (ClosedSubstack.inclusionOver ambientOver image.subcone).left
    Nonempty (e.hom ≫ incl ≅ embedding.φ) →
    Nonempty ((e.hom ≫ incl) ≫ image.p ≅ coneProjection) →
    (∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (image.p.app T).toFunctor.IsEquivalence) ∧
    (∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (image.contractionAction.zeroSection.app T).toFunctor.IsEquivalence) ∧
    (∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (coneProjection.app T).toFunctor.IsEquivalence) ∧
    (∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (coneAction.zeroSection.app T).toFunctor.IsEquivalence) ∧
    (∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : Ecal.toSchPseudofunctor.obj T),
      image.subcone.objects.prop T x ↔
        ∃ y : X.X.toSchPseudofunctor.obj T,
          Nonempty (x ≅ (image.contractionAction.zeroSection.app T).toFunctor.obj y)) ∧
    (∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (incl.app T).toFunctor.IsEquivalence) ∧
    (∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (embedding.φ.app T).toFunctor.IsEquivalence) ∧
    Nonempty (embedding.φ ≫ image.p ≅ coneProjection) ∧
    Nonempty (coneAction.zeroSection ≫ embedding.φ ≫ image.p ≅ 𝟙 X.X.toSchPseudofunctor) := by
  intro ambientOver incl h₁ h₂
  obtain ⟨i₁⟩ := h₁
  obtain ⟨i₂⟩ := h₂
  have hall := image.prop_of_isEquivalence hp
  have hincl : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (incl.app T).toFunctor.IsEquivalence :=
    fun T => image.subcone.inclusion_isEquivalence_of_forall (fun T x => (hall T x).2) T
  have hφ : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (embedding.φ.app T).toFunctor.IsEquivalence := by
    intro T
    have h1 := bicategoryEquivalence_app_isEquivalence e T
    have h2 := hincl T
    exact strongTrans_app_isEquivalence_of_iso i₁ T
      (@Functor.isEquivalence_trans _ _ _ _ _ _ (e.hom.app T).toFunctor
        (incl.app T).toFunctor h1 h2)
  have hq : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (coneProjection.app T).toFunctor.IsEquivalence := by
    intro T
    have h1 := hφ T
    have h2 := hp T
    exact strongTrans_app_isEquivalence_of_iso embedding.overX T
      (@Functor.isEquivalence_trans _ _ _ _ _ _ (embedding.φ.app T).toFunctor
        (image.p.app T).toFunctor h1 h2)
  exact ⟨hp,
    fun T => strongTrans_app_isEquivalence_of_section image.contractionAction.zeroSection_over T (hp T),
    hq,
    fun T => strongTrans_app_isEquivalence_of_section coneAction.zeroSection_over T (hq T),
    fun T x => ⟨fun _ => ⟨_, (hall T x).1⟩, fun _ => (hall T x).2⟩,
    hincl, hφ, ⟨embedding.overX⟩,
    ⟨Bicategory.whiskerLeftIso coneAction.zeroSection embedding.overX ≪≫
      coneAction.zeroSection_over⟩⟩

end HodgeAtoms.Stack
