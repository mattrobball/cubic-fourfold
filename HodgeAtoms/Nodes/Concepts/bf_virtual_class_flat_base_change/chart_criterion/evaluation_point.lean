module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf Opposite

namespace HodgeAtoms.Stack

universe w

/-- Evaluate the given natural operation on the universal section. Its value is
the point at which the operation evaluates all direct-image sections. -/
theorem exists_evaluationPoint_of_natural
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : GeometricMorphism J K) (V : C) (U : D)
    (η : ∀ F : Sheaf K (Type w), (g.R.obj F).obj.obj (op V) → F.obj.obj (op U))
    (hη : ∀ {F G : Sheaf K (Type w)} (f : F ⟶ G) (x : (g.R.obj F).obj.obj (op V)),
      η G ((g.R.map f).hom.app (op V) x) = f.hom.app (op U) (η F x)) :
    ∃ p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U),
      ∀ (F : Sheaf K (Type w)) (x : (g.R.obj F).obj.obj (op V)),
        η F x = evaluateDirectImageSection g p x := by
  let Y := g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))
  obtain ⟨e, he⟩ := evaluateDirectImageSection_equiv g Y V
  let x₀ := e.symm (𝟙 Y)
  have hx₀ (W : D) (p : Y.obj.obj (op W)) :
      evaluateDirectImageSection g p x₀ = p := by
    rw [← he, show e x₀ = 𝟙 Y from e.apply_symm_apply _]
    rfl
  refine ⟨η Y x₀, ?_⟩
  intro F x
  obtain ⟨l, hl⟩ := evaluateDirectImageSection_equiv g F V
  have hx : (g.R.map (l x)).hom.app (op V) x₀ = x := by
    apply evaluateDirectImageSection_ext g
    intro W p
    rw [evaluateDirectImageSection_map, hx₀, hl]
  exact (congrArg (η F) hx.symm).trans ((hη (l x) x₀).trans (hl x U _))

end HodgeAtoms.Stack
