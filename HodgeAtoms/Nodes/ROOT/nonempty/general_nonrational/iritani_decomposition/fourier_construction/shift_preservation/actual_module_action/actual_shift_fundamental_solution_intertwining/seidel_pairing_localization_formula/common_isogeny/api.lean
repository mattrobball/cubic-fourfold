module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
import all HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
import all HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.common_isogeny

public section

open AlgebraicGeometry CategoryTheory TauCeti.GroupScheme

namespace HodgeAtoms.TorusReparametrizations

universe u v

/-- All stages of a finite family map to every self-isogeny refining a single base. -/
@[blueprint "HodgeAtoms.TorusReparametrizations.exists_common_self_refinement"]
theorem exists_common_self_refinement {S : Scheme.{u}} {T : Grp (Over S)}
    (hT : IsSplitTorusOver T) {ι : Type v} [Fintype ι] (stage : ι → TorusReparametrizations T) :
    ∃ b : {b : T ⟶ T // IsIsogeny b}, ∀ σ : {σ : T ⟶ T // IsIsogeny σ},
      (∃ t : {t : T ⟶ T // IsIsogeny t}, t.val ≫ b.val = σ.val) →
      ∀ i, Nonempty (stage i ⟶ ofIsogeny σ.val hT σ.property) := by
  obtain ⟨b, hb, h⟩ := hT.exists_common_isogeny (U := fun i => (stage i).unop.obj.left)
    (fun i => (stage i).unop.property.1) (fun i => (stage i).unop.obj.hom)
    (fun i => (stage i).unop.property.2)
  refine ⟨⟨b, hb⟩, ?_⟩
  rintro σ ⟨t, ht⟩ i
  obtain ⟨f, _, hf⟩ := h i
  have w : (t.val ≫ f) ≫ (stage i).unop.obj.hom = σ.val := by
    rw [Category.assoc, hf]
    exact ht
  let a : (ofIsogeny σ.val hT σ.property).unop ⟶ (stage i).unop :=
    ObjectProperty.homMk (Over.homMk (t.val ≫ f) w)
  exact ⟨a.op⟩

end HodgeAtoms.TorusReparametrizations
