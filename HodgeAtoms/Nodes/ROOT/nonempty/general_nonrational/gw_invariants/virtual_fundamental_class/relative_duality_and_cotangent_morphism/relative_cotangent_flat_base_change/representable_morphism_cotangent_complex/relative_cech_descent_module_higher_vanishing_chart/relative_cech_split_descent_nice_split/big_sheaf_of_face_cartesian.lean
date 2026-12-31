module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.chart_functors
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.face_cartesian_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.sheaf_of_transition_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.pulled_back_sections_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.total_site_chart_section_transitions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)

set_option autoImplicit false

universe u

variable {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}

set_option quotPrecheck false in
local notation "Sec" M:arg T:arg q:arg => chartSections ((spModPb (A := T) q).obj M)

/-- The sections of a cartesian module on the total site over all spaces over the members of the
diagram, with their pullbacks and transitions, and their values on étale charts. -/
private theorem exists_transitionSections
    (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
    (hK : ∀ {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n), simplicialFaceCartesian φ K) :
    ∃ (S : TransitionSections D)
      (θ : ∀ a : SimplicialSpaceEtaleSite D,
        ↥(K.val.obj (op a)) ≃+ S.sec a.obj.right a.obj.left a.obj.hom),
      ∀ {a b : SimplicialSpaceEtaleSite D} (r : a ⟶ b) (x : ↥(K.val.obj (op b))),
        θ a (K.val.map r.op x) = S.tr r.hom.right a.obj.hom
          (@CategoryStruct.comp AlgSpace.{u} _ _ _ _ r.hom.left b.obj.hom)
          r.hom.w.symm (S.pull r.hom.left rfl (θ b x)) := by
  obtain ⟨M, -, θ, tr, -, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    total_site_chart_section_additive_transitions (D := D)
  let S : TransitionSections D :=
    { sec := fun n T q => Sec ((M n).obj K) T q
      group := fun n T q => inferInstance
      pull := fun {n T' T} t {q s} h z => spPull ((M n).obj K) t h z
      tr := fun {m n} φ {T} q q' h z => tr K φ q q' h z
      pull_add := fun {n T' T} t {q s} h x y => spPull_add ((M n).obj K) t h x y
      tr_add := fun {m n} φ {T} q q' h x y => h₇ K φ q q' h x y
      pull_id := fun {n T} q h x => spPull_id ((M n).obj K) q h x
      pull_comp := fun {n T'' T' T} t' t {q s s'} h h' h'' x =>
        spPull_comp ((M n).obj K) t' t h h' rfl h'' x
      tr_pull := fun {m n} φ {T T'} t q q' h s s' h₁ h₂ h' z => h₃ K φ t q q' h s s' h₁ h₂ h' z
      tr_comp := fun {m n k} φ ψ χ hχ {T} q q' q'' h h' h'' z =>
        h₄ K φ ψ χ hχ q q' q'' h h' h'' z
      tr_bijective := fun {m n} φ {T} q q' h => h₅ K φ (hK φ) q q' h
      glue := fun {n T} q R hR x hx =>
        existsUnique_spPull_eq_of_mem_etaleSpaceCoverings q ((M n).obj K) R hR x hx }
  exact ⟨S, fun a => { θ K a with map_add' := h₆ K a }, fun r x => h₂ K r x⟩

/-- The underlying sheaf of abelian groups of a cartesian module on the total site of a
semi-simplicial algebraic space is the restriction of a sheaf of abelian groups on the site of all
spaces over the members of the diagram, for which every arrow with invertible map of spaces has an
invertible restriction. -/
theorem exists_bigSheaf_of_simplicialFaceCartesian
    (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
    (hK : ∀ {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n), simplicialFaceCartesian φ K) :
    ∃ (K' : Sheaf (SimplicialSpaceEtaleSite.topology D ⊤) AddCommGrpCat.{u + 1})
      (α : (SheafOfModules.toSheaf _).obj K ⟶
        ((chartInclusion D @IsEtaleSpaceHom).sheafPushforwardContinuous
        AddCommGrpCat.{u + 1} (SimplicialSpaceEtaleSite.topology D)
          (SimplicialSpaceEtaleSite.topology D ⊤)).obj K'),
      IsIso α ∧ ∀ {a b : SimplicialSpaceEtaleSite D ⊤} (r : a ⟶ b), IsIso r.hom.left →
        IsIso (K'.obj.map r.op) := by
  obtain ⟨S, θ, hθ⟩ := exists_transitionSections K hK
  exact S.exists_sheaf_iso_restriction ((SheafOfModules.toSheaf _).obj K) θ hθ

end HodgeAtoms.Stack
