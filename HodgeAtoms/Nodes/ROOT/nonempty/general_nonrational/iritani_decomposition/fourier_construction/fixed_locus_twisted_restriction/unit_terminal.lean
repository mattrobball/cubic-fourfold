module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glue_iso
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.holds_via_some_strong_trans_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.germ
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
public noncomputable section
open scoped CategoryTheory.MonoidalCategory
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

/-- The identity chart is terminal on the small étale site of a scheme stack. -/
theorem bigJFixed_unit_terminal (X : Scheme.{0}) :
    let F := (schemeStack X).toSchPseudofunctor
    let V : AlgebraicSpaceEtaleObject F :=
      ⟨AlgSpace.ofScheme.obj X, 𝟙 F,
       isRepresentableWith_strongTrans_id (U := X) (P := @Etale) (fun _ => inferInstance)⟩
    Nonempty (IsTerminal V) := by
  intro F V
  refine ⟨IsTerminal.ofUniqueHom (fun W => ?_) ?_⟩
  · refine ⟨⟨homOfStrongTrans W.v⟩, ?_⟩
    apply eqToIso
    have he (f g : (ofAlgSpace W.V).toSchPseudofunctor ⟶
        (ofAlgSpace (AlgSpace.ofScheme.obj X)).toSchPseudofunctor)
        (h : homOfStrongTrans f = homOfStrongTrans g) : f = g := by
      rw [← rcspbOfPresheafMapHomOfStrongTrans (A := W.V) (B := AlgSpace.ofScheme.obj X) f,
        ← rcspbOfPresheafMapHomOfStrongTrans (A := W.V) (B := AlgSpace.ofScheme.obj X) g, h]
    apply he
    ext T x
    exact (homOfStrongTrans_app _ T x).trans (homOfStrongTrans_app _ T x).symm
  · intro W f
    have uniq (l m : W ⟶ V) : l = m := by
      have he : l.φ = m.φ := by
        apply InducedCategory.hom_ext
        ext T x
        exact ((l.α T x).hom).eq.symm.trans ((m.α T x).hom).eq
      obtain ⟨φ, a⟩ := l
      obtain ⟨ψ, b⟩ := m
      change φ = ψ at he
      subst ψ
      refine EtaleSiteHom.ext_α ?_ ?_
      · rfl
      intro T x
      apply heq_of_eq
      have hh {A : Type} {b c : A} (l r : Discrete.Hom b c) : l = r := by
        cases l; cases r; rfl
      exact hh _ _
    exact uniq _ _

end HodgeAtoms
