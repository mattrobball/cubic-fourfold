module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.atlases
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.atlases
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.source.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport.lift.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas.api
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "SM" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
attribute [local instance] smallEtaleHasDerivedCategory
section
variable {B : Scheme.{0}} {N C : StackInGroupoids.{0}}

/-- An inclusion of charts and a smooth lift on the base give cotangent transitivity. -/
theorem mixedLiftTransitivity
    (hN : IsDeligneMumford N) (hC : IsAlgebraicStack C)
    (f : StackInGroupoids.Hom N (schemeStack B)) (g : StackInGroupoids.Hom N C)
    (b : StackInGroupoids.Hom C (schemeStack B)) (hf : f = g.vcomp b)
    (G : RelativeDmCotangentPresentation g) (P : RelativeDmCotangentPresentation f)
    (V : SmoothAtlas (schemeStack B).toSchPseudofunctor) (h : P.base = V)
    (k : G.base.U ⟶ V.U) (c : SM k ≫ V.map ≅ G.base.map ≫ b)
    (hl : IsSmoothAtlasLift b V G.base k c)
    (hi : MixedChartInclusion P V h G.source.map (G.chartMap ≫ k)) :
    Nonempty (StackCotangentTransitivityForComposite g b hN hC
      (schemeStack_isDeligneMumford B).isAlgebraicStack G (hf ▸ P)) := by
  subst f V
  unfold MixedChartInclusion at hi
  obtain ⟨l, ⟨el⟩, hk⟩ := hi
  simp only [eqToHom_refl, Category.comp_id] at hk
  let L : RelativeDmCotangentPresentationMap (X := N) (S := schemeStack B) (X' := N)
      (S' := C) P G (𝟙 N.toSchPseudofunctor) b
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp b)) :=
    { sourceMap := l
      baseMap := k
      sourceComm := el ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) G.source.map).symm
      baseComm := c
      chartsComm := hk
      coherent := by
        apply Iso.ext
        exact (subsingleton_strongTrans_hom_schemeStack _ _).elim _ _ }
  exact stackCotangentTransitivity_of_lift hN hC
    (schemeStack_isDeligneMumford B).isAlgebraicStack G P L hl
end

/-- Simultaneous charts for two towers with the same composite to a scheme.
The second base is equivalent to that scheme. -/
theorem mixedCommonPresentations {B : Scheme.{0}} {N C H : StackInGroupoids.{0}}
    (hN : IsDeligneMumford N) (hC : IsAlgebraicStack C) (hH : IsAlgebraicStack H)
    (f : StackInGroupoids.Hom N (schemeStack B))
    (g : StackInGroupoids.Hom N C) (b : StackInGroupoids.Hom C (schemeStack B))
    (fl : StackInGroupoids.Hom N H) (e : StackInGroupoids.Hom H (schemeStack B))
    (heq : ∀ V, (e.app V).toFunctor.IsEquivalence)
    (hf : f = g.vcomp b) (he : f = fl.vcomp e)
    (A : RelativeDmCotangentPresentation fl) :
    let hB := (schemeStack_isDeligneMumford B).isAlgebraicStack
    ∃ (a : SmoothAtlas C.toSchPseudofunctor) (P : RelativeDmCotangentPresentation f),
      Nonempty (StackCotangentTransitivityForComposite g b hN hC hB
        (RelativeDmCotangentPresentation.ofSmoothAtlas (f := g) hN hC a) (hf ▸ P)) ∧
      Nonempty (StackCotangentTransitivityForComposite fl e hN hH hB A (he ▸ P)) := by
  intro hB
  obtain ⟨V, m, d, hd, hy⟩ := mixedEquivalenceChart hH f fl e heq he A
  obtain ⟨a, ha⟩ : ∃ a : SmoothAtlas C.toSchPseudofunctor,
      ∃ (k : a.U ⟶ V.U) (c : SM k ≫ V.map ≅ a.map ≫ b), IsSmoothAtlasLift b V a k c :=
    mixedSmoothAtlasLift hC b V
  let G := RelativeDmCotangentPresentation.ofSmoothAtlas (f := g) hN hC a
  have hG : G.base = a := RelativeDmCotangentPresentation.ofSmoothAtlas_base hN hC a
  rw [← hG] at ha
  obtain ⟨k, c, hc⟩ := ha
  obtain ⟨l, ⟨el⟩⟩ := ofSmoothAtlas_source_factor g hN hC a
  let H := hN.exists_etale_atlas
  have hx := mixedSchemeAtlas f g b hf G V k c H.choose_spec.choose
    H.choose_spec.choose_spec.1 H.choose_spec.choose_spec.2 l el
  obtain ⟨P, hp, i, j⟩ := mixedJointAtlas f V _ _ _ _ hx hy
  exact ⟨a, P, mixedLiftTransitivity hN hC f g b hf G P V hp k c hc i,
    mixedLiftTransitivity hN hH f fl e he A P V hp m d hd j⟩

end HodgeAtoms
