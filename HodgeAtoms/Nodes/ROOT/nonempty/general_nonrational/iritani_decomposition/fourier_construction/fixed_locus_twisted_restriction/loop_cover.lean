module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_ext
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.etaleChartHomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_pulled_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.overBridge
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import StacksFrontier.Topology.Sheaves.Cohomology.LocallyConcentratedFormality
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
attribute [local irreducible] Sheaf.modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing dmStackDerivedPullback
local notation "H₁[" Z "]" => DerivedCategory.homologyFunctor (DifferentialStackModules Z) (-1)

/-- Equality on degree minus one cohomology can be tested after derived pullback
to an étale neighbourhood of each point of each affine chart of a cover. -/
theorem bigJFixed_loop_cover {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (X Y : DerivedCategory (DifferentialStackModules Q)) (u v : X ⟶ Y)
    (I : Type) (B : I → CommRingCat.{0})
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (Spec (B i))) Q)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (hcov : (etaleTopology Q.toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (Spec (B i)), t i, ht i⟩))
    (h : ∀ i (x : Spec (B i)), ∃ (R : CommRingCat.{0}) (E : Spec R ⟶ Spec (B i)),
      Etale E ∧ x ∈ Set.range E ∧
      (H₁[schemeStack (Spec R)]).map ((dmStackDerivedPullback ((schemeStackMap E).vcomp (t i)) hQ DM[Spec R]).map u) =
      (H₁[schemeStack (Spec R)]).map ((dmStackDerivedPullback ((schemeStackMap E).vcomp (t i)) hQ DM[Spec R]).map v)) :
    (H₁[Q]).map u = (H₁[Q]).map v := by
  refine Stacks.SheafOfModules.hom_ext_of_coversTop hcov ?_
  intro i
  let A : AlgebraicSpaceEtaleObject Q.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj (Spec (B i)), t i, ht i⟩
  change ((H₁[Q]).map u).over A = ((H₁[Q]).map v).over A
  rw [← etalePullbackHomToOverHom_map hQ, ← etalePullbackHomToOverHom_map hQ]
  refine congrArg (etalePullbackHomToOverHom hQ A) ?_
  apply bigJFixed_etale_ext (T := Spec (B i))
  intro x
  obtain ⟨R,E,hE,⟨y,hy⟩,he⟩ := h i x
  refine ⟨Spec R,E,y,hE,hy,?_⟩
  have ha := isRepresentableWith_holdsViaSome_comp (P := @Etale)
    (fun _ _ _ _ => inferInstance) (schemeStackMap E) (t i)
    (schemeStackMap_representableEtale E) (ht i)
  obtain ⟨e⟩ := (etaleChartHomologyPullback hQ _ ha DM[Spec R]).2.2 (-1)
  let c := e ≪≫ Functor.isoWhiskerLeft H₁[Q]
    (etaleModuleCompIso (t i) (schemeStackMap E) hQ DM[Spec (B i)] DM[Spec R])
  exact (cancel_epi (c.hom.app X)).mp
    ((c.hom.naturality u).symm.trans
      ((congrArg (fun f => f ≫ c.hom.app Y) he).trans (c.hom.naturality v)))
end HodgeAtoms.Stack
