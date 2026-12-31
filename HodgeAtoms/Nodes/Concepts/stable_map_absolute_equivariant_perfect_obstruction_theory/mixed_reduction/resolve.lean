module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.presented.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.differential
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.lift

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.descent
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex.of_two_term
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A quasi-coherent complex marked by a linearized two-term object on the principal cover
has a two-term resolution on the mixed stack itself. -/
theorem markedTwoTermResolution
    {k : Type} [Field k] {r : ℕ} {v dim : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r)))) (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (a : EdidinGrahamStablePair (K := k) r v dim)
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    (p : StackInGroupoids.Hom (a.principalCover q).X X.X)
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap (a.principalProjection q).left p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford (a.principalCover q).X)
    (hZ : IsDeligneMumford (a.mixed q).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hO : dmTorsorActionTriple (a.principalProjection q).left p act O)
    (K : DerivedCategory (DifferentialStackModules X.X))
    (A : GlobalTwoTermPresentation X.X hX K)
    (lin : EquivariantTwoTermLinearization S G hX act K A hGX)
    (desc : EquivariantActionGroupoidDescent S G hX act K hGX (smallEtaleHasDerivedCategory _)
      lin.hTriple (smallEtaleHasDerivedCategory _))
    (hs : lin.PresentationSquare S G hX (smallEtaleHasDerivedCategory _) desc)
    (E : DerivedCategory (DifferentialStackModules (a.mixed q).X))
    (hE : IsDmSmallQcoh hZ E)
    (jE : (dmStackDerivedPullback (a.principalProjection q).left hZ hP).obj E ≅
      (dmStackDerivedPullback p hX hP).obj K)
    (hj : DmEquivariantTorsorObjectMarking (a.principalProjection q).left p act O
      hX hP hZ hGX lin.hTriple jE desc) :
    let Z := (a.mixed q).X
    ∃ R : CochainComplex (DifferentialStackModules Z) ℤ,
      R.IsStrictlyGE (-1) ∧ R.IsStrictlyLE 0 ∧
      (∀ n : ℤ, n = -1 ∨ n = 0 →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) (R.X n)) ∧
      Nonempty (DerivedCategory.Q.obj R ≅ E) := by
  intro Z
  obtain ⟨R, ge, le, h₁, h₀, j, _, hmark⟩ :=
    goodPairTwoTermDescent q a p act O hX hP hZ hGX hO K A lin desc hs
  have free : ∀ n : ℤ, n = -1 ∨ n = 0 →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) (R.X n) := by
    rintro n (rfl | rfl)
    · exact h₁
    · exact h₀
  refine ⟨R, ge, le, free, ?_⟩
  have hR := perfectAmplitudeComplex_of_twoTerm hZ R ge le free
  have hqc := (isDmSmallQcoh_iff hZ _).mpr (perfectAmplitudeComplex_qc_bounded hZ _ hR).1
  have hi : IsEquivariantDerivedHom hX act desc desc (𝟙 K) := by
    rw [isEquivariantDerivedHom_iff, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
  let jR := j ≪≫ (dmStackDerivedPullback p hX hP).mapIso A.iso
  have he := dmMarkedHomKernelPair (a.principalProjection q).left p hP hZ O jR jE hmark hj _ hi
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at he
  obtain ⟨i, _⟩ := goodPairPrincipalProjection_descendIso a q hP hZ _ E hqc hE (jR ≪≫ jE.symm) he
  exact ⟨i⟩

end HodgeAtoms
