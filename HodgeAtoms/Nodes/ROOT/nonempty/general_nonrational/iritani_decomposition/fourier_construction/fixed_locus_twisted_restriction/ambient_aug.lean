module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cotangent_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_base
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.EquivariantPerfectObstructionTheory
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.linearization_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "Base" S:max => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)

seal DerivedCategory.Q in
/-- The composite from an absolute equivariant obstruction theory to ordinary
differentials intertwines its descent with the two sectionwise differential maps. -/
theorem bigJFixed_ambient_augmentation {S : Scheme.{u}} {G : Over S} [GrpObj G]
    (X : StackOver S)
    (act : DmStackGroupAction (S := S) (G := G) X.X X.toBase)
    (base : DmStackGroupAction (S := S) (G := G) (Base S).X (Base S).toBase)
    (m : EquivariantDmStackMorphism X.X (Base S).X X.toBase (Base S).toBase X.toBase act base)
    (hX : IsDeligneMumford X.X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hGS : IsAlgebraicStack (groupSchemeActionProduct G (Base S)).X) (hflat : Flat G.hom)
    (E : EquivariantPerfectObstructionTheory (X := X) (Y := Base S)
      m hX (schemeStack_isDeligneMumford S).isAlgebraicStack hGX hGS hflat) :
    let Y : StackOver G.left := ⟨(groupSchemeActionProduct G X).X, actFst (G := G) X.toBase⟩
    let Ω := dmBaseDifferentials hX X.toBase
    let Ω' := dmBaseDifferentials hGX Y.toBase
    let p : StackInGroupoids.Hom Y.X X.X := groupSchemeActionProjectionPseudofunctor G X
    let φ := E.underlying.morphism ≫ dmCotangentToDifferentials (X := X) hX E.underlying.presentation
    ∀ (d : (dmModulePullback p hX hGX).obj Ω ⟶ Ω')
      (e : (dmModulePullback act.smul hX hGX).obj Ω ⟶ Ω'),
      DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
        (schemeStack_isDeligneMumford G.left) hGX X.toBase Y.toBase p d →
      DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
        (schemeStack_isDeligneMumford G.left) hGX X.toBase Y.toBase act.smul e →
      (dmStackDerivedPullback p hX hGX).map φ ≫ dmDegreeZeroPullback p hX hGX Ω ≫
          (DerivedCategory.singleFunctor _ 0).map d =
        E.sourceDescent.descentIso.hom ≫ (dmStackDerivedPullback act.smul hX hGX).map φ ≫
          dmDegreeZeroPullback act.smul hX hGX Ω ≫ (DerivedCategory.singleFunctor _ 0).map e := by
  intro Y Ω Ω' p φ d e hd he
  let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
  let hT := (schemeStack_isDeligneMumford G.left).isAlgebraicStack
  let A := E.underlying.presentation
  let B : RelativeDmCotangentPresentation m.onProduct :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hGX hGS hGS.nonempty_smoothAtlas.some
  let C : RelativeDmCotangentPresentation Y.toBase :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hGX hT hT.nonempty_smoothAtlas.some
  obtain ⟨j, ⟨t⟩⟩ := bigJFixed_product_base G m.onProduct Y.toBase m.onProduct_fst
  have hp := bigJFixed_cotangent_over X Y hX hGX hGS m.onProduct p
    (groupSchemeActionProjectionPseudofunctor G (Base S)) j (eqToIso m.onProduct_snd.symm)
    t A B C d hd
  have ha := bigJFixed_cotangent_over X Y hX hGX hGS m.onProduct act.smul
    base.smul j (eqToIso m.smul_hom) t A B C e he
  have hδ := dmCotangentTorusLinearization_hom_comp m hX hS hGX hGS A B hflat
  have hφ := (isEquivariantDerivedHom_iff hX act E.sourceDescent _ E.underlying.morphism).mp
    (E.equivariant B)
  rw [dmCotangentActionDescent_descentIso] at hφ
  dsimp only [φ, Ω, A, p, hS] at hp ha hδ hφ ⊢
  simp only [Functor.map_comp, Category.assoc]
  rw [ ← hp, ← ha, ← hδ, Category.assoc, ← Category.assoc, hφ]
  simp only [Category.assoc]

end HodgeAtoms
