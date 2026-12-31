module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.equivariant_obstruction_arrow_kernel_pair
public import HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_hom_descent
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Data.Finsupp.Interval
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.CategoryTheory.Comma.Over

public import HodgeAtoms.Nodes.Concepts.equivariant_obstruction_arrow_torsor_descent
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.reflect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.Concepts.dm_stack_derived_pullback_homology
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option cleanup.letToHave false

variable {k : Type u} [Field k] (r : ℕ)
variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {X Y : StackOver (Spec (CommRingCat.of k))}
variable {f : StackInGroupoids.Hom X.X Y.X}
variable {action : DmStackGroupAction (G := G) X.X X.toBase}
variable {actY : DmStackGroupAction (G := G) Y.X Y.toBase}
variable {m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f action actY}
variable {hX : IsDeligneMumford X.X} {hY : IsAlgebraicStack Y.X}
variable {hGX : IsDeligneMumford (groupSchemeActionProduct G X).X}
variable {hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X} {hFlat : Flat G.hom}
variable (pot : EquivariantPerfectObstructionTheory m hX hY hGX hGY hFlat)
variable (B : RelativeDmCotangentPresentation m.onProduct)

/-- For a nonpositive marked source, the descended arrow over a smooth
surjective torus torsor also satisfies both obstruction-theory conditions. -/
theorem equivariantObstructionArrowTorsorDescent_lowDegree
    {P Z : StackOver (Spec (CommRingCat.of k))} (q : StackOver.Hom P Z)
    (p : StackInGroupoids.Hom P.X X.X) (hP : IsDeligneMumford P.X) (hZ : IsDeligneMumford Z.X)
    (O : DmTorsorActionOverlap q.left p action)
    {U W : StackInGroupoids.{u}} (hU : IsAlgebraicStack U) (hW : IsAlgebraicStack W)
    (zMap : StackInGroupoids.Hom Z.X W) (g : StackInGroupoids.Hom P.X U)
    (baseStage : StackInGroupoids.Hom U W) (baseOriginal : StackInGroupoids.Hom U Y.X)
    (stageCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := P.X.toSchPseudofunctor) (G := W.toSchPseudofunctor)) (q.left.vcomp zMap) (g.vcomp baseStage))
    (originalCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := P.X.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor)) (p.vcomp f) (g.vcomp baseOriginal))
    (A : RelativeDmCotangentPresentation zMap) (C : RelativeDmCotangentPresentation g)
    (hs : SmoothSurjectiveDMStackHom hP hZ q.left)
    {E : DerivedCategory (DifferentialStackModules Z.X)}
    (hLE : E.IsLE 0)
    (jE : (dmStackDerivedPullback q.left hZ hP).obj E ≅ (dmStackDerivedPullback p hX hP).obj pot.E)
    (hE : DmEquivariantTorsorObjectMarking q.left p action O hX hP hZ hGX
      pot.linearization.hTriple jE pot.sourceDescent) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let pt := Over.mk (𝟙 S)
    let BT := quotientStackOver T.X pt
    ∀ (z : StackOver.Hom Z BT) (e : StackOver.Hom (schemeOverStack pt) BT)
      (v : StackOver.Hom P (schemeOverStack pt)),
      IsTwoCartesian q.left v.left z.left e.left →
      let κZ := (RelativeDmCotangentDescent hZ hP hW hU zMap g q.left baseStage stageCell A C).val
      let κX := (RelativeDmCotangentDescent hX hP hY hU f g p baseOriginal originalCell
        pot.underlying.presentation C).val
      ∀ [IsIso κZ] [IsIso κX],
        let jK := asIso κZ ≪≫ (asIso κX).symm
        DmEquivariantTorsorObjectMarking q.left p action O hX hP hZ hGX
          pot.linearization.hTriple jK
          (dmCotangentActionDescent m hX hY hGX hGY pot.underlying.presentation B hFlat
            pot.linearization.hTriple) →
        ∃ ψ : E ⟶ A.cotangentObject hZ hW,
          (dmStackDerivedPullback q.left hZ hP).map ψ ≫ κZ =
            jE.hom ≫ (dmStackDerivedPullback p hX hP).map pot.underlying.morphism ≫ κX ∧
          IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules Z.X) 0).map ψ) ∧
          Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules Z.X) (-1)).map ψ) := by
  intro S T pt BT z e v cart κZ κX iZ iX jK hκ
  have hK := (isDmSmallQcoh_iff hZ (A.cotangentObject hZ hW)).mpr
    (relativeDmCotangent_cohomology_isQuasicoherent A hZ hW)
  obtain ⟨ψ, hψ, _⟩ := equivariantObstructionArrowTorsorDescent r pot B q p hP hZ O hU hW
    zMap g baseStage baseOriginal stageCell originalCell A C hK jE hE z e v cart hκ
  change (dmStackDerivedPullback q.left hZ hP).map ψ ≫ κZ =
    jE.hom ≫ (dmStackDerivedPullback p hX hP).map pot.underlying.morphism ≫ κX at hψ
  refine ⟨ψ, hψ, smoothSurjective_reflects_lowDegree q.left hZ hP
    hs ψ hLE
    (relativeDmCotangent_isLE A hZ hW) ?_ ?_⟩
  all_goals
    have h := dmStackDerivedPullback_homology_iso_epi p hX hP pot.underlying.morphism
      (by
        have : pot.underlying.resolution.IsStrictlyLE 0 := pot.underlying.boundedAbove
        have : pot.underlying.resolution.IsLE 0 := inferInstance
        infer_instance)
      (relativeDmCotangent_isLE pot.underlying.presentation hX hY)
      pot.underlying.isoH0 pot.underlying.epiHMinus1
    obtain ⟨h₀, h₁⟩ := h
    have heq : (dmStackDerivedPullback q.left hZ hP).map ψ =
        (jE.hom ≫ (dmStackDerivedPullback p hX hP).map pot.underlying.morphism ≫ κX) ≫
          inv κZ := by
      rw [← hψ, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [heq, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  · let H := DerivedCategory.homologyFunctor (DifferentialStackModules P.X) 0
    exact @IsIso.comp_isIso _ _ _ _ _ _ _
      (@IsIso.comp_isIso _ _ _ _ _ _ _ (H.mapIso jE).isIso_hom
        (@IsIso.comp_isIso _ _ _ _ _ _ _ h₀ (H.mapIso (asIso κX)).isIso_hom))
      (H.mapIso (asIso κZ).symm).isIso_hom
  · let H := DerivedCategory.homologyFunctor (DifferentialStackModules P.X) (-1)
    exact epi_comp' (epi_comp' (IsIso.epi_of_iso (H.mapIso jE).hom)
      (epi_comp' h₁ (IsIso.epi_of_iso (H.mapIso (asIso κX)).hom)))
      (IsIso.epi_of_iso (H.mapIso (asIso κZ).symm).hom)

end HodgeAtoms
