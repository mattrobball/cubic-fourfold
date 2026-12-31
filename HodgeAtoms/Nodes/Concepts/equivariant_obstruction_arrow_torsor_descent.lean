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

@[expose] public noncomputable section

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

/-- Descent of the stored equivariant obstruction arrow, using the actual two
cotangent maps on the common cover to specify its target identification. -/
@[blueprint "equivariant_obstruction_arrow_torsor_descent"]
theorem equivariantObstructionArrowTorsorDescent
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
    (hK : IsDmSmallQcoh hZ (A.cotangentObject hZ hW))
    {E : DerivedCategory (DifferentialStackModules Z.X)}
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
        ∃! ψ : E ⟶ A.cotangentObject hZ hW,
          (dmStackDerivedPullback q.left hZ hP).map ψ ≫ κZ =
            jE.hom ≫ (dmStackDerivedPullback p hX hP).map pot.underlying.morphism ≫ κX := by
  intro S T pt BT z e v cart κZ κX iZ iX jK hκ
  let L := dmStackDerivedPullback q.left hZ hP
  let w := jE.hom ≫ (dmStackDerivedPullback p hX hP).map pot.underlying.morphism ≫ jK.inv
  have hw : DmKernelPairArrowEquation q.left hP hZ w :=
    equivariantObstructionArrowKernelPair pot B q.left p hP hZ O jE jK hE hκ
  obtain ⟨hinj, himage⟩ := torusTorsorDerivedHomDescent r q hP hZ E _ hK z e v cart
  obtain ⟨ψ, hψ⟩ := (himage w).2 hw
  have hwκ : w ≫ κZ =
      jE.hom ≫ (dmStackDerivedPullback p hX hP).map pot.underlying.morphism ≫ κX := by
    simp [w, jK, Category.assoc]
  refine ⟨ψ, ?_, ?_⟩
  · exact (congrArg (fun u => u ≫ κZ) hψ).trans hwκ
  · intro χ hχ
    apply hinj
    apply (cancel_mono κZ).1
    exact hχ.trans ((congrArg (fun u => u ≫ κZ) hψ).trans hwκ).symm

end HodgeAtoms
