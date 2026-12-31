module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.discreteCat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_comm
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_slice
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_action

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Equivariant maps of schemes to a fixed scheme `V` give equivariant maps of the actions on
their points, and the underlying maps of the latter are the given maps of schemes, once the
stacks of points are identified with the schemes. The identification for `V` can be chosen once
for all maps. -/
theorem exists_schemeAction_target {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {V : Over S} [ModObj G.X V] (Y : FppfSliceStack S)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (hY : Y.val = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V))
    (hB : B.action = (schemeActionPoints G V ⋙ discreteCat.{u, u + 1}).toPseudofunctor') :
    ∃ q : StackInGroupoids.Hom (schemeStack V.left)
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, q.IsFiberwiseEquiv ∧
      ∀ {U : Over S} [ModObj G.X U] (i : U ⟶ V) [IsModHom G.X i] (X : FppfSliceStack S)
        (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
        (_ : X.val = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U))
        (hA : A.action = (schemeActionPoints G U ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
        (f : A.action ⟶ B.action)
        (_ : f = eqToHom hA ≫ schemeActionMapStrongTrans G i ≫ eqToHom hB.symm),
        ∃ p : StackInGroupoids.Hom (schemeStack U.left)
            (StackOver.ofSlice X.val X.property.1 X.property.2).X, p.IsFiberwiseEquiv ∧
          Nonempty (@Iso ((schemeStack U.left).toSchPseudofunctor ⟶
              (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor)
            Pseudofunctor.StrongTrans.homCategory
            (p.vcomp (coherentActionUnderlyingMap G X A Y B f).left)
            ((schemeStackMap i.left).vcomp q)) := by
  obtain ⟨F', hF'⟩ := Y
  change F' = _ at hY
  subst hY
  refine ⟨_, ofAlgSpace_to_ofSlice_isFiberwiseEquiv V hF'.1 hF'.2, ?_⟩
  intro U _ i _ X A hX hA f hf
  have h := coherentActionUnderlyingMap_comm_square G i X _ A B hX rfl hA hB f hf
  obtain ⟨F, hF⟩ := X
  change F = _ at hX
  subst hX
  exact ⟨_, ofAlgSpace_to_ofSlice_isFiberwiseEquiv U hF.1 hF.2, h⟩

/-- An equivariant map of schemes gives an equivariant map of the actions on their points, and
the underlying map of the latter is the given map of schemes, once the stacks of points are
identified with the schemes. -/
theorem exists_schemeAction_map {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {U V : Over S} [ModObj G.X U] [ModObj G.X V] (i : U ⟶ V) [IsModHom G.X i]
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (hX : X.val = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U))
    (hY : Y.val = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V))
    (hA : A.action = (schemeActionPoints G U ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (hB : B.action = (schemeActionPoints G V ⋙ discreteCat.{u, u + 1}).toPseudofunctor') :
    ∃ (f : A.action ⟶ B.action)
      (p : StackInGroupoids.Hom (schemeStack U.left)
        (StackOver.ofSlice X.val X.property.1 X.property.2).X)
      (q : StackInGroupoids.Hom (schemeStack V.left)
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X),
      p.IsFiberwiseEquiv ∧ q.IsFiberwiseEquiv ∧
      Nonempty (@Iso ((schemeStack U.left).toSchPseudofunctor ⟶
          (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (p.vcomp (coherentActionUnderlyingMap G X A Y B f).left)
        ((schemeStackMap i.left).vcomp q)) := by
  obtain ⟨q, hq, h⟩ := exists_schemeAction_target G Y B hY hB
  obtain ⟨p, hp, hpq⟩ := h i X A hX hA _ rfl
  exact ⟨_, p, q, hp, hq, hpq⟩

/-- Restricting the action on the points of a scheme along a homomorphism of split tori gives
the action on points for the restricted action on the scheme. -/
theorem restrictGroup_schemeActionPoints {R : Type u} [Field R] {r s : ℕ}
    (ρ : TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin s)) ⟶
      TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r)))
    (V : Over (Spec (CommRingCat.of R)))
    [ModObj (TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r))).X V]
    [IsSeparated V.hom] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    {F : LocallyDiscrete (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r)))) F)
    (hA : A.action = (schemeActionPoints (TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r))) V ⋙
      discreteCat.{u, u + 1}).toPseudofunctor') :
    (A.restrictGroup (yonedaGrp.map ρ)).action =
      (@schemeActionPoints _ (TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin s))) V
        (Mod.scalarRestriction ρ.hom.hom V) ⋙ discreteCat.{u, u + 1}).toPseudofunctor' := by
  have hf : Flat (TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r))).X.hom := splitTorus_flat r
  have hf' : Flat (TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin s))).X.hom := splitTorus_flat s
  exact (congrArg (fun F => (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor.comp F) hA).trans
    ((schemeActionEquivariantChowStack_action_action _ V ρ).symm.trans
      (schemeActionEquivariantChowStack_action_eq_schemeActionPoints _ V ρ))

end HodgeAtoms.Stack
