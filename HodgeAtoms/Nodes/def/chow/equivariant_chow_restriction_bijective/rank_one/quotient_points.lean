module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.discreteCat
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.equiv_points
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.scheme_action
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.quotient_points
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.identity.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Isomorphic maps of stacks agree on points. -/
theorem stackPointsMap_eq_of_nonempty_iso {X Y : StackInGroupoids.{u}}
    {f g : StackInGroupoids.Hom X Y}
    (e : Nonempty (@Iso (X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory f g)) :
    stackPointsMap f = stackPointsMap g := by
  obtain ⟨e⟩ := e
  have h := stackPointsMap_comp_of_iso (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) f g
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f ≪≫ e)
  rwa [stackPointsMap_id, Function.comp_id] at h

/-- The points of the quotient of a scheme `V` by a smooth affine group are the images of the
points of `V`, and for an equivariant map `i : U ⟶ V` the images of the points of `i` come from the
quotient of `U`. -/
theorem exists_schemeQuotient_points {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] [Smooth G.X.hom]
    [QuasiCompact G.X.hom] {V : Over S} [ModObj G.X V] (Y : FppfSliceStack S)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (hY : Y.val = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V))
    (hB : B.action = (schemeActionPoints G V ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (hYD : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    ∃ t : V.left → dmFiniteTypeProperStacks.points (stackActionQuotient G Y B).X,
      Function.Surjective t ∧
      ∀ {U : Over S} [ModObj G.X U] (i : U ⟶ V) [IsModHom G.X i] (X : FppfSliceStack S)
        (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
        (_ : X.val = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U))
        (hA : A.action = (schemeActionPoints G U ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
        (_ : IsDeligneMumford (StackOver.ofSlice X.val X.property.1 X.property.2).X)
        (f : A.action ⟶ B.action)
        (_ : f = eqToHom hA ≫ schemeActionMapStrongTrans G i ≫ eqToHom hB.symm),
        ∀ x ∈ Set.range i.left,
          t x ∈ Set.range (stackPointsMap (stackActionQuotientMap G X Y A B f).left) := by
  obtain ⟨t, ht⟩ := exists_quotient_points_map G Y B
  obtain ⟨q, hq, H⟩ := exists_schemeAction_target G Y B hY hB
  let o := StackPoints.ofScheme
    (Pseudofunctor.StrongTrans.id (schemeStack V.left).toSchPseudofunctor)
  refine ⟨fun x => t (stackPointsMap q (o x)), ?_, ?_⟩
  · intro c
    obtain ⟨m, hm, hmt⟩ := ht Y B hYD (𝟙 B.action)
    obtain ⟨y, hy⟩ := hm c
    obtain ⟨z, hz⟩ := (stackPointsMap_bijective_of_isFiberwiseEquiv q hq).2
      (stackPointsMap (coherentActionUnderlyingMap G Y B Y B (𝟙 B.action)).left y)
    obtain ⟨x, hx⟩ := (isHomeomorph_stackPointsOfScheme_id V.left).surjective z
    refine ⟨x, ?_⟩
    have h1 := hmt y
    rw [hy, stackPointsMap_eq_of_nonempty_iso (stackActionQuotientMap_id_iso G Y B)] at h1
    have h2 : stackPointsMap (Pseudofunctor.StrongTrans.id
        (stackActionQuotient G Y B).X.toSchPseudofunctor) c = c :=
      congrFun (stackPointsMap_id _) c
    exact (congrArg t ((congrArg (stackPointsMap q) hx).trans hz)).trans (h1.symm.trans h2)
  · intro U _ i _ X A hX hA hXD f hf x hx
    obtain ⟨m, -, hmt⟩ := ht X A hXD f
    obtain ⟨p, -, hp⟩ := H i X A hX hA f hf
    have hx' : o x ∈ Set.range (stackPointsMap (schemeStackMap i.left)) := by
      rw [range_stackPointsMap_schemeStackMap]
      exact ⟨x, hx, rfl⟩
    obtain ⟨w, hw⟩ := hx'
    refine ⟨m (stackPointsMap p w), ?_⟩
    have h1 := (stackPointsMap_vcomp_apply p _ w).symm.trans
      ((congrFun (stackPointsMap_eq_of_nonempty_iso hp) w).trans
        ((stackPointsMap_vcomp_apply (schemeStackMap i.left) q w).trans
          (congrArg (stackPointsMap q) hw)))
    exact (hmt _).trans (congrArg t h1)

end HodgeAtoms.Stack
