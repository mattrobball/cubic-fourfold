module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.is_normal_dm_stack
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import Mathlib.AlgebraicGeometry.FunctionField

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- If the map induced by a scheme automorphism sends the scheme generic point to ξ,
every point of the function-field spectrum also represents ξ. -/
@[blueprint "normalSchemeStack_genericPointData_fieldPoint"]
theorem normalSchemeStack_genericPointData_fieldPoint {B : Scheme.{u}}
    (S : Scheme.{u}) [S.Over B] [IsIntegral S]
    (p : StackInGroupoids.Hom (schemeStack S)
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ B)))).X)
    {e : S ⟶ S} [IsIso e]
    (hp : p = schemeStackMap e)
    (ξ : StackPoints
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ B)))).X)
    (hξS : StackPoints.ofScheme p (genericPoint S) = ξ) :
    ∀ z : Spec S.functionField,
      StackPoints.ofObj
        ((p.app (.mk (op (Spec S.functionField)))).toFunctor.obj
          (show (schemeStack S).toSchPseudofunctor.obj (.mk (op (Spec S.functionField))) from
            ⟨⟨S.fromSpecStalk (genericPoint S)⟩⟩)) z = ξ := by
  subst hp hξS
  intro z
  let f : Spec S.functionField ⟶ S := S.fromSpecStalk (genericPoint S)
  have hfz : f z = genericPoint S := by
    have hz : z = IsLocalRing.closedPoint (S.presheaf.stalk (genericPoint S)) := by
      have : z.asIdeal.IsPrime := z.isPrime
      have : (IsLocalRing.closedPoint S.functionField).asIdeal.IsPrime := PrimeSpectrum.isPrime _
      apply PrimeSpectrum.ext
      exact (Ideal.eq_bot_of_prime z.asIdeal).trans
        (Ideal.eq_bot_of_prime (IsLocalRing.closedPoint S.functionField).asIdeal).symm
    rw [hz]
    exact S.fromSpecStalk_closedPoint
  apply Quot.sound
  let L : Scheme.{u} := Spec ((Spec S.functionField).residueField z)
  have hL : IsSpecOfField L :=
    ⟨(Spec S.functionField).residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩
  let j : L ⟶ Spec (S.residueField (genericPoint S)) :=
    Spec.map (f.residueFieldMap z) ≫
      eqToHom (congrArg (fun x => Spec (S.residueField x)) hfz)
  refine ⟨L, hL, 𝟙 L, j, ⟨?_⟩⟩
  have hcomm : j ≫ S.fromSpecResidueField (genericPoint S) =
      (Spec S.functionField).fromSpecResidueField z ≫ f := by
    have hcomp : Spec.map (f.residueFieldMap z) ≫ S.fromSpecResidueField (f z) =
        (Spec S.functionField).fromSpecResidueField z ≫ f :=
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f z
    have htr : ∀ {a b : S} (h : a = b),
        eqToHom (congrArg (fun x => Spec (S.residueField x)) h) ≫
          S.fromSpecResidueField b = S.fromSpecResidueField a := by
      rintro a _ rfl
      simp
    rw [Category.assoc, htr hfz, hcomp]
  have heq : pt (yoneda.obj S)
      (((schemeStack S).toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.obj
        (((schemeStack S).toSchPseudofunctor.map
          ((Spec S.functionField).fromSpecResidueField z).op.toLoc).toFunctor.obj
          (((schemeStackMap e).app (.mk (op (Spec S.functionField)))).toFunctor.obj ⟨⟨f⟩⟩))) =
      pt (yoneda.obj S)
        (((schemeStack S).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
          (((schemeStack S).toSchPseudofunctor.map
            (S.fromSpecResidueField (genericPoint S)).op.toLoc).toFunctor.obj
            (((schemeStackMap e).app (.mk (op S))).toFunctor.obj ⟨⟨𝟙 S⟩⟩))) := by
    change 𝟙 L ≫ (Spec S.functionField).fromSpecResidueField z ≫ (f ≫ e) =
      j ≫ S.fromSpecResidueField (genericPoint S) ≫ (𝟙 S ≫ e)
    simpa [Category.assoc] using congrArg (· ≫ e) hcomm.symm
  have hsub : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj S)).obj (.mk (op L))}
      (u v : M ⟶ N), u = v := fun u v => Subsingleton.elim u v
  exact ⟨homOfEq (yoneda.obj S) heq, homOfEq (yoneda.obj S) heq.symm, hsub _ _, hsub _ _⟩

end HodgeAtoms.Stack
