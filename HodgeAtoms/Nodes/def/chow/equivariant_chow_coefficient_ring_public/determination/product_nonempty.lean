module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stack_lift
import Mathlib.AlgebraicGeometry.PullbackCarrier

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k]

local notation "S" => Spec (CommRingCat.of k)

/-- A product over a stack equivalent to the base field has a geometric point
if both factors admit objects on nonempty schemes. -/
theorem geometricPoint_nonempty_of_product_over_field {X Y W P : StackOver (Spec (CommRingCat.of k))}
    (p : StackOver.Hom W X) (q : StackOver.Hom W Y)
    (f : StackOver.Hom X P) (g : StackOver.Hom Y P)
    (hs : IsTwoCartesian p.left q.left f.left g.left)
    (e : StackOver.Hom ⟨schemeStack S, schemeStackMap (𝟙 S)⟩ P)
    (he : e.left.IsFiberwiseEquiv)
    {A B : Scheme.{u}} (a : A) (b : B)
    (x : X.X.toSchPseudofunctor.obj ⟨op A⟩) (y : Y.X.toSchPseudofunctor.obj ⟨op B⟩) :
    Nonempty (GeometricPoint W.X) := by
  classical
  obtain ⟨z, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := X.str x) (g := Y.str y)
    a b (Subsingleton.elim _ _)
  let R := pullback (X.str x) (Y.str y)
  let T := Spec (R.residueField z)
  let t : T ⟶ R := R.fromSpecResidueField z
  let i := t ≫ pullback.fst (X.str x) (Y.str y)
  let j := t ≫ pullback.snd (X.str x) (Y.str y)
  let u := (X.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj x
  let v := (Y.X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj y
  have huv : X.str u = Y.str v := by
    have hx : X.str u = i ≫ X.str x :=
      hom_eq (yoneda.obj S) ((Cat.Hom.toNatIso (X.toBase.naturality i.op.toLoc)).hom.app x)
    have hy : Y.str v = j ≫ Y.str y :=
      hom_eq (yoneda.obj S) ((Cat.Hom.toNatIso (Y.toBase.naturality j.op.toLoc)).hom.app y)
    rw [hx, hy]
    unfold i j
    rw [Category.assoc, pullback.condition, Category.assoc]
  let F := (e.left.app ⟨op T⟩).toFunctor
  have : F.IsEquivalence := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp he T
  have lift (c : P.X.toSchPseudofunctor.obj ⟨op T⟩) :
      Nonempty (F.obj ⟨⟨P.str c⟩⟩ ≅ c) := by
    let w := F.objPreimage c
    let h : F.obj w ≅ c := F.objObjPreimageIso c
    have hw : w.down.as = P.str c := by
      have h₁ : P.str (F.obj w) = w.down.as ≫ 𝟙 S := e.str_app T w
      have h₂ : P.str (F.obj w) = P.str c :=
        hom_eq (yoneda.obj S) ((P.toBase.app ⟨op T⟩).toFunctor.map h.hom)
      exact (Category.comp_id _).symm.trans (h₁.symm.trans h₂)
    have hobj : (⟨⟨P.str c⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op T⟩) = w :=
      ULift.ext (Discrete.ext hw.symm)
    exact ⟨F.mapIso (eqToIso hobj) ≪≫ h⟩
  obtain ⟨hf⟩ := lift ((f.left.app ⟨op T⟩).toFunctor.obj u)
  obtain ⟨hg⟩ := lift ((g.left.app ⟨op T⟩).toFunctor.obj v)
  rw [f.str_app T u, huv] at hf
  rw [g.str_app T v] at hg
  obtain ⟨w, -⟩ := exists_lift_of_isTwoCartesian hs T u v (hf.symm ≪≫ hg)
  by_contra hn
  have hempty := stackPoints_isEmpty_of_not_nonempty_geometricPoint W.X hn
  exact hempty.false (Quot.mk _ ⟨T, IsSpecOfField.ofSpec (R.residueField z)
    (Field.toIsField _), w⟩ : StackPoints W.X)

end HodgeAtoms.Stack
