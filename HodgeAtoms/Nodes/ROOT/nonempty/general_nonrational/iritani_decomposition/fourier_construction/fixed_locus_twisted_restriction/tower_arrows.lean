module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom_lift.api
public import Mathlib.Data.Fin.Tuple.Basic

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
variable {S : Scheme.{0}}
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Over the slice the matching projections, composed with fully faithful
arm inclusions, still give independent arrows to each of the factors. -/
theorem bigJFixed_tower_arrows {n : ℕ}
    (X C : FppfSliceStack S) (Y : Fin n → FppfSliceStack S)
    (B : Fin n → StackOver S) {F : StackOver S}
    (a : Fin n → StackOver.Hom (OnBase C) F)
    (b : ∀ i, StackOver.Hom (B i) F)
    (r : ∀ i, StackOver.Hom (B i) (OnBase (Y i)))
    (hd : ∀ V, IsDiscrete (F.X.toSchPseudofunctor.obj V)) :
    let D := bigJFixedOrderedMatching B a b
    ∀ (e : StackOver.Hom (OnBase X) D.1) (U : Over S),
    let V : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op U.left⟩
    (e.left.app V).toFunctor.FullyFaithful →
    (∀ i, ((r i).left.app V).toFunctor.FullyFaithful) →
    let p := sliceMapOfStackOverHom (F := X) (H := C) (cmp e D.2.1)
    let q := fun i => sliceMapOfStackOverHom (F := X) (H := Y i)
      (cmp (cmp e (D.2.2 i)) (r i))
    let W := Fin.cons (α := fun _ : Fin (n+1) => FppfSliceStack S) C Y
    let L := Fin.cons (α := fun i => X.val ⟶ (W i).val) p q
    ∀ x y : X.val.obj ⟨op U⟩, Function.Bijective fun h : x ⟶ y =>
      fun i => ((L i).app ⟨op U⟩).toFunctor.map h := by
  intro D e U V he hr p q W L x y
  let I := inclFibre (F := X.val) U.left U.hom
  let J := fun A : FppfSliceStack S => inclFibre (F := A.val) U.left U.hom
  let E := (e.left.app V).toFunctor
  let P := (D.2.1.left.app V).toFunctor
  let Q := fun i => ((D.2.2 i).left.app V).toFunctor
  let l := fun i => ((L i).app ⟨op U⟩).toFunctor
  let T := fun i => (l i).obj x ⟶ (l i).obj y
  apply (Function.Bijective.of_comp_iff' (Fin.consEquiv T).symm.bijective _).mp
  have bi (A : FppfSliceStack S) (s t : A.val.obj ⟨op U⟩) :
      Function.Bijective ((J A).map (X := s) (Y := t)) :=
    ⟨(J A).map_injective,(J A).map_surjective⟩
  have pi := Function.Bijective.piMap (fun i : Fin n =>
    bi (Y i) ((l i.succ).obj x) ((l i.succ).obj y))
  have bb := (bi C ((l 0).obj x) ((l 0).obj y)).prodMap pi
  apply (Function.Bijective.of_comp_iff' bb _).mp
  change Function.Bijective fun h : x ⟶ y =>
    (((p.app ⟨op U⟩).toFunctor ⋙ J C).map h, fun i => (((q i).app ⟨op U⟩).toFunctor ⋙ J (Y i)).map h)
  have eq (A : FppfSliceStack S) (f : StackOver.Hom (OnBase X) (OnBase A)) :
      ((sliceMapOfStackOverHom (F := X) (H := A) f).app ⟨op U⟩).toFunctor ⋙ J A =
        I ⋙ (f.left.app V).toFunctor := by
    rw [← sliceMapExtension_app (F := X) (H := A) f U.left]
    exact (sliceMap_inclFibre_eq _ U.left U.hom).symm
  have aux (p' : X.val.obj ⟨op U⟩ ⥤ (OnBase C).X.toSchPseudofunctor.obj V)
      (q' : ∀ i : Fin n, X.val.obj ⟨op U⟩ ⥤ (OnBase (Y i)).X.toSchPseudofunctor.obj V)
      (ep : p' = I ⋙ (Over.Hom.left (cmp e D.2.1) |>.app V).toFunctor)
      (eq' : q' = fun i => I ⋙ (Over.Hom.left (cmp (cmp e (D.2.2 i)) (r i)) |>.app V).toFunctor) :
      Function.Bijective fun h : x ⟶ y => (p'.map h, fun i => (q' i).map h) := by
    subst p' q'
    have bI : Function.Bijective (I.map (X := x) (Y := y)) := ⟨I.map_injective,I.map_surjective⟩
    let z := E.obj (I.obj x)
    let w := E.obj (I.obj y)
    have bd := (bigJFixed_node_product B a b hd V).2.2 z w
    have br := Function.Bijective.piMap (fun i => (hr i).map_bijective ((Q i).obj z) ((Q i).obj w))
    have id : Function.Bijective (fun h : P.obj z ⟶ P.obj w => h) := Function.bijective_id
    exact (id.prodMap br).comp (bd.comp ((he.map_bijective _ _).comp bI))
  exact aux _ _ (eq C (cmp e D.2.1)) (funext fun i => eq (Y i) (cmp (cmp e (D.2.2 i)) (r i)))
end HodgeAtoms
