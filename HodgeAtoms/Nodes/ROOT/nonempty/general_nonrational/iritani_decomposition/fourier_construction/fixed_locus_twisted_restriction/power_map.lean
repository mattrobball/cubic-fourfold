module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.def.stack_layer.strong_trans_to_of_presheaf
import HodgeAtoms.Nodes.def.stack_layer.space_rep_comparison_mono

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
variable {S : Scheme.{0}}
set_option quotPrecheck false in
local notation "valAt(" f "," V "," z ")" => (((Over.Hom.left f).app V).toFunctor.obj z).down.as

/-- Coordinates detect equality at every test object, including the empty power
because both morphisms preserve the structure map. -/
theorem bigJFixed_power_ext (F : Over S) (X : StackOver S) (n : ℕ)
    (A B : StackOver.Hom X (schemeOverStack (schemePower F n)))
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : X.X.toSchPseudofunctor.obj V)
    (h : ∀ i, valAt(A,V,z) ≫ WidePullback.π (fun _ : Fin n => F.hom) i =
      valAt(B,V,z) ≫ WidePullback.π (fun _ : Fin n => F.hom) i) :
    valAt(A,V,z) = valAt(B,V,z) := by
  apply WidePullback.hom_ext (arrows := fun _ : Fin n => F.hom)
  · exact h
  · exact (StackOver.Hom.str_app A V.as.unop z).trans
      (StackOver.Hom.str_app B V.as.unop z).symm

/-- A tuple of stack evaluations defines a simultaneous evaluation to the scheme power. -/
theorem bigJFixed_power_map (F : Over S) (X : StackOver S) (n : ℕ)
    (a : Fin n → StackOver.Hom X (schemeOverStack F)) :
    ∃ A : StackOver.Hom X (schemeOverStack (schemePower F n)),
      ∀ V z i, valAt(A,V,z) ≫ WidePullback.π (fun _ : Fin n => F.hom) i =
        valAt(a i,V,z) := by
  let M := X.X.toSchPseudofunctor
  let p := fun _ : Fin n => F.hom
  let g := fun (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : M.obj V) =>
    WidePullback.lift (arrows := p) (X.str z) (fun i => valAt(a i,V,z))
      (fun i => StackOver.Hom.str_app (a i) V.as.unop z)
  have hp : ∀ V (z : M.obj V) i, g V z ≫ WidePullback.π p i = valAt(a i,V,z) := by
    intro V z i
    exact WidePullback.lift_π p (X.str z) (fun j => valAt(a j,V,z))
      (fun j => StackOver.Hom.str_app (a j) V.as.unop z) i
  have hs : ∀ V (z : M.obj V), g V z ≫ WidePullback.base p = X.str z := by
    intro V z
    exact WidePullback.lift_base p (X.str z) (fun j => valAt(a j,V,z))
      (fun j => StackOver.Hom.str_app (a j) V.as.unop z)
  have hm : ∀ V (x y : M.obj V), (x ⟶ y) → g V x = g V y := by
    intro V x y e
    apply WidePullback.hom_ext
    · intro i
      rw [hp, hp]
      exact congrArg (pt (yoneda.obj F.left)) (eq_of_hom_schemeFibre
        (((a i).left.app V).toFunctor.map e))
    · rw [hs, hs]
      exact congrArg (pt (yoneda.obj S)) (eq_of_hom_schemeFibre
        ((X.toBase.app V).toFunctor.map e))
  have hn : ∀ {V W} (f : V ⟶ W) (x : M.obj V),
      g W ((M.map f).toFunctor.obj x) = f.as.unop ≫ g V x := by
    intro V W f x
    apply WidePullback.hom_ext
    · intro i
      rw [Category.assoc, hp, hp]
      exact congrArg (pt (yoneda.obj F.left)) (eq_of_hom_schemeFibre
        (((a i).left.naturality f).hom.toNatTrans.app x))
    · rw [Category.assoc, hs, hs]
      exact congrArg (pt (yoneda.obj S)) (eq_of_hom_schemeFibre
        ((X.toBase.naturality f).hom.toNatTrans.app x))
  let t := strongTransToOfPresheaf.{1} (M := M) (P := yoneda.obj (schemePower F n).left) g hm hn
  have ht : ∀ V (z : M.obj V), ((t.app V).toFunctor.obj z).down.as = g V z :=
    strongTransToOfPresheaf_obj (M := M) (P := yoneda.obj (schemePower F n).left) g hm hn
  have hb : ∀ T (z : M.obj ⟨Opposite.op T⟩),
      (schemeOverStack (schemePower F n)).str ((t.app _).toFunctor.obj z) = X.str z := by
    intro T z
    change ((t.app _).toFunctor.obj z).down.as ≫ WidePullback.base p = _
    rw [ht]
    exact WidePullback.lift_base _ _ _ _
  refine ⟨StackOver.Hom.mk' t hb, fun V z i => ?_⟩
  change ((t.app V).toFunctor.obj z).down.as ≫ WidePullback.π p i = _
  exact (congrArg (fun l : V.as.unop ⟶ (schemePower F n).left => l ≫ WidePullback.π p i) (ht V z)).trans (hp V z i)
end HodgeAtoms
