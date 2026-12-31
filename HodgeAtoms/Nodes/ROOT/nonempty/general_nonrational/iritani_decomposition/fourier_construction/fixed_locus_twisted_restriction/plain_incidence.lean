module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.binary_projection.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeAtoms.Stack Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

variable {S : Scheme.{u}}
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "Hom" => StackOver.Hom
set_option quotPrecheck false in
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
set_option quotPrecheck false in
local notation "fib(" A "," V ")" => (StackOver.X A).toSchPseudofunctor.obj V
set_option backward.isDefEq.respectTransparency false

/-- The cut of the canonical product by the diagonal of `Y` is equivalent to
the locus where the two evaluations to `Y` agree. -/
theorem bigJFixed_plain_incidence {Y : Over S} {X C Z : StackOver S}
    (c : Hom C (schemeOverStack Y)) (β : Hom X (schemeOverStack Y))
    (u : Hom (schemeOverStack Y) Z)
    (hz : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, IsDiscrete (fib(Z,V))) :
    let B := Over.mk (pullback.fst Y.hom Y.hom ≫ Y.hom)
    ∀ (j : Hom (schemeOverStack Y) (schemeOverStack B))
      (_ : j.left = schemeStackMap (pullback.diagonal Y.hom)),
    let P := StackOver.twoFibreProduct (cmp β u) (cmp c u)
    let x := StackOver.twoFibreProductFst (cmp β u) (cmp c u)
    let y := StackOver.twoFibreProductSnd (cmp β u) (cmp c u)
    ∀ (g : Hom P (schemeOverStack B)),
      (∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : fib(P,V)),
        (pt(g,V).obj z).down.as ≫ pullback.fst Y.hom Y.hom =
          (pt(β,V).obj (pt(x,V).obj z)).down.as) →
      (∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : fib(P,V)),
        (pt(g,V).obj z).down.as ≫ pullback.snd Y.hom Y.hom =
          (pt(c,V).obj (pt(y,V).obj z)).down.as) →
      let Q := StackOver.twoFibreProduct g j
      let π := StackOver.twoFibreProductFst g j
      let M := StackOver.twoFibreProduct c β
      ∃ L : Hom Q M, L.left.IsFiberwiseEquiv ∧
        Nonempty ((L.left ≫ (StackOver.twoFibreProductFst c β).left :
          Q.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor) ≅ π.left ≫ y.left) ∧
        Nonempty ((L.left ≫ (StackOver.twoFibreProductSnd c β).left :
          Q.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ π.left ≫ x.left) := by
  intro B j hj P x y g h₁ h₂ Q π M
  have disc (D : Over S) (V : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      IsDiscrete (fib(schemeOverStack D,V)) := by
    change IsDiscrete ((schemeOverStack D).toOver.left.toSchPseudofunctor.obj V)
    unfold schemeOverStack
    rw [StackOver.ofAlgSpace_toOver_left]
    exact Pseudofunctor.isDiscrete_ofPresheaf_obj.{u+1} (yoneda.obj D.left) V
  have act (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : fib(schemeOverStack Y,V)) :
      (pt(j,V).obj z).down.as = z.down.as ≫ pullback.diagonal Y.hom := by
    rw [hj,schemeStackMap_def]
    rfl
  refine bigJFixed_binary_projection c β u j hz (disc B) (disc Y) ?_ g ?_
  · intro V z w h
    have eq := congrArg (fun t : fib(schemeOverStack B,V) => t.down.as) h
    dsimp only at eq
    rw [act,act] at eq
    apply ULift.ext
    apply Discrete.ext
    simpa only [Category.assoc,pullback.diagonal_fst,Category.comp_id] using
      congrArg (· ≫ pullback.fst Y.hom Y.hom) eq
  · intro V z
    constructor
    · rintro ⟨w,hw⟩
      apply ULift.ext
      apply Discrete.ext
      rw [← h₁,← h₂,← hw,act,Category.assoc,Category.assoc,
        pullback.diagonal_fst,pullback.diagonal_snd]
    · intro h
      refine ⟨pt(β,V).obj (pt(x,V).obj z), ?_⟩
      apply ULift.ext
      apply Discrete.ext
      rw [act]
      apply pullback.hom_ext
      · rw [Category.assoc,pullback.diagonal_fst,h₁]
        exact Category.comp_id _
      · rw [Category.assoc,pullback.diagonal_snd,h₂,h]
        exact Category.comp_id _

end HodgeAtoms.Stack
