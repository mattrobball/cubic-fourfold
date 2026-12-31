module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordering_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slot_permutation
import StacksFrontier.AlgebraicGeometry.GroupScheme.Examples.Constant
import StacksFrontier.AlgebraicGeometry.FiniteEtaleColimits.SplitLocal

import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_stack_glue_objects
import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import TauCeti.AlgebraicGeometry.Limits.Coproduct
public section
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u

/-- Realizing the constant orders over the original chart suffices for
all locally constant orders, by stack descent over a disjoint union. -/
theorem bigJFixed_slot_glue {B Z : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom B Z) {U X : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) Z)
    {m : ℕ} (s : Fin m → (U ⟶ X))
    {I : Type} [Fintype I] [Nonempty I] (ρ : I ↪ Equiv.Perm (Fin m)) :
    let C := fun b : Scheme.{u}ᵒᵖ =>
      CategoricalPullback (q.app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor
    let base : ∀ b, C b → (b.unop ⟶ U) := fun (b : Scheme.{u}ᵒᵖ) (x : C b) =>
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b x.snd
    ∀ (t : ∀ b, C b → Fin m → (b.unop ⟶ X)),
    (∀ a, ∃ x, base (op U) x = 𝟙 U ∧ ∀ z i, t (op U) x i z = s (ρ a i) z) →
    (∀ b (x y : C b), Nonempty (x ⟶ y) → ∀ (z : b.unop) i, t b x i z = t b y i z) →
    (∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (x : C b) (z : b'.unop) i,
      t b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q p v).obj x) i z =
        t b x i (v.unop z)) →
    (∀ b (g : b.unop ⟶ U) (σ : LocallyConstant b.unop I),
      ∃ x, base b x = g ∧ ∀ (z : b.unop) i, t b x i z = s (ρ (σ z) i) (g z)) := by
  intro C base t const inv res b g σ
  choose x hx tx using const
  let F := fun _ : I => U
  let A := ∐ F
  let d : A ⟶ U := Sigma.desc fun _ : I => 𝟙 U
  let : NeZero (Fintype.card I) := ⟨Fintype.card_pos.ne'⟩
  let : Group I := ((Fintype.equivFin I).trans Multiplicative.ofAdd).group
  let j : A ⟶ Stacks.AlgebraicGeometry.constantSchemeOverIntegers I :=
    Sigma.desc fun i => terminal.from U ≫ Sigma.ι (fun _ : I => ⊤_ Scheme.{u}) i
  have pb : IsPullback d j (terminal.from U) (Sigma.desc fun _ : I => 𝟙 (⊤_ Scheme.{u})) :=
    Stacks.Etale.isPullback_sigmaDesc_id (terminal.from U)
  obtain ⟨y,hy⟩ := coproduct_glueObjects_of_stack (StackInGroupoids.twoFiberProduct q p) F x
  let r (a) : C (op U) :=
    (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q p (Sigma.ι F a).op).obj y
  have ar (a) : Nonempty (r a ⟶ x a) := ⟨(hy a).some.hom⟩
  have by' : base (op A) y = d := by
    apply Sigma.hom_ext
    intro a
    have he : base (op U) (r a) = base (op U) (x a) :=
      Pseudofunctor.ofPresheaf.eq_of_hom (ar a).some.snd
    rw [hx] at he
    exact he.trans (Sigma.ι_comp_desc (fun _ : I => 𝟙 U) a).symm
  let v := pb.lift g (Stacks.AlgebraicGeometry.ofIndexMap.{u,0} I σ) (Subsingleton.elim _ _)
  have vd : v ≫ d = g := pb.lift_fst _ _ _
  have vj : v ≫ j = Stacks.AlgebraicGeometry.ofIndexMap I σ := pb.lift_snd _ _ _
  refine ⟨(TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q p v.op).obj y, ?_, ?_⟩
  · change v ≫ base (op A) y = g
    rw [by',vd]
  intro z i
  obtain ⟨a,w,hw⟩ := sigmaι_jointly_surjective F (v z)
  have eq : σ z = a := by
    rw [← Stacks.AlgebraicGeometry.indexMap_ofIndexMap I σ,← vj]
    apply (Stacks.AlgebraicGeometry.indexMap_eq_iff_mem_range _ _ _ _).mpr
    refine ⟨terminal.from U w, ?_⟩
    rw [Scheme.Hom.comp_apply,← hw,← Scheme.Hom.comp_apply (Sigma.ι F a) j]
    unfold j
    rw [Sigma.ι_comp_desc]
    rfl
  have we : g z = w := by
    rw [← vd,Scheme.Hom.comp_apply,← hw,← Scheme.Hom.comp_apply]
    simp [d,F]
  refine (res v.op y z i).trans ?_
  rw [eq,we]
  change t (op A) y i (v z) = _
  rw [← hw]
  exact (res (Sigma.ι F a).op y w i).symm.trans
    ((inv _ _ _ (ar a) w i).trans (tx a w i))
end HodgeAtoms
