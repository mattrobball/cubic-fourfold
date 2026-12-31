module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_map
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Hom" => StackOver.Hom
set_option quotPrecheck false in
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
set_option quotPrecheck false in
local notation "fib(" A "," V ")" => (StackOver.X A).toSchPseudofunctor.obj V

/-- The ordered pair of two evaluations lies on the diagonal precisely
when their values on this object are equal. -/
theorem bigJFixed_pair_incidence {Y : Over S} {P : StackOver S}
    (c β : Hom P (schemeOverStack Y)) :
    let B := Over.mk (pullback.fst Y.hom Y.hom ≫ Y.hom)
    ∀ (j : Hom (schemeOverStack Y) (schemeOverStack B)),
    j.left = schemeStackMap (pullback.diagonal Y.hom) →
    (∀ V : LocallyDiscrete Scheme.{0}ᵒᵖ, Function.Injective (pt(j,V).obj)) ∧
    ∃ g : Hom P (schemeOverStack B),
    (∀ V z, (pt(g,V).obj z).down.as ≫ pullback.fst Y.hom Y.hom = (pt(β,V).obj z).down.as) ∧
    (∀ V z, (pt(g,V).obj z).down.as ≫ pullback.snd Y.hom Y.hom = (pt(c,V).obj z).down.as) ∧
    ∀ V (z : fib(P,V)), pt(g,V).obj z ∈ Set.range (pt(j,V).obj) ↔
      (pt(c,V).obj z).down.as = (pt(β,V).obj z).down.as := by
  intro B j hj
  have act (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : fib(schemeOverStack Y,V)) :
      (pt(j,V).obj z).down.as = z.down.as ≫ pullback.diagonal Y.hom := by
    rw [hj,schemeStackMap_def]
    rfl
  constructor
  · intro V z w h
    have eq := congrArg (fun t : fib(schemeOverStack B,V) => t.down.as) h
    have eq' := (act V z).symm.trans (eq.trans (act V w))
    apply ULift.ext
    apply Discrete.ext
    exact (cancel_mono (pullback.diagonal Y.hom)).mp eq'
  let p : B ⟶ Y := Over.homMk (pullback.fst _ _) rfl
  let q : B ⟶ Y := Over.homMk (pullback.snd _ _) pullback.condition.symm
  have hB : IsTwoCartesian (schemeOverStackMap p).left (schemeOverStackMap q).left
      (schemeOverStack Y).toBase (schemeOverStack Y).toBase := by
    rw [schemeOverStackMap_left,schemeOverStackMap_left]
    exact schemePullbackIsTwoCartesian (IsPullback.of_hasPullback Y.hom Y.hom)
  obtain ⟨g, -, -, hg⟩ := bigJFixed_product_map (schemeOverStackMap p) (schemeOverStackMap q)
    hB p q (schemeOverStackMap_left p) (schemeOverStackMap_left q) β c
  have h₁ : ∀ V z, (pt(g,V).obj z).down.as ≫ pullback.fst Y.hom Y.hom =
      (pt(β,V).obj z).down.as := fun V z => (hg V z).1
  have h₂ : ∀ V z, (pt(g,V).obj z).down.as ≫ pullback.snd Y.hom Y.hom =
      (pt(c,V).obj z).down.as := fun V z => (hg V z).2
  refine ⟨g,h₁,h₂,fun V z => ?_⟩
  constructor
  · rintro ⟨w,hw⟩
    have hw' := (congrArg (fun t : fib(schemeOverStack B,V) => t.down.as) hw).symm.trans (act V w)
    refine (h₂ V z).symm.trans (Eq.trans ?_ (h₁ V z))
    have pair (t : V.as.unop ⟶ pullback Y.hom Y.hom) (k : V.as.unop ⟶ Y.left)
        (ht : t = k ≫ pullback.diagonal Y.hom) :
        t ≫ pullback.snd Y.hom Y.hom = t ≫ pullback.fst Y.hom Y.hom := by
      rw [ht,Category.assoc,Category.assoc,pullback.diagonal_fst,pullback.diagonal_snd]
    exact pair _ _ hw'
  · intro eq
    refine ⟨pt(β,V).obj z, ?_⟩
    apply ULift.ext
    apply Discrete.ext
    refine (act V _).trans ?_
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg ((pt(β,V).obj z).down.as ≫ ·)
        (pullback.diagonal_fst Y.hom)).trans ((Category.comp_id _).trans (h₁ V z).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg ((pt(β,V).obj z).down.as ≫ ·)
        (pullback.diagonal_snd Y.hom)).trans ((Category.comp_id _).trans
          (eq.symm.trans (h₂ V z).symm)))

/-- The test into the square of a scheme power factors through the
diagonal at an object exactly when all the node evaluations there agree. -/
theorem bigJFixed_power_incidence (F : Over S) {P : StackOver S} {n : ℕ}
    (a b : Fin n → Hom P (schemeOverStack F)) :
    let Y := schemePower F n
    let B := Over.mk (pullback.fst Y.hom Y.hom ≫ Y.hom)
    ∀ (c β : Hom P (schemeOverStack Y)),
    (∀ V z k, (pt(c,V).obj z).down.as ≫ WidePullback.π (fun _ : Fin n => F.hom) k =
      (pt(a k,V).obj z).down.as) →
    (∀ V z k, (pt(β,V).obj z).down.as ≫ WidePullback.π (fun _ : Fin n => F.hom) k =
      (pt(b k,V).obj z).down.as) →
    ∀ (j : Hom (schemeOverStack Y) (schemeOverStack B)),
    j.left = schemeStackMap (pullback.diagonal Y.hom) →
    (∀ V : LocallyDiscrete Scheme.{0}ᵒᵖ, Function.Injective (pt(j,V).obj)) ∧
    ∃ g : Hom P (schemeOverStack B),
    (∀ V z, (pt(g,V).obj z).down.as ≫ pullback.fst Y.hom Y.hom = (pt(β,V).obj z).down.as) ∧
    (∀ V z, (pt(g,V).obj z).down.as ≫ pullback.snd Y.hom Y.hom = (pt(c,V).obj z).down.as) ∧
    ∀ V (z : fib(P,V)), pt(g,V).obj z ∈ Set.range (pt(j,V).obj) ↔
      ∀ k, pt(a k,V).obj z = pt(b k,V).obj z := by
  intro Y B c β hc hβ j hj
  obtain ⟨inj,g,h₁,h₂,hm⟩ := bigJFixed_pair_incidence c β j hj
  refine ⟨inj,g,h₁,h₂,fun V z => (hm V z).trans ?_⟩
  constructor
  · intro eq k
    apply ULift.ext
    apply Discrete.ext
    exact (hc V z k).symm.trans ((congrArg (· ≫ WidePullback.π (fun _ : Fin n => F.hom) k)
      eq).trans (hβ V z k))
  · intro h
    refine bigJFixed_power_ext F P n c β V z fun k => ?_
    exact (hc V z k).trans ((congrArg (fun t : fib(schemeOverStack F,V) => t.down.as)
      (h k)).trans (hβ V z k).symm)

end HodgeAtoms
