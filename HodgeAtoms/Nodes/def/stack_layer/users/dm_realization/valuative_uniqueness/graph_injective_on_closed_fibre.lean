module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.CategoryTheory.EquivalenceRelation
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Intersection.Projections.OffDiagonalIncidenceVariety
import StacksFrontier.AlgebraicGeometry.Variety.Projective.RationalPointHyperplane

/-!
# A jointly monic pair is injective on a closed fibre

Let `p : Z ⟶ X` and `q : Z ⟶ X'` be morphisms of schemes over an algebraically closed field
`k` that are jointly monic, with `X` locally of finite type over `k`. For a closed point
`x` of `X`, `q` is injective on the fibre `p ⁻¹' {x}`: the rational section through `x`
reduces this to the pullback of `p` along that section, where joint monicity shows that
the first projection followed by `q` is a monomorphism, hence injective on points.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Let `k` be an algebraically closed field, `p : Z ⟶ X` and `q : Z ⟶ X'` morphisms over
`Spec k` that are jointly monic, with `X` locally of finite type over `k`. Then for every
closed point `x` of `X`, `q` is injective on the fibre `p ⁻¹' {x}`. -/
@[blueprint "def.stack_layer.users.dm_realization.valuative_uniqueness.graph_injective_on_closed_fibre"]
theorem jointlyMono₂_injOn_graph_of_isClosed {k : Type u} [Field k] [IsAlgClosed k]
    {Z X X' : Scheme.{u}} (p : Z ⟶ X) (q : Z ⟶ X')
    (fX : X ⟶ Spec (CommRingCat.of k)) (fX' : X' ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType fX] [JointlyMono₂ p q]
    (hrel : p ≫ fX = q ≫ fX')
    {x : X} (hx : IsClosed ({x} : Set X)) :
    Set.InjOn q (p ⁻¹' {x}) := by
  have hxrat : Stacks.AlgebraicGeometry.IsRationalPoint fX x := Stacks.AlgebraicGeometry.isRationalPoint_of_isClosed k fX x hx
  set t := Stacks.AlgebraicGeometry.ptOfIsRationalPoint fX x hxrat with ht
  have htcomp : t ≫ fX = 𝟙 (Spec (CommRingCat.of k)) :=
    Stacks.AlgebraicGeometry.ptOfIsRationalPoint_comp fX x hxrat
  have htrange : Set.range t = {x} := Stacks.AlgebraicGeometry.range_ptOfIsRationalPoint fX x hxrat
  have hb : pullback.snd p t = (pullback.fst p t ≫ q) ≫ fX' := by
    calc pullback.snd p t = pullback.snd p t ≫ 𝟙 (Spec (CommRingCat.of k)) :=
          (Category.comp_id _).symm
      _ = pullback.snd p t ≫ (t ≫ fX) := by rw [htcomp]
      _ = (pullback.snd p t ≫ t) ≫ fX := (Category.assoc _ _ _).symm
      _ = (pullback.fst p t ≫ p) ≫ fX := by rw [pullback.condition]
      _ = pullback.fst p t ≫ (p ≫ fX) := Category.assoc _ _ _
      _ = pullback.fst p t ≫ (q ≫ fX') := by rw [hrel]
      _ = (pullback.fst p t ≫ q) ≫ fX' := (Category.assoc _ _ _).symm
  have hmono : Mono (pullback.fst p t ≫ q) := by
    constructor
    intro W f g hfg
    have hq : (f ≫ pullback.fst p t) ≫ q = (g ≫ pullback.fst p t) ≫ q := by
      simpa only [Category.assoc] using hfg
    have hb2 : f ≫ pullback.snd p t = g ≫ pullback.snd p t := by
      have e : ∀ u : W ⟶ pullback p t,
          u ≫ pullback.snd p t = ((u ≫ pullback.fst p t) ≫ q) ≫ fX' := by
        intro u
        rw [hb]
        simp only [Category.assoc]
      rw [e f, e g, hq]
    have hp : (f ≫ pullback.fst p t) ≫ p = (g ≫ pullback.fst p t) ≫ p := by
      have h1 : (f ≫ pullback.fst p t) ≫ p = (f ≫ pullback.snd p t) ≫ t := by
        rw [Category.assoc, Category.assoc, pullback.condition]
      have h2 : (g ≫ pullback.fst p t) ≫ p = (g ≫ pullback.snd p t) ≫ t := by
        rw [Category.assoc, Category.assoc, pullback.condition]
      rw [h1, h2, hb2]
    have ha : f ≫ pullback.fst p t = g ≫ pullback.fst p t :=
      JointlyMono₂.right_cancellation (f ≫ pullback.fst p t) (g ≫ pullback.fst p t) hp hq
    exact pullback.hom_ext ha hb2
  haveI := hmono
  have hinj : Function.Injective (pullback.fst p t ≫ q) := Scheme.Hom.injective _
  have hrange : Set.range (pullback.fst p t) = p ⁻¹' {x} := by
    rw [Scheme.Pullback.range_fst, htrange]
  intro y₁ hy₁ y₂ hy₂ hqy
  have hy₁' : y₁ ∈ Set.range (pullback.fst p t) := hrange.symm ▸ hy₁
  have hy₂' : y₂ ∈ Set.range (pullback.fst p t) := hrange.symm ▸ hy₂
  obtain ⟨z₁, hz₁⟩ := hy₁'
  obtain ⟨z₂, hz₂⟩ := hy₂'
  have hzz : z₁ = z₂ := hinj (by
    simp only [Scheme.Hom.comp_apply, hz₁, hz₂]
    exact hqy)
  rw [← hz₁, ← hz₂, hzz]

end HodgeAtoms.Stack
