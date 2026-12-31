module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Data.Fintype.Perm

public section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms
universe u

/-- Relative to the chosen order of the closed slots, any enumeration
of the same points on a test scheme differs by a locally constant
permutation. The characterization is unique after any further pullback. -/
theorem bigJFixed_slot_permutation {S T C : Scheme.{u}} (π : C ⟶ S) (g : T ⟶ S)
    {m : ℕ} (s : Fin m → (S ⟶ C)) (t : Fin m → (T ⟶ C))
    (hs : ∀ i, s i ≫ π = 𝟙 S) (ht : ∀ i, t i ≫ π = g)
    (closed : ∀ i, IsClosedImmersion (s i))
    (distinct : ∀ x : S, Function.Injective fun i => s i x)
    (ordered : ∀ x : T, Function.Injective fun i => t i x)
    (slots : ∀ (x : T) i, ∃ j, t i x ∈ Set.range (s j)) :
    ∃ σ : LocallyConstant T (Equiv.Perm (Fin m)),
      (∀ x i, t i x = s (σ x i) (g x)) ∧
      ∀ {W : Scheme.{u}} (h : W ⟶ T) (τ : LocallyConstant W (Equiv.Perm (Fin m))),
        (∀ x i, (h ≫ t i) x = s (τ x i) ((h ≫ g) x)) ↔
          τ = LocallyConstant.comap h.base.hom σ := by
  classical
  have atBase (x : T) (i j : Fin m) :
      t i x ∈ Set.range (s j) ↔ t i x = s j (g x) := by
    refine ⟨?_, fun e => ⟨g x, e.symm⟩⟩
    rintro ⟨y, hy⟩
    have ey : y = g x := by
      calc
        y = (s j ≫ π) y := by rw [hs]; rfl
        _ = (t i ≫ π) x := by rw [Scheme.Hom.comp_apply, hy, Scheme.Hom.comp_apply]
        _ = g x := by rw [ht]
    exact hy.symm.trans (congrArg (fun z => s j z) ey)
  choose a ha using slots
  have eq (x : T) (i : Fin m) := (atBase x i _).mp (ha x i)
  have inj (x : T) : Function.Injective (a x) := by
    intro i j e
    apply ordered x
    exact (eq x i).trans ((congrArg (fun l => s l (g x)) e).trans (eq x j).symm)
  let f := fun x => Equiv.ofBijective (a x) (Finite.injective_iff_bijective.mp (inj x))
  have cl (p : Equiv.Perm (Fin m)) : IsClosed (f ⁻¹' {p}) := by
    have he : f ⁻¹' {p} = ⋂ i, (t i) ⁻¹' Set.range (s (p i)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
      constructor
      · intro h i
        rw [← h]
        exact ha x i
      · intro h
        exact Equiv.ext fun i => distinct (g x) ((eq x i).symm.trans ((atBase x i _).mp (h i)))
    rw [he]
    exact isClosed_iInter fun i =>
      (s (p i)).isClosedEmbedding.isClosed_range.preimage (t i).continuous
  have lc : IsLocallyConstant f := by
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro p
    rw [← isClosed_compl_iff]
    have he : (f ⁻¹' {p})ᶜ = ⋃ q : {q // q ≠ p}, f ⁻¹' {q.val} := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
      exact ⟨fun h => ⟨⟨f x,h⟩,rfl⟩, fun ⟨q,h⟩ => h.symm ▸ q.property⟩
    rw [he]
    exact isClosed_iUnion_of_finite fun q => cl q.val
  refine ⟨⟨f,lc⟩, eq, ?_⟩
  intro W h τ
  constructor
  · intro H
    exact LocallyConstant.ext fun x => Equiv.ext fun i =>
      distinct (g (h x)) ((H x i).symm.trans (eq (h x) i))
  · rintro rfl x i
    exact eq (h x) i
end HodgeAtoms
