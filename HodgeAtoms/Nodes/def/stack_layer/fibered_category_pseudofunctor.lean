module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.FiberedCategory.Fiber

@[expose] public section

open CategoryTheory
open scoped Bicategory

universe u v w z r

namespace HodgeAtoms


/-- The composite of two functors satisfying `Functor.IsFibered` also satisfies `Functor.IsFibered`. -/
theorem isFibered_comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (q : E ⥤ D) (p : D ⥤ C) [q.IsFibered] [p.IsFibered] : (q ⋙ p).IsFibered := by
  open CategoryTheory.Functor IsHomLift in
  apply IsFibered.of_exists_isStronglyCartesian
  intro a R f
  obtain ⟨b, g, hg⟩ := IsPreFibered.exists_isCartesian p rfl f
  obtain ⟨c, k, hk⟩ := IsPreFibered.exists_isCartesian q rfl g
  obtain rfl : q.obj c = b := domain_eq q g k
  have hkMap : q.map k = g := by simpa using IsHomLift.fac' q g k
  subst g
  obtain rfl : p.obj (q.obj c) = R := domain_eq p f (q.map k)
  have hfMap : p.map (q.map k) = f := by simpa using IsHomLift.fac' p f (q.map k)
  subst f
  refine ⟨c, k, {
    toIsHomLift := IsHomLift.map (q ⋙ p) k
    universal_property' := ?_ }⟩
  intro a' v l hl
  have hlMap : p.IsHomLift (v ≫ p.map (q.map k)) (q.map l) :=
    IsHomLift.of_fac' _ _ _ rfl rfl (IsHomLift.fac' (q ⋙ p) _ l)
  obtain ⟨m, ⟨hm, hmComp⟩, hmUnique⟩ :=
    IsStronglyCartesian.universal_property' (p := p) (φ := q.map k) (p.map (q.map k)) v (q.map l)
  have hlLift : q.IsHomLift (m ≫ q.map k) l := hmComp ▸ inferInstance
  obtain ⟨n, ⟨hn, hnComp⟩, hnUnique⟩ :=
    IsStronglyCartesian.universal_property' (p := q) (φ := k) (q.map k) m l
  refine ⟨n, ⟨?_, hnComp⟩, ?_⟩
  · apply IsHomLift.of_fac' _ _ _ rfl rfl
    change p.map (q.map n) = _
    have hqn : q.map n = m := by simpa using IsHomLift.fac' q m n
    rw [hqn]
    exact IsHomLift.fac' p v m
  · rintro n' ⟨hn', hn'Comp⟩
    apply hnUnique
    refine ⟨?_, hn'Comp⟩
    have hpLift : p.IsHomLift v (q.map n') :=
      IsHomLift.of_fac' _ _ _ rfl rfl (IsHomLift.fac' (q ⋙ p) _ n')
    have hn'Map : q.map n' = m := hmUnique _ ⟨hpLift, by rw [← q.map_comp, hn'Comp]⟩
    rw [← hn'Map]
    infer_instance

end HodgeAtoms
