module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w t

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {I : Type*}
    (U : I → C) (cov : ∀ W, Sieve.ofObjects U W ∈ J W)
    (sub : ∀ W i, Subsingleton (W ⟶ U i))
    (dis : ∀ W i j, i ≠ j → (W ⟶ U i) → (W ⟶ U j) → (⊥ : Sieve W) ∈ J W)

include cov sub dis in
private theorem sections_bijective_of_disjoint_objects (P : Sheaf J (Type w)) :
    Function.Bijective (fun s : P.obj.sections => fun i => s.val (op (U i))) := by
  have hs := (isSheaf_iff_isSheaf_of_type J P.obj).mp P.property
  constructor
  · intro a b h
    apply Functor.sections_ext_iff.mpr
    intro W
    apply (hs _ (cov W.unop)).isSeparatedFor.ext
    rintro Z f ⟨i, ⟨g⟩⟩
    exact (a.property f.op).trans ((a.property g.op).symm.trans
      ((congrArg (P.obj.map g.op) (congrFun h i)).trans
        ((b.property g.op).trans (b.property f.op).symm)))
  · intro s
    have agree : ∀ {W : C} {i j : I} (f : W ⟶ U i) (g : W ⟶ U j),
        P.obj.map f.op (s i) = P.obj.map g.op (s j) := by
      intro W i j f g
      by_cases h : i = j
      · subst j
        rw [(sub W i).elim f g]
      · apply (hs _ (dis W i j h f g)).isSeparatedFor.ext
        intro Z k hk
        exact False.elim hk
    have loc : ∀ W : C, ∃ x : P.obj.obj (op W), ∀ {Z : C} (f : Z ⟶ W) (i : I) (g : Z ⟶ U i),
        P.obj.map f.op x = P.obj.map g.op (s i) := by
      intro W
      let t : Presieve.FamilyOfElements P.obj (Sieve.ofObjects U W).arrows :=
        fun {_} _ h => P.obj.map (Exists.choose_spec h).some.op (s (Exists.choose h))
      have ht : t.Compatible := by
        intro A B Z a b f g hf hg _
        dsimp only [t]
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
        exact agree (a ≫ (Exists.choose_spec hf).some) (b ≫ (Exists.choose_spec hg).some)
      refine ⟨(hs _ (cov W)).amalgamate t ht, ?_⟩
      intro Z f i g
      rw [(hs _ (cov W)).valid_glue ht f ⟨i, ⟨g⟩⟩]
      exact agree (Exists.choose_spec (show ∃ i, Nonempty (Z ⟶ U i) from ⟨i, ⟨g⟩⟩)).some g
    choose x hx using loc
    have nat : ∀ {W Z : C} (f : Z ⟶ W), P.obj.map f.op (x W) = x Z := by
      intro W Z f
      apply (hs _ (cov Z)).isSeparatedFor.ext
      rintro A a ⟨i, ⟨g⟩⟩
      rw [← Functor.map_comp_apply]
      exact (hx W (a ≫ f) i g).trans (hx Z a i g).symm
    refine ⟨⟨fun W => x W.unop, fun f => nat f.unop⟩, ?_⟩
    funext i
    have he := hx (U i) (𝟙 _) i (𝟙 _)
    simpa using he

include cov sub dis in
/-- Restriction to a disjoint cover by subterminal objects identifies the
morphisms of module sheaves with the product of the morphisms on the slices. -/
theorem linearHom_bijective_of_disjoint_objects {R : Sheaf J RingCat.{w}}
    (M N : SheafOfModules.{t} R) :
    Function.Bijective (fun f : M ⟶ N => fun i => (SheafOfModules.overFunctor R (U i)).map f) := by
  have h := sections_bijective_of_disjoint_objects U cov sub dis (M.val.linearHom N)
  let e := M.linearHomSectionsEquiv N
  let a := fun i => M.linearHomObjEquiv N (U i)
  have eval : ∀ (f : M ⟶ N) i, (e.symm f).val (op (U i)) =
      (a i).symm ((SheafOfModules.overFunctor R (U i)).map f) :=
    fun f i => M.linearHomSectionsEquiv_symm_apply N f (op (U i))
  constructor
  · intro f g he
    apply e.symm.injective
    apply h.injective
    funext i
    exact (eval f i).trans ((congrArg (a i).symm (congrFun he i)).trans (eval g i).symm)
  · intro f
    obtain ⟨s, hs⟩ := h.surjective (fun i => (a i).symm (f i))
    refine ⟨e s, ?_⟩
    funext i
    apply (a i).symm.injective
    refine (eval (e s) i).symm.trans ?_
    exact (congrArg (fun y => y.val (op (U i))) (e.symm_apply_apply s)).trans (congrFun hs i)

end HodgeAtoms.Stack
