module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.Algebra.Category.Grp.Basic

public section

open CategoryTheory Opposite
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

/-- It suffices to test a map of presheaves on generators of a local image. -/
theorem markedLocalImageSieve {C : Type*} [Category* C]
    (J : GrothendieckTopology C) (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {M N : F.CoGrothendieckᵒᵖ ⥤ AddCommGrpCat.{1}} (t : M ⟶ N)
    (P : ∀ x, M.obj (op x) → Prop) (Q : ∀ x, N.obj (op x) → Prop) :
    let loc := fun (A : F.CoGrothendieckᵒᵖ ⥤ AddCommGrpCat.{1})
      (R : ∀ x, A.obj (op x) → Prop) (x : F.CoGrothendieck) (m : A.obj (op x)) =>
        ∃ U : Sieve x.base, U ∈ J x.base ∧
          ∀ (y : F.CoGrothendieck) (f : y ⟶ x), U f.base →
            ∃ (z : F.CoGrothendieck) (g : y ⟶ z) (n : A.obj (op z)),
              R z n ∧ A.map g.op n = A.map f.op m
    (∀ x m, P x m → loc N Q x (t.app (op x) m)) →
      ∀ x m, loc M P x m → loc N Q x (t.app (op x) m) := by
  intro loc h x m hm
  obtain ⟨U, hU, H⟩ := hm
  have step (Y : C) (f : Y ⟶ x.base) (hf : U f) :
      ∃ V : Sieve Y, V ∈ J Y ∧
        ∀ (y : F.CoGrothendieck) (k : y ⟶ x) (r : y.base ⟶ Y),
          V r → r ≫ f = k.base →
          ∃ (z : F.CoGrothendieck) (g : y ⟶ z) (n : N.obj (op z)),
            Q z n ∧ N.map g.op n = N.map k.op (t.app (op x) m) := by
    let a : F.CoGrothendieck := domainCartesianLift x.fiber f
    let b : a ⟶ x := cartesianLift x.fiber f
    obtain ⟨z,g,n,hn,e⟩ := H a b hf
    obtain ⟨V,hV,hq⟩ := h z n hn
    refine ⟨V.pullback g.base, J.pullback_stable g.base hV, ?_⟩
    intro y k r hr hk
    have hlift : (forget F).IsHomLift (r ≫ f) k :=
      by rw [hk]; exact IsHomLift.map (forget F) k
    have hcart : (forget F).IsStronglyCartesian f b := isStronglyCartesian_homCartesianLift x.fiber f
    obtain ⟨l, ⟨hl, he⟩, _⟩ :=
      @Functor.IsStronglyCartesian.universal_property' _ _ _ _ (forget F) _ _ a x f b hcart y r k hlift
    have el : l.base = r := (@IsHomLift.eq_of_isHomLift _ _ _ _ (forget F) y a r l hl).symm
    have hv : V (l ≫ g).base := by
      change V (l.base ≫ g.base)
      rw [el]
      exact hr
    obtain ⟨w,u,p,hp,ep⟩ := hq y (l ≫ g) hv
    refine ⟨w,u,p,hp,ep.trans ?_⟩
    rw [← he, op_comp, op_comp, N.map_comp, N.map_comp]
    have eg := ConcreteCategory.congr_hom (t.naturality g.op) n
    have eb := ConcreteCategory.congr_hom (t.naturality b.op) m
    exact congrArg (fun v => N.map l.op v)
      (eg.symm.trans ((congrArg (fun v => t.app (op a) v) e).trans eb))
  choose V hV hv using step
  refine ⟨Sieve.bind U.arrows (fun {Y f} hf => V Y f hf),
    J.bind_covering hU (fun {_ _} hf => hV _ _ hf), ?_⟩
  rintro y k ⟨Y,r,f,hf,hr,hk⟩
  exact hv Y f hf y k r hr hk

end HodgeAtoms.Stack
