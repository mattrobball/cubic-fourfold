module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_action
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.transport
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

/-- The change of the gluing isomorphism on a point of the universal
curve acts on evaluation by the specified group element. -/
theorem actionPointEvaluation {S : Scheme.{0}} (T : Grp (Over S)) (Y : Over S)
    [ModObj T.X Y] {M : StackOver S} {B C : StackInGroupoids.{0}}
    {p r : StackInGroupoids.Hom M.X B} {q : StackInGroupoids.Hom C B}
    {ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p r}
    {a : DmStackGroupAction (G := T.X) M.X M.toBase}
    {hi : a.smul.vcomp r = (groupSchemeActionProjectionPseudofunctor T.X M).vcomp r}
    (K : TwoFiberProductActionPackage (M := M) (B := B) (C := C) p r q ψ a hi)
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.left))
    (m : EquivariantDmStackMorphism (twoFibreProductStack p q) (schemeStack Y.left)
      ((TauCeti.Stack.twoFiberProduct.fst p q).vcomp M.toBase)
      (schemeStackMap Y.hom) F K.action (schemeTargetAction T Y).choose)
    (W : Scheme.{0}) :
    let V := LocallyDiscrete.mk (op W)
    ∀ (z : (groupSchemeActionProduct T.X M).X.toSchPseudofunctor.obj V)
      (b : M.X.toSchPseudofunctor.obj V) (l : b ≅ fib[a.smul,V].obj z)
      (c : C.toSchPseudofunctor.obj V) (j : fib[p,V].obj z.snd ≅ fib[q,V].obj c)
      (j' : fib[p,V].obj b ≅ fib[q,V].obj c)
      (h : fib[r,V].obj (fib[a.smul,V].obj z) = fib[r,V].obj z.snd),
      j'.hom = fib[p,V].map l.hom ≫ cellAt ψ.hom V (fib[a.smul,V].obj z) ≫
        eqToHom h ≫ cellAt ψ.inv V z.snd ≫ j.hom →
      ∀ {k : W ⟶ S} (g : Over.mk k ⟶ T.X) (y : Over.mk k ⟶ Y),
        z.fst.down.as = g.left → (fib[F,V].obj ⟨z.snd, c, j⟩).down.as = y.left →
        (fib[F,V].obj ⟨b, c, j'⟩).down.as = (g • y).left := by
  intro V z b l c j j' h hj k g y hg hy
  let U : StackOver S := ⟨twoFibreProductStack p q,
    (TauCeti.Stack.twoFiberProduct.fst p q).vcomp M.toBase⟩
  let w : (groupSchemeActionProduct T.X U).X.toSchPseudofunctor.obj V :=
    ⟨z.fst, ⟨z.snd, c, j⟩, z.iso⟩
  have hz : fib[K.projection.onProduct,V].obj w = z := by
    have ha : (fib[K.projection.onProduct,V].obj w).fst = z.fst :=
      congrArg (fun f : StackInGroupoids.Hom (groupSchemeActionProduct T.X U).X
        (schemeStack T.X.left) => fib[f,V].obj w) K.projection.onProduct_fst
    have hb : (fib[K.projection.onProduct,V].obj w).snd = z.snd :=
      congrArg (fun f : StackInGroupoids.Hom (groupSchemeActionProduct T.X U).X M.X =>
        fib[f,V].obj w) K.projection.onProduct_snd
    generalize fib[K.projection.onProduct,V].obj w = t at ha hb ⊢
    rcases z with ⟨z₁,z₂,z₃⟩
    rcases t with ⟨t₁,t₂,t₃⟩
    change t₁ = z₁ at ha
    change t₂ = z₂ at hb
    subst t₁ t₂
    have : t₃ = z₃ := by ext; exact Discrete.hom_eq
    subst t₃
    rfl
  let v := fib[K.action.smul,V].obj w
  have i : v.fst = fib[a.smul,V].obj z := (K.smul_fst_coord V w).trans
    (congrArg (fib[a.smul,V].obj) hz)
  have d : v.snd = c := K.smul_snd_coord V w
  have he : eqToHom (congrArg (fib[p,V].obj) i.symm) ≫ v.iso.hom ≫
      eqToHom (congrArg (fib[q,V].obj) d) =
      cellAt ψ.hom V (fib[a.smul,V].obj z) ≫ eqToHom h ≫ cellAt ψ.inv V z.snd ≫ j.hom := by
    have aux (t : (groupSchemeActionProduct T.X M).X.toSchPseudofunctor.obj V)
        (ht : t = fib[K.projection.onProduct,V].obj w) :
        ∃ (i₀ : v.fst = fib[a.smul,V].obj t) (h₀ : fib[r,V].obj (fib[a.smul,V].obj t) = fib[r,V].obj w.snd.fst),
          eqToHom (congrArg (fib[p,V].obj) i₀.symm) ≫ v.iso.hom ≫
            eqToHom (congrArg (fib[q,V].obj) d) = cellAt ψ.hom V (fib[a.smul,V].obj t) ≫
            eqToHom h₀ ≫ cellAt ψ.inv V w.snd.fst ≫ w.snd.iso.hom := by
      subst t
      exact ⟨K.smul_fst_coord V w, K.smul_iso V w⟩
    obtain ⟨_, _, he⟩ := aux z hz.symm
    exact he
  let f : (⟨b,c,j'⟩ : U.X.toSchPseudofunctor.obj V) ⟶ v :=
    ⟨l.hom ≫ eqToHom i.symm, eqToHom d.symm, by
      change fib[p,V].map (l.hom ≫ eqToHom i.symm) ≫ v.iso.hom =
        j'.hom ≫ fib[q,V].map (eqToHom d.symm)
      rw [CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map, hj, ← he]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]⟩
  have h₁ := congrArg (fun t : StackInGroupoids.Hom (groupSchemeActionProduct T.X U).X
      (schemeStack T.X.left) => (fib[t,V].obj w).down.as) m.onProduct_fst
  have h₂ := congrArg (fun t : StackInGroupoids.Hom (groupSchemeActionProduct T.X U).X
      (schemeStack Y.left) => (fib[t,V].obj w).down.as) m.onProduct_snd
  have h₃ := congrArg (fun t : StackInGroupoids.Hom (groupSchemeActionProduct T.X U).X
      (schemeStack Y.left) => (fib[t,V].obj w).down.as) m.smul_hom
  exact (Discrete.eq_of_hom (fib[F,V].map f)).trans (h₃.trans
    ((schemeTargetAction T Y).choose_spec W (fib[m.onProduct,V].obj w) g y
      (h₁.trans hg) (h₂.trans hy)))

end HodgeAtoms.Stack
