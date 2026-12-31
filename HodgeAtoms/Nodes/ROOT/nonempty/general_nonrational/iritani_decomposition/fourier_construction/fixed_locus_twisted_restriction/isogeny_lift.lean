module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.precomp_ext

public section

open CategoryTheory HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A strict factorization of the base of a functor into the Grothendieck
construction lifts strictly to the construction of the precomposed pseudofunctor. -/
theorem bigJFixed_lift {A B D : Type*} [Category* A] [Category* B] [Category* D]
    (K : A ⥤ B) (P : LocallyDiscrete B ⥤ᵖ Cat)
    (M : D ⥤ P.Grothendieck) (G : D ⥤ A)
    (h : M ⋙ Pseudofunctor.Grothendieck.forget P = G ⋙ K) :
    let Q := K.toPseudofunctor.comp P
    ∃ L : D ⥤ Q.Grothendieck,
      L ⋙ Pseudofunctor.Grothendieck.forget Q = G ∧ L ⋙ grothendieckPrecomp K P = M := by
  intro Q
  let J := grothendieckPrecomp K P
  let π := Pseudofunctor.Grothendieck.forget P
  have liftObj (a : A) (x : P.Grothendieck) (e : x.base = K.obj a) :
      ∃ w : Q.obj ⟨a⟩, J.obj ⟨a, w⟩ = x := by
    rcases x with ⟨b, w⟩
    change b = K.obj a at e
    subst b
    exact ⟨w, rfl⟩
  choose w hw using fun d => liftObj (G.obj d) (M.obj d) (Functor.congr_obj h d)
  let obj (d : D) : Q.Grothendieck := ⟨G.obj d, w d⟩
  have liftMap {x y : Q.Grothendieck} (f : x.base ⟶ y.base)
      (g : J.obj x ⟶ J.obj y) (e : g.base = K.map f) :
      ∃ l : x ⟶ y, l.base = f ∧ J.map l = g := by
    rcases g with ⟨b, p⟩
    change b = K.map f at e
    subst b
    exact ⟨⟨f, p⟩, rfl, rfl⟩
  have lifts {d e : D} (f : d ⟶ e) :
      ∃ l : obj d ⟶ obj e, l.base = G.map f ∧
        J.map l = eqToHom (hw d) ≫ M.map f ≫ eqToHom (hw e).symm := by
    apply liftMap
    change π.map (eqToHom (hw d) ≫ M.map f ≫ eqToHom (hw e).symm) = K.map (G.map f)
    have hh : π.map (M.map f) = _ := Functor.congr_hom h f
    rw [π.map_comp, π.map_comp, eqToHom_map, eqToHom_map, hh]
    simp
  choose map hb hm using @lifts
  let L : D ⥤ Q.Grothendieck :=
    { obj := obj
      map := fun {d e} f => map f
      map_id := by
        intro d
        apply grothendieckPrecomp_hom_ext K P
        · rw [hb, G.map_id]; rfl
        · rw [hm, M.map_id, J.map_id]
          simp [obj]
      map_comp := by
        intro d e a f g
        apply grothendieckPrecomp_hom_ext K P
        · change _ = (map f).base ≫ (map g).base
          rw [hb, hb, hb, G.map_comp]
        · rw [hm, M.map_comp, J.map_comp, hm, hm]
          simp }
  refine ⟨L, CategoryTheory.Functor.ext (fun d => rfl) ?_, CategoryTheory.Functor.ext hw ?_⟩
  · intro d e f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hb f
  · exact @hm

end HodgeAtoms
