module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.local_smallness_homs_cover_injective
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Limits

namespace HodgeAtoms.Stack

universe u

/-- If the map S → T factors fppf-locally through the tests U_i, then arrows between objects
lying over that map in the 2-fibre product are unique. -/
@[blueprint "space_rep_thin_factored_cover"]
theorem space_rep_thin_factored_cover
    {F G : StackInGroupoids.{u}} (f : StackInGroupoids.Hom F G)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) G)
    {I : Type u} (U : I → Scheme.{u})
    (q : ∀ i, StackInGroupoids.Hom (schemeStack (U i)) (schemeStack T))
    (hlocalThin : ∀ i (b : Scheme.{u}ᵒᵖ),
      Quiver.IsThin (CategoricalPullback (f.app ⟨b⟩).toFunctor
        (((q i).vcomp t).app ⟨b⟩).toFunctor))
    (hpre : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t).IsPrestack Scheme.fppfTopology)
    {S : Scheme.{u}}
    (x : (schemeStack T).toSchPseudofunctor.obj ⟨op S⟩)
    {J : Type u} (V : J → Scheme.{u}) (p : ∀ j, V j ⟶ S)
    (hcover : Sieve.ofArrows V p ∈ Scheme.fppfTopology S)
    (hfactor : ∀ j, ∃ (i : I)
      (w : (schemeStack (U i)).toSchPseudofunctor.obj ⟨op (V j)⟩),
        ((q i).app ⟨op (V j)⟩).toFunctor.obj w =
          ((schemeStack T).toSchPseudofunctor.map (p j).op.toLoc).toFunctor.obj
            x)
    {c d : CategoricalPullback (f.app ⟨op S⟩).toFunctor (t.app ⟨op S⟩).toFunctor}
    (hc : c.snd = x)
    (hd : d.snd = x)
    (α β : c ⟶ d) :
    α = β := by
  classical
  let P := TauCeti.Stack.twoFiberProduct.{u + 1, u} f t
  have hlocal : ∀ j,
      (P.map (p j).op.toLoc).toFunctor.map α =
        (P.map (p j).op.toLoc).toFunctor.map β := by
    intro j
    obtain ⟨i, w, hw⟩ := hfactor j
    let r := (p j).op.toLoc
    let xj := ((schemeStack T).toSchPseudofunctor.map r).toFunctor.obj x
    let c₀ : CategoricalPullback (f.app ⟨op (V j)⟩).toFunctor
        (t.app ⟨op (V j)⟩).toFunctor := (P.map r).toFunctor.obj c
    let d₀ : CategoricalPullback (f.app ⟨op (V j)⟩).toFunctor
        (t.app ⟨op (V j)⟩).toFunctor := (P.map r).toFunctor.obj d
    have hmapc : c₀.snd = ((schemeStack T).toSchPseudofunctor.map r).toFunctor.obj c.snd := by
      simpa [c₀, P] using TauCeti.Stack.twoFiberProduct.map_obj_snd'.{u + 1, u} f t r c
    have hmapd : d₀.snd = ((schemeStack T).toSchPseudofunctor.map r).toFunctor.obj d.snd := by
      simpa [d₀, P] using TauCeti.Stack.twoFiberProduct.map_obj_snd'.{u + 1, u} f t r d
    have hc₀ : c₀.snd = xj := by
      exact hmapc.trans (congrArg (((schemeStack T).toSchPseudofunctor.map r).toFunctor.obj) hc)
    have hd₀ : d₀.snd = xj := by
      exact hmapd.trans (congrArg (((schemeStack T).toSchPseudofunctor.map r).toFunctor.obj) hd)
    let hcwT := hw.trans hc₀.symm
    let hdwT := hw.trans hd₀.symm
    have hcw : (((q i).vcomp t).app ⟨op (V j)⟩).toFunctor.obj w =
        (t.app ⟨op (V j)⟩).toFunctor.obj c₀.snd := by
      change (t.app ⟨op (V j)⟩).toFunctor.obj
        (((q i).app ⟨op (V j)⟩).toFunctor.obj w) = _
      exact congrArg ((t.app ⟨op (V j)⟩).toFunctor.obj) hcwT
    have hdw : (((q i).vcomp t).app ⟨op (V j)⟩).toFunctor.obj w =
        (t.app ⟨op (V j)⟩).toFunctor.obj d₀.snd := by
      change (t.app ⟨op (V j)⟩).toFunctor.obj
        (((q i).app ⟨op (V j)⟩).toFunctor.obj w) = _
      exact congrArg ((t.app ⟨op (V j)⟩).toFunctor.obj) hdwT
    let Q := CategoricalPullback (f.app ⟨op (V j)⟩).toFunctor
      (((q i).vcomp t).app ⟨op (V j)⟩).toFunctor
    let c' : Q := ⟨c₀.fst, w, c₀.iso ≪≫
      eqToIso hcw.symm⟩
    let d' : Q := ⟨d₀.fst, w, d₀.iso ≪≫
      eqToIso hdw.symm⟩
    let α₀ : c₀ ⟶ d₀ := (P.map r).toFunctor.map α
    let β₀ : c₀ ⟶ d₀ := (P.map r).toFunctor.map β
    let lift (θ : c₀ ⟶ d₀) : c' ⟶ d' := ⟨θ.fst, 𝟙 w, by
      have hbase : c₀.snd = d₀.snd := hc₀.trans hd₀.symm
      let hbaseArrow : c₀.snd ⟶ d₀.snd := eqToHom hbase
      have hθsnd : θ.snd = hbaseArrow := by
        exact Discrete.hom_eq (f := θ.snd) (g := hbaseArrow)
      have hθw := θ.w
      rw [hθsnd] at hθw
      dsimp [c', d']
      calc
        (f.app ⟨op (V j)⟩).toFunctor.map θ.fst ≫ (d₀.iso.hom ≫ eqToHom hdw.symm) =
          ((f.app ⟨op (V j)⟩).toFunctor.map θ.fst ≫ d₀.iso.hom) ≫ eqToHom hdw.symm := by
              simp [Category.assoc]
        _ = (c₀.iso.hom ≫ (t.app ⟨op (V j)⟩).toFunctor.map hbaseArrow) ≫
            eqToHom hdw.symm := by rw [hθw]
        _ = c₀.iso.hom ≫ eqToHom hcw.symm := by
              simp [Category.assoc, hbaseArrow, CategoryTheory.eqToHom_map]
        _ = (c₀.iso.hom ≫ eqToHom hcw.symm) ≫
            (((q i).vcomp t).app ⟨op (V j)⟩).toFunctor.map (𝟙 w) := by
              simp
      ⟩
    let α' := lift α₀
    let β' := lift β₀
    letI : Quiver.IsThin Q := hlocalThin i (op (V j))
    have h' : α' = β' := Subsingleton.elim _ _
    have hfst : α₀.fst = β₀.fst := by
      simpa only [α', β', lift] using congrArg (fun (γ : c' ⟶ d') => γ.fst) h'
    have hsnd : α₀.snd = β₀.snd := by
      exact Discrete.hom_eq (f := α₀.snd) (g := β₀.snd)
    exact CategoricalPullback.hom_ext hfst hsnd
  exact hom_ext_of_cover P Scheme.fppfTopology hpre V p hcover α β hlocal

end HodgeAtoms.Stack
