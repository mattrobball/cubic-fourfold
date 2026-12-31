module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_path
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "pf(" X ")" => StackInGroupoids.toSchPseudofunctor X
set_option quotPrecheck false
local notation "atPt(" e "," T "," x ")" => ((e).as.app ⟨op T⟩).toNatTrans.app x
local notation "fst(" g "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} g q
local notation "snd(" g "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} g q

/-- The comparison of the two universal sections descends to the points
on pulled-back curves for any compatible pair of fibre arrows. -/
theorem bigJFixed_nocut_point {n : ℕ} {B C B₂ C₂ : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    {q₂ : StackInGroupoids.Hom C₂ B₂} {s₂ : StackInGroupoids.Hom B₂ (schemeStack (Spec (.of ℂ)))}
    (m₂ : CurveStackModel n q₂ s₂) (m : CurveStackModel n q s) (σ : Equiv.Perm (Fin n))
    (a : pf(B₂) ⟶ pf(B)) (t : pf(C₂) ⟶ pf(C))
      (ab : a ≫ m.b ≅ m₂.b ≫ markedCurveStackReindex n σ)
      (e : t ≫ (show pf(C) ⟶ pf(B) from q) ≅ (show pf(C₂) ⟶ pf(B₂) from q₂) ≫ a)
      (point : ∀ (T : Scheme.{0}) (v : C₂.toSchPseudofunctor.obj ⟨op T⟩),
      let y := fib[t,⟨op T⟩].obj v
      let z := fib[q₂,⟨op T⟩].obj v
      (fib[m.c,⟨op T⟩].obj y).val.section_.hom ≫
        (familyHom atPt(m.comm.inv,T,y)).left.hom ≫
        (m.familyMap atPt(e.hom,T,v)).hom ≫
        (familyHom atPt(ab.hom,T,z)).left.hom ≫
        eqToHom (congrArg (fun O => O.left.obj)
          (familyOf_markedCurveStackReindex_space σ (fib[m₂.b,⟨op T⟩].obj z))) =
      (fib[m₂.c,⟨op T⟩].obj v).val.section_.hom ≫
        (familyHom atPt(m₂.comm.inv,T,v)).left.hom)
    {M W : StackInGroupoids.{0}} (g : StackInGroupoids.Hom M B) (p₂ : StackInGroupoids.Hom W B₂)
    (S : Scheme.{0}) (w : (twoFibreProductStack g q).toSchPseudofunctor.obj ⟨op S⟩)
    (y : (twoFibreProductStack p₂ q₂).toSchPseudofunctor.obj ⟨op S⟩)
    (k : fib[g,⟨op S⟩].obj (fib[fst(g,q),⟨op S⟩].obj w) ⟶
      fib[a,⟨op S⟩].obj (fib[p₂,⟨op S⟩].obj (fib[fst(p₂,q₂),⟨op S⟩].obj y)))
    (j : fib[snd(g,q),⟨op S⟩].obj w ⟶ fib[t,⟨op S⟩].obj (fib[snd(p₂,q₂),⟨op S⟩].obj y))
    (hpt : k ≫ fib[a,⟨op S⟩].map atPt((twoFibreProductComm p₂ q₂).hom,S,y) =
      atPt((twoFibreProductComm g q).hom,S,w) ≫ fib[q,⟨op S⟩].map j ≫
        atPt(e.hom,S,fib[snd(p₂,q₂),⟨op S⟩].obj y)) :
    let z := fib[p₂,⟨op S⟩].obj (fib[fst(p₂,q₂),⟨op S⟩].obj y)
    (m.point g S w).hom ≫ (m.familyMap k).hom ≫ (familyHom atPt(ab.hom,S,z)).left.hom ≫
      eqToHom (congrArg (fun O => O.left.obj)
        (familyOf_markedCurveStackReindex_space σ (fib[m₂.b,⟨op S⟩].obj z))) =
      (m₂.point p₂ S y).hom := by
  intro z
  let u := fib[snd(g,q),⟨op S⟩].obj w
  let v := fib[snd(p₂,q₂),⟨op S⟩].obj y
  let v' := fib[t,⟨op S⟩].obj v
  let z' := fib[q₂,⟨op S⟩].obj v
  let b := fib[m.b,⟨op S⟩]
  let b₂ := fib[m₂.b,⟨op S⟩]
  let R := fib[markedCurveStackReindex n σ,⟨op S⟩]
  let l := atPt((twoFibreProductComm g q).inv,S,w)
  let l₂ := atPt((twoFibreProductComm p₂ q₂).inv,S,y)
  let r := fib[q,⟨op S⟩].map j
  let d := atPt(e.hom,S,v)
  let c := fib[m.c,⟨op S⟩].map j
  have hk : l ≫ k = r ≫ d ≫ fib[a,⟨op S⟩].map l₂ := by
    have hl : l ≫ atPt((twoFibreProductComm g q).hom,S,w) = 𝟙 _ :=
      congrArg (fun h => atPt(h,S,w)) (twoFibreProductComm g q).inv_hom_id
    have hl₂ : atPt((twoFibreProductComm p₂ q₂).hom,S,y) ≫ l₂ = 𝟙 _ :=
      congrArg (fun h => atPt(h,S,y)) (twoFibreProductComm p₂ q₂).hom_inv_id
    have H := congrArg (fun h => l ≫ h ≫ fib[a,⟨op S⟩].map l₂) hpt
    erw [Category.assoc, ← Functor.map_comp, hl₂, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.assoc, ← Category.assoc l, hl, Category.id_comp, Category.assoc] at H
    exact H
  have hc : c.hom ≫ atPt(m.comm.inv,S,v') = atPt(m.comm.inv,S,u) ≫ b.map r :=
    (m.comm.inv.as.app ⟨op S⟩).toNatTrans.naturality j
  have ha : b.map (fib[a,⟨op S⟩].map l₂) ≫ atPt(ab.hom,S,z) =
      atPt(ab.hom,S,z') ≫ R.map (b₂.map l₂) :=
    (ab.hom.as.app ⟨op S⟩).toNatTrans.naturality l₂
  have hf : atPt(m.comm.inv,S,u) ≫ b.map l ≫ b.map k ≫ atPt(ab.hom,S,z) =
      c.hom ≫ atPt(m.comm.inv,S,v') ≫ b.map d ≫ atPt(ab.hom,S,z') ≫ R.map (b₂.map l₂) := by
    erw [← Category.assoc (b.map l), ← b.map_comp, hk, b.map_comp, b.map_comp,
      Category.assoc, Category.assoc, ha, ← Category.assoc, ← hc, Category.assoc]
    rfl
  have hs : (fib[m.c,⟨op S⟩].obj u).val.section_.hom ≫ (familyHom c.hom).left.hom =
      (fib[m.c,⟨op S⟩].obj v').val.section_.hom := congrArg (fun s => s.section_.hom) c.map_val
  have hp := point S v
  dsimp only at hp
  rw [m.point_eq, m₂.point_eq]
  exact bigJFixed_section_path σ (T := S)
    (fib[m.c,⟨op S⟩].obj u).val.section_ (fib[m.c,⟨op S⟩].obj v').val.section_
    (fib[m₂.c,⟨op S⟩].obj v).val.section_
    atPt(m.comm.inv,S,u) (b.map l) (b.map k) atPt(ab.hom,S,z)
    c.hom atPt(m.comm.inv,S,v') (b.map d) atPt(ab.hom,S,z')
    atPt(m₂.comm.inv,S,v) (b₂.map l₂) hf hs hp

end HodgeAtoms.Stack
