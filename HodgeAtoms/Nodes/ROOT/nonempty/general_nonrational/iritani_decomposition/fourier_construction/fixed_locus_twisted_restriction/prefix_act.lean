module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_coord
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor
local notation "ob(" A "," V ")" => (St A).obj V

local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "GP(" G "," Z ")" => (groupSchemeActionProduct G Z).X
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
open MonoidalCategory

/-- On any test scheme and any group element, both evaluations on
the original and transported universal points are the two projections
of a single point in the target action diagram. -/
theorem bigJFixed_prefix_act {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {M Y : StackOver S} {B C : StackInGroupoids.{0}}
    {p p' : St M.X ⟶ St B} {q : St C ⟶ St B} {ψ : p ≅ p'}
    {a : DmStackGroupAction (G := G) M.X M.toBase}
    {aY : DmStackGroupAction (G := G) Y.X Y.toBase}
    {hi : a.smul.vcomp p' = (pr[G,M]).vcomp p'}
    (K : TwoFiberProductActionPackage (M := M) (B := B) (C := C) p p' q ψ a hi)
    {l : St (twoFibreProductStack p q) ⟶ St Y.X}
    (mF : EquivariantDmStackMorphism (twoFibreProductStack p q) Y.X
      (fst(p,q).vcomp M.toBase) Y.toBase l K.action aY)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : ob(GP(G,M),V)) (v : ob(C,V))
    (i : F(p,V).obj z.snd ≅ F(q,V).obj v) :
    let u := whiskerLeftIso pr[G,M] ψ ≪≫ eqToIso hi.symm ≪≫ whiskerLeftIso a.smul ψ.symm
    ∃ (y : ob(GP(G,Y),V)) (j : F(p,V).obj (F(a.smul,V).obj z) ≅ F(q,V).obj v),
      y.fst = z.fst ∧ y.snd = F(l,V).obj ⟨z.snd,v,i⟩ ∧
      F(aY.smul,V).obj y = F(l,V).obj ⟨F(a.smul,V).obj z,v,j⟩ ∧
      j.hom = cellAt u.inv V z ≫ i.hom := by
  intro u
  let X : StackOver S := ⟨twoFibreProductStack p q,fst(p,q).vcomp M.toBase⟩
  let t : ob(GP(G,X),V) := ⟨z.fst,⟨z.snd,v,i⟩,z.iso⟩
  let w := F(K.projection.onProduct,V).obj t
  have hw₁ : w.fst = z.fst :=
    congrArg (fun g => F(g,V).obj t) K.projection.onProduct_fst
  have hw₂ : w.snd = z.snd :=
    congrArg (fun g => F(g,V).obj t) K.projection.onProduct_snd
  have ext (r s : ob(GP(G,M),V)) (h : r.fst = s.fst) (e : r.snd = s.snd) : r = s := by
    rcases r with ⟨r,r',a⟩
    rcases s with ⟨s,s',b⟩
    change r = s at h
    change r' = s' at e
    subst s s'
    have hab : a = b := Iso.ext Discrete.hom_eq
    subst b
    rfl
  obtain ⟨h₃,h⟩ := K.smul_iso V t
  obtain ⟨j,hj,hj'⟩ := bigJFixed_prefix_coord (M := M.X) (B := B) (C := C) (P := GP(G,M))
    q ψ a.smul pr[G,M] hi V z w (ext w z hw₁ hw₂) v i (F(K.action.smul,V).obj t)
    (K.smul_fst_coord V t) (K.smul_snd_coord V t) h₃ h
  refine ⟨F(mF.onProduct,V).obj t,j,congrArg (fun g => F(g,V).obj t) mF.onProduct_fst,
    congrArg (fun g => F(g,V).obj t) mF.onProduct_snd,?_,hj'⟩
  exact (congrArg (fun g => F(g,V).obj t) mF.smul_hom.symm).trans (congrArg F(l,V).obj hj)
end HodgeAtoms
