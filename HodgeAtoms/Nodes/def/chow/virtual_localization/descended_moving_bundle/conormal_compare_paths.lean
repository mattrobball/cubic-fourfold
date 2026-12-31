module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
attribute [local instance] CategoryTheory.uliftCategory

theorem conormal_compare_paths {F X : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom F X} (N : StackFiniteLocallyFreeModule F)
    {B A D C : ClosedBaseChangeChart f}
    {u : B.u ⟶ A.u} {v : schemePointObject B.t ⟶ schemePointObject A.t}
    (eu : (CoGrothendieck.map f).map u ≫ A.arrow = B.arrow ≫ v)
    (su : IsPullback B.immersion u.base v.base A.immersion)
    {t : B.u ⟶ D.u} {w : schemePointObject B.t ⟶ schemePointObject D.t}
    (et : (CoGrothendieck.map f).map t ≫ D.arrow = B.arrow ≫ w)
    (st : IsPullback B.immersion t.base w.base D.immersion)
    {a : A.u ⟶ C.u} {b : schemePointObject A.t ⟶ schemePointObject C.t}
    (ea : (CoGrothendieck.map f).map a ≫ C.arrow = A.arrow ≫ b)
    (sa : IsPullback A.immersion a.base b.base C.immersion)
    {d : D.u ⟶ C.u} {l : schemePointObject D.t ⟶ schemePointObject C.t}
    (ed : (CoGrothendieck.map f).map d ≫ C.arrow = D.arrow ≫ l)
    (sd : IsPullback D.immersion d.base l.base C.immersion)
    (el : w ≫ l = v ≫ b)
    (q : (N.pullback C.u).dual.obj ⟶ C.immersion.conormal.obj)
    (qD : (N.pullback D.u).dual.obj ⟶ D.immersion.conormal.obj)
    (nat : (Scheme.Modules.pullback d.base).map q ≫ conormalCartesianMap sd =
        (dualPullbackIsoOfIso d.base (N.pullback C.u) (N.pullback D.u)
          (stackFiniteLocallyFree_trans N d)).hom ≫ qD) :
    (dualPullbackIsoOfIso u.base (N.pullback A.u) (N.pullback B.u)
      (stackFiniteLocallyFree_trans N u)).inv ≫ (Scheme.Modules.pullback u.base).map
        ((dualPullbackIsoOfIso a.base (N.pullback C.u) (N.pullback A.u)
          (stackFiniteLocallyFree_trans N a)).inv ≫
        (Scheme.Modules.pullback a.base).map q ≫ conormalCartesianMap sa) ≫ conormalCartesianMap su =
    (dualPullbackIsoOfIso t.base (N.pullback D.u) (N.pullback B.u)
      (stackFiniteLocallyFree_trans N t)).inv ≫
      (Scheme.Modules.pullback t.base).map qD ≫ conormalCartesianMap st := by
  obtain ⟨k, ek, unique⟩ := (terminal_arrow_iff C.arrow).mp C.cartesian B.u (B.arrow ≫ v ≫ b)
  have sk : IsPullback B.immersion k.base (show B.T ⟶ C.T from (v ≫ b).base) C.immersion := (isPullback_of_terminal_arrows C.arrow C.cartesian B.arrow B.cartesian
    _ k ek.symm).flip
  have h₁ : k = u ≫ a := by
    apply Eq.symm
    apply unique
    rw [Functor.map_comp, Category.assoc, ea, ← Category.assoc, eu, Category.assoc]
  have h₂ : k = t ≫ d := by
    apply Eq.symm
    apply unique
    rw [Functor.map_comp, Category.assoc, ed, ← Category.assoc, et, Category.assoc, el]
  have hb : (v ≫ b).base = w.base ≫ l.base :=
    congrArg (fun g : schemePointObject B.t ⟶ schemePointObject C.t => g.base) el.symm
  have h := dual_to_conormal_pullback_comp N (i := C.immersion) (i'' := B.immersion) t d sd st k h₂ hb sk q
  rw [nat, Iso.inv_hom_id_assoc] at h
  exact (dual_to_conormal_pullback_comp N (i := C.immersion) (i'' := B.immersion) u a sa su k h₁
    (show (v ≫ b).base = v.base ≫ b.base from rfl) sk q).trans h.symm

end HodgeAtoms
