module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- Vertical composition of strong transformations respects heterogeneous equality. -/
theorem vcomp_heq_aux {Q Q' P P' Z : SchPseudofunctor.{0}} (hQ : Q = Q') (hP : P = P')
    (f : Q ⟶ P) (f' : Q' ⟶ P') (hf : HEq f f') (g : P ⟶ Z) (g' : P' ⟶ Z)
    (hg : HEq g g') :
    HEq (Pseudofunctor.StrongTrans.vcomp f g) (Pseudofunctor.StrongTrans.vcomp f' g') := by
  subst hQ; subst hP
  rw [eq_of_heq hf, eq_of_heq hg]

/-- A cast of a strong transformation along an equality of its source pseudofunctor
is heterogeneously equal to the original transformation. -/
theorem castHeq_hom₁_aux {P P' Z : SchPseudofunctor.{0}} (h : P = P') (a : P ⟶ Z) :
    HEq (cast (show (P ⟶ Z) = (P' ⟶ Z) from congrArg (fun P => P ⟶ Z) h) a) a := by
  cases h
  exact HEq.rfl

/-- An equality transported across heterogeneous equalities of strong transformations:
if `x = x'` over `P` and both sides are heterogeneously equal to `y`, `y'` over `P'`,
then `y = y'`. -/
theorem eq_of_heq_eq_aux {P P' : SchPseudofunctor.{0}} (h : P = P') {Z : SchPseudofunctor.{0}}
    (x x' : P ⟶ Z) (y y' : P' ⟶ Z) (h1 : HEq x y) (h2 : HEq x' y') (h3 : x = x') :
    y = y' := by
  subst h
  rw [← eq_of_heq h1, ← eq_of_heq h2]
  exact h3

/-- Application of heterogeneously equal strong transformations to heterogeneously
equal objects is heterogeneously equal. -/
theorem app_obj_heq_aux {P P' Q Q' : SchPseudofunctor.{0}} (hP : P = P') (hQ : Q = Q')
    {a : LocallyDiscrete Scheme.{0}ᵒᵖ} (f : P ⟶ Q) (f' : P' ⟶ Q') (hf : HEq f f')
    (x : P.obj a) (x' : P'.obj a) (hx : HEq x x') :
    HEq ((f.app a).toFunctor.obj x) ((f'.app a).toFunctor.obj x') := by
  subst hP; subst hQ
  rw [eq_of_heq hf, eq_of_heq hx]

/-- A cast of a strong transformation along an equality of its target pseudofunctor
is heterogeneously equal to the original transformation. -/
theorem castHeq_homZ_aux {P Z Z' : SchPseudofunctor.{0}} (h : Z = Z') (a : P ⟶ Z) :
    HEq (cast (congrArg (fun Z => P ⟶ Z) h) a) a := by
  cases h
  exact HEq.rfl

/-- Transport of a fibre-product equivalence across equalities of pseudofunctors and
heterogeneous equalities of the participating strong transformations. -/
theorem transportEquiv_aux {P P' Z W : SchPseudofunctor.{0}} (hP : P = P')
    (c : P ⟶ Z) (c' : P' ⟶ Z) (hc : HEq c c') (s : P ⟶ W) (s' : P' ⟶ W) (hs : HEq s s')
    (Tt : LocallyDiscrete Scheme.{0}ᵒᵖ) :
    ((Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app c Tt)).prod'
      (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app s Tt))).IsEquivalence →
      ((Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app c' Tt)).prod'
        (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app s' Tt))).IsEquivalence := by
  intro h
  subst hP
  have hcc := eq_of_heq hc
  have hss := eq_of_heq hs
  subst hcc
  subst hss
  exact h

/-- An isomorphism of strong transformations induces an isomorphism of their fibres
at every scheme. -/
theorem fibIsoOfCell_aux {P Q : SchPseudofunctor.{0}} {f g : P ⟶ Q}
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := P) (G := Q)) f g)
    (Tt : LocallyDiscrete Scheme.{0}ᵒᵖ) :
    Nonempty (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f Tt) ≅
      Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app g Tt)) :=
  ⟨Cat.Hom.toNatIso {
    hom := (e.hom.as.app Tt)
    inv := (e.inv.as.app Tt)
    hom_inv_id := congrArg (fun m => m.as.app Tt) e.hom_inv_id
    inv_hom_id := congrArg (fun m => m.as.app Tt) e.inv_hom_id }⟩

/-- Two casts of a strong transformation along equalities of the source pseudofunctor
agree, by proof irrelevance of the equality proofs. -/
theorem eqRec_cast_aux {P P' W : SchPseudofunctor.{0}} (h1 h2 : P = P')
    (s : P ⟶ W) :
    Eq.rec (motive := fun P _ => P ⟶ W) s h1 =
      cast (congrArg (fun P => P ⟶ W) h2) s := by
  cases h1
  cases h2
  rfl

end HodgeAtoms.Stack
