module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.smoothing_target.fibre_degree
public import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.projective_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open

/-! # Lifting stable maps to projective space with a given lift of the curve -/

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open MarkedCurveSections
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (StackInGroupoids.toSchPseudofunctor A).obj ⟨op S⟩

namespace PrestableTheory.CurveModel

variable {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n : ℕ}
  {T : PrestableTheory Y n β} (m : T.CurveModel)

/-- The map to the target of the restriction of a stable map is the restriction of its map to the
target. -/
theorem domainValue_restrict {S V : Scheme.{0}} (t : V ⟶ S) (y : ob(M(Y,n,β).X,S)) (d : ob(T.B,S))
    (b : (ap(T.p,S)).obj y ⟶ d) :
    HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map m.b).map
      ({ base := t, fiber := 𝟙 _ } :
        CoGrothendieck.mk V ((T.B.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj d) ⟶
          CoGrothendieck.mk S d)) ≫ m.domainValue y b =
      m.domainValue ((M(Y,n,β).X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj y)
        ((T.p.naturality t.op.toLoc).hom.toNatTrans.app y ≫
          (T.B.toSchPseudofunctor.map t.op.toLoc).toFunctor.map b) := by
  have : IsGroupoid (T.B.toSchPseudofunctor.obj ⟨op S⟩) := T.B.isGroupoid _
  let a : StackInGroupoids.Hom T.B T.B := Pseudofunctor.StrongTrans.id _
  let w : ob(twoFibreProductStack T.p a,S) := ⟨y, d, asIso b⟩
  let w' : ob(twoFibreProductStack T.p a,V) :=
    ((twoFibreProductStack T.p a).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj w
  let f : CoGrothendieck.mk V w' ⟶ CoGrothendieck.mk S w := { base := t, fiber := 𝟙 _ }
  have h := m.domainValue_natural a f
  have h1 : w'.iso.hom = (T.p.naturality t.op.toLoc).hom.toNatTrans.app y ≫
      (T.B.toSchPseudofunctor.map t.op.toLoc).toFunctor.map b := by
    change (TauCeti.Stack.twoFiberProduct.mapIso.{1, 0} T.p a t.op w).hom = _
    rw [TauCeti.Stack.twoFiberProduct.mapIso_hom]
    have hid : ((Pseudofunctor.StrongTrans.id T.B.toSchPseudofunctor).naturality
        t.op.toLoc).inv.toNatTrans.app d = 𝟙 _ := by
      exact Category.comp_id _
    exact congrArg ((T.p.naturality t.op.toLoc).hom.toNatTrans.app y ≫ ·)
      ((congrArg ((T.B.toSchPseudofunctor.map t.op.toLoc).toFunctor.map b ≫ ·) hid).trans
        (Category.comp_id _))
  have h2 : (CoGrothendieck.map (a.vcomp m.b)).map
      ((CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1,0} T.p a)).map f) =
      (CoGrothendieck.map m.b).map ({ base := t, fiber := 𝟙 _ } :
        CoGrothendieck.mk V ((T.B.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj d) ⟶
          CoGrothendieck.mk S d) := by
    refine (coGrothendieck_map_comp_map a m.b _).trans (congrArg _ ?_)
    refine CoGrothendieck.Hom.ext _ _ rfl ?_
    have hid : ((Pseudofunctor.StrongTrans.id T.B.toSchPseudofunctor).naturality
        t.op.toLoc).hom.toNatTrans.app d = 𝟙 _ := by
      exact Category.comp_id _
    have hsnd : ((TauCeti.Stack.twoFiberProduct.snd.{1,0} T.p a).naturality
        t.op.toLoc).hom.toNatTrans.app w = 𝟙 _ := by
      rfl
    have e1 : ((CoGrothendieck.map a).map
        ((CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1,0} T.p a)).map f)).fiber =
        (𝟙 _ ≫ ((TauCeti.Stack.twoFiberProduct.snd.{1,0} T.p a).naturality
          t.op.toLoc).hom.toNatTrans.app w) ≫
        ((Pseudofunctor.StrongTrans.id T.B.toSchPseudofunctor).naturality
          t.op.toLoc).hom.toNatTrans.app d := rfl
    rw [e1, hsnd, hid]
    simp
    rfl
  have h3 : ∀ {b₁ b₂ : (ap(T.p,V)).obj w'.fst ⟶ (T.B.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj d},
      b₁ = b₂ → m.domainValue w'.fst b₁ = m.domainValue w'.fst b₂ := by
    rintro b₁ b₂ rfl
    rfl
  have h4 := congrArg (fun k => HodgeAtoms.markedCurveTotalMap k ≫ m.domainValue y b) h2
  exact h4.symm.trans (h.trans (h3 h1))

include m in
/-- Stable maps to a variety isomorphic to projective space lift along small extensions together
with an identification of their curves with a given curve. -/
theorem exists_stableMap_lift_on_curve (r : ℕ)
    (hY : Nonempty (Y.over ≅
      Over.mk (ProjectiveSpace.toBase (Fin (r + 1)) (Spec (CommRingCat.of ℂ)))))
    {A' A : CommRingCat.{0}} (φ : A' ⟶ A) (hφ : Stacks.InfinitesimalLifting.IsSmallExtension φ)
    (hk : ∀ [IsLocalRing A'], IsAlgClosed (IsLocalRing.ResidueField A'))
    (d : ob(T.B,Spec A')) (x : ob(M(Y,n,β).X,Spec A))
    (h : (ap(T.p,Spec A)).obj x ⟶
      (T.B.toSchPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor.obj d) :
    ∃ (y : ob(M(Y,n,β).X,Spec A'))
      (g : x ⟶ (M(Y,n,β).X.toSchPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor.obj y)
      (b : (ap(T.p,Spec A')).obj y ⟶ d),
      (ap(T.p,Spec A)).map g ≫ (T.p.naturality (Spec.map φ).op.toLoc).hom.toNatTrans.app y ≫
        (T.B.toSchPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor.map b = h := by
  obtain ⟨v, ⟨y, b, hb⟩, hv⟩ := m.exists_realized_lift r hY φ hφ hk d _
    { base := Spec.map φ, fiber := 𝟙 _ } rfl (m.domainValue x h) ⟨x, h, rfl⟩
  rw [← hb, m.domainValue_restrict] at hv
  obtain ⟨g, hg⟩ := (m.domainValue_lift _ _).mp hv.symm
  exact ⟨y, g, b, hg⟩

end PrestableTheory.CurveModel
end HodgeAtoms.Stack
