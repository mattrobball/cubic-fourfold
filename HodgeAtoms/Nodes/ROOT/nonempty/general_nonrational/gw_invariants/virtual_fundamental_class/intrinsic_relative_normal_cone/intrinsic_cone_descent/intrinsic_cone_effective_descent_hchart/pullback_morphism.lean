module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent_hchart.comparison_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent_hchart.pullback_comparisons
import Mathlib.Tactic.CategoryTheory.Reassoc
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms HodgeAtoms.Stack HodgeAtoms.Cones

namespace HodgeAtoms.IntrinsicConeDescent

universe w

set_option quotPrecheck false
local notation "fibre(" Z ", " T ")" => (Z).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
/- The component over the test scheme `T` of an isomorphism of strong transformations, as an
isomorphism of functors on the fibres. -/
local notation "fibreIso(" e ", " T ")" => Cat.Hom.toNatIso (Iso.mk ((e).hom.as.app ⟨op T⟩)
  ((e).inv.as.app ⟨op T⟩) (congrArg (fun k => k.as.app ⟨op T⟩) (e).hom_inv_id)
  (congrArg (fun k => k.as.app ⟨op T⟩) (e).inv_hom_id))
set_option hygiene false in
local notation "fst[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.fst.{w + 1, w} f g
set_option hygiene false in
local notation "snd[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.snd.{w + 1, w} f g

variable {S U : Scheme.{w}} {X C N : StackInGroupoids.{w}}
  {πC : C.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
  {πN : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
  {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
  {A₀ : PointedContractingA1Action X C πC p} {B₀ : PointedContractingA1Action X N πN p}
  {t : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
  {pU : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}

set_option backward.isDefEq.respectTransparency false in
/-- An equivariant morphism `C ⟶ N` over `X` pulls back to an equivariant morphism between the
actions on the chart pullbacks, compatibly with the first projections. -/
theorem exists_pullbackEquivariantMorphism (incl : EquivariantMorphism A₀ B₀)
    (hinclZ : ∀ (T : Scheme.{w}) (x : fibre(X, T)),
      atTest(πN, T).map ((incl.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app x) ≫
          (B₀.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app x =
        (incl.overX.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(A₀.zeroSection, T).obj x) ≫
          (A₀.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app x)
    (hinclA : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)) (z : fibre(C, T)),
      atTest(πN, T).map ((incl.actMod T s).hom.app z) ≫
          scalarOverAt πN p B₀.action B₀.action_over T s (atTest(incl.φ, T).obj z) ≫
          (incl.overX.hom.as.app ⟨op T⟩).toNatTrans.app z =
        (incl.overX.hom.as.app ⟨op T⟩).toNatTrans.app ((A₀.m T s).obj z) ≫
          scalarOverAt πC p A₀.action A₀.action_over T s z)
    {A : PointedContractingA1Action (schemeStack U) (twoFibreProductStack πC t) (snd[πC, t]) pU}
    {B : PointedContractingA1Action (schemeStack U) (twoFibreProductStack πN t) (snd[πN, t]) pU}
    {eC : A.zeroSection ≫ fst[πC, t] ≅ t ≫ A₀.zeroSection}
    {mC : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)),
      A.m T s ⋙ atTest(fst[πC, t], T) ≅ atTest(fst[πC, t], T) ⋙ A₀.m T s}
    (hC : BaseChangeComparisonLaws A₀ A (fst[πC, t]) (twoFibreProductComm.{w, w + 1} πC t) eC mC)
    (hCz : ∀ (T : Scheme.{w}) (y : fibre(schemeStack U, T)),
      atTest(πC, T).map (((eC).hom.as.app ⟨op T⟩).toNatTrans.app y) ≫
        (A₀.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(t, T).obj y) =
      (atTest(A.zeroSection, T).obj y).iso.hom ≫
        atTest(t, T).map ((A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app y))
    (hCa : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)) (z : fibre(twoFibreProductStack πC t, T)),
      atTest(πC, T).map ((mC T s).hom.app z) ≫
        scalarOverAt πC p A₀.action A₀.action_over T s z.fst ≫ z.iso.hom =
      ((A.m T s).obj z).iso.hom ≫ atTest(t, T).map
        (scalarOverAt (S := S) (X := schemeStack U) (Z := twoFibreProductStack πC t) (snd[πC, t]) pU
          A.action A.action_over T s z))
    {eN : B.zeroSection ≫ fst[πN, t] ≅ t ≫ B₀.zeroSection}
    {mN : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)),
      B.m T s ⋙ atTest(fst[πN, t], T) ≅ atTest(fst[πN, t], T) ⋙ B₀.m T s}
    (hN : BaseChangeComparisonLaws B₀ B (fst[πN, t]) (twoFibreProductComm.{w, w + 1} πN t) eN mN)
    (hNz : ∀ (T : Scheme.{w}) (y : fibre(schemeStack U, T)),
      atTest(πN, T).map (((eN).hom.as.app ⟨op T⟩).toNatTrans.app y) ≫
        (B₀.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(t, T).obj y) =
      (atTest(B.zeroSection, T).obj y).iso.hom ≫
        atTest(t, T).map ((B.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app y))
    (hNa : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)) (z : fibre(twoFibreProductStack πN t, T)),
      atTest(πN, T).map ((mN T s).hom.app z) ≫
        scalarOverAt πN p B₀.action B₀.action_over T s z.fst ≫ z.iso.hom =
      ((B.m T s).obj z).iso.hom ≫ atTest(t, T).map
        (scalarOverAt (S := S) (X := schemeStack U) (Z := twoFibreProductStack πN t) (snd[πN, t]) pU
          B.action B.action_over T s z)) :
    let cell := associator (fst[πC, t]) incl.φ πN ≪≫ whiskerLeftIso _ incl.overX ≪≫
      twoFibreProductComm.{w, w + 1} πC t
    ∃ (M : EquivariantMorphism A B) (left : M.φ ≫ fst[πN, t] ≅ fst[πC, t] ≫ incl.φ),
      M.φ = TauCeti.Stack.twoFiberProduct.lift.{w + 1, w} πN t _ _ cell ∧
      left.hom ▷ πN ≫ cell.hom = (associator M.φ (fst[πN, t]) πN).hom ≫
        M.φ ◁ (twoFibreProductComm.{w, w + 1} πN t).hom ≫
        (associator M.φ (snd[πN, t]) t).inv ≫ M.overX.hom ▷ t ∧
      (associator A.zeroSection M.φ (fst[πN, t])).symm ≪≫
          whiskerRightIso M.zeroMod (fst[πN, t]) ≪≫ eN =
        whiskerLeftIso A.zeroSection left ≪≫ (associator _ (fst[πC, t]) incl.φ).symm ≪≫
          whiskerRightIso eC incl.φ ≪≫ associator t A₀.zeroSection incl.φ ≪≫
          whiskerLeftIso t incl.zeroMod ∧
      ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)) (z : fibre(twoFibreProductStack πC t, T)),
        atTest(fst[πN, t], T).map ((M.actMod T s).hom.app z) ≫
          (mN T s).hom.app (atTest(M.φ, T).obj z) ≫
          (B₀.m T s).map ((left.hom.as.app ⟨op T⟩).toNatTrans.app z) =
        (left.hom.as.app ⟨op T⟩).toNatTrans.app ((A.m T s).obj z) ≫
          atTest(incl.φ, T).map ((mC T s).hom.app z) ≫
          (incl.actMod T s).hom.app (atTest(fst[πC, t], T).obj z) := by
  intro cell
  let Ψ := TauCeti.Stack.twoFiberProduct.lift.{w + 1, w} πN t _ _ cell
  let σ : Ψ ≫ fst[πN, t] ≅ fst[πC, t] ≫ incl.φ :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{w + 1, w} πN t _ _ cell
  let o : Ψ ≫ snd[πN, t] ≅ snd[πC, t] :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{w + 1, w} πN t _ _ cell
  obtain ⟨ζ, hzero⟩ := exists_pullbackZeroComparison incl hinclZ hCz hNz
  have hact := exists_pullbackActionComparison incl hinclA hCa hNa
  choose act hact using hact
  have keyZ : ∀ (T : Scheme.{w}) y,
      atTest(fst[πN, t], T).map ((fibreIso(ζ, T)).hom.app y) ≫ (fibreIso(eN, T)).hom.app y =
      (fibreIso(σ, T)).hom.app (atTest(A.zeroSection, T).obj y) ≫
        (Functor.isoWhiskerRight (fibreIso(eC, T)) atTest(incl.φ, T) ≪≫
          Functor.isoWhiskerLeft atTest(t, T) (fibreIso(incl.zeroMod, T))).hom.app y := by
    intro T y
    have h := congrArg (fun k => (k.hom.as.app ⟨op T⟩).toNatTrans.app y) hzero
    refine (Category.id_comp _).symm.trans (h.trans ?_)
    exact congrArg ((fibreIso(σ, T)).hom.app (atTest(A.zeroSection, T).obj y) ≫ ·)
      ((Category.id_comp _).trans (congrArg
        (atTest(incl.φ, T).map ((eC.hom.as.app ⟨op T⟩).toNatTrans.app y) ≫ ·) (Category.id_comp _)))
  have hkey : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)) (z : fibre(twoFibreProductStack πC t, T)),
      atTest(fst[πN, t], T).map ((act T s).hom.app z) ≫
          (mN T s).hom.app (atTest(Ψ, T).obj z) ≫ (B₀.m T s).map ((fibreIso(σ, T)).hom.app z) =
        (fibreIso(σ, T)).hom.app ((A.m T s).obj z) ≫
          atTest(incl.φ, T).map ((mC T s).hom.app z) ≫
          (incl.actMod T s).hom.app (atTest(fst[πC, t], T).obj z) := by
    intro T s z
    refine Eq.trans ?_ ((hact T s z).trans (Category.id_comp _).symm)
    exact congrArg (atTest(fst[πN, t], T).map ((act T s).hom.app z) ≫ ·)
      ((congrArg ((mN T s).hom.app (atTest(Ψ, T).obj z) ≫ ·)
        (CategoryTheory.Functor.map_id (B₀.m T s) _)).trans (Category.comp_id _))
  have hsrc : σ.hom ▷ πN ≫ cell.hom = (associator Ψ (fst[πN, t]) πN).hom ≫
      Ψ ◁ (twoFibreProductComm.{w, w + 1} πN t).hom ≫ (associator Ψ (snd[πN, t]) t).inv ≫
        o.hom ▷ t := by
    have h := TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{w + 1, w} πN t _ _ cell
    change _ = (associator Ψ (fst[πN, t]) πN).hom ≫
      Ψ ◁ (TauCeti.Stack.twoFiberProduct.iso.{w + 1, w} πN t).hom ≫ _
    rw [h]
    simp [σ, o]
  obtain ⟨M, left, h1, h2, h3, h4⟩ := exists_equivariantMorphism_of_baseChange incl hC hN Ψ σ o cell
    (fun T z => Category.id_comp _) ζ act
    (fun T z => ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
          (Category.comp_id _)).trans
        ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)).symm)
    keyZ hkey (fun T => by
      have : (t.app ⟨op T⟩).toFunctor.Faithful :=
        ⟨fun {x y} f g _ => Subsingleton.elim (α := (ULift.down x ⟶ ULift.down y)) f g⟩
      exact TauCeti.Stack.twoFiberProduct.faithful_fst_app _ _ _)
    (fun φ ox ze ac => ∃ left : φ ≫ fst[πN, t] ≅ fst[πC, t] ≫ incl.φ,
      φ = TauCeti.Stack.twoFiberProduct.lift.{w + 1, w} πN t _ _ cell ∧
      left.hom ▷ πN ≫ cell.hom = (associator φ (fst[πN, t]) πN).hom ≫
        φ ◁ (twoFibreProductComm.{w, w + 1} πN t).hom ≫
        (associator φ (snd[πN, t]) t).inv ≫ ox.hom ▷ t ∧
      (associator A.zeroSection φ (fst[πN, t])).symm ≪≫ whiskerRightIso ze (fst[πN, t]) ≪≫ eN =
        whiskerLeftIso A.zeroSection left ≪≫ (associator _ (fst[πC, t]) incl.φ).symm ≪≫
          whiskerRightIso eC incl.φ ≪≫ associator t A₀.zeroSection incl.φ ≪≫
          whiskerLeftIso t incl.zeroMod ∧
      ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)) (z : fibre(twoFibreProductStack πC t, T)),
        atTest(fst[πN, t], T).map ((ac T s).hom.app z) ≫
          (mN T s).hom.app (atTest(φ, T).obj z) ≫
          (B₀.m T s).map ((left.hom.as.app ⟨op T⟩).toNatTrans.app z) =
        (left.hom.as.app ⟨op T⟩).toNatTrans.app ((A.m T s).obj z) ≫
          atTest(incl.φ, T).map ((mC T s).hom.app z) ≫
          (incl.actMod T s).hom.app (atTest(fst[πC, t], T).obj z))
    ⟨σ, rfl, hsrc, hzero, hkey⟩
  exact ⟨M, left, h1, h2, h3, h4⟩

end HodgeAtoms.IntrinsicConeDescent
