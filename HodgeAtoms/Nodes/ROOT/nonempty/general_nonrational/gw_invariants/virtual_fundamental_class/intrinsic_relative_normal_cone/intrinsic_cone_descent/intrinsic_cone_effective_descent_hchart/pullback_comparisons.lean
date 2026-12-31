module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent_hchart.transport_laws
import Mathlib.Tactic.CategoryTheory.Reassoc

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
/-- The action comparisons into the chart pullback, with their first components. -/
theorem exists_pullbackActionComparison (incl : EquivariantMorphism A₀ B₀)
    (hinclA : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)) (z : fibre(C, T)),
      atTest(πN, T).map ((incl.actMod T s).hom.app z) ≫
          scalarOverAt πN p B₀.action B₀.action_over T s (atTest(incl.φ, T).obj z) ≫
          (incl.overX.hom.as.app ⟨op T⟩).toNatTrans.app z =
        (incl.overX.hom.as.app ⟨op T⟩).toNatTrans.app ((A₀.m T s).obj z) ≫
          scalarOverAt πC p A₀.action A₀.action_over T s z)
    {A : PointedContractingA1Action (schemeStack U) (twoFibreProductStack πC t) (snd[πC, t]) pU}
    {B : PointedContractingA1Action (schemeStack U) (twoFibreProductStack πN t) (snd[πN, t]) pU}
    {mC : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)),
      A.m T s ⋙ atTest(fst[πC, t], T) ≅ atTest(fst[πC, t], T) ⋙ A₀.m T s}
    {mN : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)),
      B.m T s ⋙ atTest(fst[πN, t], T) ≅ atTest(fst[πN, t], T) ⋙ B₀.m T s}
    (hC : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)) (z : fibre(twoFibreProductStack πC t, T)),
      atTest(πC, T).map ((mC T s).hom.app z) ≫
        scalarOverAt πC p A₀.action A₀.action_over T s z.fst ≫ z.iso.hom =
      ((A.m T s).obj z).iso.hom ≫ atTest(t, T).map
        (scalarOverAt (S := S) (X := schemeStack U) (Z := twoFibreProductStack πC t) (snd[πC, t]) pU
          A.action A.action_over T s z))
    (hN : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)) (z : fibre(twoFibreProductStack πN t, T)),
      atTest(πN, T).map ((mN T s).hom.app z) ≫
        scalarOverAt πN p B₀.action B₀.action_over T s z.fst ≫ z.iso.hom =
      ((B.m T s).obj z).iso.hom ≫ atTest(t, T).map
        (scalarOverAt (S := S) (X := schemeStack U) (Z := twoFibreProductStack πN t) (snd[πN, t]) pU
          B.action B.action_over T s z)) :
    let cell := associator (fst[πC, t]) incl.φ πN ≪≫ whiskerLeftIso _ incl.overX ≪≫
      twoFibreProductComm.{w, w + 1} πC t
    let Ψ := TauCeti.Stack.twoFiberProduct.lift.{w + 1, w} πN t _ _ cell
    ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)),
      ∃ γ : A.m T s ⋙ atTest(Ψ, T) ≅ atTest(Ψ, T) ⋙ B.m T s, ∀ z,
        (γ.hom.app z).fst ≫ (mN T s).hom.app (atTest(Ψ, T).obj z) =
          atTest(incl.φ, T).map ((mC T s).hom.app z) ≫ (incl.actMod T s).hom.app z.fst := by
  intro cell Ψ
  have hU : ∀ (T : Scheme.{w}) {x y : fibre(schemeStack U, T)} (f g : x ⟶ y), f = g :=
    fun T {x y} f g => Subsingleton.elim (α := (ULift.down x ⟶ ULift.down y)) f g
  have hΨ : ∀ (T : Scheme.{w}) (z : fibre(twoFibreProductStack πC t, T)),
      (atTest(Ψ, T).obj z).iso.hom =
        (incl.overX.hom.as.app ⟨op T⟩).toNatTrans.app z.fst ≫ z.iso.hom :=
    fun T z => Category.id_comp _
  have hovnat : ∀ (T : Scheme.{w}) {c c' : fibre(C, T)} (f : c ⟶ c'),
      atTest(πN, T).map (atTest(incl.φ, T).map f) ≫
        (incl.overX.hom.as.app ⟨op T⟩).toNatTrans.app c' =
      (incl.overX.hom.as.app ⟨op T⟩).toNatTrans.app c ≫ atTest(πC, T).map f :=
    fun T {c c'} f => (incl.overX.hom.as.app ⟨op T⟩).toNatTrans.naturality f
  intro T s
  let OC := Functor.isoWhiskerLeft
    (scalarSectionOnTest (X := schemeStack U) (Z := twoFibreProductStack πC t) (snd[πC, t]) pU T s)
    (fibreIso(A.action_over, T))
  let ON := Functor.isoWhiskerLeft
    (scalarSectionOnTest (X := schemeStack U) (Z := twoFibreProductStack πN t) (snd[πN, t]) pU T s)
    (fibreIso(B.action_over, T))
  exact exists_pullback_comparison (hU T) (P := atTest(πN, T)) (G := atTest(t, T))
    (Ψ := atTest(Ψ, T)) (mD := A.m T s) (mQ := B.m T s) (mN := B₀.m T s)
    (Functor.isoWhiskerRight (mC T s) (atTest(incl.φ, T)) ≪≫
      Functor.isoWhiskerLeft (atTest(fst[πC, t], T)) (incl.actMod T s)) (mN T s)
    (fun z => OC.app z ≪≫ (ON.app (atTest(Ψ, T).obj z)).symm)
    (fun z => atTest(incl.φ, T).map ((mC T s).hom.app z) ≫ (incl.actMod T s).hom.app z.fst)
    (fun z => rfl) (fun q => (mN T s).hom.app q) (fun q => rfl)
    (fun q => (mN T s).inv.app q) (fun q => rfl)
    (fun z => by
      refine over_chase (P := atTest(πN, T)) (G := atTest(t, T)) _ _
        ((mN T s).app (atTest(Ψ, T).obj z)) _ _
        (scalarOverAt πN p B₀.action B₀.action_over T s (atTest(incl.φ, T).obj z.fst) ≫
          (atTest(Ψ, T).obj z).iso.hom) (ON.app (atTest(Ψ, T).obj z)) (OC.hom.app z)
        (hN T s (atTest(Ψ, T).obj z)) ?_
      have k := hinclA T s z.fst
      have k2 := hC T s z
      have k3 := hovnat T ((mC T s).hom.app z)
      have a1 := hΨ T z
      have a2 := hΨ T ((A.m T s).obj z)
      erw [a1, a2, reassoc_of% k, reassoc_of% k3, k2, Category.assoc]
      rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The zero comparison into the chart pullback, with its first component. -/
theorem exists_pullbackZeroComparison (incl : EquivariantMorphism A₀ B₀)
    (hinclZ : ∀ (T : Scheme.{w}) (x : fibre(X, T)),
      atTest(πN, T).map ((incl.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app x) ≫
          (B₀.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app x =
        (incl.overX.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(A₀.zeroSection, T).obj x) ≫
          (A₀.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app x)
    {A : PointedContractingA1Action (schemeStack U) (twoFibreProductStack πC t) (snd[πC, t]) pU}
    {B : PointedContractingA1Action (schemeStack U) (twoFibreProductStack πN t) (snd[πN, t]) pU}
    {eC : A.zeroSection ≫ fst[πC, t] ≅ t ≫ A₀.zeroSection}
    {eN : B.zeroSection ≫ fst[πN, t] ≅ t ≫ B₀.zeroSection}
    (hC : ∀ (T : Scheme.{w}) (y : fibre(schemeStack U, T)),
      atTest(πC, T).map (((eC).hom.as.app ⟨op T⟩).toNatTrans.app y) ≫
        (A₀.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(t, T).obj y) =
      (atTest(A.zeroSection, T).obj y).iso.hom ≫
        atTest(t, T).map ((A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app y))
    (hN : ∀ (T : Scheme.{w}) (y : fibre(schemeStack U, T)),
      atTest(πN, T).map (((eN).hom.as.app ⟨op T⟩).toNatTrans.app y) ≫
        (B₀.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(t, T).obj y) =
      (atTest(B.zeroSection, T).obj y).iso.hom ≫
        atTest(t, T).map ((B.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app y)) :
    let cell := associator (fst[πC, t]) incl.φ πN ≪≫ whiskerLeftIso _ incl.overX ≪≫
      twoFibreProductComm.{w, w + 1} πC t
    let Ψ := TauCeti.Stack.twoFiberProduct.lift.{w + 1, w} πN t _ _ cell
    let σ : Ψ ≫ fst[πN, t] ≅ fst[πC, t] ≫ incl.φ :=
      TauCeti.Stack.twoFiberProduct.liftCompFst.{w + 1, w} πN t _ _ cell
    ∃ ζ : A.zeroSection ≫ Ψ ≅ B.zeroSection, (associator A.zeroSection Ψ (fst[πN, t])).symm ≪≫
          whiskerRightIso ζ (fst[πN, t]) ≪≫ eN =
        whiskerLeftIso A.zeroSection σ ≪≫ (associator _ (fst[πC, t]) incl.φ).symm ≪≫
          whiskerRightIso eC incl.φ ≪≫ associator t A₀.zeroSection incl.φ ≪≫
          whiskerLeftIso t incl.zeroMod := by
  intro cell Ψ σ
  let o : Ψ ≫ snd[πN, t] ≅ snd[πC, t] :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{w + 1, w} πN t _ _ cell
  have hΨ : ∀ (T : Scheme.{w}) (z : fibre(twoFibreProductStack πC t, T)),
      (atTest(Ψ, T).obj z).iso.hom =
        (incl.overX.hom.as.app ⟨op T⟩).toNatTrans.app z.fst ≫ z.iso.hom :=
    fun T z => Category.id_comp _
  have hovnat : ∀ (T : Scheme.{w}) {c c' : fibre(C, T)} (f : c ⟶ c'),
      atTest(πN, T).map (atTest(incl.φ, T).map f) ≫
        (incl.overX.hom.as.app ⟨op T⟩).toNatTrans.app c' =
      (incl.overX.hom.as.app ⟨op T⟩).toNatTrans.app c ≫ atTest(πC, T).map f :=
    fun T {c c'} f => (incl.overX.hom.as.app ⟨op T⟩).toNatTrans.naturality f
  let ζ : A.zeroSection ≫ Ψ ≅ B.zeroSection :=
    TauCeti.Stack.twoFiberProduct.isoMk πN t
      (associator _ _ _ ≪≫ whiskerLeftIso A.zeroSection σ ≪≫ (associator _ (fst[πC, t]) incl.φ).symm ≪≫
          whiskerRightIso eC incl.φ ≪≫ associator t A₀.zeroSection incl.φ ≪≫
          whiskerLeftIso t incl.zeroMod ≪≫ eN.symm)
      (associator _ _ _ ≪≫ whiskerLeftIso A.zeroSection o ≪≫ A.zeroSection_over ≪≫
        B.zeroSection_over.symm)
      (by
        ext ⟨⟨T⟩⟩ y
        have k := over_chase (P := atTest(πN, T)) (G := atTest(t, T))
          (atTest(incl.φ, T).map ((eC.hom.as.app ⟨op T⟩).toNatTrans.app y))
          ((incl.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(t, T).obj y))
          ((fibreIso(eN, T)).app y) (atTest(B.zeroSection, T).obj y).iso.hom
          (atTest(Ψ, T).obj (atTest(A.zeroSection, T).obj y)).iso.hom
          ((B₀.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(t, T).obj y))
          ((fibreIso(B.zeroSection_over, T)).app y)
          ((A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app y)
          (hN T y) (by
            have k := hinclZ T (atTest(t, T).obj y)
            have k2 := hC T y
            have k3 := hovnat T ((eC.hom.as.app ⟨op T⟩).toNatTrans.app y)
            have a2 := hΨ T (atTest(A.zeroSection, T).obj y)
            erw [a2, k, reassoc_of% k3, k2, Category.assoc]
            rfl)
        have e1 : ((associator A.zeroSection Ψ (fst[πN, t]) ≪≫ whiskerLeftIso A.zeroSection σ ≪≫
            (associator _ (fst[πC, t]) incl.φ).symm ≪≫ whiskerRightIso eC incl.φ ≪≫
            associator t A₀.zeroSection incl.φ ≪≫ whiskerLeftIso t incl.zeroMod ≪≫
            eN.symm).hom.as.app ⟨op T⟩).toNatTrans.app y =
          (atTest(incl.φ, T).map ((eC.hom.as.app ⟨op T⟩).toNatTrans.app y) ≫
            (incl.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(t, T).obj y)) ≫
            ((fibreIso(eN, T)).app y).inv :=
          (Category.id_comp _).trans <| (Category.id_comp _).trans <| (Category.id_comp _).trans <|
            (congrArg (atTest(incl.φ, T).map ((eC.hom.as.app ⟨op T⟩).toNatTrans.app y) ≫ ·)
              (Category.id_comp _)).trans (Category.assoc _ _ _).symm
        have e2 : ((associator A.zeroSection Ψ (snd[πN, t]) ≪≫ whiskerLeftIso A.zeroSection o ≪≫
            A.zeroSection_over ≪≫ B.zeroSection_over.symm).hom.as.app ⟨op T⟩).toNatTrans.app y =
          (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app y ≫
            ((fibreIso(B.zeroSection_over, T)).app y).inv :=
          (Category.id_comp _).trans (Category.id_comp _)
        refine (Eq.trans (congrArg₂ (· ≫ ·) (congrArg atTest(πN, T).map e1)
          ((Category.id_comp _).trans (Category.comp_id _))) k).trans ?_
        exact ((Category.id_comp _).trans (congrArg
          ((atTest(Ψ, T).obj (atTest(A.zeroSection, T).obj y)).iso.hom ≫ ·)
          ((Category.id_comp _).trans (congrArg atTest(t, T).map e2)))).symm)
  refine ⟨ζ, ?_⟩
  ext1
  simp [ζ]

end HodgeAtoms.IntrinsicConeDescent
