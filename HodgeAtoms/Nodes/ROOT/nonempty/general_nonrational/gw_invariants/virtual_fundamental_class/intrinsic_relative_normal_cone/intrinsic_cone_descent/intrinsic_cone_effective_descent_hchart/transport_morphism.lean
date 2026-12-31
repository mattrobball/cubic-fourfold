module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent_hchart.transport_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_restriction_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_morphism_identifies.exists_iso_lift_of_fibrewiseFF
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

variable {S : Scheme.{w}} {Y D Q M : StackInGroupoids.{w}}
  {πD : D.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
  {πQ : Q.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
  {πM : M.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
  {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
  {A_D : PointedContractingA1Action Y D πD pY} {A_Q : PointedContractingA1Action Y Q πQ pY}
  {A_M : PointedContractingA1Action Y M πM pY}

/-- The square cell is compatible with the naturality of the maps, object by object. -/
theorem square_naturality_app {F G H : SchPseudofunctor.{w}} (ψ : F ⟶ G) (φ : G ⟶ H) (θ : F ⟶ H)
    (sq : ψ ≫ φ ≅ θ) {T T' : Scheme.{w}} (f : T' ⟶ T) (z : F.obj ⟨op T⟩) :
    atTest(φ, T').map ((ψ.naturality f.op.toLoc).hom.toNatTrans.app z) ≫
        (φ.naturality f.op.toLoc).hom.toNatTrans.app (atTest(ψ, T).obj z) ≫
        (H.map f.op.toLoc).toFunctor.map ((sq.hom.as.app ⟨op T⟩).toNatTrans.app z) =
      (sq.hom.as.app ⟨op T'⟩).toNatTrans.app ((F.map f.op.toLoc).toFunctor.obj z) ≫
        (θ.naturality f.op.toLoc).hom.toNatTrans.app z := by
  have h := congrArg (fun k => k.toNatTrans.app z) (sq.hom.as.naturality f.op.toLoc)
  simp only [Cat.Hom₂.comp_app, Pseudofunctor.StrongTrans.comp_naturality_hom_app] at h
  exact ((h.trans (Category.assoc _ _ _)).symm)

set_option backward.isDefEq.respectTransparency false in
/-- A map `ψ` with `ψ ≫ eqQ ≅ eqC`, where `eqQ` is fibrewise fully faithful and both `eqQ` and
`eqC` are equivariant, is equivariant, compatibly with the given isomorphism. -/
theorem exists_equivariantMorphism_of_square (eqC : EquivariantMorphism A_D A_M) (eqQ : EquivariantMorphism A_Q A_M)
    (hff : ∀ b : LocallyDiscrete Scheme.{w}ᵒᵖ,
      ((eqQ.φ.app b).toFunctor).Full ∧ ((eqQ.φ.app b).toFunctor).Faithful)
    (ψ : D.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) (sq : ψ ≫ eqQ.φ ≅ eqC.φ) :
    ∃ (L : EquivariantMorphism A_D A_Q) (sq' : L.φ ≫ eqQ.φ ≅ eqC.φ), L.φ = ψ ∧
      whiskerRightIso sq' πM ≪≫ eqC.overX =
        associator L.φ eqQ.φ πM ≪≫ whiskerLeftIso L.φ eqQ.overX ≪≫ L.overX ∧
      whiskerLeftIso A_D.zeroSection sq' ≪≫ eqC.zeroMod =
        (associator A_D.zeroSection L.φ eqQ.φ).symm ≪≫
          whiskerRightIso L.zeroMod eqQ.φ ≪≫ eqQ.zeroMod ∧
      ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)) (z : fibre(D, T)),
        atTest(eqQ.φ, T).map ((L.actMod T s).hom.app z) ≫
          (eqQ.actMod T s).hom.app (atTest(L.φ, T).obj z) ≫
          (A_M.m T s).map ((sq'.hom.as.app ⟨op T⟩).toNatTrans.app z) =
        (sq'.hom.as.app ⟨op T⟩).toNatTrans.app ((A_D.m T s).obj z) ≫
          (eqC.actMod T s).hom.app z := by
  obtain ⟨ζ, hζ⟩ := HodgeAtoms.IntrinsicConeDescent.exists_iso_lift_of_fibrewiseFF eqQ.φ hff
    (F := A_D.zeroSection ≫ ψ) (G := A_Q.zeroSection)
    (associator A_D.zeroSection ψ eqQ.φ ≪≫ whiskerLeftIso A_D.zeroSection sq ≪≫
      eqC.zeroMod ≪≫ eqQ.zeroMod.symm)
  have hact : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)),
      ∃ γ : A_D.m T s ⋙ atTest(ψ, T) ≅ atTest(ψ, T) ⋙ A_Q.m T s, ∀ z,
        atTest(eqQ.φ, T).map (γ.hom.app z) ≫ (eqQ.actMod T s).hom.app (atTest(ψ, T).obj z) ≫
          (A_M.m T s).map ((fibreIso(sq, T)).hom.app z) =
        (fibreIso(sq, T)).hom.app ((A_D.m T s).obj z) ≫ (eqC.actMod T s).hom.app z := fun T s => by
    have := (hff ⟨op T⟩).1
    have := (hff ⟨op T⟩).2
    exact exists_descended (Ψ := atTest(ψ, T)) (Φ := atTest(eqQ.φ, T)) (Θ := atTest(eqC.φ, T))
      (fibreIso(sq, T)) (eqC.actMod T s) (eqQ.actMod T s)
  choose act hact using hact
  let ov : ψ ≫ πQ ≅ πD := whiskerLeftIso ψ eqQ.overX.symm ≪≫ (associator ψ eqQ.φ πM).symm ≪≫
    whiskerRightIso sq πM ≪≫ eqC.overX
  have hov : whiskerRightIso sq πM ≪≫ eqC.overX =
      associator ψ eqQ.φ πM ≪≫ whiskerLeftIso ψ eqQ.overX ≪≫ ov := by
    ext1; simp [ov, ← Bicategory.whiskerLeft_comp_assoc]
  have hzero : whiskerLeftIso A_D.zeroSection sq ≪≫ eqC.zeroMod =
      (associator A_D.zeroSection ψ eqQ.φ).symm ≪≫ whiskerRightIso ζ eqQ.φ ≪≫ eqQ.zeroMod := by
    ext1; simp [hζ]
  have keyO : ∀ (T : Scheme.{w}) z, (fibreIso(eqQ.overX, T)).hom.app (atTest(ψ, T).obj z) ≫
      (fibreIso(ov, T)).hom.app z =
      atTest(πM, T).map ((fibreIso(sq, T)).hom.app z) ≫ (fibreIso(eqC.overX, T)).hom.app z := by
    intro T z
    have h := congrArg (fun k => (k.hom.as.app ⟨op T⟩).toNatTrans.app z) hov
    refine Eq.trans ?_ h.symm
    exact (Category.id_comp _).symm
  have keyZ : ∀ (T : Scheme.{w}) x, atTest(eqQ.φ, T).map ((fibreIso(ζ, T)).hom.app x) ≫
      (fibreIso(eqQ.zeroMod, T)).hom.app x =
      (fibreIso(sq, T)).hom.app (atTest(A_D.zeroSection, T).obj x) ≫
        (fibreIso(eqC.zeroMod, T)).hom.app x := by
    intro T x
    have h := congrArg (fun k => (k.hom.as.app ⟨op T⟩).toNatTrans.app x) hzero
    refine Eq.trans ?_ h.symm
    exact (Category.id_comp _).symm
  refine ⟨{ φ := ψ, overX := ov, zeroMod := ζ, actMod := act
            actMod_natural := ?_, respectUnit := ?_, respectZero := ?_, respectAssoc := ?_ },
    sq, rfl, hov, hzero, hact⟩
  · intro T T' f s z
    have := (hff ⟨op T'⟩).2
    exact descend_restrict (Ψ := atTest(ψ, T)) (Φ := atTest(eqQ.φ, T)) (Θ := atTest(eqC.φ, T))
      (fibreIso(sq, T)) (Ψ' := atTest(ψ, T')) (Φ' := atTest(eqQ.φ, T')) (Θ' := atTest(eqC.φ, T'))
      (mD := A_D.m T s) (mM := A_M.m T s) (mD' := A_D.m T' (f.appTop s)) (mM' := A_M.m T' (f.appTop s))
      (fibreIso(sq, T'))
      (Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)) (Cat.Hom.toNatIso (eqQ.φ.naturality f.op.toLoc))
      (Cat.Hom.toNatIso (eqC.φ.naturality f.op.toLoc))
      (square_naturality_app ψ eqQ.φ eqC.φ sq f)
      (fun z => (eqC.actMod T s).hom.app z) (eqQ.actMod T s) (act T s)
      (fun z => (eqC.actMod T' (f.appTop s)).hom.app z) (eqQ.actMod T' (f.appTop s))
      (act T' (f.appTop s))
      (hact T s) (hact T' (f.appTop s))
      (fun z => scalarActionPullbackAt πD pY A_D.action f s (A_D.restrictSection f s) z)
      (fun z => scalarActionPullbackAt πQ pY A_Q.action f s (A_Q.restrictSection f s) z)
      (fun z => scalarActionPullbackAt πM pY A_M.action f s (A_M.restrictSection f s) z)
      (fun g => (scalarActionPullbackAt_naturality A_M f s g).symm)
      (eqC.actMod_natural f s) (eqQ.actMod_natural f s) z
  · intro T z
    have := (hff ⟨op T⟩).2
    exact descend_unit (R := Γ(T, ⊤)) (Ψ := atTest(ψ, T)) (Φ := atTest(eqQ.φ, T))
      (Θ := atTest(eqC.φ, T)) (fibreIso(sq, T)) (mD := A_D.m T) (mQ := A_Q.m T) (mM := A_M.m T)
      (fun s z => (eqC.actMod T s).hom.app z) (eqQ.actMod T) (act T) (hact T)
      (A_D.unitIso T) (A_Q.unitIso T) (A_M.unitIso T) (eqC.respectUnit T) (eqQ.respectUnit T) z
  · intro T z
    have := (hff ⟨op T⟩).2
    exact descend_zero (R := Γ(T, ⊤)) (Ψ := atTest(ψ, T)) (Φ := atTest(eqQ.φ, T))
      (Θ := atTest(eqC.φ, T)) (fibreIso(sq, T)) (mD := A_D.m T) (mQ := A_Q.m T) (mM := A_M.m T)
      (fun s z => (eqC.actMod T s).hom.app z) (eqQ.actMod T) (act T) (hact T) (t := 𝟭 _)
      (pD := atTest(πD, T)) (pQ := atTest(πQ, T)) (pM := atTest(πM, T))
      (eD := atTest(A_D.zeroSection, T)) (eQ := atTest(A_Q.zeroSection, T))
      (eM := atTest(A_M.zeroSection, T))
      (A_D.zeroIso T) (A_Q.zeroIso T) (A_M.zeroIso T)
      (fibreIso(ov, T)) (fibreIso(eqQ.overX, T)) (fibreIso(eqC.overX, T))
      (fibreIso(ζ, T)) (fibreIso(eqQ.zeroMod, T)) (fibreIso(eqC.zeroMod, T))
      (keyO T) (keyZ T) (eqC.respectZero T) (eqQ.respectZero T) z
  · intro T s r z
    have := (hff ⟨op T⟩).2
    exact descend_assoc (R := Γ(T, ⊤)) (Ψ := atTest(ψ, T)) (Φ := atTest(eqQ.φ, T))
      (Θ := atTest(eqC.φ, T)) (fibreIso(sq, T)) (mD := A_D.m T) (mQ := A_Q.m T) (mM := A_M.m T)
      (fun s z => (eqC.actMod T s).hom.app z) (eqQ.actMod T) (act T) (hact T) s r
      (A_D.assocIso T s r) (A_Q.assocIso T s r) (A_M.assocIso T s r)
      (eqC.respectAssoc T s r) (eqQ.respectAssoc T s r) z

end HodgeAtoms.IntrinsicConeDescent
