module

public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import StacksFrontier.AlgebraicGeometry.Curves.LinearSeriesGenericPoint
import StacksFrontier.AlgebraicGeometry.FromSpecStalkOfMemAppTop
import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveLineDivisorDegree.Chart
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Spread a nonzero rational scalar to a unit inside a prescribed neighbourhood. -/
theorem exists_unit_generic_restriction {X : Scheme.{u}} [IsIntegral X]
    (W : X.Opens) (hw : genericPoint X ∈ W) (c : X.functionField) (hc : c ≠ 0) :
    ∃ (V : X.Opens) (_ : V ≤ W) (hv : genericPoint X ∈ V) (a : Γ(V, ⊤)),
      IsUnit a ∧ (V.fromSpecStalkOfMem (genericPoint X) hv).appTop a =
        (Scheme.ΓSpecIso X.functionField).inv c := by
  obtain ⟨U,_,b,hn,hb,hu⟩ := exists_isUnit_germ_eq X c hc
  have hx : genericPoint X ∈ U := TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U
  let V := U ⊓ W
  have hV : V ≤ U := inf_le_left
  have hv : genericPoint X ∈ V := ⟨hx,hw⟩
  refine ⟨V,inf_le_right,hv,(X.homOfLE hV).appTop (U.topIso.inv b),
    (hu.map U.topIso.inv.hom).map (X.homOfLE hV).appTop.hom,?_⟩
  rw [Stacks.AlgebraicGeometry.Scheme.fromSpecStalkOfMem_appTop_homOfLE,
    Stacks.AlgebraicGeometry.appTop_fromSpecStalkOfMem_topIso_inv]
  exact congrArg (Scheme.ΓSpecIso X.functionField).inv hb

set_option backward.isDefEq.respectTransparency false in
/-- A dominant field point of an open subscheme factors through the ambient generic field. -/
theorem generic_frame_dominant_factor {X : Scheme.{u}} [IsIntegral X]
    (V : X.Opens) (hv : genericPoint X ∈ V)
    {K : Type u} [Field K] (e : Spec (CommRingCat.of K) ⟶ V) (he : IsDominant e) :
    ∃ i : Spec (CommRingCat.of K) ⟶ Spec X.functionField,
      i ≫ V.fromSpecStalkOfMem (genericPoint X) hv = e := by
  have : Nonempty V.toScheme := ⟨⟨_,hv⟩⟩
  have : IsDominant V.ι := Stacks.Chow.isDominant_of_isOpenImmersion _
  let f := e ≫ V.ι
  have h : f (IsLocalRing.closedPoint K) = genericPoint X := by
    rw [Subsingleton.elim (IsLocalRing.closedPoint K) (genericPoint (Spec (CommRingCat.of K)))]
    exact isDominant_iff_genericPoint_eq.mp (inferInstance : IsDominant (e ≫ V.ι))
  have aux (x : X) (hx : f (IsLocalRing.closedPoint K) = x) :
      ∃ i : Spec (CommRingCat.of K) ⟶ Spec (X.presheaf.stalk x), i ≫ X.fromSpecStalk x = f := by
    subst x
    exact ⟨_,Scheme.Spec_stalkClosedPointTo_fromSpecStalk f⟩
  obtain ⟨i,hi⟩ := aux _ h
  refine ⟨i,(cancel_mono V.ι).mp ?_⟩
  rw [Category.assoc,Scheme.Opens.fromSpecStalkOfMem_ι]
  exact hi

end HodgeAtoms.Stack
