module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.EquivariantConeChartRestriction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.EquivariantConeChartRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.pointedPullbackScalarProjection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.pointedPullbackScalarProjection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.pullbackScalar
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.pullbackScalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.pullbackZero
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.pullbackZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.squareOverSourceAndZero
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.squareOverSourceAndZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.squareScalar
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.squareScalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.scalarComparisonSquareCommutes
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.scalarComparisonSquareCommutes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_pullback_zero_projection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_pullback_zero_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_action_lift_data_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.two_fibre_product_universal_comm_app

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "fibre(" Z ", " T ")" => (Z).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "fst[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g
local notation "snd[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g

/-! ### The laws of the pulled-back action relative to the first projection -/

section Laws

universe u

variable {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : HodgeAtoms.Cones.PointedContractingA1Action X Z q p)
    (t : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ground : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (overGround : t ≫ p ≅ ground)

/-- The zero comparison with the first projection lies over `X`. -/
theorem pullbackZeroProjection_over (T : Scheme.{u}) (y : fibre(Y, T)) :
    atTest(q, T).map
        (((A.pullbackZeroProjection t ground overGround).hom.as.app ⟨op T⟩).toNatTrans.app y) ≫
      (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(t, T).obj y) =
    (atTest((A.pullback t ground overGround).zeroSection, T).obj y).iso.hom ≫
      atTest(t, T).map
        (((A.pullback t ground overGround).zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app y) := by
  let θ := α_ t A.zeroSection q ≪≫ whiskerLeftIso t A.zeroSection_over ≪≫ ρ_ t ≪≫ (λ_ t).symm
  have hθ : (θ.hom.as.app ⟨op T⟩).toNatTrans.app y =
      (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(t, T).obj y) := by
    simp [θ]
    erw [Cat.whiskerLeft_app, Cat.Hom₂.comp_app, Cat.Hom₂.id_app,
      CategoryTheory.Category.comp_id, CategoryTheory.Category.comp_id]
  have h := twoFibreProduct_universal_comm_app.{u, u + 1} q t _ θ
    (twoFibreProductLift.{u, u + 1} q t (t ≫ A.zeroSection) (𝟙 _) θ)
    (A.pullbackZeroProjection t ground overGround)
    (twoFibreProductLift_sndIso.{u, u + 1} q t (t ≫ A.zeroSection) (𝟙 _) θ)
    (twoFibreProductLift_comm.{u, u + 1} q t (t ≫ A.zeroSection) (𝟙 _) θ) ⟨op T⟩ y
  rw [hθ] at h
  exact h

/-- The scalar comparison with the first projection lies over `X`. -/
theorem pointedPullbackScalarProjection_over (T : Scheme.{u}) (s : Γ(T, ⊤))
    (w : fibre(twoFibreProductStack q t, T)) :
    atTest(q, T).map ((pointedPullbackScalarProjection A t ground overGround T s).hom.app w) ≫
      HodgeAtoms.Cones.scalarOverAt q p A.action A.action_over T s w.fst ≫ w.iso.hom =
    (((A.pullback t ground overGround).m T s).obj w).iso.hom ≫
      atTest(t, T).map (HodgeAtoms.Cones.scalarOverAt (S := S) (X := Y) (Z := twoFibreProductStack q t)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q t) ground
        (A.pullback t ground overGround).action
        (A.pullback t ground overGround).action_over T s w) :=
  (A.pullbackActionLiftDataCanonicalRestriction t ground overGround).1 T s w

/-- The scalar comparison with the first projection respects the units. -/
theorem pointedPullbackScalarProjection_unit (T : Scheme.{u})
    (w : fibre(twoFibreProductStack q t, T)) :
    atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t), T).map (((A.pullback t ground overGround).unitIso T).hom.app w) ≫
      (pointedPullbackScalarProjection A t ground overGround T 1).hom.app w =
    (A.unitIso T).hom.app w.fst :=
  (A.pullbackCanonicalComparisons t ground overGround).2.2.2.2.1 T w

/-- The scalar and zero comparisons with the first projection respect the value at zero. -/
theorem pullbackZeroProjection_zero (T : Scheme.{u})
    (w : fibre(twoFibreProductStack q t, T)) :
    atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t), T).map (((A.pullback t ground overGround).zeroIso T).hom.app w) ≫
      ((A.pullbackZeroProjection t ground overGround).hom.as.app ⟨op T⟩).toNatTrans.app w.snd =
    (pointedPullbackScalarProjection A t ground overGround T 0).hom.app w ≫
      (A.zeroIso T).hom.app w.fst ≫ atTest(A.zeroSection, T).map w.iso.hom :=
  (A.pullbackCanonicalComparisons t ground overGround).2.2.2.2.2.1 T w

/-- The scalar comparison with the first projection respects multiplication of scalars. -/
theorem pointedPullbackScalarProjection_assoc (T : Scheme.{u}) (s r : Γ(T, ⊤))
    (w : fibre(twoFibreProductStack q t, T)) :
    (pointedPullbackScalarProjection A t ground overGround T (s * r)).hom.app w ≫
      (A.assocIso T s r).hom.app w.fst =
    atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t), T).map (((A.pullback t ground overGround).assocIso T s r).hom.app w) ≫
      (pointedPullbackScalarProjection A t ground overGround T s).hom.app
        (((A.pullback t ground overGround).m T r).obj w) ≫
      (A.m T s).map ((pointedPullbackScalarProjection A t ground overGround T r).hom.app w) :=
  (A.pullbackCanonicalComparisons t ground overGround).2.2.2.2.2.2.1 T s r w

/-- The scalar comparison with the first projection respects restriction of the test scheme. -/
theorem pointedPullbackScalarProjection_restrict {T T' : Scheme.{u}} (f : T' ⟶ T)
    (s : Γ(T, ⊤)) (w : fibre(twoFibreProductStack q t, T)) :
    (HodgeAtoms.Cones.scalarActionPullbackAt (S := S) (X := Y) (Z := twoFibreProductStack q t)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q t) ground
        (A.pullback t ground overGround).action f s
        ((A.pullback t ground overGround).restrictSection f s) w).fst ≫
      (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        ((pointedPullbackScalarProjection A t ground overGround T s).hom.app w) =
    (pointedPullbackScalarProjection A t ground overGround T' (f.appTop s)).hom.app
        (((twoFibreProductStack q t).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w) ≫
      HodgeAtoms.Cones.scalarActionPullbackAt q p A.action f s (A.restrictSection f s) w.fst :=
  (A.pullbackCanonicalComparisons t ground overGround).2.2.2.2.2.2.2 f s w



end Laws

/-! ### Unfolding lemmas for the chart restriction conditions -/

/-- The scalar comparison square, written out object by object. -/
theorem scalarComparisonSquareCommutes_iff
    {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {a : A ⥤ A} {b : B ⥤ B} {c : C ⥤ C} {d : D ⥤ D}
    {F : A ⥤ B} {G : C ⥤ D} {P : A ⥤ C} {R : B ⥤ D}
    (θ : F ⋙ R ≅ P ⋙ G) (top : a ⋙ F ≅ F ⋙ b) (bottom : c ⋙ G ≅ G ⋙ d)
    (left : a ⋙ P ≅ P ⋙ c) (right : b ⋙ R ≅ R ⋙ d) :
    scalarComparisonSquareCommutes θ top bottom left right ↔ ∀ z : A,
      R.map (top.hom.app z) ≫ right.hom.app (F.obj z) ≫ d.map (θ.hom.app z) =
        θ.hom.app (a.obj z) ≫ G.map (left.hom.app z) ≫ bottom.hom.app (P.obj z) := Iff.rfl

namespace EquivariantConeChartRestrictionWitness

variable
    {X C₀ N : StackInGroupoids.{0}} {B U : Scheme.{0}}
    {πC₀ : C₀.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πN : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {baseMap : X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor}
    {actC₀ : HodgeAtoms.Cones.PointedContractingA1Action X C₀ πC₀ baseMap}
    {actN : HodgeAtoms.Cones.PointedContractingA1Action X N πN baseMap}
    (incl₀ : HodgeAtoms.Cones.EquivariantMorphism actC₀ actN)
    (t : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ground : U ⟶ B) (overGround : t ≫ baseMap ≅ HodgeAtoms.schemeStackMap ground)
    {Q : StackInGroupoids.{0}}
    {πQ : Q.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    {actQ : HodgeAtoms.Cones.PointedContractingA1Action
      (schemeStack U) Q πQ (HodgeAtoms.schemeStackMap ground)}
    (eqQ : HodgeAtoms.Cones.EquivariantMorphism actQ
      (actN.pullback t (HodgeAtoms.schemeStackMap ground) overGround))
    (w : EquivariantConeChartRestrictionWitness incl₀ t ground overGround eqQ)

/-- The scalar square between the local inclusion, `eqQ` and `eqC`, object by object. -/
theorem squareScalar_iff : squareScalar incl₀ t ground overGround eqQ w ↔
    ∀ (T : Scheme.{0}) (s : Γ(T, ⊤))
      (z : fibre(twoFibreProductStack πC₀ t, T)),
      atTest(eqQ.φ, T).map ((w.eqLocal.actMod T s).hom.app z) ≫
        (eqQ.actMod T s).hom.app (atTest(w.eqLocal.φ, T).obj z) ≫
        ((actN.pullback t (HodgeAtoms.schemeStackMap ground) overGround).m T s).map
          ((w.square.hom.as.app ⟨op T⟩).toNatTrans.app z) =
      (w.square.hom.as.app ⟨op T⟩).toNatTrans.app
          (((actC₀.pullback t (HodgeAtoms.schemeStackMap ground) overGround).m T s).obj z) ≫
        (w.eqC.actMod T s).hom.app z := Iff.rfl

/-- The base and zero-section equations of the square between `eqLocal`, `eqQ` and `eqC`. -/
theorem squareOverSourceAndZero_iff : squareOverSourceAndZero incl₀ t ground overGround eqQ w ↔
    whiskerRightIso w.square snd[πN, t] ≪≫ w.eqC.overX =
      associator w.eqLocal.φ eqQ.φ snd[πN, t] ≪≫
        whiskerLeftIso w.eqLocal.φ eqQ.overX ≪≫ w.eqLocal.overX ∧
    whiskerLeftIso (actC₀.pullback t (HodgeAtoms.schemeStackMap ground) overGround).zeroSection
        w.square ≪≫ w.eqC.zeroMod =
      (associator (actC₀.pullback t (HodgeAtoms.schemeStackMap ground) overGround).zeroSection
          w.eqLocal.φ eqQ.φ).symm ≪≫
        whiskerRightIso w.eqLocal.zeroMod eqQ.φ ≪≫ eqQ.zeroMod := Iff.rfl

/-- The pulled-back zero sections give the same comparison along both routes. -/
theorem pullbackZero_iff : pullbackZero incl₀ t ground overGround eqQ w ↔
    (associator (actC₀.pullback t (HodgeAtoms.schemeStackMap ground) overGround).zeroSection
        w.eqC.φ fst[πN, t]).symm ≪≫
      whiskerRightIso w.eqC.zeroMod fst[πN, t] ≪≫
      actN.pullbackZeroProjection t (HodgeAtoms.schemeStackMap ground) overGround =
    whiskerLeftIso (actC₀.pullback t (HodgeAtoms.schemeStackMap ground) overGround).zeroSection
        w.left ≪≫
      (associator _ fst[πC₀, t] incl₀.φ).symm ≪≫
      whiskerRightIso (actC₀.pullbackZeroProjection t (HodgeAtoms.schemeStackMap ground) overGround)
        incl₀.φ ≪≫
      associator t actC₀.zeroSection incl₀.φ ≪≫ whiskerLeftIso t incl₀.zeroMod := Iff.rfl

/-- The pulled-back scalar comparisons give a commuting square, object by object. -/
theorem pullbackScalar_iff : pullbackScalar incl₀ t ground overGround eqQ w ↔
    ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : fibre(twoFibreProductStack πC₀ t, T)),
      atTest(fst[πN, t], T).map ((w.eqC.actMod T s).hom.app z) ≫
        (pointedPullbackScalarProjection actN t (HodgeAtoms.schemeStackMap ground) overGround
          T s).hom.app (atTest(w.eqC.φ, T).obj z) ≫
        (actN.m T s).map ((w.left.hom.as.app ⟨op T⟩).toNatTrans.app z) =
      (w.left.hom.as.app ⟨op T⟩).toNatTrans.app
          (((actC₀.pullback t (HodgeAtoms.schemeStackMap ground) overGround).m T s).obj z) ≫
        atTest(incl₀.φ, T).map
          ((pointedPullbackScalarProjection actC₀ t (HodgeAtoms.schemeStackMap ground) overGround
            T s).hom.app z) ≫
        (incl₀.actMod T s).hom.app (atTest(fst[πC₀, t], T).obj z) := by
  have h : ∀ (T : Scheme.{0}) (z : fibre(twoFibreProductStack πC₀ t, T)),
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp w.left ⟨op T⟩)).hom.app z =
        (w.left.hom.as.app ⟨op T⟩).toNatTrans.app z := fun T z => by
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  have h0 : pullbackScalar incl₀ t ground overGround eqQ w ↔
    ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : fibre(twoFibreProductStack πC₀ t, T)),
      atTest(fst[πN, t], T).map ((w.eqC.actMod T s).hom.app z) ≫
        (pointedPullbackScalarProjection actN t (HodgeAtoms.schemeStackMap ground) overGround
          T s).hom.app (atTest(w.eqC.φ, T).obj z) ≫
        (actN.m T s).map ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp w.left ⟨op T⟩)).hom.app z) =
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp w.left ⟨op T⟩)).hom.app
          (((actC₀.pullback t (HodgeAtoms.schemeStackMap ground) overGround).m T s).obj z) ≫
        atTest(incl₀.φ, T).map
          ((pointedPullbackScalarProjection actC₀ t (HodgeAtoms.schemeStackMap ground) overGround
            T s).hom.app z) ≫
        (incl₀.actMod T s).hom.app (atTest(fst[πC₀, t], T).obj z) := Iff.rfl
  refine h0.trans (forall_congr' fun T => forall_congr' fun s => forall_congr' fun z => ?_)
  rw [h, h]

end EquivariantConeChartRestrictionWitness

end HodgeAtoms.Stack
