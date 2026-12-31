module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pullback_assoc_coherence_map_merge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pentagon_fst_mid_l1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pentagon_fst_mid_l2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pentagon_fst_mid_r2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_mul_over_bullet
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_unit_outer_bullet
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_unit_outer_fst_abstract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_unit_outer_snd_abstract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_unit_inner_bullet
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_unit_inner_fst_abstract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_unit_inner_snd_abstract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pentagon_bullet
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pentagon_snd_gen_abstract

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
local notation "fibre(" X ", " T ")" => (X).toSchPseudofunctor.obj ⟨op T⟩
set_option hygiene false in
local notation "over(" T ", " s ", " w ")" =>
  scalarOverAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 maps.2.2 T s w

set_option backward.isDefEq.respectTransparency false in
/-- Associativity pentagon, first projection, left half, second part, over abstract functors. -/
private theorem pullbackAssocCoherencePentagonFstL2Abstract
    {C₁ C₂ : Type*} [CategoryTheory.Category C₁] [CategoryTheory.Category C₂]
    {Fst : C₁ ⥤ C₂}
    {mr ms mt mst mA : C₁ ⥤ C₁}
    {Amr Ams Amt Amst AmA : C₂ ⥤ C₂}
    (Pr : mr ⋙ Fst ≅ Fst ⋙ Amr) (Ps : ms ⋙ Fst ≅ Fst ⋙ Ams)
    (Pt : mt ⋙ Fst ≅ Fst ⋙ Amt) (Pst : mst ⋙ Fst ≅ Fst ⋙ Amst)
    (PA : mA ⋙ Fst ≅ Fst ⋙ AmA)
    (Aa1 : AmA ≅ Amst ⋙ Amr) (Aa2 : Amst ≅ Amt ⋙ Ams)
    {z : C₁}
    (c1 : (mA).obj z ⟶ ((mst ⋙ mr).obj z))
    (c2 : (mst).obj z ⟶ ((mt ⋙ ms).obj z))
    (hCF1 : Fst.map c1 ≫ Pr.hom.app ((mst).obj z) ≫ Amr.map (Pst.hom.app z) =
      PA.hom.app z ≫ Aa1.hom.app (Fst.obj z))
    (hCF2 : Fst.map c2 ≫ Ps.hom.app ((mt).obj z) ≫ Ams.map (Pt.hom.app z) =
      Pst.hom.app z ≫ Aa2.hom.app (Fst.obj z)) :
    Fst.map c1 ≫ Pr.hom.app ((mst).obj z) ≫ Amr.map (Fst.map c2) ≫
        Amr.map (Ps.hom.app ((mt).obj z)) ≫
        Amr.map (Ams.map (Pt.hom.app z)) =
      PA.hom.app z ≫ Aa1.hom.app (Fst.obj z) ≫
        Amr.map (Aa2.hom.app (Fst.obj z)) := by
  simp only [← Functor.map_comp, Category.assoc]
  rw [hCF2]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hCF1]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency false in
/-- Transport of a scalar equality through the first-projection identification. -/
private theorem pullbackCoherenceEqMProj
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let D := actionDomain Y W qY pY
    let line := HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
    let proj := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} line pY) qY
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s),
    ∀ (T : Scheme.{u}) {c₁ c₂ : Γ(T, ⊤)} (h : c₁ = c₂)
      (w : fibre(W, T)),
      atTest(first, T).map (eqToHom (congrArg (fun c => (m T c).obj w) h)) ≫
          (mProj T c₂).hom.app w =
        (mProj T c₁).hom.app w ≫
          eqToHom (congrArg (fun c => (A.m T c).obj w.fst) h) := by
  intro W qY _ line _ maps first m mProj
  intro T c₁ c₂ h w
  subst h
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Transport of a scalar equality through the over-Y comparison. -/
private theorem pullbackCoherenceEqOver
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let D := actionDomain Y W qY pY
    let line := HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
    let proj := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} line pY) qY
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (T : Scheme.{u}) {c₁ c₂ : Γ(T, ⊤)} (h : c₁ = c₂)
      (w : fibre(W, T)),
      atTest(qY, T).map (eqToHom (congrArg (fun c => (m T c).obj w) h)) ≫
          over(T, c₂, w) =
        over(T, c₁, w) := by
  intro W qY _ line _ maps first m
  intro T c₁ c₂ h w
  subst h
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The unit inverse through the first projection. -/
private theorem pullbackCoherenceFunitInv
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let D := actionDomain Y W qY pY
    let line := HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
    let proj := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} line pY) qY
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s)
      (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre(W, T)) ≅ m T 1)
      (hUnitProj : ∀ (T : Scheme.{u}) (w : fibre(W, T)),
        atTest(first, T).map ((unitIso T).hom.app w) ≫ (mProj T 1).hom.app w =
          (A.unitIso T).hom.app w.fst),
    ∀ (T : Scheme.{u}) (w : fibre(W, T)),
      atTest(first, T).map ((unitIso T).inv.app w) =
        (mProj T 1).hom.app w ≫ (A.unitIso T).inv.app w.fst := by
  intro W qY _ line _ maps first m mProj unitIso hUnitProj
  intro T w
  apply (cancel_epi (atTest(first, T).map ((unitIso T).hom.app w))).mp
  calc atTest(first, T).map ((unitIso T).hom.app w) ≫
          atTest(first, T).map ((unitIso T).inv.app w)
      = atTest(first, T).map ((unitIso T).hom.app w ≫ (unitIso T).inv.app w) := by
        rw [Functor.map_comp]
    _ = 𝟙 _ := by simp
    _ = atTest(first, T).map ((unitIso T).hom.app w) ≫
          ((mProj T 1).hom.app w ≫ (A.unitIso T).inv.app w.fst) := by
        rw [← Category.assoc, hUnitProj T w]
        exact (Iso.hom_inv_id_app (A.unitIso T) w.fst).symm

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the pullback over-comparison at a variable morphism. -/
private theorem pullbackCoherenceOverRaw
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let D := actionDomain Y W qY pY
    let line := HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
    let proj := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} line pY) qY
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (T : Scheme.{u}) (s : Γ(T, ⊤))
      {a b : fibre(W, T)} (ψ : a ⟶ b),
      atTest(qY, T).map ((m T s).map ψ) ≫ over(T, s, b) =
        over(T, s, a) ≫ atTest(qY, T).map ψ := by
  intro W qY _ line _ maps first m
  intro T s a b ψ
  simpa [over, scalarOverAt, m, qY,
    TauCeti.Stack.twoFiberProduct.snd,
    scalarSectionOnTest,
    CategoricalPullback.π₂_map] using
    (maps.2.2.hom.as.app ⟨op T⟩).toNatTrans.naturality
      ((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s).map ψ)

set_option backward.isDefEq.respectTransparency false in
/-- First-projection law for the packaged multiplication comparison. -/
private theorem pullbackCoherenceCf
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let D := actionDomain Y W qY pY
    let line := HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
    let proj := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} line pY) qY
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s)
      (component : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
          (m T (s * t)).obj w ≅ ((m T t) ⋙ (m T s)).obj w)
      (hCompFirst : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
        atTest(first, T).map ((component T s t w).hom) ≫
          (mProj T s).hom.app ((m T t).obj w) ≫
          (A.m T s).map ((mProj T t).hom.app w) =
          (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst)
      (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
          m T (s * t) ≅ m T t ⋙ m T s)
      (hApp : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
        (assocIso T s t).hom.app w = (component T s t w).hom),
    ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
      atTest(first, T).map ((assocIso T s t).hom.app w) ≫
          (mProj T s).hom.app ((m T t).obj w) ≫
          (A.m T s).map ((mProj T t).hom.app w) =
        (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst := by
  intro W qY _ line _ maps first m mProj component hCompFirst assocIso hApp
  intro T s t w
  rw [hApp T s t w]
  exact hCompFirst T s t w

set_option backward.isDefEq.respectTransparency false in
/-- Over-Y law for the packaged multiplication comparison. -/
private theorem pullbackCoherenceCo
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let D := actionDomain Y W qY pY
    let line := HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
    let proj := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} line pY) qY
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
      ∀ (component : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
          (m T (s * t)).obj w ≅ ((m T t) ⋙ (m T s)).obj w)
      (hCompOver : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (z : fibre(W, T)),
        atTest(qY, T).map ((component T s t z).hom) ≫
          over(T, s, (m T t).obj z) ≫ over(T, t, z) = over(T, s * t, z))
      (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
          m T (s * t) ≅ m T t ⋙ m T s)
      (hApp : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
        (assocIso T s t).hom.app w = (component T s t w).hom),
    ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
      atTest(qY, T).map ((assocIso T s t).hom.app w) ≫
          over(T, s, (m T t).obj w) ≫ over(T, t, w) =
        over(T, s * t, w) := by
  intro W qY _ line _ maps first m component hCompOver assocIso hApp
  intro T s t w
  rw [hApp T s t w]
  exact hCompOver T s t w

set_option backward.isDefEq.respectTransparency false in
/-- The over-Y comparisons are isomorphisms. -/
private theorem pullbackCoherenceIsoOver
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let D := actionDomain Y W qY pY
    let line := HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
    let proj := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} line pY) qY
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(W, T)),
      IsIso (over(T, s, w)) := by
  intro W qY _ line _ maps first m
  intro T s w
  exact ⟨(maps.2.2.inv.as.app ⟨op T⟩).toNatTrans.app
      ((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s).obj w),
    congrArg (fun t => (t.as.app ⟨op T⟩).toNatTrans.app
      ((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s).obj w))
      maps.2.2.hom_inv_id,
    congrArg (fun t => (t.as.app ⟨op T⟩).toNatTrans.app
      ((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s).obj w))
      maps.2.2.inv_hom_id⟩


set_option backward.isDefEq.respectTransparency false in
/-- Associativity pentagon, first projection, left half, over abstract functors. -/
private theorem pullbackAssocCoherencePentagonFstLAbstract
    {C₁ C₂ : Type*} [CategoryTheory.Category C₁] [CategoryTheory.Category C₂]
    {Fst : C₁ ⥤ C₂}
    {mr ms mt mst mA : C₁ ⥤ C₁}
    {Amr Ams Amt Amst AmA : C₂ ⥤ C₂}
    (Pr : mr ⋙ Fst ≅ Fst ⋙ Amr) (Ps : ms ⋙ Fst ≅ Fst ⋙ Ams)
    (Pt : mt ⋙ Fst ≅ Fst ⋙ Amt) (Pst : mst ⋙ Fst ≅ Fst ⋙ Amst)
    (PA : mA ⋙ Fst ≅ Fst ⋙ AmA)
    (Aa1 : AmA ≅ Amst ⋙ Amr) (Aa2 : Amst ≅ Amt ⋙ Ams)
    {z : C₁}
    (c1 : (mA).obj z ⟶ ((mst ⋙ mr).obj z))
    (c2 : (mst).obj z ⟶ ((mt ⋙ ms).obj z))
    (hCF1 : Fst.map c1 ≫ Pr.hom.app ((mst).obj z) ≫ Amr.map (Pst.hom.app z) =
      PA.hom.app z ≫ Aa1.hom.app (Fst.obj z))
    (hCF2 : Fst.map c2 ≫ Ps.hom.app ((mt).obj z) ≫ Ams.map (Pt.hom.app z) =
      Pst.hom.app z ≫ Aa2.hom.app (Fst.obj z))
    (hNatPr : Fst.map ((mr).map c2) ≫ Pr.hom.app ((ms).obj ((mt).obj z)) =
      Pr.hom.app ((mst).obj z) ≫ Amr.map (Fst.map c2)) :
    Fst.map (c1 ≫ (mr).map c2) ≫
        (Pr.hom.app ((ms).obj ((mt).obj z)) ≫
        Amr.map (Ps.hom.app ((mt).obj z)) ≫
        Amr.map (Ams.map (Pt.hom.app z))) =
      PA.hom.app z ≫ Aa1.hom.app (Fst.obj z) ≫
        Amr.map (Aa2.hom.app (Fst.obj z)) := by
  calc Fst.map (c1 ≫ (mr).map c2) ≫
          (Pr.hom.app ((ms).obj ((mt).obj z)) ≫
          Amr.map (Ps.hom.app ((mt).obj z)) ≫
          Amr.map (Ams.map (Pt.hom.app z)))
      = Fst.map c1 ≫ Fst.map ((mr).map c2) ≫
          Pr.hom.app ((ms).obj ((mt).obj z)) ≫
          Amr.map (Ps.hom.app ((mt).obj z)) ≫
          Amr.map (Ams.map (Pt.hom.app z)) := by
        simp only [Functor.map_comp, Category.assoc]
    _ = Fst.map c1 ≫ Pr.hom.app ((mst).obj z) ≫
          Amr.map (Fst.map c2) ≫
          Amr.map (Ps.hom.app ((mt).obj z)) ≫
          Amr.map (Ams.map (Pt.hom.app z)) := by
        rw [reassoc_of% hNatPr]
    _ = PA.hom.app z ≫ Aa1.hom.app (Fst.obj z) ≫
          Amr.map (Aa2.hom.app (Fst.obj z)) := by
        simp only [← Functor.map_comp, Category.assoc]
        rw [hCF2]
        simp only [Functor.map_comp, Category.assoc]
        rw [reassoc_of% hCF1]

set_option backward.isDefEq.respectTransparency false in
/-- Associativity pentagon, first projection, right half, over abstract functors. -/
private theorem pullbackAssocCoherencePentagonFstRAbstract
    {C₁ C₂ : Type*} [CategoryTheory.Category C₁] [CategoryTheory.Category C₂]
    {Fst : C₁ ⥤ C₂}
    {mr ms mt mrs mA mB : C₁ ⥤ C₁}
    {Amr Ams Amt Amst Amrs AmA AmB : C₂ ⥤ C₂}
    (Pr : mr ⋙ Fst ≅ Fst ⋙ Amr) (Ps : ms ⋙ Fst ≅ Fst ⋙ Ams)
    (Pt : mt ⋙ Fst ≅ Fst ⋙ Amt) (Prs : mrs ⋙ Fst ≅ Fst ⋙ Amrs)
    (PA : mA ⋙ Fst ≅ Fst ⋙ AmA) (PB : mB ⋙ Fst ≅ Fst ⋙ AmB)
    (Aa1 : AmA ≅ Amst ⋙ Amr) (Aa2 : Amst ≅ Amt ⋙ Ams)
    (Aa3 : AmB ≅ Amt ⋙ Amrs) (Aa4 : Amrs ≅ Ams ⋙ Amr)
    {z : C₁} {e : (mA).obj z ⟶ (mB).obj z}
    {eA : (AmA).obj (Fst.obj z) ⟶ (AmB).obj (Fst.obj z)}
    (c3 : (mB).obj z ⟶ ((mt ⋙ mrs).obj z))
    (c4 : (mrs).obj ((mt).obj z) ⟶ ((ms ⋙ mr).obj ((mt).obj z)))
    (hCF3 : Fst.map c3 ≫ Prs.hom.app ((mt).obj z) ≫ Amrs.map (Pt.hom.app z) =
      PB.hom.app z ≫ Aa3.hom.app (Fst.obj z))
    (hCF4 : Fst.map c4 ≫ Pr.hom.app ((ms).obj ((mt).obj z)) ≫
        Amr.map (Ps.hom.app ((mt).obj z)) =
      Prs.hom.app ((mt).obj z) ≫ Aa4.hom.app (Fst.obj ((mt).obj z)))
    (hNatAa : Aa4.hom.app (Fst.obj ((mt).obj z)) ≫
        Amr.map (Ams.map (Pt.hom.app z)) =
      Amrs.map (Pt.hom.app z) ≫ Aa4.hom.app ((Amt).obj (Fst.obj z)))
    (hApent : Aa1.hom.app (Fst.obj z) ≫ Amr.map (Aa2.hom.app (Fst.obj z)) =
      eA ≫ Aa3.hom.app (Fst.obj z) ≫ Aa4.hom.app ((Amt).obj (Fst.obj z)))
    (hEq : Fst.map e ≫ PB.hom.app z = PA.hom.app z ≫ eA) :
    Fst.map (e ≫ c3 ≫ c4) ≫
        (Pr.hom.app ((ms).obj ((mt).obj z)) ≫
        Amr.map (Ps.hom.app ((mt).obj z)) ≫
        Amr.map (Ams.map (Pt.hom.app z))) =
      PA.hom.app z ≫ Aa1.hom.app (Fst.obj z) ≫
        Amr.map (Aa2.hom.app (Fst.obj z)) := by
  calc Fst.map (e ≫ c3 ≫ c4) ≫
          (Pr.hom.app ((ms).obj ((mt).obj z)) ≫
          Amr.map (Ps.hom.app ((mt).obj z)) ≫
          Amr.map (Ams.map (Pt.hom.app z)))
      = Fst.map e ≫ Fst.map c3 ≫ Fst.map c4 ≫
          Pr.hom.app ((ms).obj ((mt).obj z)) ≫
          Amr.map (Ps.hom.app ((mt).obj z)) ≫
          Amr.map (Ams.map (Pt.hom.app z)) := by
        simp only [Functor.map_comp, Category.assoc]
    _ = Fst.map e ≫ Fst.map c3 ≫ Prs.hom.app ((mt).obj z) ≫
          Aa4.hom.app (Fst.obj ((mt).obj z)) ≫
          Amr.map (Ams.map (Pt.hom.app z)) := by
        rw [reassoc_of% hCF4]
    _ = Fst.map e ≫ Fst.map c3 ≫ Prs.hom.app ((mt).obj z) ≫
          Amrs.map (Pt.hom.app z) ≫
          Aa4.hom.app ((Amt).obj (Fst.obj z)) := by
        rw [hNatAa]
    _ = PA.hom.app z ≫ eA ≫ Aa3.hom.app (Fst.obj z) ≫
          Aa4.hom.app ((Amt).obj (Fst.obj z)) := by
        rw [reassoc_of% hCF3, reassoc_of% hEq]
    _ = PA.hom.app z ≫ Aa1.hom.app (Fst.obj z) ≫
          Amr.map (Aa2.hom.app (Fst.obj z)) := by
        rw [← hApent]

set_option backward.isDefEq.respectTransparency false in
/-- Associativity pentagon, second projection, left half, over abstract functors. -/
private theorem pullbackAssocCoherencePentagonSndLAbstract
    {C₁ C₃ : Type*} [CategoryTheory.Category C₁] [CategoryTheory.Category C₃]
    {Q : C₁ ⥤ C₃}
    {mr ms mt mst mA : C₁ ⥤ C₁}
    (Or : ∀ w : C₁, Q.obj ((mr).obj w) ⟶ Q.obj w)
    (Os : ∀ w : C₁, Q.obj ((ms).obj w) ⟶ Q.obj w)
    (Ot : ∀ w : C₁, Q.obj ((mt).obj w) ⟶ Q.obj w)
    (Ost : ∀ w : C₁, Q.obj ((mst).obj w) ⟶ Q.obj w)
    (OA : ∀ w : C₁, Q.obj ((mA).obj w) ⟶ Q.obj w)
    {z : C₁}
    (c1 : (mA).obj z ⟶ ((mst ⋙ mr).obj z))
    (c2 : (mst).obj z ⟶ ((mt ⋙ ms).obj z))
    (hCO1 : Q.map c1 ≫ Or ((mst).obj z) ≫ Ost z = OA z)
    (hCO2 : Q.map c2 ≫ Os ((mt).obj z) ≫ Ot z = Ost z)
    (hOverC : Q.map ((mr).map c2) ≫ Or ((ms).obj ((mt).obj z)) =
      Or ((mst).obj z) ≫ Q.map c2) :
    Q.map (c1 ≫ (mr).map c2) ≫
        (Or ((ms).obj ((mt).obj z)) ≫ Os ((mt).obj z) ≫ Ot z) = OA z := by
  calc Q.map (c1 ≫ (mr).map c2) ≫
          (Or ((ms).obj ((mt).obj z)) ≫ Os ((mt).obj z) ≫ Ot z)
      = Q.map c1 ≫ Q.map ((mr).map c2) ≫
          Or ((ms).obj ((mt).obj z)) ≫ Os ((mt).obj z) ≫ Ot z := by
        simp only [Functor.map_comp, Category.assoc]
    _ = Q.map c1 ≫ Or ((mst).obj z) ≫ Q.map c2 ≫
          Os ((mt).obj z) ≫ Ot z := by
        rw [reassoc_of% hOverC]
    _ = Q.map c1 ≫ Or ((mst).obj z) ≫ Ost z := by
        rw [hCO2]
    _ = OA z := hCO1

set_option backward.isDefEq.respectTransparency false in
/-- Associativity pentagon, second projection, right half, over abstract functors. -/
private theorem pullbackAssocCoherencePentagonSndRAbstract
    {C₁ C₃ : Type*} [CategoryTheory.Category C₁] [CategoryTheory.Category C₃]
    {Q : C₁ ⥤ C₃}
    {mr ms mt mrs mA mB : C₁ ⥤ C₁}
    (Or : ∀ w : C₁, Q.obj ((mr).obj w) ⟶ Q.obj w)
    (Os : ∀ w : C₁, Q.obj ((ms).obj w) ⟶ Q.obj w)
    (Ot : ∀ w : C₁, Q.obj ((mt).obj w) ⟶ Q.obj w)
    (Ors : ∀ w : C₁, Q.obj ((mrs).obj w) ⟶ Q.obj w)
    (OA : ∀ w : C₁, Q.obj ((mA).obj w) ⟶ Q.obj w)
    (OB : ∀ w : C₁, Q.obj ((mB).obj w) ⟶ Q.obj w)
    {z : C₁} {e : (mA).obj z ⟶ (mB).obj z}
    (c3 : (mB).obj z ⟶ ((mt ⋙ mrs).obj z))
    (c4 : (mrs).obj ((mt).obj z) ⟶ ((ms ⋙ mr).obj ((mt).obj z)))
    (hCO3 : Q.map c3 ≫ Ors ((mt).obj z) ≫ Ot z = OB z)
    (hCO4 : Q.map c4 ≫ Or ((ms).obj ((mt).obj z)) ≫ Os ((mt).obj z) =
      Ors ((mt).obj z))
    (hEq : Q.map e ≫ OB z = OA z) :
    Q.map (e ≫ c3 ≫ c4) ≫
        (Or ((ms).obj ((mt).obj z)) ≫ Os ((mt).obj z) ≫ Ot z) = OA z := by
  calc Q.map (e ≫ c3 ≫ c4) ≫
          (Or ((ms).obj ((mt).obj z)) ≫ Os ((mt).obj z) ≫ Ot z)
      = Q.map e ≫ Q.map c3 ≫ Q.map c4 ≫
          Or ((ms).obj ((mt).obj z)) ≫ Os ((mt).obj z) ≫ Ot z := by
        simp only [Functor.map_comp, Category.assoc]
    _ = Q.map e ≫ Q.map c3 ≫ Ors ((mt).obj z) ≫ Ot z := by
        rw [reassoc_of% hCO4]
    _ = Q.map e ≫ OB z := by
        rw [hCO3]
    _ = OA z := hEq



set_option backward.isDefEq.respectTransparency false in
/-- Associativity pentagon, first projection, left half, first part, over abstract functors. -/
private theorem pullbackAssocCoherencePentagonFstL1Abstract
    {C₁ C₂ : Type*} [CategoryTheory.Category C₁] [CategoryTheory.Category C₂]
    {Fst : C₁ ⥤ C₂}
    {mr ms mt mst mA : C₁ ⥤ C₁}
    {Amr Ams Amt Amst : C₂ ⥤ C₂}
    (Pr : mr ⋙ Fst ≅ Fst ⋙ Amr) (Ps : ms ⋙ Fst ≅ Fst ⋙ Ams)
    (Pt : mt ⋙ Fst ≅ Fst ⋙ Amt) (Pst : mst ⋙ Fst ≅ Fst ⋙ Amst)
    {z : C₁}
    (c1 : (mA).obj z ⟶ ((mst ⋙ mr).obj z))
    (c2 : (mst).obj z ⟶ ((mt ⋙ ms).obj z))
    (hNatPr : Fst.map ((mr).map c2) ≫ Pr.hom.app ((ms).obj ((mt).obj z)) =
      Pr.hom.app ((mst).obj z) ≫ Amr.map (Fst.map c2)) :
    Fst.map (c1 ≫ (mr).map c2) ≫
        (Pr.hom.app ((ms).obj ((mt).obj z)) ≫
        Amr.map (Ps.hom.app ((mt).obj z)) ≫
        Amr.map (Ams.map (Pt.hom.app z))) =
      Fst.map c1 ≫ Pr.hom.app ((mst).obj z) ≫ Amr.map (Fst.map c2) ≫
        Amr.map (Ps.hom.app ((mt).obj z)) ≫
        Amr.map (Ams.map (Pt.hom.app z)) := by
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hNatPr]

set_option backward.isDefEq.respectTransparency false in
/-- Associativity pentagon, first projection, right half, first part, over abstract functors. -/
private theorem pullbackAssocCoherencePentagonFstR1Abstract
    {C₁ C₂ : Type*} [CategoryTheory.Category C₁] [CategoryTheory.Category C₂]
    {Fst : C₁ ⥤ C₂}
    {mr ms mt mrs mA mB : C₁ ⥤ C₁}
    {Amr Ams Amt Amrs : C₂ ⥤ C₂}
    (Pr : mr ⋙ Fst ≅ Fst ⋙ Amr) (Ps : ms ⋙ Fst ≅ Fst ⋙ Ams)
    (Pt : mt ⋙ Fst ≅ Fst ⋙ Amt) (Prs : mrs ⋙ Fst ≅ Fst ⋙ Amrs)
    (Aa4 : Amrs ≅ Ams ⋙ Amr)
    {z : C₁} {e : (mA).obj z ⟶ (mB).obj z}
    (c3 : (mB).obj z ⟶ ((mt ⋙ mrs).obj z))
    (c4 : (mrs).obj ((mt).obj z) ⟶ ((ms ⋙ mr).obj ((mt).obj z)))
    (hCF4 : Fst.map c4 ≫ Pr.hom.app ((ms).obj ((mt).obj z)) ≫
        Amr.map (Ps.hom.app ((mt).obj z)) =
      Prs.hom.app ((mt).obj z) ≫ Aa4.hom.app (Fst.obj ((mt).obj z)))
    (hNatAa : Aa4.hom.app (Fst.obj ((mt).obj z)) ≫
        Amr.map (Ams.map (Pt.hom.app z)) =
      Amrs.map (Pt.hom.app z) ≫ Aa4.hom.app ((Amt).obj (Fst.obj z))) :
    Fst.map (e ≫ c3 ≫ c4) ≫
        (Pr.hom.app ((ms).obj ((mt).obj z)) ≫
        Amr.map (Ps.hom.app ((mt).obj z)) ≫
        Amr.map (Ams.map (Pt.hom.app z))) =
      Fst.map e ≫ Fst.map c3 ≫ Prs.hom.app ((mt).obj z) ≫
        Amrs.map (Pt.hom.app z) ≫ Aa4.hom.app ((Amt).obj (Fst.obj z)) := by
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hCF4, hNatAa]

set_option backward.isDefEq.respectTransparency false in
/-- Associativity pentagon, first projection, right half, second part, over abstract functors. -/
private theorem pullbackAssocCoherencePentagonFstR2Abstract
    {C₁ C₂ : Type*} [CategoryTheory.Category C₁] [CategoryTheory.Category C₂]
    {Fst : C₁ ⥤ C₂}
    {mt mrs mA mB : C₁ ⥤ C₁}
    {Amr Ams Amt Amst Amrs AmA AmB : C₂ ⥤ C₂}
    (Pt : mt ⋙ Fst ≅ Fst ⋙ Amt) (Prs : mrs ⋙ Fst ≅ Fst ⋙ Amrs)
    (PA : mA ⋙ Fst ≅ Fst ⋙ AmA) (PB : mB ⋙ Fst ≅ Fst ⋙ AmB)
    (Aa1 : AmA ≅ Amst ⋙ Amr) (Aa2 : Amst ≅ Amt ⋙ Ams)
    (Aa3 : AmB ≅ Amt ⋙ Amrs) (Aa4 : Amrs ≅ Ams ⋙ Amr)
    {z : C₁} {e : (mA).obj z ⟶ (mB).obj z}
    {eA : (AmA).obj (Fst.obj z) ⟶ (AmB).obj (Fst.obj z)}
    (c3 : (mB).obj z ⟶ ((mt ⋙ mrs).obj z))
    (hCF3 : Fst.map c3 ≫ Prs.hom.app ((mt).obj z) ≫ Amrs.map (Pt.hom.app z) =
      PB.hom.app z ≫ Aa3.hom.app (Fst.obj z))
    (hApent : Aa1.hom.app (Fst.obj z) ≫ Amr.map (Aa2.hom.app (Fst.obj z)) =
      eA ≫ Aa3.hom.app (Fst.obj z) ≫ Aa4.hom.app ((Amt).obj (Fst.obj z)))
    (hEq : Fst.map e ≫ PB.hom.app z = PA.hom.app z ≫ eA) :
    Fst.map e ≫ Fst.map c3 ≫ Prs.hom.app ((mt).obj z) ≫
        Amrs.map (Pt.hom.app z) ≫ Aa4.hom.app ((Amt).obj (Fst.obj z)) =
      PA.hom.app z ≫ Aa1.hom.app (Fst.obj z) ≫
        Amr.map (Aa2.hom.app (Fst.obj z)) := by
  rw [reassoc_of% hCF3, reassoc_of% hEq, ← hApent]

set_option backward.isDefEq.respectTransparency false in
/-- Associativity pentagon, second projection, left half, first part, over abstract functors. -/
private theorem pullbackAssocCoherencePentagonSndL1Abstract
    {C₁ C₃ : Type*} [CategoryTheory.Category C₁] [CategoryTheory.Category C₃]
    {Q : C₁ ⥤ C₃}
    {mr ms mt mst mA : C₁ ⥤ C₁}
    (Or : ∀ w : C₁, Q.obj ((mr).obj w) ⟶ Q.obj w)
    (Os : ∀ w : C₁, Q.obj ((ms).obj w) ⟶ Q.obj w)
    (Ot : ∀ w : C₁, Q.obj ((mt).obj w) ⟶ Q.obj w)
    {z : C₁}
    (c1 : (mA).obj z ⟶ ((mst ⋙ mr).obj z))
    (c2 : (mst).obj z ⟶ ((mt ⋙ ms).obj z))
    (hOverC : Q.map ((mr).map c2) ≫ Or ((ms).obj ((mt).obj z)) =
      Or ((mst).obj z) ≫ Q.map c2) :
    Q.map (c1 ≫ (mr).map c2) ≫
        (Or ((ms).obj ((mt).obj z)) ≫ Os ((mt).obj z) ≫ Ot z) =
      Q.map c1 ≫ Or ((mst).obj z) ≫ Q.map c2 ≫ Os ((mt).obj z) ≫ Ot z := by
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hOverC]

set_option backward.isDefEq.respectTransparency false in
/-- Associativity pentagon, second projection, left half, second part, over abstract functors. -/
private theorem pullbackAssocCoherencePentagonSndL2Abstract
    {C₁ C₃ : Type*} [CategoryTheory.Category C₁] [CategoryTheory.Category C₃]
    {Q : C₁ ⥤ C₃}
    {mr ms mt mst mA : C₁ ⥤ C₁}
    (Or : ∀ w : C₁, Q.obj ((mr).obj w) ⟶ Q.obj w)
    (Os : ∀ w : C₁, Q.obj ((ms).obj w) ⟶ Q.obj w)
    (Ot : ∀ w : C₁, Q.obj ((mt).obj w) ⟶ Q.obj w)
    (Ost : ∀ w : C₁, Q.obj ((mst).obj w) ⟶ Q.obj w)
    (OA : ∀ w : C₁, Q.obj ((mA).obj w) ⟶ Q.obj w)
    {z : C₁}
    (c1 : (mA).obj z ⟶ ((mst ⋙ mr).obj z))
    (c2 : (mst).obj z ⟶ ((mt ⋙ ms).obj z))
    (hCO1 : Q.map c1 ≫ Or ((mst).obj z) ≫ Ost z = OA z)
    (hCO2 : Q.map c2 ≫ Os ((mt).obj z) ≫ Ot z = Ost z) :
    Q.map c1 ≫ Or ((mst).obj z) ≫ Q.map c2 ≫ Os ((mt).obj z) ≫ Ot z = OA z := by
  rw [hCO2]
  exact hCO1

set_option backward.isDefEq.respectTransparency false in
/-- Outer unit triangle, first projection, at concrete pullback data. -/
private theorem pullbackAssocCoherenceOuterFst
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let D := actionDomain Y W qY pY
    let line := HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
    let proj := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} line pY) qY
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s)
      (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre(W, T)) ≅ m T 1)
      (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
          m T (s * t) ≅ m T t ⋙ m T s)
      (hCF : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
          atTest(first, T).map ((assocIso T s t).hom.app w) ≫
              (mProj T s).hom.app ((m T t).obj w) ≫
              (A.m T s).map ((mProj T t).hom.app w) =
            (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst)
      (hFunitInv : ∀ (T : Scheme.{u}) (w : fibre(W, T)),
          atTest(first, T).map ((unitIso T).inv.app w) =
            (mProj T 1).hom.app w ≫ (A.unitIso T).inv.app w.fst)
      (hNatInv : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre(W, T)),
          (A.unitIso T).inv.app ((m T s).obj z).fst ≫ (mProj T s).hom.app z =
            (A.m T 1).map ((mProj T s).hom.app z) ≫
              (A.unitIso T).inv.app ((A.m T s).obj z.fst))
      (hAout : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre(W, T)),
          (A.assocIso T 1 s).hom.app z.fst ≫
              (A.unitIso T).inv.app ((A.m T s).obj z.fst) =
            eqToHom (congrArg (fun c => (A.m T c).obj z.fst) (one_mul s)))
      (hEqMProj : ∀ (T : Scheme.{u}) {c₁ c₂ : Γ(T, ⊤)} (h : c₁ = c₂)
          (w : fibre(W, T)),
          atTest(first, T).map (eqToHom (congrArg (fun c => (m T c).obj w) h)) ≫
              (mProj T c₂).hom.app w =
            (mProj T c₁).hom.app w ≫
              eqToHom (congrArg (fun c => (A.m T c).obj w.fst) h)),
    ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre(W, T)),
      atTest(first, T).map ((assocIso T 1 s).hom.app z ≫
        (unitIso T).inv.app ((m T s).obj z)) =
        atTest(first, T).map
          (eqToHom (congrArg (fun c => (m T c).obj z) (one_mul s))) := by
  intro W qY _ line _ maps first m mProj unitIso assocIso hCF hFunitInv hNatInv
    hAout hEqMProj T s z
  exact pullbackUnitOuterFstAbstract (mProj T 1) (mProj T s) (mProj T (1 * s))
    (unitIso T) (A.unitIso T) (A.assocIso T 1 s) ((assocIso T 1 s).hom.app z)
    (hCF T 1 s z) (hFunitInv T ((m T s).obj z)) (hNatInv T s z) (hAout T s z)
    (hEqMProj T (one_mul s) z)

set_option backward.isDefEq.respectTransparency false in
/-- Outer unit triangle, second projection, at concrete pullback data. -/
private theorem pullbackAssocCoherenceOuterSnd
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let D := actionDomain Y W qY pY
    let line := HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
    let proj := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} line pY) qY
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre(W, T)) ≅ m T 1)
      (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
          m T (s * t) ≅ m T t ⋙ m T s)
      (hCO : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
          atTest(qY, T).map ((assocIso T s t).hom.app w) ≫
              over(T, s, (m T t).obj w) ≫ over(T, t, w) =
            over(T, s * t, w))
      (hQunitInv : ∀ (T : Scheme.{u}) (w : fibre(W, T)),
          atTest(qY, T).map ((unitIso T).inv.app w) = over(T, 1, w))
      (hEqOver : ∀ (T : Scheme.{u}) {c₁ c₂ : Γ(T, ⊤)} (h : c₁ = c₂)
          (w : fibre(W, T)),
          atTest(qY, T).map (eqToHom (congrArg (fun c => (m T c).obj w) h)) ≫
              over(T, c₂, w) =
            over(T, c₁, w))
      (hIsoOver : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(W, T)),
          IsIso (over(T, s, w))),
    ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre(W, T)),
      atTest(qY, T).map ((assocIso T 1 s).hom.app z ≫
        (unitIso T).inv.app ((m T s).obj z)) =
        atTest(qY, T).map
          (eqToHom (congrArg (fun c => (m T c).obj z) (one_mul s))) := by
  intro W qY _ line _ maps first m unitIso assocIso hCO hQunitInv hEqOver hIsoOver
    T s z
  haveI := hIsoOver T s z
  exact pullbackUnitOuterSndAbstract (unitIso T)
    (fun w => over(T, s, w)) (fun w => over(T, 1, w)) (fun w => over(T, 1 * s, w))
    ((assocIso T 1 s).hom.app z) (hCO T 1 s z) (hQunitInv T ((m T s).obj z))
    (hEqOver T (one_mul s) z)

set_option backward.isDefEq.respectTransparency false in
/-- Inner unit triangle, first projection, at concrete pullback data. -/
private theorem pullbackAssocCoherenceInnerFst
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let D := actionDomain Y W qY pY
    let line := HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
    let proj := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} line pY) qY
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s)
      (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre(W, T)) ≅ m T 1)
      (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
          m T (s * t) ≅ m T t ⋙ m T s)
      (hCF : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
          atTest(first, T).map ((assocIso T s t).hom.app w) ≫
              (mProj T s).hom.app ((m T t).obj w) ≫
              (A.m T s).map ((mProj T t).hom.app w) =
            (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst)
      (hNatPs : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre(W, T)),
          atTest(first, T).map ((m T s).map ((unitIso T).inv.app z)) ≫
              (mProj T s).hom.app z =
            (mProj T s).hom.app ((m T 1).obj z) ≫
              (A.m T s).map (atTest(first, T).map ((unitIso T).inv.app z)))
      (hFunitInv : ∀ (T : Scheme.{u}) (w : fibre(W, T)),
          atTest(first, T).map ((unitIso T).inv.app w) =
            (mProj T 1).hom.app w ≫ (A.unitIso T).inv.app w.fst)
      (hAinn : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre(W, T)),
          (A.assocIso T s 1).hom.app z.fst ≫
              (A.m T s).map ((A.unitIso T).inv.app z.fst) =
            eqToHom (congrArg (fun c => (A.m T c).obj z.fst) (mul_one s)))
      (hEqMProj : ∀ (T : Scheme.{u}) {c₁ c₂ : Γ(T, ⊤)} (h : c₁ = c₂)
          (w : fibre(W, T)),
          atTest(first, T).map (eqToHom (congrArg (fun c => (m T c).obj w) h)) ≫
              (mProj T c₂).hom.app w =
            (mProj T c₁).hom.app w ≫
              eqToHom (congrArg (fun c => (A.m T c).obj w.fst) h)),
    ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre(W, T)),
      atTest(first, T).map ((assocIso T s 1).hom.app z ≫
        (m T s).map ((unitIso T).inv.app z)) =
        atTest(first, T).map
          (eqToHom (congrArg (fun c => (m T c).obj z) (mul_one s))) := by
  intro W qY _ line _ maps first m mProj unitIso assocIso hCF hNatPs hFunitInv
    hAinn hEqMProj T s z
  exact pullbackUnitInnerFstAbstract (mProj T 1) (mProj T s) (mProj T (s * 1))
    (unitIso T) (A.unitIso T) (A.assocIso T s 1) ((assocIso T s 1).hom.app z)
    (hCF T s 1 z) (hNatPs T s z) (hFunitInv T z) (hAinn T s z)
    (hEqMProj T (mul_one s) z)

set_option backward.isDefEq.respectTransparency false in
/-- Inner unit triangle, second projection, at concrete pullback data. -/
private theorem pullbackAssocCoherenceInnerSnd
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let D := actionDomain Y W qY pY
    let line := HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
    let proj := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} line pY) qY
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre(W, T)) ≅ m T 1)
      (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
          m T (s * t) ≅ m T t ⋙ m T s)
      (hCO : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
          atTest(qY, T).map ((assocIso T s t).hom.app w) ≫
              over(T, s, (m T t).obj w) ≫ over(T, t, w) =
            over(T, s * t, w))
      (hOverRaw : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤))
          {a b : fibre(W, T)} (ψ : a ⟶ b),
          atTest(qY, T).map ((m T s).map ψ) ≫ over(T, s, b) =
            over(T, s, a) ≫ atTest(qY, T).map ψ)
      (hQunitInv : ∀ (T : Scheme.{u}) (w : fibre(W, T)),
          atTest(qY, T).map ((unitIso T).inv.app w) = over(T, 1, w))
      (hEqOver : ∀ (T : Scheme.{u}) {c₁ c₂ : Γ(T, ⊤)} (h : c₁ = c₂)
          (w : fibre(W, T)),
          atTest(qY, T).map (eqToHom (congrArg (fun c => (m T c).obj w) h)) ≫
              over(T, c₂, w) =
            over(T, c₁, w))
      (hIsoOver : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(W, T)),
          IsIso (over(T, s, w))),
    ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre(W, T)),
      atTest(qY, T).map ((assocIso T s 1).hom.app z ≫
        (m T s).map ((unitIso T).inv.app z)) =
        atTest(qY, T).map
          (eqToHom (congrArg (fun c => (m T c).obj z) (mul_one s))) := by
  intro W qY _ line _ maps first m unitIso assocIso hCO hOverRaw hQunitInv
    hEqOver hIsoOver T s z
  haveI := hIsoOver T s z
  exact pullbackUnitInnerSndAbstract (unitIso T)
    (fun w => over(T, s, w)) (fun w => over(T, 1, w)) (fun w => over(T, s * 1, w))
    ((assocIso T s 1).hom.app z) (hCO T s 1 z) (hOverRaw T s ((unitIso T).inv.app z))
    (hQunitInv T z) (hEqOver T (mul_one s) z)


set_option backward.isDefEq.respectTransparency false in
/-- Associativity pentagon, second projection, right half, at concrete pullback data. -/
private theorem pullbackAssocCoherencePentagonSndR
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let D := actionDomain Y W qY pY
    let line := HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
    let proj := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} line pY) qY
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
          m T (s * t) ≅ m T t ⋙ m T s)
      (hCO : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
          atTest(qY, T).map ((assocIso T s t).hom.app w) ≫
              over(T, s, (m T t).obj w) ≫ over(T, t, w) =
            over(T, s * t, w))
      (hEqOver : ∀ (T : Scheme.{u}) {c₁ c₂ : Γ(T, ⊤)} (h : c₁ = c₂)
          (w : fibre(W, T)),
          atTest(qY, T).map (eqToHom (congrArg (fun c => (m T c).obj w) h)) ≫
              over(T, c₂, w) =
            over(T, c₁, w)),
    ∀ (T : Scheme.{u}) (r s t : Γ(T, ⊤)) (z : fibre(W, T)),
      atTest(qY, T).map
          (eqToHom (congrArg (fun c => (m T c).obj z) (mul_assoc r s t).symm) ≫
            (assocIso T (r * s) t).hom.app z ≫
            (assocIso T r s).hom.app ((m T t).obj z)) ≫
        (over(T, r, (m T s).obj ((m T t).obj z)) ≫
        over(T, s, (m T t).obj z) ≫ over(T, t, z)) =
      over(T, r * (s * t), z) := by
  intro W qY _ line _ maps first m assocIso hCO hEqOver T r s t z
  exact pullbackAssocCoherencePentagonSndRAbstract
    (fun w => over(T, r, w)) (fun w => over(T, s, w)) (fun w => over(T, t, w))
    (fun w => over(T, r * s, w)) (fun w => over(T, r * (s * t), w))
    (fun w => over(T, (r * s) * t, w))
    ((assocIso T (r * s) t).hom.app z) ((assocIso T r s).hom.app ((m T t).obj z))
    (hCO T (r * s) t z) (hCO T r s ((m T t).obj z)) (hEqOver T (mul_assoc r s t).symm z)


set_option backward.isDefEq.respectTransparency false in
/-- Associativity pentagon, first projection, left pasting first part, over abstract morphisms. -/
private theorem pullbackAssocCoherencePentagonFstGenL1Abstract
    {D : Type*} [CategoryTheory.Category D]
    {O₀ O₁ O₂ O₃ O₄ O₅ R₁ R₃ : D}
    {a : O₀ ⟶ O₁} {b : O₁ ⟶ O₂} {pr : O₂ ⟶ O₃} {s₁ : O₃ ⟶ O₄} {s₂ : O₄ ⟶ O₅}
    {pr' : O₁ ⟶ R₁} {m₂ : R₁ ⟶ O₃} {pst' : R₁ ⟶ R₃} {aa2 : R₃ ⟶ O₅}
    (hN1 : b ≫ pr = pr' ≫ m₂)
    (hC2 : m₂ ≫ s₁ ≫ s₂ = pst' ≫ aa2) :
    (a ≫ b) ≫ (pr ≫ s₁ ≫ s₂) = a ≫ pr' ≫ pst' ≫ aa2 := by
  simp only [Category.assoc]
  rw [reassoc_of% hN1, hC2]

set_option backward.isDefEq.respectTransparency false in
/-- Associativity pentagon, first projection, left pasting second part, over abstract morphisms. -/
private theorem pullbackAssocCoherencePentagonFstGenL2Abstract
    {D : Type*} [CategoryTheory.Category D]
    {O₀ O₁ R₁ R₃ P₁ O₅ : D}
    {a : O₀ ⟶ O₁} {pr' : O₁ ⟶ R₁} {pst' : R₁ ⟶ R₃} {aa2 : R₃ ⟶ O₅}
    {pa : O₀ ⟶ P₁} {aa1 : P₁ ⟶ R₃}
    (hC1 : a ≫ pr' ≫ pst' = pa ≫ aa1) :
    a ≫ pr' ≫ pst' ≫ aa2 = pa ≫ aa1 ≫ aa2 := by
  rw [reassoc_of% hC1]

set_option backward.isDefEq.respectTransparency false in
/-- Associativity pentagon, first projection, right pasting first part, over abstract morphisms. -/
private theorem pullbackAssocCoherencePentagonFstGenR1Abstract
    {D : Type*} [CategoryTheory.Category D]
    {O₀ O₄ O₅ Q₁ Q₂ Q₃ R₃ P₁ P₃ P₄ : D}
    {pa : O₀ ⟶ P₁} {aa1 : P₁ ⟶ R₃} {aa2 : R₃ ⟶ O₅}
    {e₁ : O₀ ⟶ Q₁} {c₃ : Q₁ ⟶ Q₂} {prs : Q₂ ⟶ Q₃} {t₁ : Q₃ ⟶ P₄}
    {aa4' : P₄ ⟶ O₅} {aa4 : Q₃ ⟶ O₄} {s₂ : O₄ ⟶ O₅}
    {pb : Q₁ ⟶ P₃} {aa3 : P₃ ⟶ P₄} {ea : P₁ ⟶ P₃}
    (hP : aa1 ≫ aa2 = ea ≫ aa3 ≫ aa4')
    (hE : e₁ ≫ pb = pa ≫ ea)
    (hC3 : c₃ ≫ prs ≫ t₁ = pb ≫ aa3)
    (hN2 : aa4 ≫ s₂ = t₁ ≫ aa4') :
    pa ≫ aa1 ≫ aa2 = e₁ ≫ c₃ ≫ prs ≫ aa4 ≫ s₂ := by
  rw [hP, ← reassoc_of% hE, ← reassoc_of% hC3, ← hN2]

set_option backward.isDefEq.respectTransparency false in
/-- Associativity pentagon, first projection, right pasting second part, over abstract morphisms. -/
private theorem pullbackAssocCoherencePentagonFstGenR2Abstract
    {D : Type*} [CategoryTheory.Category D]
    {O₀ O₂ O₃ O₄ O₅ Q₁ Q₂ Q₃ : D}
    {e₁ : O₀ ⟶ Q₁} {c₃ : Q₁ ⟶ Q₂} {c₄ : Q₂ ⟶ O₂} {pr : O₂ ⟶ O₃}
    {s₁ : O₃ ⟶ O₄} {s₂ : O₄ ⟶ O₅}
    {prs : Q₂ ⟶ Q₃} {aa4 : Q₃ ⟶ O₄}
    (hC4 : c₄ ≫ pr ≫ s₁ = prs ≫ aa4) :
    e₁ ≫ c₃ ≫ prs ≫ aa4 ≫ s₂ = (e₁ ≫ c₃ ≫ c₄) ≫ (pr ≫ s₁ ≫ s₂) := by
  simp only [Category.assoc]
  rw [← reassoc_of% hC4]

/-- Associativity pentagon, first projection, right part at concrete pullback data, with cancel tail. -/
private theorem pullbackAssocCoherencePentagonFstMidR1
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY)
    (aY : actionDomain Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY ⟶
      (twoFibreProductStack q g).toSchPseudofunctor)
    (aYOver : aY ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) pY)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    ∀ (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(aY, T)) ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s)
      (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
          (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T (s * t) ⋙ atTest(aY, T)) ≅ (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T t ⋙ atTest(aY, T)) ⋙ (scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(aY, T)))
      (hEqMProj : ∀ (T : Scheme.{u}) {c₁ c₂ : Γ(T, ⊤)} (h : c₁ = c₂)
          (w : fibre(W, T)),
          atTest(first, T).map (eqToHom (congrArg (fun c => ((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T c ⋙ atTest(aY, T))).obj w) h)) ≫
              (mProj T c₂).hom.app w =
            (mProj T c₁).hom.app w ≫
              eqToHom (congrArg (fun c => (A.m T c).obj w.fst) h))
      (hCF : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
          atTest(first, T).map ((assocIso T s t).hom.app w) ≫
              (mProj T s).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T t ⋙ atTest(aY, T))).obj w) ≫
              (A.m T s).map ((mProj T t).hom.app w) =
            (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst)
      (hNatAa : ∀ (T : Scheme.{u}) (r s t : Γ(T, ⊤)) (z : fibre(W, T)),
          (A.assocIso T r s).hom.app ((((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T t ⋙ atTest(aY, T))).obj z).fst) ≫
              (A.m T r).map ((A.m T s).map ((mProj T t).hom.app z)) =
            (A.m T (r * s)).map ((mProj T t).hom.app z) ≫
              (A.assocIso T r s).hom.app ((A.m T t).obj z.fst))
      (hApent : ∀ (T : Scheme.{u}) (r s t : Γ(T, ⊤)) (z : fibre(W, T)),
          (A.assocIso T r (s * t)).hom.app z.fst ≫
              (A.m T r).map ((A.assocIso T s t).hom.app z.fst) =
            eqToHom (congrArg (fun c => (A.m T c).obj z.fst) (mul_assoc r s t).symm) ≫
              (A.assocIso T (r * s) t).hom.app z.fst ≫
              (A.assocIso T r s).hom.app ((A.m T t).obj z.fst)),
    ∀ (T : Scheme.{u}) (r s t : Γ(T, ⊤)) (z : fibre(W, T)),
      (mProj T (r * (s * t))).hom.app z ≫
        (A.assocIso T r (s * t)).hom.app z.fst ≫
        (A.m T r).map ((A.assocIso T s t).hom.app z.fst) =
      atTest(first, T).map (eqToHom (congrArg (fun c => ((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T c ⋙ atTest(aY, T))).obj z) (mul_assoc r s t).symm)) ≫
        atTest(first, T).map ((assocIso T (r * s) t).hom.app z) ≫
        (mProj T (r * s)).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T t ⋙ atTest(aY, T))).obj z) ≫
        (A.assocIso T r s).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T t ⋙ atTest(aY, T))).obj z).fst ≫
        (A.m T r).map ((A.m T s).map ((mProj T t).hom.app z)) := by
  intro W qY first mProj assocIso hEqMProj hCF hNatAa hApent T r s t z
  exact pullbackAssocCoherencePentagonFstGenR1Abstract (hApent T r s t z) (hEqMProj T (mul_assoc r s t).symm z) (hCF T (r * s) t z) (hNatAa T r s t z)

set_option backward.isDefEq.respectTransparency false in
/-- Second-projection part of the associativity pentagon for the pulled-back multiplication comparison. -/
private theorem pullbackAssocCoherencePentagonSnd
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let D := actionDomain Y W qY pY
    let line := HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
    let proj := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} line pY) qY
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (component : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
          (m T (s * t)).obj w ≅ ((m T t) ⋙ (m T s)).obj w)
      (hCompOver : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (z : fibre(W, T)),
        atTest(qY, T).map ((component T s t z).hom) ≫
          over(T, s, (m T t).obj z) ≫ over(T, t, z) = over(T, s * t, z))
      (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
          m T (s * t) ≅ m T t ⋙ m T s)
      (hApp : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
        (assocIso T s t).hom.app w = (component T s t w).hom)
      (hEqOver : ∀ (T : Scheme.{u}) {c₁ c₂ : Γ(T, ⊤)} (h : c₁ = c₂)
          (w : fibre(W, T)),
          atTest(qY, T).map (eqToHom (congrArg (fun c => (m T c).obj w) h)) ≫
              over(T, c₂, w) =
            over(T, c₁, w))
      (hOverRaw : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤))
          {a b : fibre(W, T)} (ψ : a ⟶ b),
          atTest(qY, T).map ((m T s).map ψ) ≫ over(T, s, b) =
            over(T, s, a) ≫ atTest(qY, T).map ψ)
      (hCO : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
          atTest(qY, T).map ((assocIso T s t).hom.app w) ≫
              over(T, s, (m T t).obj w) ≫ over(T, t, w) =
            over(T, s * t, w))
      (hIsoOver : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(W, T)),
          IsIso (over(T, s, w))),
    ∀ (T : Scheme.{u}) (r s t : Γ(T, ⊤)) (z : fibre(W, T)),
      atTest(qY, T).map ((assocIso T r (s * t)).hom.app z ≫
          (m T r).map ((assocIso T s t).hom.app z)) =
        atTest(qY, T).map
          (eqToHom (congrArg (fun c => (m T c).obj z) (mul_assoc r s t).symm) ≫
            (assocIso T (r * s) t).hom.app z ≫
            (assocIso T r s).hom.app ((m T t).obj z)) := by
  intro W qY _ line _ maps first m component hCompOver assocIso hApp
    hEqOver hOverRaw hCO hIsoOver T r s t z
  haveI := hIsoOver T r ((m T s).obj ((m T t).obj z))
  haveI := hIsoOver T s ((m T t).obj z)
  haveI := hIsoOver T t z
  have hOverC : atTest(qY, T).map ((m T r).map ((assocIso T s t).hom.app z)) ≫
        over(T, r, (m T s).obj ((m T t).obj z)) =
      over(T, r, (m T (s * t)).obj z) ≫
        atTest(qY, T).map ((assocIso T s t).hom.app z) :=
    hOverRaw T r _
  apply (cancel_mono (over(T, r, (m T s).obj ((m T t).obj z)) ≫
      over(T, s, (m T t).obj z) ≫ over(T, t, z))).mp
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
  exact pullbackAssocCoherencePentagonSndGenAbstract hOverC (hCO T s t z)
    (hCO T r (s * t) z) (hCO T r s ((m T t).obj z)) (hCO T (r * s) t z)
    (hEqOver T (mul_assoc r s t).symm z)

/-- Coherence for the pulled-back multiplication comparison packaged from the component
characterized by its two projection compatibilities, with the unit comparison characterized
by its law over `Y` and its projection to the original unit comparison. -/
@[blueprint "pointed_contracting_a1_action_pullback_pointwise_assoc_coherence"]
theorem PointedContractingA1Action.pullbackPointwiseAssocCoherence
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let D := actionDomain Y W qY pY
    let line := HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
    let proj := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} line pY) qY
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
      m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s) →
    (hMult : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : fibre(W, T)),
      atTest(q, T).map ((mProj T s).hom.app w) ≫
        scalarOverAt (S := S) (X := X) (Z := Z) q p A.action A.action_over T s w.fst ≫ w.iso.hom =
      ((m T s).obj w).iso.hom ≫ atTest(g, T).map (over(T, s, w))) →
    (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre(W, T)) ≅ m T 1) →
    (hUnit : coherentUnitOver Y W qY pY maps.2.1 maps.2.2 unitIso) →
    (hUnitProj : ∀ (T : Scheme.{u}) (w : fibre(W, T)),
      atTest(first, T).map ((unitIso T).hom.app w) ≫ (mProj T 1).hom.app w =
        (A.unitIso T).hom.app w.fst) →
    (component : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
        (m T (s * t)).obj w ≅ ((m T t) ⋙ (m T s)).obj w) →
    (hCompOver : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (z : fibre(W, T)),
      atTest(qY, T).map ((component T s t z).hom) ≫
        over(T, s, (m T t).obj z) ≫ over(T, t, z) = over(T, s * t, z)) →
    (hCompFirst : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
      atTest(first, T).map ((component T s t w).hom) ≫
        (mProj T s).hom.app ((m T t).obj w) ≫
        (A.m T s).map ((mProj T t).hom.app w) =
        (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst) →
    (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
        m T (s * t) ≅ m T t ⋙ m T s) →
    (hApp : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
      (assocIso T s t).hom.app w = (component T s t w).hom) →
    coherentMulOver Y W qY pY maps.2.1 maps.2.2 assocIso ∧
    coherentUnitTriangleOuter Y W qY pY maps.2.1 unitIso assocIso ∧
    coherentUnitTriangleInner Y W qY pY maps.2.1 unitIso assocIso ∧
    coherentAssocPentagon Y W qY pY maps.2.1 assocIso := by
  intro W qY _ line _ maps first m mProj hMult unitIso hUnit hUnitProj
    component hCompOver hCompFirst assocIso hApp
  have coherence :
      (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(maps.2.1, T)) ⋙ atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T) ≅ atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T) ⋙ A.m T s) →
      (unitIso : ∀ (T : Scheme.{u}), 𝟭 (fibre((twoFibreProductStack q g), T)) ≅ (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T 1 ⋙ atTest(maps.2.1, T))) →
      (hUnit : coherentUnitOver Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY maps.2.1 maps.2.2 unitIso) →
      (hUnitProj : ∀ (T : Scheme.{u}) (w : fibre((twoFibreProductStack q g), T)),
        atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map ((unitIso T).hom.app w) ≫ (mProj T 1).hom.app w =
          (A.unitIso T).hom.app w.fst) →
      (component : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
          ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T (s * t) ⋙ atTest(maps.2.1, T))).obj w ≅ (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(maps.2.1, T))) ⋙ ((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(maps.2.1, T)))).obj w) →
      (hCompOver : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (z : fibre((twoFibreProductStack q g), T)),
        atTest((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g), T).map ((component T s t z).hom) ≫
          scalarOverAt (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY maps.2.1 maps.2.2 T s (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(maps.2.1, T))).obj z) ≫ scalarOverAt (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY maps.2.1 maps.2.2 T t z = scalarOverAt (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY maps.2.1 maps.2.2 T (s * t) z) →
      (hCompFirst : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
        atTest((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g), T).map ((component T s t w).hom) ≫
          (mProj T s).hom.app (((scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(maps.2.1, T))).obj w) ≫
          (A.m T s).map ((mProj T t).hom.app w) =
          (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst) →
      (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
          (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T (s * t) ⋙ atTest(maps.2.1, T)) ≅ (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T t ⋙ atTest(maps.2.1, T)) ⋙ (scalarSectionOnTest (S := S) (X := Y) (Z := twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY T s ⋙ atTest(maps.2.1, T))) →
      (hApp : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre((twoFibreProductStack q g), T)),
        (assocIso T s t).hom.app w = (component T s t w).hom) →
      coherentMulOver Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY maps.2.1 maps.2.2 assocIso ∧
      coherentUnitTriangleOuter Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY maps.2.1 unitIso assocIso ∧
      coherentUnitTriangleInner Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY maps.2.1 unitIso assocIso ∧
      coherentAssocPentagon Y (twoFibreProductStack q g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g) pY maps.2.1 assocIso := by
    intro mProj unitIso hUnit hUnitProj component hCompOver hCompFirst assocIso hApp
    exact ⟨pullbackMulOverBullet A g pY gOver maps.2.1 maps.2.2 component hCompOver assocIso hApp,
      pullbackUnitOuterBullet A g pY gOver maps.2.1 maps.2.2 mProj unitIso hUnit hUnitProj component hCompOver hCompFirst assocIso hApp,
      pullbackUnitInnerBullet A g pY gOver maps.2.1 maps.2.2 mProj unitIso hUnit hUnitProj component hCompOver hCompFirst assocIso hApp,
      pullbackPentagonBullet A g pY gOver maps.2.1 maps.2.2 mProj component hCompOver hCompFirst assocIso hApp⟩
  exact coherence mProj unitIso hUnit hUnitProj component hCompOver hCompFirst assocIso hApp

end HodgeAtoms.Cones
