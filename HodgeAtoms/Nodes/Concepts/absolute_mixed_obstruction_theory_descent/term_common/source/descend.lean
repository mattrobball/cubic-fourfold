module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.property
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.face.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.overBridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.global_twist_choice
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_cover_factor_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "Lf" => dmStackDerivedPullback
local notation "Lm" => dmModulePullback
local notation "Free" Z:max => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z)))

open DmSquare

local notation "Pb" f ", " hZ ", " hA => CategoryTheory.Sheaf.modulePullback
  (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))
  (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))
  (inducedEtaleRingedToposMorphism f hZ hA)

/-- Paste five commuting squares along their rows. -/
private theorem paste_five {K : Type*} [Category K] {a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : K}
    {v0 : a0 ⟶ b0} {v1 : a1 ⟶ b1} {v2 : a2 ⟶ b2} {v3 : a3 ⟶ b3} {v4 : a4 ⟶ b4} {v5 : a5 ⟶ b5}
    {p0 : a0 ⟶ a1} {p1 : a1 ⟶ a2} {p2 : a2 ⟶ a3} {p3 : a3 ⟶ a4} {p4 : a4 ⟶ a5}
    {q0 : b0 ⟶ b1} {q1 : b1 ⟶ b2} {q2 : b2 ⟶ b3} {q3 : b3 ⟶ b4} {q4 : b4 ⟶ b5}
    (h0 : v0 ≫ q0 = p0 ≫ v1) (h1 : v1 ≫ q1 = p1 ≫ v2) (h2 : v2 ≫ q2 = p2 ≫ v3)
    (h3 : v3 ≫ q3 = p3 ≫ v4) (h4 : v4 ≫ q4 = p4 ≫ v5) :
    v0 ≫ q0 ≫ q1 ≫ q2 ≫ q3 ≫ q4 = (p0 ≫ p1 ≫ p2 ≫ p3 ≫ p4) ≫ v5 := by
  simp only [Category.assoc]
  rw [reassoc_of% h0, reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]

/-- Two maps of sheaves of modules agree when they agree over an object covering the site. -/
private theorem hom_eq_of_over_eq {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} (L D : SheafOfModules.{u} R) (U : C)
    (hcov : J.CoversTop (fun _ : PUnit.{1} => U)) (x y : L ⟶ D) (h : x.over U = y.over U) :
    x = y := by
  apply (L.linearHomSectionsEquiv D).symm.injective
  refine hcov.sections_ext (L.val.linearHom D) (fun _ => ?_)
  exact (SheafOfModules.linearHomSectionsEquiv_symm_apply L D x (.op U)).trans
    ((congrArg (L.linearHomObjEquiv D U).symm h).trans
      (SheafOfModules.linearHomSectionsEquiv_symm_apply L D y (.op U)).symm)

/-- A map over a covering object whose two restrictions agree everywhere comes from a
global map. -/
private theorem exists_hom_over {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} (L D : SheafOfModules.{u} R) (U : C)
    (hcov : J.CoversTop (fun _ : PUnit.{1} => U)) (φ : L.over U ⟶ D.over U)
    (h : ∀ (Q : C) (f g : Q ⟶ U),
      (L.val.linearHom D).obj.map f.op ((L.linearHomObjEquiv D U).symm φ) =
        (L.val.linearHom D).obj.map g.op ((L.linearHomObjEquiv D U).symm φ)) :
    ∃ ψ : L ⟶ D, ψ.over U = φ := by
  have hcompat : (show Presheaf.FamilyOfElementsOnObjects (L.val.linearHom D).obj
      (fun _ : PUnit.{1} => U) from fun _ => (L.linearHomObjEquiv D U).symm φ).IsCompatible :=
    fun Q _ _ f g => h Q f g
  obtain ⟨σ, hσ, _⟩ := hcompat.existsUnique_section hcov (L.val.linearHom D).property
  refine ⟨L.linearHomSectionsEquiv D σ, ?_⟩
  apply (L.linearHomObjEquiv D U).symm.injective
  have heq := congrArg (fun t => t.val (.op U))
    ((L.linearHomSectionsEquiv D).symm_apply_apply σ)
  exact (SheafOfModules.linearHomSectionsEquiv_symm_apply L D _ (.op U)).symm.trans
    (heq.trans (hσ PUnit.unit))

/-- Cancel the two composition comparisons around a conjugated map. -/
private theorem conj_chase {C D : Type*} [Category C] [Category D] (U : C ⥤ D)
    {x x' y y' : C} {z p q r : D} (κ : x ≅ x') (lam : y ≅ y') (k : x ⟶ y)
    (a : z ⟶ q) (mx : q ≅ U.obj x) (my : r ≅ U.obj y) (w : q ⟶ r) (b : r ⟶ p)
    (n : mx.hom ≫ U.map k = w ≫ my.hom) :
    (a ≫ mx.hom ≫ U.map κ.hom) ≫ U.map (κ.inv ≫ k ≫ lam.hom) ≫
      (U.map lam.inv ≫ my.inv ≫ b) = a ≫ w ≫ b := by
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_map_assoc,
    Iso.inv_hom_id_map_assoc]
  rw [reassoc_of% n, Iso.hom_inv_id_assoc]

/-- Solve a cell equation for the middle cell. -/
private theorem solve_cell {K : Type*} [Category K] {x y z w w' : K}
    {A : x ⟶ y} {Ai : y ⟶ x} {G : y ⟶ z} {C : x ⟶ w} {I : w ⟶ w'} {B : w' ⟶ z}
    (h : A ≫ G = C ≫ I ≫ B) (hi : Ai ≫ A = 𝟙 y) : G = Ai ≫ C ≫ I ≫ B := by
  rw [← h, reassoc_of% hi]

/-- A map compatible with the overlap of a cover is compatible on every pair of
test maps into the cover which agree over the base. -/
private theorem compat_on_test {W Z T : StackInGroupoids.{0}} (π : StackInGroupoids.Hom W Z)
    (hW : IsDeligneMumford W) (hZ : IsDeligneMumford Z) (hT : IsDeligneMumford T)
    (hR : IsDeligneMumford (twoFibreProductStack π π))
    (w₁ w₂ : StackInGroupoids.Hom T W) (gm : (w₁ ≫ π : St T ⟶ St Z) ≅ w₂ ≫ π)
    {M N : DifferentialStackModules Z}
    (φ : (Lm π hZ hW).obj M ⟶ (Lm π hZ hW).obj N)
    (hφ : (Lm (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π) hW hR).map φ ≫
        (dmModuleSquareOfCell π (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π) π
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π)
          (twoFibreProductComm π π) hZ hW hW hR).hom.app N =
      (dmModuleSquareOfCell π (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π) π
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π)
          (twoFibreProductComm π π) hZ hW hW hR).hom.app M ≫
        (Lm (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π) hW hR).map φ) :
    (Lm w₁ hW hT).map φ ≫ (dmModuleSquareOfCell π w₁ π w₂ gm hZ hW hW hT).hom.app N =
      (dmModuleSquareOfCell π w₁ π w₂ gm hZ hW hW hT).hom.app M ≫ (Lm w₂ hW hT).map φ := by
  let a : StackInGroupoids.Hom (twoFibreProductStack π π) W :=
    TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π
  let b : StackInGroupoids.Hom (twoFibreProductStack π π) W :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π
  let r : StackInGroupoids.Hom T (twoFibreProductStack π π) :=
    twoFibreProductLift π π w₁ w₂ gm
  let a' : (r ≫ a : St T ⟶ St W) ≅ w₁ := twoFibreProductLift_fstIso π π w₁ w₂ gm
  let b' : (r ≫ b : St T ⟶ St W) ≅ w₂ := twoFibreProductLift_sndIso π π w₁ w₂ gm
  have cell : gm =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a'.symm π ≪≫
        (Pseudofunctor.StrongTrans.associator r a π ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) r (twoFibreProductComm π π) ≪≫
          (Pseudofunctor.StrongTrans.associator r b π).symm) ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) b' π := by
    apply iso_eq_of_cellAt_eq
    intro V y
    simp only [cellAt_trans_hom, cellAt_whiskerLeftIso_hom, cellAt_whiskerRightIso_hom,
      Iso.symm_hom, cellAt_associator_hom, cellAt_associator_inv, Category.id_comp,
      Category.comp_id, Category.assoc]
    have h : (π.app V).toFunctor.map (cellAt a'.hom V y) ≫ cellAt gm.hom V y =
        𝟙 _ ≫ cellAt (twoFibreProductComm π π).hom V ((r.app V).toFunctor.obj y) ≫ 𝟙 _ ≫
          (π.app V).toFunctor.map (cellAt b'.hom V y) :=
      congrArg (fun m => (m.as.app V).toNatTrans.app y)
        (twoFibreProductLift_comm π π w₁ w₂ gm)
    replace h := h.trans (Category.id_comp _)
    have i1 : cellAt a'.inv V y ≫ cellAt a'.hom V y = 𝟙 _ := by
      change cellAt a'.symm.hom V y ≫ cellAt a'.hom V y = 𝟙 _
      rw [← cellAt_trans_hom a'.symm a', Iso.symm_self_id]
      rfl
    refine solve_cell h ?_
    erw [← CategoryTheory.Functor.map_comp, i1, CategoryTheory.Functor.map_id]
    rfl
  have S : ∀ K : DifferentialStackModules Z,
      (dmModuleSquareOfCell π w₁ π w₂ gm hZ hW hW hT).hom.app K =
        (etalePullbackTwoIso hW hT a'.symm).hom.app ((Lm π hZ hW).obj K) ≫
          (dmModulePullbackComp r a hT hR hW).inv.app ((Lm π hZ hW).obj K) ≫
          (Lm r hR hT).map
            ((dmModuleSquareOfCell π a π b (twoFibreProductComm π π) hZ hW hW hR).hom.app K) ≫
          (dmModulePullbackComp r b hT hR hW).hom.app ((Lm π hZ hW).obj K) ≫
          (etalePullbackTwoIso hW hT b').hom.app ((Lm π hZ hW).obj K) := by
    intro K
    have Sa := sq_whiskerRight_app π a'.symm hZ hW hT K
    have Sb := sq_whiskerRight_app π b' hZ hW hT K
    have Sm := sq_whiskerLeft_app r π a π b (twoFibreProductComm π π) hZ hW hW hR hT K
    have e : (dmModuleSquareOfCell π w₁ π w₂ gm hZ hW hW hT).hom.app K =
        (dmModuleSquareOfCell π w₁ π (r.vcomp a)
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a'.symm π)
            hZ hW hW hT).hom.app K ≫
          (dmModuleSquareOfCell π (r.vcomp a) π (r.vcomp b)
            (Pseudofunctor.StrongTrans.associator r a π ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) r
                (twoFibreProductComm π π) ≪≫
              (Pseudofunctor.StrongTrans.associator r b π).symm) hZ hW hW hT).hom.app K ≫
          (dmModuleSquareOfCell π (r.vcomp b) π w₂
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) b' π)
            hZ hW hW hT).hom.app K := by
      erw [sq_trans_app π (r.vcomp a) π (r.vcomp b) _ π w₂ _ hZ hW hW hW hT K,
        sq_trans_app π w₁ π (r.vcomp a) _ π w₂ _ hZ hW hW hW hT K]
      simp only [Iso.trans_assoc] at cell ⊢
      rw [← cell]
    erw [e, Sa, Sm, Sb]
    simp only [Category.assoc]
  have n1 : (Lm w₁ hW hT).map φ ≫
        (etalePullbackTwoIso hW hT a'.symm).hom.app ((Lm π hZ hW).obj N) =
      (etalePullbackTwoIso hW hT a'.symm).hom.app ((Lm π hZ hW).obj M) ≫
        (Lm (r.vcomp a) hW hT).map φ :=
    (etalePullbackTwoIso hW hT a'.symm).hom.naturality φ
  have n2 : (Lm (r.vcomp a) hW hT).map φ ≫
        (dmModulePullbackComp r a hT hR hW).inv.app ((Lm π hZ hW).obj N) =
      (dmModulePullbackComp r a hT hR hW).inv.app ((Lm π hZ hW).obj M) ≫
        (Lm r hR hT).map ((Lm a hW hR).map φ) :=
    (dmModulePullbackComp r a hT hR hW).inv.naturality φ
  have n3 := congrArg (fun k => (Lm r hR hT).map k) hφ
  simp only [Functor.map_comp] at n3
  have n4 : (Lm r hR hT).map ((Lm b hW hR).map φ) ≫
        (dmModulePullbackComp r b hT hR hW).hom.app ((Lm π hZ hW).obj N) =
      (dmModulePullbackComp r b hT hR hW).hom.app ((Lm π hZ hW).obj M) ≫
        (Lm (r.vcomp b) hW hT).map φ :=
    (dmModulePullbackComp r b hT hR hW).hom.naturality φ
  have n5 : (Lm (r.vcomp b) hW hT).map φ ≫
        (etalePullbackTwoIso hW hT b').hom.app ((Lm π hZ hW).obj N) =
      (etalePullbackTwoIso hW hT b').hom.app ((Lm π hZ hW).obj M) ≫ (Lm w₂ hW hT).map φ :=
    (etalePullbackTwoIso hW hT b').hom.naturality φ
  rw [S M, S N]
  exact paste_five n1 n2 n3 n4 n5

/-- An étale surjective chart of the target lifts along any map from a scheme
after an étale surjective cover of that scheme. -/
private theorem exists_surjective_chart_lift {Z : StackInGroupoids.{0}} {A B : Scheme.{0}}
    (f : StackInGroupoids.Hom (schemeStack A) Z)
    (he : IsRepresentableWith (HoldsViaSome @Etale) f)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) f)
    (t : StackInGroupoids.Hom (schemeStack B) Z) :
    ∃ (C : Scheme.{0}) (v : C ⟶ B) (u : C ⟶ A), Etale v ∧ Surjective v ∧
      Nonempty ((show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (HodgeAtoms.schemeStackMap v).vcomp t) ≅
        (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (HodgeAtoms.schemeStackMap u).vcomp f)) := by
  obtain ⟨R₁, π₁, hπ₁⟩ := he.2.2 B t
  obtain ⟨R₂, π₂, hπ₂⟩ := hs.2.2 B t
  have hRS : HoldsViaSome @Surjective R₁.toBase :=
    (representation_invariance (P := HoldsViaSome @Surjective) (Or.inr (Or.inl rfl)) R₂ R₁).mp
      ⟨π₂, hπ₂⟩
  have h₁E : Etale (yoneda.preimage (π₁.a ≫ R₁.toBase)) := hπ₁
  have h₁S : Surjective (yoneda.preimage (π₁.a ≫ R₁.toBase)) :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl))
      R₁.isAlgebraicSpace R₁.toBase).mp hRS π₁
  obtain ⟨r, hr, ⟨iso_diag⟩⟩ := diagonal_chart_cover_factor_iso R₁ π₁.a
  refine ⟨π₁.U, yoneda.preimage (π₁.a ≫ R₁.toBase), yoneda.preimage (π₁.a ≫ R₁.toSource),
    h₁E, h₁S, ⟨?_⟩⟩
  have hu : (HodgeAtoms.schemeStackMap (yoneda.preimage (π₁.a ≫ R₁.toSource)) :
      (schemeStack π₁.U).toSchPseudofunctor ⟶ (schemeStack A).toSchPseudofunctor) = r := by
    rw [hr, HodgeAtoms.schemeStackMap_def, yoneda.map_preimage]
  rw [hu]
  rw [HodgeAtoms.schemeStackMap_def]
  exact iso_diag

/-- Pullback along an étale surjective chart of a Deligne–Mumford stack is faithful. -/
private theorem chart_map_injective {Z : StackInGroupoids.{0}} (hZ : IsDeligneMumford Z)
    (U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (hcov : (etaleTopology Z.toSchPseudofunctor).CoversTop (fun _ : PUnit.{1} => U))
    {M N : DifferentialStackModules Z} (x y : M ⟶ N)
    (h : (Pb U.v, hZ, algebraicSpace_isDeligneMumford U.V).map x =
      (Pb U.v, hZ, algebraicSpace_isDeligneMumford U.V).map y) : x = y := by
  have h1 : x.over U = y.over U := by
    rw [← etalePullbackHomToOverHom_map hZ U x, ← etalePullbackHomToOverHom_map hZ U y]
    exact congrArg (etalePullbackHomToOverHom hZ U) h
  exact hom_eq_of_over_eq M N U hcov x y h1

/-- A map between the pullbacks to an étale surjective chart which agrees on all
pairs of test maps comes from a map on the stack. -/
private theorem exists_chart_descent {Z : StackInGroupoids.{0}} (hZ : IsDeligneMumford Z)
    (U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (hcov : (etaleTopology Z.toSchPseudofunctor).CoversTop (fun _ : PUnit.{1} => U))
    {M N : DifferentialStackModules Z}
    (φ : (Pb U.v, hZ, algebraicSpace_isDeligneMumford U.V).obj M ⟶ (Pb U.v, hZ, algebraicSpace_isDeligneMumford U.V).obj N)
    (hφ : ∀ (Q : StackInGroupoids.{0}) (hQ : IsDeligneMumford Q)
      (t : StackInGroupoids.Hom Q Z) (u₁ u₂ : StackInGroupoids.Hom Q (ofAlgSpace U.V))
      (c₁ : (u₁ ≫ U.v : St Q ⟶ St Z) ≅ t) (c₂ : (u₂ ≫ U.v : St Q ⟶ St Z) ≅ t),
      ((etaleModuleCompIso U.v u₁ hZ (algebraicSpace_isDeligneMumford U.V) hQ).symm ≪≫ etaleModuleTwoIso c₁ hZ hQ).inv.app M ≫
          (Pb u₁, algebraicSpace_isDeligneMumford U.V, hQ).map φ ≫
          ((etaleModuleCompIso U.v u₁ hZ (algebraicSpace_isDeligneMumford U.V) hQ).symm ≪≫ etaleModuleTwoIso c₁ hZ hQ).hom.app N =
        ((etaleModuleCompIso U.v u₂ hZ (algebraicSpace_isDeligneMumford U.V) hQ).symm ≪≫ etaleModuleTwoIso c₂ hZ hQ).inv.app M ≫
          (Pb u₂, algebraicSpace_isDeligneMumford U.V, hQ).map φ ≫
          ((etaleModuleCompIso U.v u₂ hZ (algebraicSpace_isDeligneMumford U.V) hQ).symm ≪≫ etaleModuleTwoIso c₂ hZ hQ).hom.app N) :
    ∃ ψ : M ⟶ N, (Pb U.v, hZ, algebraicSpace_isDeligneMumford U.V).map ψ = φ := by
  obtain ⟨ψ, hψ⟩ := exists_hom_over M N U hcov (etalePullbackHomToOverHom hZ U φ)
    (fun Q fi fj => by
    exact (etalePullbackHomToOverHom_restrict hZ fi φ).trans
      ((congrArg (fun k => (M.linearHomObjEquiv N Q).symm
          (etalePullbackHomToOverHom hZ Q k))
        (hφ (ofAlgSpace Q.V) (algebraicSpace_isDeligneMumford Q.V) Q.v
          (CategoryTheory.Pseudofunctor.ofPresheafMap fi.φ.hom)
          (CategoryTheory.Pseudofunctor.ofPresheafMap fj.φ.hom) fi.iso.symm fj.iso.symm)).trans
        (etalePullbackHomToOverHom_restrict hZ fj φ).symm))
  refine ⟨ψ, etalePullbackHomToOverHom_injective hZ U ?_⟩
  exact (etalePullbackHomToOverHom_map hZ U ψ).trans hψ

unseal dmModulePullback in
/-- The étale comparison of a composite with a cell is the comparison of module
pullbacks. -/
private theorem etale_tri_eq {Z A Q : StackInGroupoids.{0}} (hZ : IsDeligneMumford Z)
    (hA : IsDeligneMumford A) (hQ : IsDeligneMumford Q) (f : StackInGroupoids.Hom A Z)
    (u : StackInGroupoids.Hom Q A) {t : StackInGroupoids.Hom Q Z}
    (c : (u ≫ f : St Q ⟶ St Z) ≅ t) :
    (etaleModuleCompIso f u hZ hA hQ).symm ≪≫ etaleModuleTwoIso c hZ hQ =
      dmModulePullbackComp u f hQ hA hZ ≪≫ etalePullbackTwoIso hZ hQ c := by
  rw [dmModulePullbackComp_eq_etaleModuleCompIso, etalePullbackTwoIso_eq,
    etaleModuleTwoIso_eq]

unseal dmModulePullback in
/-- Faithfulness along an étale surjective chart, for the module pullback. -/
private theorem dm_chart_injective {Z : StackInGroupoids.{0}} (hZ : IsDeligneMumford Z)
    {A : Scheme.{0}} (f : StackInGroupoids.Hom (schemeStack A) Z)
    (he : IsRepresentableWith (HoldsViaSome @Etale) f)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) f)
    (hA : IsDeligneMumford (schemeStack A))
    {M N : DifferentialStackModules Z} (x y : M ⟶ N)
    (h : (Lm f hZ hA).map x = (Lm f hZ hA).map y) : x = y :=
  chart_map_injective hZ ⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj A, f, he⟩
    (coversTop_of_etale_surjective_schemeChart hZ A f he hs) x y h

section
set_option allowUnsafeReducibility true
attribute [local reducible] dmModulePullback

/-- Descent of maps along an étale surjective chart, for the module pullback. -/
private theorem dm_chart_descent {Z : StackInGroupoids.{0}} (hZ : IsDeligneMumford Z)
    (U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (hcov : (etaleTopology Z.toSchPseudofunctor).CoversTop (fun _ : PUnit.{1} => U))
    {M N : DifferentialStackModules Z}
    (φ : (Lm U.v hZ (algebraicSpace_isDeligneMumford U.V)).obj M ⟶ (Lm U.v hZ (algebraicSpace_isDeligneMumford U.V)).obj N)
    (hφ : ∀ (Q : StackInGroupoids.{0}) (hQ : IsDeligneMumford Q)
      (t : StackInGroupoids.Hom Q Z) (u₁ u₂ : StackInGroupoids.Hom Q (ofAlgSpace U.V))
      (c₁ : (u₁ ≫ U.v : St Q ⟶ St Z) ≅ t) (c₂ : (u₂ ≫ U.v : St Q ⟶ St Z) ≅ t),
      (dmModulePullbackComp u₁ U.v hQ (algebraicSpace_isDeligneMumford U.V) hZ ≪≫ etalePullbackTwoIso hZ hQ c₁).inv.app M ≫
          (Lm u₁ (algebraicSpace_isDeligneMumford U.V) hQ).map φ ≫
          (dmModulePullbackComp u₁ U.v hQ (algebraicSpace_isDeligneMumford U.V) hZ ≪≫ etalePullbackTwoIso hZ hQ c₁).hom.app N =
        (dmModulePullbackComp u₂ U.v hQ (algebraicSpace_isDeligneMumford U.V) hZ ≪≫ etalePullbackTwoIso hZ hQ c₂).inv.app M ≫
          (Lm u₂ (algebraicSpace_isDeligneMumford U.V) hQ).map φ ≫
          (dmModulePullbackComp u₂ U.v hQ (algebraicSpace_isDeligneMumford U.V) hZ ≪≫ etalePullbackTwoIso hZ hQ c₂).hom.app N) :
    ∃ ψ : M ⟶ N, (Lm U.v hZ (algebraicSpace_isDeligneMumford U.V)).map ψ = φ :=
  exists_chart_descent hZ U hcov φ (fun Q hQ t u₁ u₂ c₁ c₂ => by
    rw [etale_tri_eq hZ (algebraicSpace_isDeligneMumford U.V) hQ U.v u₁ c₁,
      etale_tri_eq hZ (algebraicSpace_isDeligneMumford U.V) hQ U.v u₂ c₂]
    exact hφ Q hQ t u₁ u₂ c₁ c₂)

end

/-- A map of pulled back modules compatible with the overlap of a cover comes
from exactly one map, when the target is a vector bundle and some surjective
étale chart lifts to the cover. -/
theorem dmPullback_existsUnique {W Z : StackInGroupoids.{0}} (π : StackInGroupoids.Hom W Z)
    (hW : IsDeligneMumford W) (hZ : IsDeligneMumford Z)
    (hπ : IsRepresentableWith (fun _ _ _ => True) π)
    {A : Scheme.{0}} (l : StackInGroupoids.Hom (schemeStack A) W)
    (he : IsRepresentableWith (HoldsViaSome @Etale) (l.vcomp π))
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) (l.vcomp π))
    {M N : DifferentialStackModules Z} (hN : (Free Z) N)
    (φ : (Lm π hZ hW).obj M ⟶ (Lm π hZ hW).obj N) :
    let R := twoFibreProductStack π π
    let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford π π hW hZ hW
    let a : StackInGroupoids.Hom R W := TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π
    let b : StackInGroupoids.Hom R W := TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π
    let θ := dmModuleSquareOfCell π a π b (twoFibreProductComm π π) hZ hW hW hR
    (Lm a hW hR).map φ ≫ θ.hom.app N = θ.hom.app M ≫ (Lm b hW hR).map φ →
      ∃! ψ : M ⟶ N, (Lm π hZ hW).map ψ = φ := by
  intro R hR a b θ hφ
  have hA : IsDeligneMumford (schemeStack A) := schemeStack_isDeligneMumford A
  let S := ofAlgSpace (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj A)
  have hS : IsDeligneMumford S := algebraicSpace_isDeligneMumford _
  let lS : StackInGroupoids.Hom S W := l
  let f : StackInGroupoids.Hom S Z := lS.vcomp π
  have heS : IsRepresentableWith (HoldsViaSome @Etale) f := he
  let U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor :=
    ⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj A, f, heS⟩
  have hcov : (etaleTopology Z.toSchPseudofunctor).CoversTop (fun _ : PUnit.{1} => U) :=
    coversTop_of_etale_surjective_schemeChart hZ A (l.vcomp π) he hs
  let κ := dmModulePullbackComp lS π hS hW hZ
  let φA : (Lm f hZ hS).obj M ⟶ (Lm f hZ hS).obj N :=
    κ.inv.app M ≫ (Lm lS hW hS).map φ ≫ κ.hom.app N
  have cocycle : ∀ (Q : StackInGroupoids.{0}) (hQ : IsDeligneMumford Q)
      (t : StackInGroupoids.Hom Q Z) (u₁ u₂ : StackInGroupoids.Hom Q S)
      (c₁ : (u₁ ≫ f : St Q ⟶ St Z) ≅ t) (c₂ : (u₂ ≫ f : St Q ⟶ St Z) ≅ t),
      (dmModulePullbackComp u₁ f hQ hS hZ ≪≫ etalePullbackTwoIso hZ hQ c₁).inv.app M ≫
          (Lm u₁ hS hQ).map φA ≫
          (dmModulePullbackComp u₁ f hQ hS hZ ≪≫ etalePullbackTwoIso hZ hQ c₁).hom.app N =
        (dmModulePullbackComp u₂ f hQ hS hZ ≪≫ etalePullbackTwoIso hZ hQ c₂).inv.app M ≫
          (Lm u₂ hS hQ).map φA ≫
          (dmModulePullbackComp u₂ f hQ hS hZ ≪≫ etalePullbackTwoIso hZ hQ c₂).hom.app N := by
    intro Q hQ t u₁ u₂ c₁ c₂
    have conj : ∀ (u : StackInGroupoids.Hom Q S)
        (c : (u ≫ f : St Q ⟶ St Z) ≅ t),
        let w : StackInGroupoids.Hom Q W := u.vcomp lS
        let c' : (w ≫ π : St Q ⟶ St Z) ≅ t :=
          Pseudofunctor.StrongTrans.associator u lS π ≪≫ c
        let E := dmModulePullbackComp w π hQ hW hZ ≪≫ etalePullbackTwoIso hZ hQ c'
        (dmModulePullbackComp u f hQ hS hZ ≪≫ etalePullbackTwoIso hZ hQ c).inv.app M ≫
            (Lm u hS hQ).map φA ≫
            (dmModulePullbackComp u f hQ hS hZ ≪≫ etalePullbackTwoIso hZ hQ c).hom.app N =
          E.inv.app M ≫ (Lm w hW hQ).map φ ≫ E.hom.app N := by
      intro u c w c' E
      let mu := dmModulePullbackComp u lS hQ hS hW
      have key : ∀ K : DifferentialStackModules Z,
          (dmModulePullbackComp u f hQ hS hZ ≪≫ etalePullbackTwoIso hZ hQ c).app K =
            (Lm u hS hQ).mapIso (κ.app K).symm ≪≫ mu.app ((Lm π hZ hW).obj K) ≪≫ E.app K := by
        intro K
        apply Iso.ext
        have hassoc := comp_hom_associator hZ hW hS hQ π lS u K
        have htr := congrArg (fun e => e.hom.app K) (etalePullbackTwoIso_trans hZ hQ
          (Pseudofunctor.StrongTrans.associator u lS π) c)
        simp only [Iso.trans_hom, NatTrans.comp_app] at htr
        simp only [Iso.app_hom, Iso.trans_hom, NatTrans.comp_app, Functor.mapIso_hom,
          Iso.symm_hom, Iso.app_inv, E, c', mu, κ, w]
        erw [htr, reassoc_of% hassoc]
        erw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id_app,
          CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc]
      have hhom : (dmModulePullbackComp u f hQ hS hZ ≪≫ etalePullbackTwoIso hZ hQ c).hom.app N =
          (Lm u hS hQ).map (κ.inv.app N) ≫ mu.hom.app ((Lm π hZ hW).obj N) ≫ E.hom.app N :=
        congrArg Iso.hom (key N)
      have hinv : (dmModulePullbackComp u f hQ hS hZ ≪≫ etalePullbackTwoIso hZ hQ c).inv.app M =
          E.inv.app M ≫ mu.inv.app ((Lm π hZ hW).obj M) ≫ (Lm u hS hQ).map (κ.hom.app M) := by
        have := congrArg Iso.inv (key M)
        simp only [Iso.app_inv, Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, Iso.app_hom,
          Category.assoc] at this
        exact this
      rw [hhom, hinv]
      exact conj_chase (Lm u hS hQ) (κ.app M) (κ.app N) ((Lm lS hW hS).map φ) (E.inv.app M)
        ((mu.app ((Lm π hZ hW).obj M)).symm) ((mu.app ((Lm π hZ hW).obj N)).symm)
        ((Lm w hW hQ).map φ) (E.hom.app N) (by
          exact (mu.inv.naturality φ).symm ▸ rfl)
    rw [conj u₁ c₁, conj u₂ c₂]
    let w₁ : StackInGroupoids.Hom Q W := u₁.vcomp lS
    let w₂ : StackInGroupoids.Hom Q W := u₂.vcomp lS
    let d₁ : (w₁ ≫ π : St Q ⟶ St Z) ≅ t := Pseudofunctor.StrongTrans.associator u₁ lS π ≪≫ c₁
    let d₂ : (w₂ ≫ π : St Q ⟶ St Z) ≅ t := Pseudofunctor.StrongTrans.associator u₂ lS π ≪≫ c₂
    let E₁ := dmModulePullbackComp w₁ π hQ hW hZ ≪≫ etalePullbackTwoIso hZ hQ d₁
    let E₂ := dmModulePullbackComp w₂ π hQ hW hZ ≪≫ etalePullbackTwoIso hZ hQ d₂
    change (E₁.app M).inv ≫ (Lm w₁ hW hQ).map φ ≫ (E₁.app N).hom =
      (E₂.app M).inv ≫ (Lm w₂ hW hQ).map φ ≫ (E₂.app N).hom
    have S : ∀ K : DifferentialStackModules Z,
        (dmModuleSquareOfCell π w₁ π w₂ (d₁ ≪≫ d₂.symm) hZ hW hW hQ).hom.app K =
          (E₁.app K).hom ≫ (E₂.app K).inv := by
      intro K
      have htr := congrArg (fun e => e.hom.app K) (etalePullbackTwoIso_trans hZ hQ d₁ d₂.symm)
      simp only [Iso.trans_hom, NatTrans.comp_app] at htr
      rw [dmModuleSquareOfCell_hom_app]
      erw [htr, etaleTwo_symm_hom_app hZ hQ d₂ K]
      simp only [E₁, E₂, Iso.app_hom, Iso.app_inv, Iso.trans_hom, Iso.trans_inv,
        NatTrans.comp_app, Category.assoc]
    have h := compat_on_test π hW hZ hQ hR w₁ w₂ (d₁ ≪≫ d₂.symm) φ hφ
    rw [S M, S N] at h
    rw [Iso.inv_comp_eq]
    apply (cancel_mono (E₂.app N).inv).mp
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    simpa only [Category.assoc] using h
  obtain ⟨ψ, hψ⟩ := dm_chart_descent hZ U hcov φA cocycle
  have hlψS : (Lm lS hW hS).map ((Lm π hZ hW).map ψ) = (Lm lS hW hS).map φ := by
    have n : (Lm lS hW hS).map ((Lm π hZ hW).map ψ) ≫ κ.hom.app N =
        κ.hom.app M ≫ (Lm f hZ hS).map ψ := κ.hom.naturality ψ
    have hψ' : (Lm f hZ hS).map ψ = φA := hψ
    rw [hψ'] at n
    simp only [φA, Iso.hom_inv_id_app_assoc] at n
    exact (cancel_mono (κ.hom.app N)).mp n
  have hlψ : (Lm l hW hA).map ((Lm π hZ hW).map ψ) = (Lm l hW hA).map φ := hlψS
  have hπψ : (Lm π hZ hW).map ψ = φ := by
    obtain ⟨B, n, hne, hns⟩ := hW.exists_etale_atlas
    obtain ⟨C, v, u, hv, hvs, ⟨c⟩⟩ := exists_surjective_chart_lift f he hs (n.vcomp π)
    obtain ⟨hme, hms⟩ := isRepresentableWith_etale_surjective_comp_scheme v n hne hns
    have hC : IsDeligneMumford (schemeStack C) := schemeStack_isDeligneMumford C
    let m : StackInGroupoids.Hom (schemeStack C) W := (HodgeAtoms.schemeStackMap v).vcomp n
    let uA : StackInGroupoids.Hom (schemeStack C) (schemeStack A) := HodgeAtoms.schemeStackMap u
    let w : StackInGroupoids.Hom (schemeStack C) W := uA.vcomp l
    let gm : (m ≫ π : St (schemeStack C) ⟶ St Z) ≅ w ≫ π :=
      Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap v) n π ≪≫ c ≪≫
        (Pseudofunctor.StrongTrans.associator uA l π).symm
    apply dm_chart_injective hW m hme hms hC
    have h1 := compat_on_test π hW hZ hC hR m w gm φ hφ
    have h2 := compat_on_test π hW hZ hC hR m w gm ((Lm π hZ hW).map ψ) (θ.hom.naturality ψ)
    have hw : (Lm w hW hC).map ((Lm π hZ hW).map ψ) = (Lm w hW hC).map φ := by
      let mu := dmModulePullbackComp uA l hC hA hW
      have n1 : (Lm uA hA hC).map ((Lm l hW hA).map ((Lm π hZ hW).map ψ)) ≫
            mu.hom.app ((Lm π hZ hW).obj N) =
          mu.hom.app ((Lm π hZ hW).obj M) ≫ (Lm w hW hC).map ((Lm π hZ hW).map ψ) :=
        mu.hom.naturality ((Lm π hZ hW).map ψ)
      have n2 : (Lm uA hA hC).map ((Lm l hW hA).map φ) ≫ mu.hom.app ((Lm π hZ hW).obj N) =
          mu.hom.app ((Lm π hZ hW).obj M) ≫ (Lm w hW hC).map φ := mu.hom.naturality φ
      rw [hlψ] at n1
      exact (cancel_epi (mu.hom.app ((Lm π hZ hW).obj M))).mp (n1.symm.trans n2)
    rw [hw] at h2
    exact (cancel_mono ((dmModuleSquareOfCell π m π w gm hZ hW hW hC).hom.app N)).mp
      (h2.trans h1.symm)
  refine ⟨ψ, hπψ, fun ψ' hψ' => ?_⟩
  apply dm_chart_injective hZ (l.vcomp π) he hs hA
  let κA := dmModulePullbackComp l π hA hW hZ
  have n : (Lm l hW hA).map ((Lm π hZ hW).map ψ') ≫ κA.hom.app N =
      κA.hom.app M ≫ (Lm (l.vcomp π) hZ hA).map ψ' := κA.hom.naturality ψ'
  have n' : (Lm l hW hA).map ((Lm π hZ hW).map ψ) ≫ κA.hom.app N =
      κA.hom.app M ≫ (Lm (l.vcomp π) hZ hA).map ψ := κA.hom.naturality ψ
  rw [hψ', ← hπψ] at n
  exact (cancel_epi (κA.hom.app M)).mp (n.symm.trans n')

end HodgeAtoms
