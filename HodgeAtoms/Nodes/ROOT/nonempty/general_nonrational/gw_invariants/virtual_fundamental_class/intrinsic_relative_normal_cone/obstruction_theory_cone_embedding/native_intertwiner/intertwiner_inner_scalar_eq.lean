module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwines
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.model_over_tests_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.vertical_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.clause_transport

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack Limits TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


open Pseudofunctor.CoGrothendieck (map mapCompIso)
open HodgeAtoms.Cones
set_option quotPrecheck false

local notation "fibre(" Z ", " T ")" => (Z).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor

set_option backward.isDefEq.respectTransparency false in
/-- Any inner intertwiner isomorphism between comparison points at the same test scheme induces the
canonical transport on underlying test schemes and pulls back equal outer scalars to each other. -/
theorem intertwiner_inner_scalar_eq {Base : Scheme.{0}}
    {Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom Y (schemeStack Base)}
    {X : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (bc : Y.toSchPseudofunctor.CoGrothendieck ⥤ X.CoGrothendieck)
    {N V : StackInGroupoids.{0}}
    {πN : StackInGroupoids.Hom N Y}
    {πV : StackInGroupoids.Hom V Y}
    (A : Cones.PointedContractingA1Action Y N πN p)
    (B : Cones.PointedContractingA1Action Y V πV p)
    {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    (a : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck)
    (b : V.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Q).CoGrothendieck)
    (LP : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (LQ : StructureSheafLinearPicardStack J ⟨_, hR⟩ Q)
    (ca : IntrinsicConeActionComparisonMaps A LP bc a)
    (cb : IntrinsicConeActionComparisonMaps B LQ bc b)
    (M : PicardStackMorphism P Q
      (fun z => LP.monoidal z.as.unop) (fun z => LQ.monoidal z.as.unop)
      (fun z => LP.symmetric z.as.unop) (fun z => LQ.symmetric z.as.unop)
      (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
    (φ : N.toSchPseudofunctor ⟶ V.toSchPseudofunctor)
    (τ : map φ ⋙ b.functor ≅ a.functor ⋙ map (totalStackMorphism M.toStrongTrans))
    (T : Scheme.{0}) (s t : Γ(T, ⊤)) (z : fibre(N, T))
    (e_t : (map (scalarDomainMorphism (R := (commRingSheafUniverseLift.{1, 0, 0, 1}
        (Scheme.bigStructureSheaf Base)).obj) M.toStrongTrans)).obj
        (intrinsicConeActionCompareAt ca T t z).point ≅
      (intrinsicConeActionCompareAt cb T t (atTest(φ, T).obj z)).point)
    (hEt1 : (map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1}
        (scalarProdSnd (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj X)
        (totalStackProj Q))).map e_t.hom =
      (map (totalStackMorphism M.toStrongTrans)).map
        (intrinsicConeActionCompareAt ca T t z).projection.inv ≫
      τ.inv.app ((Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor T).obj z) ≫
      (intrinsicConeActionCompareAt cb T t (atTest(φ, T).obj z)).projection.hom)
    (hTa : (intrinsicConeActionCompareAt ca T t z).point.base.left = T)
    (hTb : (intrinsicConeActionCompareAt cb T t (atTest(φ, T).obj z)).point.base.left = T)
    (r_a : ((commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj).obj
      (op (intrinsicConeActionCompareAt ca T t z).point.base))
    (r_b : ((commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj).obj
      (op (intrinsicConeActionCompareAt cb T t (atTest(φ, T).obj z)).point.base))
    (hra : (hTa ▸ r_a.down) = s) (hrb : (hTb ▸ r_b.down) = s) :
    ((commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj).map
      e_t.hom.base.op r_b = r_a := by
  revert hrb
  revert hra
  revert r_b
  revert r_a
  revert hTb
  revert hTa
  revert hEt1
  revert e_t
  rw [intrinsicConeActionCompareAt_eq ca T t z,
    intrinsicConeActionCompareAt_eq cb T t (atTest(φ, T).obj z)]
  intro e_t hEt1 hTa hTb r_a r_b hra hrb
  let RR := (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj
  let U_P := Pseudofunctor.CoGrothendieck.forget (totalStack P) ⋙ Over.forget Base
  let U_Q := Pseudofunctor.CoGrothendieck.forget (totalStack Q) ⋙ Over.forget Base
  let sndN := map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p) πN)
  let sndV := map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p) πV)
  obtain ⟨e_a⟩ := model_over_tests_iso bc A a LP ca
  obtain ⟨e_b⟩ := model_over_tests_iso bc B b LQ cb
  have hA_iso : Functor.isoWhiskerLeft sndN e_a =
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ca.actedOn U_P ≪≫
      Functor.associator _ _ _ ≪≫
      eqToIso ca.domainOverTests :=
    HodgeAtoms.forget_natIso_unique (Cones.actionDomain Y N πN p)
      ⟨Functor.isoWhiskerLeft sndN e_a⟩ _ _
  have hB_iso : Functor.isoWhiskerLeft sndV e_b =
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight cb.actedOn U_Q ≪≫
      Functor.associator _ _ _ ≪≫
      eqToIso cb.domainOverTests :=
    HodgeAtoms.forget_natIso_unique (Cones.actionDomain Y V πV p)
      ⟨Functor.isoWhiskerLeft sndV e_b⟩ _ _
  have hτ_iso : Functor.isoWhiskerLeft (map φ) e_b =
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight τ U_Q ≪≫
      Functor.associator _ _ _ ≪≫
      e_a :=
    HodgeAtoms.forget_natIso_unique N.toSchPseudofunctor
      ⟨Functor.isoWhiskerLeft (map φ) e_b⟩ _ _
  let dN := (Pseudofunctor.CoGrothendieck.ι (Cones.actionDomain Y N πN p) T).obj
    ((Cones.scalarSectionOnTest πN p T t).obj z)
  let dV := (Pseudofunctor.CoGrothendieck.ι (Cones.actionDomain Y V πV p) T).obj
    ((Cones.scalarSectionOnTest πV p T t).obj (atTest(φ, T).obj z))
  let iz := (Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor T).obj z
  let jφz := (Pseudofunctor.CoGrothendieck.ι V.toSchPseudofunctor T).obj (atTest(φ, T).obj z)
  have hA_pt : e_a.hom.app iz =
      U_P.map (ca.actedOn.hom.app dN) ≫ eqToHom hTa := by
    have h := congrArg (fun α => α.hom.app dN) hA_iso
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp,
      CategoryTheory.eqToIso.hom, CategoryTheory.eqToHom_app] at h
    exact h
  have hB_pt : e_b.hom.app jφz =
      U_Q.map (cb.actedOn.hom.app dV) ≫ eqToHom hTb := by
    have h := congrArg (fun α => α.hom.app dV) hB_iso
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp,
      CategoryTheory.eqToIso.hom, CategoryTheory.eqToHom_app] at h
    exact h
  have hτ_pt : e_b.hom.app jφz = U_Q.map (τ.hom.app iz) ≫ e_a.hom.app iz := by
    have h := congrArg (fun α => α.hom.app iz) hτ_iso
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp] at h
    exact h
  have hbase : e_t.hom.base.left = eqToHom (hTa.trans hTb.symm) := by
    have h1 : e_t.hom.base.left =
        U_P.map (ca.actedOn.inv.app dN) ≫
          U_Q.map (τ.inv.app iz) ≫
          U_Q.map (cb.actedOn.hom.app dV) := by
      have h := congrArg U_Q.map hEt1
      simp only [Functor.map_comp] at h
      exact h
    have hA_inv : U_P.map (ca.actedOn.inv.app dN) =
        eqToHom hTa ≫ e_a.inv.app iz := by
      apply (cancel_epi (U_P.map (ca.actedOn.hom.app dN))).mp
      rw [← U_P.map_comp, Iso.hom_inv_id_app, U_P.map_id, ← Category.assoc, ← hA_pt,
        Iso.hom_inv_id_app]
      rfl
    have hB_hom : U_Q.map (cb.actedOn.hom.app dV) =
        e_b.hom.app jφz ≫ eqToHom hTb.symm := by
      rw [hB_pt]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hτ_inv : U_Q.map (τ.inv.app iz) = e_a.hom.app iz ≫ e_b.inv.app jφz := by
      apply (cancel_epi (U_Q.map (τ.hom.app iz))).mp
      rw [← U_Q.map_comp, Iso.hom_inv_id_app, U_Q.map_id,
        ← Category.assoc, ← hτ_pt, Iso.hom_inv_id_app]
      rfl
    rw [h1, hA_inv, hτ_inv, hB_hom]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, eqToHom_trans]
  have htr : (hTa ▸ (RR.map e_t.hom.base.op r_b).down) = s :=
    HodgeAtoms.ringSection_transport e_t.hom.base hTa hTb hbase r_b s hrb
  have heq_tr : (hTa ▸ (RR.map e_t.hom.base.op r_b).down : Γ(T, ⊤)) = (hTa ▸ r_a.down) :=
    htr.trans hra.symm
  have key : ∀ {U T' : Scheme.{0}} (h : U = T') (x y : ULift.{1, 0} Γ(U, ⊤)),
      (h ▸ x.down : Γ(T', ⊤)) = (h ▸ y.down) → x = y := by
    intro U T' h x y hxy
    subst h
    exact ULift.ext hxy
  exact key hTa (RR.map e_t.hom.base.op r_b) r_a heq_tr

end HodgeAtoms.Stack
