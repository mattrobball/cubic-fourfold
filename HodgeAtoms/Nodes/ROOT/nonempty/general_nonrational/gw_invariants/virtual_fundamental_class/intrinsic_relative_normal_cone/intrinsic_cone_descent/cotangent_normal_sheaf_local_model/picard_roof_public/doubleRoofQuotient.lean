module

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_term_quasi_isomorphism_invariance_slice_equivalence
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.linear_truncation_quotient_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.kernel_cokernel_map_composition

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w u v

section

set_option backward.isDefEq.respectTransparency false in
/-- Good truncation recovers the original arrow naturally in its square. -/
theorem exists_double_truncation_natural (E : Type*) [Category* E] [Abelian E] :
    Nonempty (cochainDoubleFunctor E 0 ⋙ goodTruncationArrow E ≅ 𝟭 (Arrow E)) := by
  let D := cochainDoubleFunctor E 0
  let T := goodTruncationArrow E
  let rel : (ComplexShape.up ℤ).Rel 0 1 := rfl
  have hl (A : Arrow E) : IsIso (cokernel.π ((D.obj A).d (-1) 0)) := by
    change IsIso (cokernel.π ((double A.hom rel).d (-1) 0))
    rw [double_d_eq_zero₀ _ _ _ _ (by decide)]
    infer_instance
  have hr (A : Arrow E) : IsIso (kernel.ι ((D.obj A).d 1 2)) := by
    change IsIso (kernel.ι ((double A.hom rel).d 1 2))
    rw [double_d_eq_zero₁ _ _ _ _ (by decide)]
    infer_instance
  let l (A : Arrow E) := (asIso (cokernel.π ((D.obj A).d (-1) 0))).symm ≪≫
    doubleXIso₀ A.hom rel
  let r (A : Arrow E) := asIso (kernel.ι ((D.obj A).d 1 2)) ≪≫
    doubleXIso₁ A.hom rel (by decide)
  have comm (A : Arrow E) : (l A).hom ≫ A.hom = (T.obj (D.obj A)).hom ≫ (r A).hom := by
    let K := D.obj A
    apply (cancel_epi (cokernel.π (K.d (-1) 0))).mp
    change _ = cokernel.π (K.d (-1) 0) ≫
      cokernel.desc (K.d (-1) 0) (kernel.lift (K.d 1 2) (K.d 0 1) _) _ ≫ (r A).hom
    simp only [l, r, K, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
      IsIso.hom_inv_id_assoc, cokernel.π_desc_assoc, kernel.lift_ι_assoc]
    change _ = (double A.hom rel).d 0 1 ≫ _
    rw [double_d _ _ (by decide)]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let i (A : Arrow E) : T.obj (D.obj A) ≅ A := Arrow.isoMk (l A) (r A) (comm A)
  refine ⟨NatIso.ofComponents i ?_⟩
  intro A B f
  apply Arrow.hom_ext
  · change (T.map (D.map f)).left ≫ (l B).hom = (l A).hom ≫ f.left
    apply (cancel_epi (cokernel.π ((D.obj A).d (-1) 0))).mp
    change cokernel.π ((D.obj A).d (-1) 0) ≫
      cokernel.map ((D.obj A).d (-1) 0) ((D.obj B).d (-1) 0)
        ((D.map f).f (-1)) ((D.map f).f 0) ((D.map f).comm (-1) 0) ≫ (l B).hom = _
    simp only [l, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc,
      IsIso.hom_inv_id_assoc, cokernel.map, cokernel.π_desc_assoc]
    rw [show (D.map f).f 0 = _ from cochainDoubleFunctor_map_f0 0 f]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · change (T.map (D.map f)).right ≫ (r B).hom = (r A).hom ≫ f.right
    change kernel.map ((D.obj A).d 1 2) ((D.obj B).d 1 2)
      ((D.map f).f 1) ((D.map f).f 2) ((D.map f).comm 1 2).symm ≫ (r B).hom = _
    simp only [r, Iso.trans_hom, asIso_hom, kernel.map, kernel.lift_ι_assoc, Category.assoc]
    rw [show (D.map f).f 1 = _ from cochainDoubleFunctor_map_f1_zero f]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A square invertible on the derived doubles induces isomorphisms
on both the kernel and the cokernel of the original arrows. -/
theorem double_kernel_cokernel_of_isIso {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{w} E] {A B : Arrow E} (f : A ⟶ B)
    (h : IsIso ((cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q).map f)) :
    IsIso (kernel.map A.hom B.hom f.left f.right f.w.symm) ∧
    IsIso (cokernel.map A.hom B.hom f.left f.right f.w) := by
  let g := (cochainDoubleFunctor E 0).map f
  have hg : QuasiIso g := (DerivedCategory.isIso_Q_map_iff_quasiIso E g).mp h
  obtain ⟨hk, hc⟩ := goodTruncationArrow_kernel_cokernel_isIso_of_quasiIso g
  have leg {X Y : Arrow E} (e : X ≅ Y) :
      IsIso (kernel.map X.hom Y.hom e.hom.left e.hom.right e.hom.w.symm) ∧
      IsIso (cokernel.map X.hom Y.hom e.hom.left e.hom.right e.hom.w) :=
    ⟨(kernel.mapIso X.hom Y.hom (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e)
      e.hom.w.symm).isIso_hom, (cokernel.mapIso X.hom Y.hom (Arrow.leftFunc.mapIso e)
        (Arrow.rightFunc.mapIso e) e.hom.w.symm).isIso_hom⟩
  obtain ⟨i⟩ := exists_double_truncation_natural E
  let t := (goodTruncationArrow E).map g
  have ht : t ≫ i.hom.app B = i.hom.app A ≫ f := i.hom.naturality f
  have h₁ := leg (i.app A).symm
  have h₂ := leg (i.app B)
  have p := isIso_kernel_cokernel_map_comp t (i.hom.app B) hk h₂.1 hc h₂.2
  have q := isIso_kernel_cokernel_map_comp (i.inv.app A) (t ≫ i.hom.app B) h₁.1 p.1 h₁.2 p.2
  rw [ht, i.inv_hom_id_app_assoc] at q
  exact q

end

/-- On every slice the prescribed quotient pushforward of a roof leg
is an equivalence if its two-term derived map is invertible. -/
theorem double_pushforward_isEquivalence {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (O : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf O))]
    {A B : Arrow (SheafOfModules.{w} (ringCatSheaf O))} (f : A ⟶ B)
    (h : IsIso ((cochainDoubleFunctor _ 0 ⋙ DerivedCategory.Q).map f)) (U : C) :
    let l := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.map f
    let res := J.overPullback AddCommGrpCat.{w} U
    (QuotientObject.pushforward (J := J.over U) (res.map l.left) (res.map l.right)
      (res.map_commSq (CommSq.mk l.w.symm)).w).IsEquivalence := by
  obtain ⟨hk, hc⟩ := double_kernel_cokernel_of_isIso f h
  have k := toSheaf_kernel_map_isIso O _ _ _ _ f.w.symm hk
  have c := toSheaf_cokernel_map_isIso O _ _ _ _ f.w.symm hc
  intro l res
  exact (twoTermQuasiIsomorphism_invariance_slice_equivalence l.left l.right l.w.symm k c U).1

end HodgeAtoms.Stack
