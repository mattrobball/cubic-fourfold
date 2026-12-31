module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.AlgebraicGeometry.Limits.Affine.Integral
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.EqToHom
import StacksFrontier.AlgebraicGeometry.LimitDescentGlueing.Glueing
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.sections_descend_common_stage

public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u



/-- Descend a locally finitely presented quasi-compact quasi-separated family and finitely many
sections to a finitely generated subalgebra. -/
@[blueprint "degree_substack_curve_family_finite_presentation_spreadout"]
theorem degree_substack_curve_family_finite_presentation_spreadout
    (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
    (C : Scheme.{u}) (π : C ⟶ Spec (.of A))
    (hlfp : LocallyOfFinitePresentation π) (hqc : QuasiCompact π)
    (hqs : QuasiSeparated π)
    (n : ℕ) (x : Fin n → (Spec (.of A) ⟶ C))
    (hsection : ∀ i, x i ≫ π = 𝟙 _) :
    ∃ A₀ : Subalgebra R A,
      ∃ hA₀ : A₀.FG,
        ∃ C₀ : Scheme.{u},
          ∃ π₀ : C₀ ⟶ Spec (.of A₀),
            ∃ hlfp₀ : LocallyOfFinitePresentation π₀,
              ∃ hqc₀ : QuasiCompact π₀,
                ∃ hqs₀ : QuasiSeparated π₀,
                  ∃ x₀ : Fin n → (Spec (.of A₀) ⟶ C₀),
                    ∃ hsection₀ : ∀ i, x₀ i ≫ π₀ = 𝟙 _,
                      ∃ φ₀ : Spec (.of A) ⟶ Spec (.of A₀),
                        ∃ hφcanonical : φ₀ =
                          Spec.map (CommRingCat.ofHom A₀.val.toRingHom),
                          ∃ hφR : φ₀ ≫
                            Spec.map (CommRingCat.ofHom (algebraMap R A₀)) =
                              Spec.map (CommRingCat.ofHom (algebraMap R A)),
                            ∃ e : pullback π₀ φ₀ ≅ C,
                              ∃ hebase : e.hom ≫ π = pullback.snd π₀ φ₀,
                                ∃ xU : Fin n → (Spec (.of A) ⟶ pullback π₀ φ₀),
                                  ∃ hxUfst : ∀ i,
                                    xU i ≫ pullback.fst π₀ φ₀ = φ₀ ≫ x₀ i,
                                    ∃ hxUsnd : ∀ i,
                                      xU i ≫ pullback.snd π₀ φ₀ = 𝟙 _,
                                      ∀ i, xU i ≫ e.hom = x i := by
  classical
  have heqself : ∀ {X : Scheme.{u}} (h : X = X), eqToHom h = 𝟙 X := by
    intro X h; cases h; rfl
  -- The system of spectra of finitely generated subalgebras, as schemes.
  set Dc : (Finset A)ᵒᵖ ⥤ Scheme.{u} :=
    CommRingCat.specSubalgebraDiagram (CommRingCat.of R) A ⋙
      Over.forget (Spec (CommRingCat.of R)) with Dc_def
  set cc0 : Cone Dc := (Over.forget (Spec (CommRingCat.of R))).mapCone
    (CommRingCat.specSubalgebraCone (CommRingCat.of R) A) with cc0_def
  have hcc0 : IsLimit cc0 := isLimitOfPreserves _
    (CommRingCat.isLimitSpecSubalgebraCone (CommRingCat.of R) A)
  have hobj : ∀ s : Finset A, Dc.obj (op s) =
      Spec (CommRingCat.of (Algebra.adjoin R (s : Set A))) := by
    intro s
    show ((CommRingCat.specSubalgebraDiagram (CommRingCat.of R) A).obj (op s)).left = _
    rw [CommRingCat.specSubalgebraDiagram_obj]
    exact rfl
  have hpt : cc0.pt = Spec (CommRingCat.of A) := by
    show ((Over.forget (Spec (CommRingCat.of R))).mapCone
      (CommRingCat.specSubalgebraCone (CommRingCat.of R) A)).pt = _
    rw [CategoryTheory.Functor.mapCone_pt, CategoryTheory.Over.forget_obj,
      CommRingCat.specSubalgebraCone_pt]
    exact rfl
  haveI : CategoryTheory.FinallySmall.{u} (Finset A) :=
    CategoryTheory.FinallySmall.mk' (CategoryTheory.Functor.id (Finset A))
  haveI : ∀ {s t : (Finset A)ᵒᵖ} (a : s ⟶ t), IsAffineHom (Dc.map a) := fun a =>
    inferInstanceAs (IsAffineHom (((CommRingCat.specSubalgebraDiagram
      (CommRingCat.of R) A).map a).left))
  haveI : ∀ s : (Finset A)ᵒᵖ, CompactSpace (Dc.obj s) := by
    intro s
    have hs : Dc.obj s = Spec (CommRingCat.of (Algebra.adjoin R (s.unop : Set A))) := by
      have h := hobj s.unop
      rwa [Opposite.op_unop] at h
    rw [hs]; infer_instance
  haveI : ∀ s : (Finset A)ᵒᵖ, QuasiSeparatedSpace (Dc.obj s) := by
    intro s
    have hs : Dc.obj s = Spec (CommRingCat.of (Algebra.adjoin R (s.unop : Set A))) := by
      have h := hobj s.unop
      rwa [Opposite.op_unop] at h
    rw [hs]; infer_instance
  -- Extend the cone along the identification of its apex with `Spec A`.
  set cc : Cone Dc := cc0.extend (eqToHom hpt.symm) with cc_def
  have hcc : IsLimit cc := IsLimit.extendIso (eqToHom hpt.symm) hcc0
  haveI : LocallyOfFinitePresentation π := hlfp
  haveI : QuasiCompact π := hqc
  haveI : QuasiSeparated π := hqs
  have hCqc : CompactSpace C := (quasiCompact_iff_compactSpace π).mp hqc
  have hCqs : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨i, Xi, hXiqc, hXiqs, hXiLFP, ⟨eOver⟩⟩ :=
    Stacks.AlgebraicGeometry.LimitDescent.exists_model_of_finitePresentation Dc cc hcc
      (Over.mk π) hCqc hCqs hlfp
  haveI : CompactSpace Xi.left := hXiqc
  haveI : QuasiSeparatedSpace Xi.left := hXiqs
  haveI : LocallyOfFinitePresentation Xi.hom := hXiLFP
  -- The model isomorphism, as a scheme isomorphism.
  let ePB : pullback Xi.hom (cc.π.app (op i)) ≅ C :=
    eqToIso (CategoryTheory.Over.pullback_obj_left (cc.π.app (op i)) Xi).symm ≪≫
      ((Over.forget cc.pt).mapIso eOver).symm
  have hK : eqToHom (CategoryTheory.Over.pullback_obj_left (cc.π.app (op i)) Xi) ≫
        pullback.snd Xi.hom (cc.π.app (op i)) =
      ((CategoryTheory.Over.pullback (cc.π.app (op i))).obj Xi).hom := by
    simp [CategoryTheory.Over.pullback_obj_hom, CategoryTheory.Over.pullback_obj_left]
  have hePBsnd : ePB.inv ≫ pullback.snd Xi.hom (cc.π.app (op i)) = π := by
    show (eOver.hom.left ≫
        eqToHom (CategoryTheory.Over.pullback_obj_left (cc.π.app (op i)) Xi)) ≫
        pullback.snd Xi.hom (cc.π.app (op i)) = π
    rw [Category.assoc, hK]
    exact eOver.hom.w
  have hePBhom : ePB.hom ≫ π = pullback.snd Xi.hom (cc.π.app (op i)) := by
    show (eqToHom (CategoryTheory.Over.pullback_obj_left (cc.π.app (op i)) Xi).symm ≫
        eOver.inv.left) ≫ π = pullback.snd Xi.hom (cc.π.app (op i))
    have hinv : eOver.inv.left ≫ π =
        ((CategoryTheory.Over.pullback (cc.π.app (op i))).obj Xi).hom := eOver.inv.w
    rw [Category.assoc, hinv, ← hK]
    simp
  -- The sections over the model, and their descent to a common later stage.
  obtain ⟨j, -, σ, x₀b, hx₀sec, hx₀key⟩ := sections_descend_common_stage hcc i Xi.hom n
    (fun k => x k ≫ ePB.inv ≫ pullback.fst Xi.hom (cc.π.app (op i)))
    (fun k => by
      calc (x k ≫ ePB.inv ≫ pullback.fst Xi.hom (cc.π.app (op i))) ≫ Xi.hom
          = x k ≫ ePB.inv ≫ (pullback.fst Xi.hom (cc.π.app (op i)) ≫ Xi.hom) := by
            simp only [Category.assoc]
        _ = x k ≫ ePB.inv ≫ (pullback.snd Xi.hom (cc.π.app (op i)) ≫
              cc.π.app (op i)) := by
            rw [pullback.condition]
        _ = x k ≫ ((ePB.inv ≫ pullback.snd Xi.hom (cc.π.app (op i))) ≫
              cc.π.app (op i)) := by
            simp only [Category.assoc]
        _ = x k ≫ (π ≫ cc.π.app (op i)) := by rw [hePBsnd]
        _ = cc.π.app (op i) := by
            rw [← Category.assoc, hsection k, Category.id_comp])
  -- The final model over `Spec` of the later subalgebra.
  set π₀ :=
    pullback.snd Xi.hom (Dc.map σ) ≫ eqToHom (hobj j) with π₀_def
  set φ₀ := cc.π.app (op j) ≫ eqToHom (hobj j) with φ₀_def
  set x₀fin : Fin n → (Spec (CommRingCat.of (Algebra.adjoin R (j : Set A))) ⟶
      pullback Xi.hom (Dc.map σ)) :=
    fun k => eqToHom (hobj j).symm ≫ x₀b k with x₀fin_def
  have hsec : ∀ k, x₀fin k ≫ π₀ = 𝟙 _ := by
    intro k
    show (eqToHom (hobj j).symm ≫ x₀b k) ≫
        (pullback.snd Xi.hom (Dc.map σ) ≫ eqToHom (hobj j)) = 𝟙 _
    calc (eqToHom (hobj j).symm ≫ x₀b k) ≫
          (pullback.snd Xi.hom (Dc.map σ) ≫ eqToHom (hobj j))
        = eqToHom (hobj j).symm ≫ ((x₀b k ≫ pullback.snd Xi.hom (Dc.map σ)) ≫
            eqToHom (hobj j)) := by
          simp only [Category.assoc]
      _ = eqToHom (hobj j).symm ≫ eqToHom (hobj j) := by
          rw [hx₀sec k, Category.id_comp]
      _ = 𝟙 _ := by
          rw [eqToHom_trans]
          exact heqself _
  have hlfp₀ : LocallyOfFinitePresentation π₀ := by
    show LocallyOfFinitePresentation
      (pullback.snd Xi.hom (Dc.map σ) ≫ eqToHom (hobj j))
    infer_instance
  have hqc₀ : QuasiCompact π₀ := by
    have hC₀ : CompactSpace ↥(pullback Xi.hom (Dc.map σ)) :=
      QuasiCompact.compactSpace_of_compactSpace (pullback.snd Xi.hom (Dc.map σ))
    exact (quasiCompact_iff_compactSpace π₀).mpr hC₀
  have hqs₀ : QuasiSeparated π₀ := by
    haveI : QuasiSeparatedSpace ↥(pullback Xi.hom (Dc.map σ)) :=
      quasiSeparatedSpace_of_quasiSeparated (pullback.snd Xi.hom (Dc.map σ))
    infer_instance
  have hφcanon : φ₀ =
      Spec.map (CommRingCat.ofHom (Algebra.adjoin R (j : Set A)).val.toRingHom) := by
    have hleg := CommRingCat.specSubalgebraCone_π_app_left (CommRingCat.of R) A (op j)
    simp only [Opposite.unop_op, TauCeti.CommRingCat.adjoinFinsetCocone_ι_app] at hleg
    have hmid : eqToHom (congrArg Over.left
          (CommRingCat.specSubalgebraCone_pt (CommRingCat.of R) A)).symm ≫
          ((CommRingCat.specSubalgebraCone (CommRingCat.of R) A).π.app (op j)).left =
        Spec.map (CommRingCat.ofHom (Algebra.adjoin R (j : Set A)).val.toRingHom) ≫
          eqToHom (congrArg Over.left
            (CommRingCat.specSubalgebraDiagram_obj (CommRingCat.of R) A (op j))).symm := by
      have h := congrArg (· ≫ eqToHom (congrArg Over.left
        (CommRingCat.specSubalgebraDiagram_obj (CommRingCat.of R) A (op j))).symm) hleg
      calc eqToHom (congrArg Over.left
            (CommRingCat.specSubalgebraCone_pt (CommRingCat.of R) A)).symm ≫
            ((CommRingCat.specSubalgebraCone (CommRingCat.of R) A).π.app (op j)).left
          = (eqToHom (congrArg Over.left
              (CommRingCat.specSubalgebraCone_pt (CommRingCat.of R) A)).symm ≫
              ((CommRingCat.specSubalgebraCone (CommRingCat.of R) A).π.app (op j)).left ≫
              eqToHom (congrArg Over.left (CommRingCat.specSubalgebraDiagram_obj
                (CommRingCat.of R) A (op j)))) ≫
              eqToHom (congrArg Over.left (CommRingCat.specSubalgebraDiagram_obj
                (CommRingCat.of R) A (op j))).symm := by
            simp only [Category.assoc, eqToHom_trans, heqself, Category.comp_id]
        _ = Spec.map (CommRingCat.ofHom (Algebra.adjoin R (j : Set A)).val.toRingHom) ≫
              eqToHom (congrArg Over.left (CommRingCat.specSubalgebraDiagram_obj
                (CommRingCat.of R) A (op j))).symm := h
    have hccπ : cc.π.app (op j) = eqToHom hpt.symm ≫ cc0.π.app (op j) := rfl
    calc φ₀ = eqToHom hpt.symm ≫ cc0.π.app (op j) ≫ eqToHom (hobj j) := by
          rw [φ₀_def, hccπ, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom (Algebra.adjoin R (j : Set A)).val.toRingHom) := by
          show eqToHom (congrArg Over.left
              (CommRingCat.specSubalgebraCone_pt (CommRingCat.of R) A)).symm ≫
              ((CommRingCat.specSubalgebraCone (CommRingCat.of R) A).π.app (op j)).left ≫
              eqToHom (hobj j) = _
          calc eqToHom (congrArg Over.left
                (CommRingCat.specSubalgebraCone_pt (CommRingCat.of R) A)).symm ≫
                ((CommRingCat.specSubalgebraCone (CommRingCat.of R) A).π.app (op j)).left ≫
                eqToHom (hobj j)
              = (Spec.map (CommRingCat.ofHom
                    (Algebra.adjoin R (j : Set A)).val.toRingHom) ≫
                  eqToHom (congrArg Over.left (CommRingCat.specSubalgebraDiagram_obj
                    (CommRingCat.of R) A (op j))).symm) ≫ eqToHom (hobj j) := by
                rw [← Category.assoc, hmid]
            _ = Spec.map (CommRingCat.ofHom
                  (Algebra.adjoin R (j : Set A)).val.toRingHom) ≫
                  eqToHom (show Spec (CommRingCat.of (Algebra.adjoin R (j : Set A))) =
                      Spec (CommRingCat.of (Algebra.adjoin R (j : Set A))) from
                    (congrArg Over.left (CommRingCat.specSubalgebraDiagram_obj
                      (CommRingCat.of R) A (op j))).symm.trans (hobj j)) := by
                rw [Category.assoc, eqToHom_trans]
            _ = Spec.map (CommRingCat.ofHom
                  (Algebra.adjoin R (j : Set A)).val.toRingHom) := by
                rw [heqself, Category.comp_id]
  have hφR : φ₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Algebra.adjoin R (j : Set A)))) =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    rw [hφcanon, ← AlgebraicGeometry.Spec.map_comp]
    congr 1
  set e1 : pullback π₀ φ₀ ≅
      pullback (pullback.snd Xi.hom (Dc.map σ)) (cc.π.app (op j)) :=
    { hom := pullback.map π₀ φ₀ _ _ (𝟙 _) (𝟙 _) (eqToHom (hobj j).symm)
        (by show π₀ ≫ eqToHom (hobj j).symm =
              𝟙 _ ≫ pullback.snd Xi.hom (Dc.map σ)
            simp [π₀_def, Category.assoc, eqToHom_trans])
        (by show φ₀ ≫ eqToHom (hobj j).symm = 𝟙 _ ≫ cc.π.app (op j)
            simp [φ₀_def, Category.assoc, eqToHom_trans])
      inv := pullback.map _ _ π₀ φ₀ (𝟙 _) (𝟙 _) (eqToHom (hobj j))
        (by show pullback.snd Xi.hom (Dc.map σ) ≫ eqToHom (hobj j) = 𝟙 _ ≫ π₀
            simp [π₀_def])
        (by show cc.π.app (op j) ≫ eqToHom (hobj j) = 𝟙 _ ≫ φ₀
            simp [φ₀_def])
      hom_inv_id := by
        apply pullback.hom_ext <;> simp [pullback.map]
      inv_hom_id := by
        apply pullback.hom_ext <;> simp [pullback.map] } with e1_def
  set e2 : pullback Xi.hom (cc.π.app (op j) ≫ Dc.map σ) ≅
      pullback Xi.hom (cc.π.app (op i)) :=
    eqToIso (congrArg (fun g => pullback Xi.hom g) (cc.w σ)) with e2_def
  set past : pullback (pullback.snd Xi.hom (Dc.map σ)) (cc.π.app (op j)) ≅
      pullback Xi.hom (cc.π.app (op j) ≫ Dc.map σ) :=
    pullbackLeftPullbackSndIso Xi.hom (Dc.map σ) (cc.π.app (op j)) with past_def
  set e : pullback π₀ φ₀ ≅ C := e1 ≪≫ past ≪≫ e2 ≪≫ ePB with e_def
  have hebase : e.hom ≫ π = pullback.snd π₀ φ₀ := by
    show (((e1.hom ≫ past.hom) ≫ e2.hom) ≫ ePB.hom) ≫ π = pullback.snd π₀ φ₀
    calc (((e1.hom ≫ past.hom) ≫ e2.hom) ≫ ePB.hom) ≫ π
        = e1.hom ≫ past.hom ≫ e2.hom ≫ (ePB.hom ≫ π) := by
          simp only [Category.assoc]
      _ = e1.hom ≫ past.hom ≫ e2.hom ≫ pullback.snd Xi.hom (cc.π.app (op i)) := by
          rw [hePBhom]
      _ = e1.hom ≫ past.hom ≫
            pullback.snd Xi.hom (cc.π.app (op j) ≫ Dc.map σ) := by
          simp [e2_def, CategoryTheory.Limits.eqToHom_comp_pullback_snd]
      _ = e1.hom ≫ pullback.snd (pullback.snd Xi.hom (Dc.map σ)) (cc.π.app (op j)) := by
          simp [past_def]
      _ = pullback.snd π₀ φ₀ := by
          simp [e1_def, pullback.map]
  set xU : Fin n → (Spec (CommRingCat.of A) ⟶ pullback π₀ φ₀) :=
    fun k => x k ≫ e.inv with xU_def
  refine ⟨Algebra.adjoin R (j : Set A), Subalgebra.fg_adjoin_finset j,
    pullback Xi.hom (Dc.map σ), π₀, hlfp₀, hqc₀, hqs₀, x₀fin, hsec, φ₀, hφcanon, hφR,
    e, hebase, xU, ?_, ?_, ?_⟩
  · intro k
    show (x k ≫ e.inv) ≫ pullback.fst π₀ φ₀ =
        φ₀ ≫ (eqToHom (hobj j).symm ≫ x₀b k)
    apply pullback.hom_ext
    · calc ((x k ≫ e.inv) ≫ pullback.fst π₀ φ₀) ≫
            pullback.fst Xi.hom (Dc.map σ)
          = x k ≫ ePB.inv ≫ pullback.fst Xi.hom (cc.π.app (op i)) := by
            simp [e_def, past_def, e2_def, e1_def, pullback.map, Category.assoc,
              CategoryTheory.Limits.eqToHom_comp_pullback_fst]
        _ = cc.π.app (op j) ≫ x₀b k ≫ pullback.fst Xi.hom (Dc.map σ) :=
            (hx₀key k).symm
        _ = (φ₀ ≫ (eqToHom (hobj j).symm ≫ x₀b k)) ≫
              pullback.fst Xi.hom (Dc.map σ) := by
            simp [φ₀_def, Category.assoc, heqself]
    · -- Second component: cancel the final `eqToHom (hobj j)`.
      have hcond : pullback.fst π₀ φ₀ ≫ pullback.snd Xi.hom (Dc.map σ) ≫
            eqToHom (hobj j) = pullback.snd π₀ φ₀ ≫ φ₀ :=
        pullback.condition
      have h1 : (((x k ≫ e.inv) ≫ pullback.fst π₀ φ₀) ≫
            pullback.snd Xi.hom (Dc.map σ)) ≫ eqToHom (hobj j) = φ₀ := by
        calc (((x k ≫ e.inv) ≫ pullback.fst π₀ φ₀) ≫
              pullback.snd Xi.hom (Dc.map σ)) ≫ eqToHom (hobj j)
            = (x k ≫ e.inv) ≫ (pullback.snd π₀ φ₀ ≫ φ₀) := by
              simp only [Category.assoc, hcond]
          _ = (x k ≫ π) ≫ φ₀ := by
              rw [← hebase]
              simp only [Category.assoc, Iso.inv_hom_id_assoc]
          _ = φ₀ := by rw [hsection k, Category.id_comp]
      have h2 : ((φ₀ ≫ (eqToHom (hobj j).symm ≫ x₀b k)) ≫
            pullback.snd Xi.hom (Dc.map σ)) ≫ eqToHom (hobj j) = φ₀ := by
        have hsec' : (eqToHom (hobj j).symm ≫ x₀b k) ≫
            pullback.snd Xi.hom (Dc.map σ) ≫ eqToHom (hobj j) = 𝟙 _ := hsec k
        calc ((φ₀ ≫ (eqToHom (hobj j).symm ≫ x₀b k)) ≫
              pullback.snd Xi.hom (Dc.map σ)) ≫ eqToHom (hobj j)
            = φ₀ ≫ ((eqToHom (hobj j).symm ≫ x₀b k) ≫
                pullback.snd Xi.hom (Dc.map σ) ≫ eqToHom (hobj j)) := by
              simp only [Category.assoc]
          _ = φ₀ := by rw [hsec', Category.comp_id]
      apply (cancel_mono (eqToHom (hobj j))).mp
      rw [h1, h2]
  · intro k
    show (x k ≫ e.inv) ≫ pullback.snd π₀ φ₀ = 𝟙 _
    simp [← hebase, hsection k]
  · intro k
    show (x k ≫ e.inv) ≫ e.hom = x k
    simp

end HodgeAtoms.Stack
