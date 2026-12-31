module

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.scheme_tautological_base_change_comp

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- The canonical identification between the two pullbacks of an invertible sheaf,
viewed in the finite locally free category. -/
private noncomputable def invertibleToFiniteLocallyFreePullbackBridge
    {T' T : Scheme.{u}} (f : T' ⟶ T) (L : InvertibleSheaf T) :
    (FiniteLocallyFreeSheaf.pullback f).obj
        ((InvertibleSheaf.toFiniteLocallyFree T).obj L) ⟶
      (InvertibleSheaf.toFiniteLocallyFree T').obj ((InvertibleSheaf.pullback f).obj L) :=
  eqToHom (ObjectProperty.FullSubcategory.ext
    (InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj f L))

private theorem invertibleToFiniteLocallyFreePullbackBridge_map
    {T' T : Scheme.{u}} (f : T' ⟶ T) {L K : InvertibleSheaf T} (u : L ⟶ K) :
    (FiniteLocallyFreeSheaf.pullback f).map
        ((InvertibleSheaf.toFiniteLocallyFree T).map u) ≫
      invertibleToFiniteLocallyFreePullbackBridge f K =
    invertibleToFiniteLocallyFreePullbackBridge f L ≫
      (InvertibleSheaf.toFiniteLocallyFree T').map
        ((InvertibleSheaf.pullback f).map u) := by
  apply ObjectProperty.hom_ext
  simp [invertibleToFiniteLocallyFreePullbackBridge,
    FiniteLocallyFreeSheaf.pullback_map_hom, InvertibleSheaf.pullback_map,
    CategoryTheory.eqToHom_trans_assoc, ObjectProperty.FullSubcategory.comp_hom]

private theorem invertibleToFiniteLocallyFreePullbackBridge_comp
    {T'' T' T : Scheme.{u}} (f₂ : T'' ⟶ T') (f₁ : T' ⟶ T)
    (L : InvertibleSheaf T) :
    (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).inv.app
        ((InvertibleSheaf.toFiniteLocallyFree T).obj L) ≫
      (FiniteLocallyFreeSheaf.pullback f₂).map
        (invertibleToFiniteLocallyFreePullbackBridge f₁ L) ≫
      invertibleToFiniteLocallyFreePullbackBridge f₂
        ((InvertibleSheaf.pullback f₁).obj L) =
    invertibleToFiniteLocallyFreePullbackBridge (f₂ ≫ f₁) L ≫
      (InvertibleSheaf.toFiniteLocallyFree T'').map
        ((InvertibleSheaf.pullbackComp f₂ f₁).inv.app L) := by
  apply ObjectProperty.hom_ext
  simp [invertibleToFiniteLocallyFreePullbackBridge,
    FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
    InvertibleSheaf.pullbackComp_inv_app_hom,
    CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_trans_assoc,
    ObjectProperty.FullSubcategory.comp_hom]

private theorem invertibleToFiniteLocallyFreePullbackBridge_comp_congr
    {T'' T' T : Scheme.{u}} (f₂ : T'' ⟶ T') (f₁ : T' ⟶ T) (f₁₂ : T'' ⟶ T)
    (hf : f₂ ≫ f₁ = f₁₂) (L : InvertibleSheaf T) :
    (finiteLocallyFreePullbackCongr hf.symm
        ((InvertibleSheaf.toFiniteLocallyFree T).obj L)).hom ≫
      (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).inv.app
        ((InvertibleSheaf.toFiniteLocallyFree T).obj L) ≫
      (FiniteLocallyFreeSheaf.pullback f₂).map
        (invertibleToFiniteLocallyFreePullbackBridge f₁ L) ≫
      invertibleToFiniteLocallyFreePullbackBridge f₂
        ((InvertibleSheaf.pullback f₁).obj L) =
    invertibleToFiniteLocallyFreePullbackBridge f₁₂ L ≫
      (InvertibleSheaf.toFiniteLocallyFree T'').map
        ((invertiblePullbackCongr hf.symm L).hom ≫
          (InvertibleSheaf.pullbackComp f₂ f₁).inv.app L) := by
  subst hf
  have hcongr : (finiteLocallyFreePullbackCongr
      (rfl : f₂ ≫ f₁ = f₂ ≫ f₁) ((InvertibleSheaf.toFiniteLocallyFree T).obj L)).hom =
      𝟙 _ := by
    apply ObjectProperty.hom_ext
    simp [finiteLocallyFreePullbackCongr, Scheme.Modules.pullbackCongr]
  have hcongrInv : (invertiblePullbackCongr
      (rfl : f₂ ≫ f₁ = f₂ ≫ f₁) L).hom = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    simp [invertiblePullbackCongr_hom_hom, Scheme.Modules.pullbackCongr]
  simpa only [hcongr, hcongrInv, Functor.map_comp, Functor.map_id,
    Category.id_comp] using invertibleToFiniteLocallyFreePullbackBridge_comp f₂ f₁ L

/-- Congruence of `schemeTautologicalLineBaseChange` along equal base maps and
compatible module isomorphisms. -/
theorem schemeTautologicalLineBaseChange_congr
    {T' T : Scheme.{u}} {g₁ g₂ : T' ⟶ T} (hg : g₁ = g₂)
    (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T')
    (e₁ : (Scheme.Modules.pullback g₁).obj D.obj ≅ D'.obj)
    (e₂ : (Scheme.Modules.pullback g₂).obj D.obj ≅ D'.obj)
    (he : (Scheme.Modules.pullbackCongr hg).hom.app D.obj ≫ e₂.hom = e₁.hom) :
    let f₁ := @Scheme.Modules.projectiveBundleMap.{u} T T' g₁
      D.obj D'.obj D.property D'.property e₁.hom
      (@IsIso.epi_of_iso _ _ _ _ e₁.hom (Iso.isIso_hom e₁))
    let f₂ := @Scheme.Modules.projectiveBundleMap.{u} T T' g₂
      D.obj D'.obj D.property D'.property e₂.hom
      (@IsIso.epi_of_iso _ _ _ _ e₂.hom (Iso.isIso_hom e₂))
    let hf : f₁ = f₂ := by
      subst hg
      have he' : e₁ = e₂ := Iso.ext (by
        have h : (Scheme.Modules.pullbackCongr (rfl : g₁ = g₁)).hom.app D.obj =
            𝟙 ((Scheme.Modules.pullback g₁).obj D.obj) := by
          simp [Scheme.Modules.pullbackCongr]; rfl
        rw [h] at he
        erw [Category.id_comp] at he
        exact he.symm)
      subst he'
      rfl
    finiteLocallyFreePullbackCongr hf.symm
        ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D)) ≪≫
      schemeTautologicalLineBaseChange g₁ D D' e₁ =
    schemeTautologicalLineBaseChange g₂ D D' e₂ := by
  subst hg
  have he' : e₁ = e₂ := Iso.ext (by
    have h : (Scheme.Modules.pullbackCongr (rfl : g₁ = g₁)).hom.app D.obj =
        𝟙 ((Scheme.Modules.pullback g₁).obj D.obj) := by
      simp [Scheme.Modules.pullbackCongr]; rfl
    rw [h] at he
    erw [Category.id_comp] at he
    exact he.symm)
  subst he'
  apply Iso.ext
  apply ObjectProperty.hom_ext
  simp [finiteLocallyFreePullbackCongr, Scheme.Modules.pullbackCongr]

/-- Abstract dualization of a composition identity for pullback isomorphisms in
`FiniteLocallyFreeSheaf`. -/
private lemma dual_baseChange_comp
    {P'' P' P : Scheme.{u}}
    (f₂ : P'' ⟶ P') (f₁ : P' ⟶ P) (f₁₂ : P'' ⟶ P) (hf : f₂ ≫ f₁ = f₁₂)
    (A : FiniteLocallyFreeSheaf P) (B : FiniteLocallyFreeSheaf P') (C : FiniteLocallyFreeSheaf P'')
    (α₁ : (FiniteLocallyFreeSheaf.pullback f₁).obj A ≅ B)
    (α₂ : (FiniteLocallyFreeSheaf.pullback f₂).obj B ≅ C)
    (α₁₂ : (FiniteLocallyFreeSheaf.pullback f₁₂).obj A ≅ C)
    (hα : (finiteLocallyFreePullbackCongr hf.symm A).hom ≫
        (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).inv.app A ≫
        (FiniteLocallyFreeSheaf.pullback f₂).map α₁.hom ≫ α₂.hom = α₁₂.hom) :
    (finiteLocallyFreePullbackCongr hf.symm A.dual).hom ≫
      (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).inv.app A.dual ≫
      (FiniteLocallyFreeSheaf.pullback f₂).map
        ((FiniteLocallyFreeSheaf.pullbackDualIso f₁ A).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map α₁.inv.op) ≫
      (FiniteLocallyFreeSheaf.pullbackDualIso f₂ B).hom ≫
      FiniteLocallyFreeSheaf.dualFunctor.map α₂.inv.op =
    (FiniteLocallyFreeSheaf.pullbackDualIso f₁₂ A).hom ≫
      FiniteLocallyFreeSheaf.dualFunctor.map α₁₂.inv.op := by
  subst hf
  have hid : ∀ (F : FiniteLocallyFreeSheaf P),
      (finiteLocallyFreePullbackCongr (rfl : f₂ ≫ f₁ = f₂ ≫ f₁) F).hom = 𝟙 _ := by
    intro F; apply ObjectProperty.hom_ext
    simp [finiteLocallyFreePullbackCongr, Scheme.Modules.pullbackCongr]
  rw [hid] at hα ⊢
  rw [Category.id_comp] at hα ⊢
  have hα_iso : (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).symm.app A ≪≫
      (FiniteLocallyFreeSheaf.pullback f₂).mapIso α₁ ≪≫ α₂ = α₁₂ := by
    apply Iso.ext
    simpa only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc] using
      (by convert hα using 1; rfl)
  have hα_inv : α₁₂.inv =
      α₂.inv ≫ (FiniteLocallyFreeSheaf.pullback f₂).map α₁.inv ≫
        (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).hom.app A := by
    rw [← hα_iso]
    simp only [Iso.trans_inv, Functor.mapIso_inv, Category.assoc]
    rfl
  have hnat_d := FiniteLocallyFreeSheaf.pullbackDualIso_naturality f₂ α₁.inv
  have hcomp_d := (FiniteLocallyFreeSheaf.pullbackDualIso_hom_comp f₂ f₁ A).symm
  have hs1 : (FiniteLocallyFreeSheaf.pullback f₂).map
        ((FiniteLocallyFreeSheaf.pullbackDualIso f₁ A).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map α₁.inv.op) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f₂ B).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map α₂.inv.op =
      (FiniteLocallyFreeSheaf.pullback f₂).map (FiniteLocallyFreeSheaf.pullbackDualIso f₁ A).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f₂ ((FiniteLocallyFreeSheaf.pullback f₁).obj A)).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback f₂).map α₁.inv).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map α₂.inv.op := by
    have hm := (FiniteLocallyFreeSheaf.pullback f₂).map_comp
      (FiniteLocallyFreeSheaf.pullbackDualIso f₁ A).hom
      (FiniteLocallyFreeSheaf.dualFunctor.map α₁.inv.op)
    rw [hm, Category.assoc]
    have h1 := congrArg (· ≫ FiniteLocallyFreeSheaf.dualFunctor.map α₂.inv.op) hnat_d
    exact congrArg _ (by
      exact (Category.assoc _ _ _).symm.trans (h1.trans (Category.assoc _ _ _)))
  rw [hs1]
  have hs2 := congrArg (fun m => m ≫
      FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback f₂).map α₁.inv).op ≫
      FiniteLocallyFreeSheaf.dualFunctor.map α₂.inv.op) hcomp_d
  have hs2' : (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).inv.app A.dual ≫
        (FiniteLocallyFreeSheaf.pullback f₂).map (FiniteLocallyFreeSheaf.pullbackDualIso f₁ A).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f₂ ((FiniteLocallyFreeSheaf.pullback f₁).obj A)).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback f₂).map α₁.inv).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map α₂.inv.op =
      (FiniteLocallyFreeSheaf.pullbackDualIso (f₂ ≫ f₁) A).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).hom.app A).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback f₂).map α₁.inv).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map α₂.inv.op := by
    exact (Category.assoc _ _ _).symm.trans (hs2.trans (Category.assoc _ _ _))
  rw [hs2', hα_inv]
  simp only [op_comp, Functor.map_comp, Category.assoc]
  rfl

private lemma dualSegment_hom {T' : Scheme.{u}} {E E' : FiniteLocallyFreeSheaf T'}
    (a : E ≅ E') {Z : FiniteLocallyFreeSheaf T'}
    (h : Z = FiniteLocallyFreeSheaf.dualFunctor.obj (Opposite.op E')) :
    ((FiniteLocallyFreeSheaf.dualFunctor.mapIso (a.op)).symm ≪≫ (eqToIso h).symm).hom =
      FiniteLocallyFreeSheaf.dualFunctor.map (a.inv.op) ≫ eqToHom h.symm := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Iso.op_inv, eqToIso.inv]

private lemma pullbackMap_comp_eqToHom_cancel {A B : Type*} [Category A] [Category B]
    (P : A ⥤ B) {a b d e : A} (h : a = b) (u : d ⟶ e) (v : e ⟶ b) {z : B} (w : P.obj b ⟶ z) :
    P.map (u ≫ v ≫ eqToHom h.symm) ≫ P.map (eqToHom h) ≫ w = P.map (u ≫ v) ≫ w := by
  cases h; simp

/-- Composition law for `schemeTautologicalLineBaseChange` along composable base maps. -/
theorem schemeTautologicalLineBaseChange_comp
    {T'' T' T : Scheme.{u}} (h : T'' ⟶ T') (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T') (D'' : QuasicoherentSheaf T'')
    (e₁ : (Scheme.Modules.pullback g).obj D.obj ≅ D'.obj)
    (e₂ : (Scheme.Modules.pullback h).obj D'.obj ≅ D''.obj) :
    let e₁₂ : (Scheme.Modules.pullback (h ≫ g)).obj D.obj ≅ D''.obj :=
      (Scheme.Modules.pullbackComp h g).symm.app D.obj ≪≫
        (Scheme.Modules.pullback h).mapIso e₁ ≪≫ e₂
    let f₁ := @Scheme.Modules.projectiveBundleMap.{u} T T' g
      D.obj D'.obj D.property D'.property e₁.hom
      (@IsIso.epi_of_iso _ _ _ _ e₁.hom (Iso.isIso_hom e₁))
    let f₂ := @Scheme.Modules.projectiveBundleMap.{u} T' T'' h
      D'.obj D''.obj D'.property D''.property e₂.hom
      (@IsIso.epi_of_iso _ _ _ _ e₂.hom (Iso.isIso_hom e₂))
    let f₁₂ := @Scheme.Modules.projectiveBundleMap.{u} T T'' (h ≫ g)
      D.obj D''.obj D.property D''.property e₁₂.hom
      (@IsIso.epi_of_iso _ _ _ _ e₁₂.hom (Iso.isIso_hom e₁₂))
    let hf : f₂ ≫ f₁ = f₁₂ := by
      have he₁ : Epi e₁.hom := @IsIso.epi_of_iso _ _ _ _ e₁.hom (Iso.isIso_hom e₁)
      have he₂ : Epi e₂.hom := @IsIso.epi_of_iso _ _ _ _ e₂.hom (Iso.isIso_hom e₂)
      have he₁₂ : Epi e₁₂.hom := @IsIso.epi_of_iso _ _ _ _ e₁₂.hom (Iso.isIso_hom e₁₂)
      exact @projectiveBundleMap_comp_pullback_universe T T' T'' h g D.obj D'.obj D''.obj
        D.property D'.property D''.property e₁.hom e₂.hom he₁ he₂ he₁₂
    finiteLocallyFreePullbackCongr hf.symm
        ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D)) ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).symm.app
        ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D)) ≪≫
      (FiniteLocallyFreeSheaf.pullback f₂).mapIso
        (schemeTautologicalLineBaseChange g D D' e₁) ≪≫
      schemeTautologicalLineBaseChange h D' D'' e₂ =
    schemeTautologicalLineBaseChange (h ≫ g) D D'' e₁₂ := by
  intro e₁₂ f₁ f₂ f₁₂ hf
  have hO1 := schemeTautologicalO1BaseChange_comp h g D D' D'' e₁ e₂
  apply Iso.ext
  have hhom :
      (finiteLocallyFreePullbackCongr hf.symm
          ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D))).hom ≫
        ((FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).inv.app
          ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D))) ≫
        (FiniteLocallyFreeSheaf.pullback f₂).map
          (schemeTautologicalLineBaseChange g D D' e₁).hom ≫
        (schemeTautologicalLineBaseChange h D' D'' e₂).hom =
      (schemeTautologicalLineBaseChange (h ≫ g) D D'' e₁₂).hom := by
    let O1D : FiniteLocallyFreeSheaf _ :=
      (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 D)
    let O1D' : FiniteLocallyFreeSheaf _ :=
      (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 D')
    let O1D'' : FiniteLocallyFreeSheaf _ :=
      (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 D'')
    have h1 : (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D) = O1D.dual := by
      apply ObjectProperty.FullSubcategory.ext; exact InvertibleSheaf.dual_obj _
    have h2 : (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D') = O1D'.dual := by
      apply ObjectProperty.FullSubcategory.ext; exact InvertibleSheaf.dual_obj _
    have h3 : (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D'') = O1D''.dual := by
      apply ObjectProperty.FullSubcategory.ext; exact InvertibleSheaf.dual_obj _
    have h31 : (FiniteLocallyFreeSheaf.pullback f₁).obj O1D =
        (InvertibleSheaf.toFiniteLocallyFree _).obj
          ((InvertibleSheaf.pullback f₁).obj (schemeTautologicalO1 D)) := by
      apply ObjectProperty.FullSubcategory.ext
      exact InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj f₁
        (schemeTautologicalO1 D)
    have h32 : (FiniteLocallyFreeSheaf.pullback f₂).obj O1D' =
        (InvertibleSheaf.toFiniteLocallyFree _).obj
          ((InvertibleSheaf.pullback f₂).obj (schemeTautologicalO1 D')) := by
      apply ObjectProperty.FullSubcategory.ext
      exact InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj f₂
        (schemeTautologicalO1 D')
    have h312 : (FiniteLocallyFreeSheaf.pullback f₁₂).obj O1D =
        (InvertibleSheaf.toFiniteLocallyFree _).obj
          ((InvertibleSheaf.pullback f₁₂).obj (schemeTautologicalO1 D)) := by
      apply ObjectProperty.FullSubcategory.ext
      exact InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj f₁₂
        (schemeTautologicalO1 D)
    let α₁ : (FiniteLocallyFreeSheaf.pullback f₁).obj O1D ≅ O1D' :=
      eqToIso h31 ≪≫ (InvertibleSheaf.toFiniteLocallyFree _).mapIso
        (schemeTautologicalO1BaseChange g D D' e₁)
    let α₂ : (FiniteLocallyFreeSheaf.pullback f₂).obj O1D' ≅ O1D'' :=
      eqToIso h32 ≪≫ (InvertibleSheaf.toFiniteLocallyFree _).mapIso
        (schemeTautologicalO1BaseChange h D' D'' e₂)
    let α₁₂ : (FiniteLocallyFreeSheaf.pullback f₁₂).obj O1D ≅ O1D'' :=
      eqToIso h312 ≪≫ (InvertibleSheaf.toFiniteLocallyFree _).mapIso
        (schemeTautologicalO1BaseChange (h ≫ g) D D'' e₁₂)
    have hdual_α :
        (finiteLocallyFreePullbackCongr hf.symm O1D.dual).hom ≫
        (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).inv.app O1D.dual ≫
        (FiniteLocallyFreeSheaf.pullback f₂).map
          ((FiniteLocallyFreeSheaf.pullbackDualIso f₁ O1D).hom ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              (eqToIso (by apply ObjectProperty.FullSubcategory.ext; rw [FiniteLocallyFreeSheaf.pullback_obj_obj]; exact (InvertibleSheaf.pullback_obj_obj f₁ _).symm) ≪≫
                (InvertibleSheaf.toFiniteLocallyFree _).mapIso (schemeTautologicalO1BaseChange g D D' e₁)).inv.op) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f₂ O1D').hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (eqToIso (by apply ObjectProperty.FullSubcategory.ext; rw [FiniteLocallyFreeSheaf.pullback_obj_obj]; exact (InvertibleSheaf.pullback_obj_obj f₂ _).symm) ≪≫
            (InvertibleSheaf.toFiniteLocallyFree _).mapIso (schemeTautologicalO1BaseChange h D' D'' e₂)).inv.op =
        (FiniteLocallyFreeSheaf.pullbackDualIso f₁₂ O1D).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (eqToIso (by apply ObjectProperty.FullSubcategory.ext; rw [FiniteLocallyFreeSheaf.pullback_obj_obj]; exact (InvertibleSheaf.pullback_obj_obj f₁₂ _).symm) ≪≫
            (InvertibleSheaf.toFiniteLocallyFree _).mapIso (schemeTautologicalO1BaseChange (h ≫ g) D D'' e₁₂)).inv.op := by
      refine dual_baseChange_comp f₂ f₁ f₁₂ hf O1D O1D' O1D'' α₁ α₂ α₁₂ ?_
      have hO1hom := congrArg Iso.hom hO1
      have hO1map := congrArg
        (fun u => (InvertibleSheaf.toFiniteLocallyFree _).map u) hO1hom
      have hO1map' :
          (InvertibleSheaf.toFiniteLocallyFree _).map
            ((invertiblePullbackCongr hf.symm (schemeTautologicalO1 D)).hom ≫
              (InvertibleSheaf.pullbackComp f₂ f₁).inv.app (schemeTautologicalO1 D) ≫
              (InvertibleSheaf.pullback f₂).map
                (schemeTautologicalO1BaseChange g D D' e₁).hom ≫
              (schemeTautologicalO1BaseChange h D' D'' e₂).hom) =
            (InvertibleSheaf.toFiniteLocallyFree _).map
              (schemeTautologicalO1BaseChange (h ≫ g) D D'' e₁₂).hom := by
        simpa only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
          InvertibleSheaf.pullbackComp_inv_app_hom, InvertibleSheaf.pullback_map,
          e₁₂, f₁, f₂, f₁₂] using hO1map
      have hα :
          (finiteLocallyFreePullbackCongr hf.symm O1D).hom ≫
            (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).inv.app O1D ≫
            (FiniteLocallyFreeSheaf.pullback f₂).map α₁.hom ≫ α₂.hom = α₁₂.hom := by
        calc
          (finiteLocallyFreePullbackCongr hf.symm O1D).hom ≫
              (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).inv.app O1D ≫
              (FiniteLocallyFreeSheaf.pullback f₂).map α₁.hom ≫ α₂.hom =
            (finiteLocallyFreePullbackCongr hf.symm O1D).hom ≫
              (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).inv.app O1D ≫
              (FiniteLocallyFreeSheaf.pullback f₂).map
                (invertibleToFiniteLocallyFreePullbackBridge f₁
                  (schemeTautologicalO1 D)) ≫
              (FiniteLocallyFreeSheaf.pullback f₂).map
                ((InvertibleSheaf.toFiniteLocallyFree _).map
                  (schemeTautologicalO1BaseChange g D D' e₁).hom) ≫
              invertibleToFiniteLocallyFreePullbackBridge f₂
                (schemeTautologicalO1 D') ≫
              (InvertibleSheaf.toFiniteLocallyFree _).map
                (schemeTautologicalO1BaseChange h D' D'' e₂).hom := by
              simp [α₁, α₂, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom,
                invertibleToFiniteLocallyFreePullbackBridge, Functor.map_comp,
                Category.assoc]
          _ = (finiteLocallyFreePullbackCongr hf.symm O1D).hom ≫
                (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).inv.app O1D ≫
                (FiniteLocallyFreeSheaf.pullback f₂).map
                  (invertibleToFiniteLocallyFreePullbackBridge f₁
                    (schemeTautologicalO1 D)) ≫
                (FiniteLocallyFreeSheaf.pullback f₂).map
                  ((InvertibleSheaf.toFiniteLocallyFree _).map
                    (schemeTautologicalO1BaseChange g D D' e₁).hom) ≫
                invertibleToFiniteLocallyFreePullbackBridge f₂
                  (schemeTautologicalO1 D') ≫
                (InvertibleSheaf.toFiniteLocallyFree _).map
                  (schemeTautologicalO1BaseChange h D' D'' e₂).hom := by
              simp only [α₁, α₂, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom,
                Functor.map_comp, Category.assoc]
          _ = (finiteLocallyFreePullbackCongr hf.symm O1D).hom ≫
                (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).inv.app O1D ≫
                (FiniteLocallyFreeSheaf.pullback f₂).map
                  (invertibleToFiniteLocallyFreePullbackBridge f₁
                    (schemeTautologicalO1 D)) ≫
                invertibleToFiniteLocallyFreePullbackBridge f₂
                  ((InvertibleSheaf.pullback f₁).obj (schemeTautologicalO1 D)) ≫
                (InvertibleSheaf.toFiniteLocallyFree _).map
                  ((InvertibleSheaf.pullback f₂).map
                    (schemeTautologicalO1BaseChange g D D' e₁).hom) ≫
                (InvertibleSheaf.toFiniteLocallyFree _).map
                  (schemeTautologicalO1BaseChange h D' D'' e₂).hom := by
              have hn := invertibleToFiniteLocallyFreePullbackBridge_map f₂
                (schemeTautologicalO1BaseChange g D D' e₁).hom
              have hn' := congrArg (fun m =>
                  (finiteLocallyFreePullbackCongr hf.symm O1D).hom ≫
                  (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).inv.app O1D ≫
                  (FiniteLocallyFreeSheaf.pullback f₂).map
                    (invertibleToFiniteLocallyFreePullbackBridge f₁
                      (schemeTautologicalO1 D)) ≫
                  m ≫
                  (InvertibleSheaf.toFiniteLocallyFree _).map
                    (schemeTautologicalO1BaseChange h D' D'' e₂).hom) hn
              simpa only [Category.assoc] using hn'
          _ = invertibleToFiniteLocallyFreePullbackBridge f₁₂
                (schemeTautologicalO1 D) ≫
              (InvertibleSheaf.toFiniteLocallyFree _).map
                ((invertiblePullbackCongr hf.symm (schemeTautologicalO1 D)).hom ≫
                  (InvertibleSheaf.pullbackComp f₂ f₁).inv.app
                    (schemeTautologicalO1 D)) ≫
              (InvertibleSheaf.toFiniteLocallyFree _).map
                ((InvertibleSheaf.pullback f₂).map
                  (schemeTautologicalO1BaseChange g D D' e₁).hom) ≫
              (InvertibleSheaf.toFiniteLocallyFree _).map
                (schemeTautologicalO1BaseChange h D' D'' e₂).hom := by
              have hc := invertibleToFiniteLocallyFreePullbackBridge_comp_congr
                f₂ f₁ f₁₂ hf (schemeTautologicalO1 D)
              have ht := congrArg (fun m => m ≫
                  (InvertibleSheaf.toFiniteLocallyFree _).map
                    ((InvertibleSheaf.pullback f₂).map
                      (schemeTautologicalO1BaseChange g D D' e₁).hom) ≫
                  (InvertibleSheaf.toFiniteLocallyFree _).map
                    (schemeTautologicalO1BaseChange h D' D'' e₂).hom) hc
              simpa only [Category.assoc] using ht
          _ = α₁₂.hom := by
              simp only [α₁₂, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom,
                ← Functor.map_comp, Category.assoc,
                invertibleToFiniteLocallyFreePullbackBridge, hO1map']
      exact hα
    have hcongr_nat_line :
        (finiteLocallyFreePullbackCongr hf.symm
          ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D))).hom ≫
        (FiniteLocallyFreeSheaf.pullback (f₂ ≫ f₁)).map (eqToHom h1) =
        (FiniteLocallyFreeSheaf.pullback f₁₂).map (eqToHom h1) ≫
          (finiteLocallyFreePullbackCongr hf.symm O1D.dual).hom := by
      have hgen : ∀ {A B : Scheme.{u}} {p q : A ⟶ B} (hpq : p = q)
          {X Y : FiniteLocallyFreeSheaf B} (φ : X ⟶ Y),
          (finiteLocallyFreePullbackCongr hpq X).hom ≫ (FiniteLocallyFreeSheaf.pullback q).map φ =
          (FiniteLocallyFreeSheaf.pullback p).map φ ≫ (finiteLocallyFreePullbackCongr hpq Y).hom := by
        intro A B p q hpq X Y φ; subst hpq
        apply ObjectProperty.hom_ext
        simp [finiteLocallyFreePullbackCongr, Scheme.Modules.pullbackCongr]
      exact hgen hf.symm (eqToHom h1)
    have hline_nat := (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).inv.naturality (eqToHom h1)
    simp only [schemeTautologicalLineBaseChange_def] at hdual_α ⊢
    dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      eqToIso.hom, eqToIso.inv, Category.assoc] at hdual_α ⊢
    rw [Functor.map_comp (self := FiniteLocallyFreeSheaf.pullback f₂)]
    rw [show (FiniteLocallyFreeSheaf.pullback f₂).map
          ((FiniteLocallyFreeSheaf.pullback f₁).map (eqToHom h1)) =
        (FiniteLocallyFreeSheaf.pullback f₁ ⋙ FiniteLocallyFreeSheaf.pullback f₂).map
          (eqToHom h1) from rfl]
    rw [Category.assoc
      ((FiniteLocallyFreeSheaf.pullback f₁ ⋙ FiniteLocallyFreeSheaf.pullback f₂).map
        (eqToHom h1)) _ _]
    rw [← Category.assoc
      ((FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).inv.app _)
      ((FiniteLocallyFreeSheaf.pullback f₁ ⋙ FiniteLocallyFreeSheaf.pullback f₂).map
        (eqToHom h1)) _]
    rw [← hline_nat]
    have hstep_c :
        ((finiteLocallyFreePullbackCongr hf.symm
            ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D))).hom ≫
          (FiniteLocallyFreeSheaf.pullback (f₂ ≫ f₁)).map (eqToHom h1)) ≫
            (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).inv.app O1D.dual =
        ((FiniteLocallyFreeSheaf.pullback f₁₂).map (eqToHom h1) ≫
          (finiteLocallyFreePullbackCongr hf.symm O1D.dual).hom) ≫
            (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).inv.app O1D.dual := by
      exact congrArg (fun m => m ≫
        (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).inv.app O1D.dual) hcongr_nat_line
    let u := (FiniteLocallyFreeSheaf.pullbackDualIso f₁ O1D).hom
    let v := FiniteLocallyFreeSheaf.dualFunctor.map
      ((eqToIso h31 ≪≫
        (InvertibleSheaf.toFiniteLocallyFree _).mapIso
          (schemeTautologicalO1BaseChange g D D' e₁)).inv.op)
    let w := (FiniteLocallyFreeSheaf.pullbackDualIso f₂ O1D').hom ≫
      FiniteLocallyFreeSheaf.dualFunctor.map
        ((eqToIso h32 ≪≫
          (InvertibleSheaf.toFiniteLocallyFree _).mapIso
            (schemeTautologicalO1BaseChange h D' D'' e₂)).inv.op) ≫
      eqToHom h3.symm
    have h2_cancel :
        (FiniteLocallyFreeSheaf.pullback f₂).map
            (u ≫ v ≫ eqToHom h2.symm) ≫
          (FiniteLocallyFreeSheaf.pullback f₂).map (eqToHom h2) ≫ w =
        (FiniteLocallyFreeSheaf.pullback f₂).map (u ≫ v) ≫ w :=
      pullbackMap_comp_eqToHom_cancel _ h2 u v w
    let tail :=
      (FiniteLocallyFreeSheaf.pullback f₂).map
          (u ≫ v ≫ eqToHom h2.symm) ≫
        (FiniteLocallyFreeSheaf.pullback f₂).map (eqToHom h2) ≫ w
    have hpbObj :
        (FiniteLocallyFreeSheaf.pullback f₁ ⋙ FiniteLocallyFreeSheaf.pullback f₂).obj O1D.dual =
          (FiniteLocallyFreeSheaf.pullback f₂).obj
            ((FiniteLocallyFreeSheaf.pullback f₁).obj O1D.dual) := rfl
    let tail' := (eqToHom hpbObj) ≫ tail
    have hstep_full :
        (((finiteLocallyFreePullbackCongr hf.symm
              ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D))).hom ≫
            (FiniteLocallyFreeSheaf.pullback (f₂ ≫ f₁)).map (eqToHom h1)) ≫
          (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).inv.app O1D.dual) ≫ tail' =
        (((FiniteLocallyFreeSheaf.pullback f₁₂).map (eqToHom h1) ≫
            (finiteLocallyFreePullbackCongr hf.symm O1D.dual).hom) ≫
          (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).inv.app O1D.dual) ≫ tail' := by
      exact congrArg (fun m => m ≫ tail') hstep_c
    trans (((finiteLocallyFreePullbackCongr hf.symm
            ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D))).hom ≫
          (FiniteLocallyFreeSheaf.pullback (f₂ ≫ f₁)).map (eqToHom h1)) ≫
        (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).inv.app O1D.dual) ≫ tail'
    · have heqpb : eqToHom hpbObj = 𝟙 _ := eqToHom_refl _ hpbObj
      simp only [tail', tail, h2_cancel, heqpb, CategoryTheory.eqToHom_refl,
        CategoryTheory.eqToHom_trans, CategoryTheory.eqToIso.hom, CategoryTheory.eqToIso.inv,
        CategoryTheory.Iso.op_inv, CategoryTheory.Iso.trans_inv,
        Functor.mapIso_hom, Functor.mapIso_inv, Iso.trans_hom,
        Iso.symm_hom, Category.id_comp, Category.assoc]
      apply congrArg (fun m =>
        (finiteLocallyFreePullbackCongr hf.symm
          ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D))).hom ≫
        (FiniteLocallyFreeSheaf.pullback (f₂ ≫ f₁)).map (eqToHom h1) ≫
          (FiniteLocallyFreeSheaf.pullbackComp f₂ f₁).inv.app O1D.dual ≫ m)
      have hself : ∀ {T : Scheme.{u}} {X : FiniteLocallyFreeSheaf T} (h : X = X),
          eqToHom h = 𝟙 X := by
        intro T X h; cases h; rfl
      simp only [u, v, w, α₁, α₂, f₁, f₂, f₁₂, O1D, O1D', O1D'', FiniteLocallyFreeSheaf.dual]
      erw [dualSegment_hom, dualSegment_hom]
      simp only [Iso.trans_inv, Functor.mapIso_inv, CategoryTheory.eqToIso.inv,
        CategoryTheory.op_comp, Functor.map_comp,
        CategoryTheory.eqToIso.hom, CategoryTheory.Iso.op_hom]
      simp only [← Category.assoc, ← Functor.map_comp]
      set_option backward.isDefEq.respectTransparency false in
      simp only [Category.assoc, CategoryTheory.eqToHom_trans, hself, Category.comp_id,
        Functor.map_id, Category.id_comp] <;> rfl
    · rw [hstep_full]
      have hh := congrArg (fun m => (FiniteLocallyFreeSheaf.pullback f₁₂).map (eqToHom h1) ≫
          (m ≫ eqToHom h3.symm)) hdual_α
      simp only [tail', tail, u, v, w, h2_cancel, hpbObj, CategoryTheory.eqToHom_refl,
        CategoryTheory.eqToHom_trans, CategoryTheory.eqToIso.hom, CategoryTheory.eqToIso.inv,
        CategoryTheory.Iso.op_inv, CategoryTheory.Iso.trans_inv, Functor.mapIso_inv,
        Iso.trans_hom, Iso.symm_hom, Category.id_comp, Category.assoc] at hh ⊢
      exact hh
  exact hhom

end HodgeAtoms.Stack
