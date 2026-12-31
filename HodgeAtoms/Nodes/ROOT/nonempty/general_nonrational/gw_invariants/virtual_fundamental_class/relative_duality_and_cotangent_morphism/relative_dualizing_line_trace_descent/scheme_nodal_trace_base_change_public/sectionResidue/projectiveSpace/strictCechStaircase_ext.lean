module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.unitOfIdentity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.strictCechStaircase

public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule ι_mem_homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp derivedStructureSheaf
  derivedPushforwardCompIso derivedPullbackStructureSheafIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
set_option quotPrecheck false in
/-- The quotient map of `A` by the ideal of the sequence `r`. -/
local notation "quot[" A ", " r "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
  (Ideal.span (Set.range (dotProductEquiv A (Fin _) r)))))
set_option quotPrecheck false in
/-- The closed subscheme of `Spec A` cut out by the sequence `r`. -/
local notation "V[" A ", " r "]" => Spec (CommRingCat.of
  (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin _) r))))

attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor
local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))


open CategoryTheory.Limits TauCeti.CategoryTheory
open AlgebraicGeometry.Scheme.Modules (pushforward pullbackObjUnitIso pullbackPushforwardAdjunction)
local notation "K[" X ", " n "]" => CochainComplex.singleFunctor (Scheme.Modules X) n
local notation "O[" X "]" => SheafOfModules.unit (Scheme.ringCatSheaf X)
local notation "pc[" x "]" =>
  (@Ideal.primeCompl _ _ (HomogeneousIdeal.toIdeal (ProjectiveSpectrum.asHomogeneousIdeal x))
    (ProjectiveSpectrum.isPrime x))




/-- Let J be a complex of abelian sheaves with short exact cycle sequences from degree minus n through degree zero. For a ladder of degree p cohomology classes of the cycles in degree minus p related by the connecting maps with sign (−1)^p, the inclusion of the initial class into J equals the shifted Ext realization of any class mapping to the last class, composed with the terminal inclusion. -/
theorem strictCechStaircase_ext {P : Scheme.{u}} (n : ℕ) (T : (Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u})) (c : Sheaf.H T n)
    (J : CochainComplex ((Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u})) ℤ) (i : ∀ p : ℕ, (CochainComplex.singleFunctor ((Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u})) (-(p : ℤ))).obj
      (J.cycles (-(p : ℤ))) ⟶ J)
    (b : T ⟶ J.cycles (-(n : ℤ)))
    (g : ∀ p : ℕ, Sheaf.H (J.cycles (-(p : ℤ))) p)
    (hs : ∀ p : ℕ, p < n →
      (ShortComplex.mk (J.iCycles (-((p+1 : ℕ) : ℤ))) (J.toCycles (-((p+1 : ℕ) : ℤ)) (-(p : ℤ))) (J.iCycles_toCycles _ _)).ShortExact)
    (hi : ∀ p : ℕ, (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ)
        (-(p : ℤ)) (J.cycles (-(p : ℤ)))).inv ≫ (i p).f (-(p : ℤ)) = J.iCycles (-(p : ℤ)))
    (hg : ∀ (p : ℕ) (hp : p < n), g (p+1) =
        ((-1 : ℤ)^p) • Sheaf.H.δ (hs p hp) p (p+1) rfl (g p))
    (hn : g n = Sheaf.H.map b n c) :
    (DerivedCategory.singleFunctor ((Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u})) 0).map (Abelian.Ext.homEquiv₀ (g 0)) ≫
        DerivedCategory.Q.map (i 0) =
      Abelian.Ext.hom c ≫
        ((DerivedCategory.singleFunctors ((Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}))).shiftIso (n : ℤ) (-(n : ℤ)) 0
          (add_neg_cancel _)).hom.app T ≫
        (DerivedCategory.singleFunctor ((Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u})) (-(n : ℤ))).map b ≫ DerivedCategory.Q.map (i n) := by
  have hstep_gen : ∀ (C : Type (u + 1)) [Category.{u} C] [Abelian C] [HasDerivedCategory.{u + 1} C]
      (J : CochainComplex C ℤ) (p : ℕ)
      (hS : (ShortComplex.mk (J.iCycles (-((p + 1 : ℕ) : ℤ)))
        (J.toCycles (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ))) (J.iCycles_toCycles _ _)).ShortExact)
      (ip : (CochainComplex.singleFunctor C (-(p : ℤ))).obj (J.cycles (-(p : ℤ))) ⟶ J)
      (ip1 : (CochainComplex.singleFunctor C (-((p + 1 : ℕ) : ℤ))).obj (J.cycles (-((p + 1 : ℕ) : ℤ))) ⟶ J)
      (hip : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(p : ℤ)) (J.cycles (-(p : ℤ)))).inv ≫
        ip.f (-(p : ℤ)) = J.iCycles (-(p : ℤ)))
      (hip1 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-((p + 1 : ℕ) : ℤ))
        (J.cycles (-((p + 1 : ℕ) : ℤ)))).inv ≫ ip1.f (-((p + 1 : ℕ) : ℤ)) = J.iCycles (-((p + 1 : ℕ) : ℤ))),
      (hS.singleδ)⟦(p : ℤ)⟧' ≫
        (((DerivedCategory.singleFunctors C).shiftIso 1 (-1) 0 (by omega)).hom.app
            (J.cycles (-((p + 1 : ℕ) : ℤ))))⟦(p : ℤ)⟧' ≫
        ((DerivedCategory.singleFunctors C).shiftIso (p : ℤ) (-((p + 1 : ℕ) : ℤ)) (-1) (by omega)).hom.app
            (J.cycles (-((p + 1 : ℕ) : ℤ))) ≫
        DerivedCategory.Q.map ip1 =
      ((-1 : ℤ) ^ p) •
        (((DerivedCategory.singleFunctors C).shiftIso (p : ℤ) (-(p : ℤ)) 0 (add_neg_cancel _)).hom.app
            (J.cycles (-(p : ℤ))) ≫
          DerivedCategory.Q.map ip) := by
    intro C _ _ _ J p hS ip ip1 hip hip1
    have hd_eq : ∀ {K : CochainComplex C ℤ} {a₁ a₂ b₁ b₂ : ℤ} (ha : a₁ = a₂) (hb : b₁ = b₂)
        {Z : C} (h : K.X b₁ ⟶ Z),
        eqToHom (congrArg K.X ha) ≫ K.d a₂ b₂ ≫ eqToHom (congrArg K.X hb.symm) ≫ h = K.d a₁ b₁ ≫ h := by
      rintro K a₁ _ b₁ _ rfl rfl Z h
      simp
    have hf_eq : ∀ {K L : CochainComplex C ℤ} (φ : K ⟶ L) {a₁ a₂ : ℤ} (ha : a₁ = a₂)
        {Z : C} (h : L.X a₂ ⟶ Z),
        eqToHom (congrArg K.X ha) ≫ φ.f a₂ ≫ h = φ.f a₁ ≫ eqToHom (congrArg L.X ha) ≫ h := by
      rintro K L φ a₁ _ rfl Z h
      simp
    have hshift_single : ∀ (m a a' : ℤ) (ha' : m + a = a') (X : C) (k : ℤ)
        (heq : (((CochainComplex.singleFunctor C a').obj X)⟦m⟧).X k =
          ((CochainComplex.singleFunctor C a).obj X).X k),
        (((CochainComplex.singleFunctors C).shiftIso m a a' ha').hom.app X).f k = eqToHom heq := by
      intro m a a' ha' X k heq
      rfl
    have hpow : (((p : ℤ).negOnePow : ℤˣ) : ℤ) = (-1 : ℤ) ^ p := by
      rw [Int.negOnePow_def, zpow_natCast]
      simp
    let S : ShortComplex C :=
      ShortComplex.mk (J.iCycles (-((p + 1 : ℕ) : ℤ)))
        (J.toCycles (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ))) (J.iCycles_toCycles _ _)
    let SK : ShortComplex (CochainComplex C ℤ) :=
      S.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0)
    have hSK : SK.ShortExact := hS.map_of_exact (HomologicalComplex.single C (ComplexShape.up ℤ) 0)
    let q : CochainComplex.mappingCone SK.f ⟶ SK.X₃ :=
      CochainComplex.mappingCone.descShortComplex SK
    have : QuasiIso q := CochainComplex.mappingCone.quasiIso_descShortComplex hSK
    have : IsIso (DerivedCategory.Q.map q) :=
      Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) q ‹_›
    let m : CochainComplex.mappingCone SK.f ⟶ SK.X₁⟦(1 : ℤ)⟧ :=
      (CochainComplex.mappingCone.triangle SK.f).mor₃
    have h0 : DerivedCategory.Q.map q ≫ hS.singleδ ≫
        ((DerivedCategory.singleFunctors C).shiftIso 1 (-1) 0 (by omega)).hom.app S.X₁ =
        DerivedCategory.Q.map (m ≫
          ((CochainComplex.singleFunctors C).shiftIso 1 (-1) 0 (by omega)).hom.app S.X₁) := by
      rw [ShortComplex.ShortExact.descShortComplex_singleδ_assoc]
      dsimp only [DerivedCategory.singleFunctors]
      rw [SingleFunctors.postcomp_shiftIso_hom_app]
      have hc : (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app
            (CochainComplex.mappingCone.triangle ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map S.f)).obj₁ ≫
          (DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app
            (((CochainComplex.singleFunctors C).functor 0).obj S.X₁) = 𝟙 _ :=
        Iso.hom_inv_id_app _ _
      rw [reassoc_of% hc, ← Functor.map_comp]
      rfl
    let fL : (CochainComplex.mappingCone SK.f)⟦(p : ℤ)⟧ ⟶ J :=
      (m ≫ ((CochainComplex.singleFunctors C).shiftIso 1 (-1) 0 (by omega)).hom.app S.X₁)⟦(p : ℤ)⟧' ≫
        ((CochainComplex.singleFunctors C).shiftIso (p : ℤ) (-((p + 1 : ℕ) : ℤ)) (-1) (by omega)).hom.app S.X₁ ≫
        ip1
    let fR : (CochainComplex.mappingCone SK.f)⟦(p : ℤ)⟧ ⟶ J :=
      ((-1 : ℤ) ^ p) •
        (q⟦(p : ℤ)⟧' ≫
          ((CochainComplex.singleFunctors C).shiftIso (p : ℤ) (-(p : ℤ)) 0 (add_neg_cancel _)).hom.app S.X₃ ≫
          ip)
    have hLHS :
        (DerivedCategory.Q.commShiftIso (p : ℤ)).hom.app (CochainComplex.mappingCone SK.f) ≫
          (DerivedCategory.Q.map q)⟦(p : ℤ)⟧' ≫
          (hS.singleδ)⟦(p : ℤ)⟧' ≫
          (((DerivedCategory.singleFunctors C).shiftIso 1 (-1) 0 (by omega)).hom.app S.X₁)⟦(p : ℤ)⟧' ≫
          ((DerivedCategory.singleFunctors C).shiftIso (p : ℤ) (-((p + 1 : ℕ) : ℤ)) (-1) (by omega)).hom.app S.X₁ ≫
          DerivedCategory.Q.map ip1 =
        DerivedCategory.Q.map fL := by
      have h0' : ∀ {Z : DerivedCategory C}
          (φ : (((DerivedCategory.singleFunctors C).functor (-1)).obj S.X₁)⟦(p : ℤ)⟧ ⟶ Z),
          (DerivedCategory.Q.map q)⟦(p : ℤ)⟧' ≫ (hS.singleδ)⟦(p : ℤ)⟧' ≫
            (((DerivedCategory.singleFunctors C).shiftIso 1 (-1) 0 (by omega)).hom.app S.X₁)⟦(p : ℤ)⟧' ≫ φ =
          (DerivedCategory.Q.map (m ≫
            ((CochainComplex.singleFunctors C).shiftIso 1 (-1) 0 (by omega)).hom.app S.X₁))⟦(p : ℤ)⟧' ≫ φ := by
        intro Z φ
        rw [← Category.assoc ((hS.singleδ)⟦(p : ℤ)⟧'),
            ← Category.assoc ((DerivedCategory.Q.map q)⟦(p : ℤ)⟧'),
            ← Functor.map_comp, ← Functor.map_comp, h0]
      rw [h0', ← Functor.commShiftIso_hom_naturality_assoc DerivedCategory.Q
          (m ≫ ((CochainComplex.singleFunctors C).shiftIso 1 (-1) 0 (by omega)).hom.app S.X₁) (p : ℤ)]
      dsimp only [DerivedCategory.singleFunctors]
      rw [SingleFunctors.postcomp_shiftIso_hom_app, Category.assoc, Iso.hom_inv_id_app_assoc,
          ← Functor.map_comp, ← Functor.map_comp]
    have hRHS :
        (DerivedCategory.Q.commShiftIso (p : ℤ)).hom.app (CochainComplex.mappingCone SK.f) ≫
          (DerivedCategory.Q.map q)⟦(p : ℤ)⟧' ≫
          (((-1 : ℤ) ^ p) •
            (((DerivedCategory.singleFunctors C).shiftIso (p : ℤ) (-(p : ℤ)) 0 (add_neg_cancel _)).hom.app S.X₃ ≫
              DerivedCategory.Q.map ip)) =
        DerivedCategory.Q.map fR := by
      rw [Preadditive.comp_zsmul, Preadditive.comp_zsmul,
          ← Functor.commShiftIso_hom_naturality_assoc DerivedCategory.Q q (p : ℤ)]
      dsimp only [DerivedCategory.singleFunctors]
      rw [SingleFunctors.postcomp_shiftIso_hom_app, Category.assoc]
      have hc : (DerivedCategory.Q.commShiftIso (p : ℤ)).hom.app SK.X₃ ≫
          (DerivedCategory.Q.commShiftIso (p : ℤ)).inv.app
            (((CochainComplex.singleFunctors C).functor 0).obj S.X₃) = 𝟙 _ :=
        Iso.hom_inv_id_app _ _
      rw [reassoc_of% hc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_zsmul]
    let hhom : ∀ j₁ j₂ : ℤ, ((CochainComplex.mappingCone SK.f)⟦(p : ℤ)⟧).X j₁ ⟶ J.X j₂ :=
      fun j₁ j₂ =>
        if h₁ : j₁ = -(p : ℤ) then
          if h₂ : j₂ = -((p + 1 : ℕ) : ℤ) then
            (-((-1 : ℤ) ^ p)) •
              (eqToHom (show ((CochainComplex.mappingCone SK.f)⟦(p : ℤ)⟧).X j₁ =
                  (CochainComplex.mappingCone SK.f).X 0 by
                subst h₁; exact congrArg (CochainComplex.mappingCone SK.f).X (neg_add_cancel (p : ℤ))) ≫
              (CochainComplex.mappingCone.snd SK.f).v 0 0 (add_zero 0) ≫
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S.X₂).hom ≫
              eqToHom (show S.X₂ = J.X j₂ by subst h₂; rfl))
          else 0
        else 0
    have hHom : Homotopy fL fR :=
      { hom := hhom
        zero := fun j₁ j₂ hrel => by
          dsimp only [hhom]
          split_ifs with h₁ h₂
          · exfalso
            apply hrel
            simp only [ComplexShape.up_Rel, h₁, h₂]
            omega
          · rfl
          · rfl
        comm := fun j => by
          by_cases hj1 : j = -((p + 1 : ℕ) : ℤ)
          · subst hj1
            rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ)) by simp),
                prevD_eq _ (show (ComplexShape.up ℤ).Rel (-((p + 1 : ℕ) : ℤ) - 1) (-((p + 1 : ℕ) : ℤ)) by simp)]
            have hprev0 : hhom (-((p + 1 : ℕ) : ℤ)) (-((p + 1 : ℕ) : ℤ) - 1) = 0 :=
              dite_eq_right (by omega)
            rw [hprev0, zero_comp, add_zero]
            have hfR0 : fR.f (-((p + 1 : ℕ) : ℤ)) = 0 := by
              dsimp only [fR]
              simp only [HomologicalComplex.zsmul_f_apply, HomologicalComplex.comp_f]
              have hzero : IsZero (((CochainComplex.singleFunctor C (-(p : ℤ))).obj S.X₃).X (-((p + 1 : ℕ) : ℤ))) :=
                HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-(p : ℤ)) S.X₃ (-((p + 1 : ℕ) : ℤ)) (by omega)
              rw [hzero.eq_of_src (ip.f _) 0, comp_zero, comp_zero, smul_zero]
            rw [hfR0, add_zero]
            have hhom1 : hhom (-(p : ℤ)) (-((p + 1 : ℕ) : ℤ)) =
                (-((-1 : ℤ) ^ p)) •
                  (eqToHom (congrArg (CochainComplex.mappingCone SK.f).X (neg_add_cancel (p : ℤ))) ≫
                    (CochainComplex.mappingCone.snd SK.f).v 0 0 (add_zero 0) ≫
                    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S.X₂).hom) := by
              dsimp only [hhom]
              rw [dite_eq_left rfl, dite_eq_left rfl, eqToHom_refl, Category.comp_id]
            rw [hhom1]
            let e1 : (CochainComplex.mappingCone SK.f).X (-1) ≅
                ((CochainComplex.mappingCone SK.f)⟦(p : ℤ)⟧).X (-((p + 1 : ℕ) : ℤ)) :=
              eqToIso (congrArg (CochainComplex.mappingCone SK.f).X
                (show (-1 : ℤ) = -((p + 1 : ℕ) : ℤ) + (p : ℤ) by omega))
            rw [← cancel_epi e1.hom]
            refine (CochainComplex.mappingCone.ext_from_iff SK.f 0 (-1) (by omega) _ _).mpr ⟨?_, ?_⟩
            · rw [← cancel_epi (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S.X₁).inv]
              have hL1 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S.X₁).inv ≫
                  (CochainComplex.mappingCone.inl SK.f).v 0 (-1) (by omega) ≫ e1.hom ≫
                  fL.f (-((p + 1 : ℕ) : ℤ)) = -J.iCycles (-((p + 1 : ℕ) : ℤ)) := by
                dsimp only [fL, e1]
                simp only [eqToIso.hom, HomologicalComplex.comp_f, CochainComplex.shiftFunctor_map_f', Category.assoc]
                rw [hf_eq m (show -1 = -((p + 1 : ℕ) : ℤ) + (p : ℤ) by omega)]
                rw [CochainComplex.mappingCone.inl_v_triangle_mor₃_f_assoc SK.f 0 (-1) (by omega)]
                simp only [Preadditive.neg_comp, Preadditive.comp_neg]
                congr 1
                rw [hshift_single 1 (-1) 0 (by omega) S.X₁ (-((p + 1 : ℕ) : ℤ) + (p : ℤ))
                      (by change ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj S.X₁).X _ =
                            ((HomologicalComplex.single C (ComplexShape.up ℤ) (-1)).obj S.X₁).X _
                          rw [show -((p + 1 : ℕ) : ℤ) + (p : ℤ) + 1 = 0 by omega,
                              show -((p + 1 : ℕ) : ℤ) + (p : ℤ) = -1 by omega]
                          simp),
                    hshift_single (p : ℤ) (-((p + 1 : ℕ) : ℤ)) (-1) (by omega) S.X₁ (-((p + 1 : ℕ) : ℤ))
                      (by change ((HomologicalComplex.single C (ComplexShape.up ℤ) (-1)).obj S.X₁).X _ =
                            ((HomologicalComplex.single C (ComplexShape.up ℤ) (-((p + 1 : ℕ) : ℤ))).obj S.X₁).X _
                          rw [show -((p + 1 : ℕ) : ℤ) + (p : ℤ) = -1 by omega]
                          simp)]
                simp only [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
                  CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq,
                  eqToIso.inv, eqToHom_trans_assoc]
                exact hip1
              have hR1 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S.X₁).inv ≫
                  (CochainComplex.mappingCone.inl SK.f).v 0 (-1) (by omega) ≫ e1.hom ≫
                  ((CochainComplex.mappingCone SK.f)⟦(p : ℤ)⟧).d (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ)) ≫
                  ((-((-1 : ℤ) ^ p)) •
                    (eqToHom (congrArg (CochainComplex.mappingCone SK.f).X (neg_add_cancel (p : ℤ))) ≫
                      (CochainComplex.mappingCone.snd SK.f).v 0 0 (add_zero 0) ≫
                      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S.X₂).hom)) =
                  -J.iCycles (-((p + 1 : ℕ) : ℤ)) := by
                rw [CochainComplex.shiftFunctor_obj_d', Units.smul_def, hpow]
                simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, smul_smul]
                have hsign : (-((-1 : ℤ) ^ p)) * ((-1 : ℤ) ^ p) = -1 := by
                  rw [neg_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
                rw [hsign, neg_one_zsmul]
                congr 1
                dsimp only [e1]
                rw [eqToIso.hom, hd_eq (K := CochainComplex.mappingCone SK.f)
                      (show (-1 : ℤ) = -((p + 1 : ℕ) : ℤ) + (p : ℤ) by omega)
                      (show (0 : ℤ) = -(p : ℤ) + (p : ℤ) by omega)]
                rw [CochainComplex.mappingCone.inl_v_d_assoc SK.f 0 (-1) 1 (by omega) (by omega)]
                have hd0 : SK.X₁.d 0 1 = 0 := rfl
                rw [hd0, zero_comp, sub_zero, Category.assoc,
                    CochainComplex.mappingCone.inr_f_snd_v_assoc SK.f 0]
                dsimp only [SK, ShortComplex.map]
                simp only [HomologicalComplex.single_map_f_self, Category.assoc,
                  Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
                rfl
              rw [hL1, hR1]
            · have hzero : IsZero (SK.X₂.X (-1)) :=
                HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 S.X₂ (-1) (by omega)
              exact hzero.eq_of_src _ _
          · by_cases hj2 : j = -(p : ℤ)
            · subst hj2
              rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (-(p : ℤ)) (-(p : ℤ) + 1) by simp),
                  prevD_eq _ (show (ComplexShape.up ℤ).Rel (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ)) by simp)]
              have hdnext0 : hhom (-(p : ℤ) + 1) (-(p : ℤ)) = 0 :=
                dite_eq_right (by omega)
              rw [hdnext0, comp_zero, zero_add]
              have hhom2 : hhom (-(p : ℤ)) (-((p + 1 : ℕ) : ℤ)) =
                  (-((-1 : ℤ) ^ p)) •
                    (eqToHom (congrArg (CochainComplex.mappingCone SK.f).X (neg_add_cancel (p : ℤ))) ≫
                      (CochainComplex.mappingCone.snd SK.f).v 0 0 (add_zero 0) ≫
                      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S.X₂).hom) := by
                dsimp only [hhom]
                rw [dite_eq_left rfl, dite_eq_left rfl, eqToHom_refl, Category.comp_id]
              rw [hhom2]
              let e0 : (CochainComplex.mappingCone SK.f).X 0 ≅
                  ((CochainComplex.mappingCone SK.f)⟦(p : ℤ)⟧).X (-(p : ℤ)) :=
                eqToIso (congrArg (CochainComplex.mappingCone SK.f).X
                  (show (0 : ℤ) = -(p : ℤ) + (p : ℤ) by omega))
              rw [← cancel_epi e0.hom]
              refine (CochainComplex.mappingCone.ext_from_iff SK.f 1 0 (by omega) _ _).mpr ⟨?_, ?_⟩
              · have hzero : IsZero (SK.X₁.X 1) :=
                  HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 S.X₁ 1 (by omega)
                exact hzero.eq_of_src _ _
              · rw [← cancel_epi (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S.X₂).inv]
                have hL2 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S.X₂).inv ≫
                    (CochainComplex.mappingCone.inr SK.f).f 0 ≫ e0.hom ≫ fL.f (-(p : ℤ)) = 0 := by
                  dsimp only [fL, e0]
                  simp only [eqToIso.hom, HomologicalComplex.comp_f, CochainComplex.shiftFunctor_map_f', Category.assoc]
                  rw [hf_eq m (show (0 : ℤ) = -(p : ℤ) + (p : ℤ) by omega)]
                  rw [CochainComplex.mappingCone.inr_f_triangle_mor₃_f_assoc SK.f 0, zero_comp, comp_zero]
                have hP2 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S.X₂).inv ≫
                    (CochainComplex.mappingCone.inr SK.f).f 0 ≫ e0.hom ≫
                    ((-((-1 : ℤ) ^ p)) •
                      (eqToHom (congrArg (CochainComplex.mappingCone SK.f).X (neg_add_cancel (p : ℤ))) ≫
                        (CochainComplex.mappingCone.snd SK.f).v 0 0 (add_zero 0) ≫
                        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S.X₂).hom)) ≫
                    J.d (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ)) =
                    (-((-1 : ℤ) ^ p)) • J.d (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ)) := by
                  dsimp only [e0]
                  simp only [eqToIso.hom, Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc,
                    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
                  rw [CochainComplex.mappingCone.inr_f_snd_v_assoc SK.f 0, Iso.inv_hom_id_assoc]
                have hR2 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S.X₂).inv ≫
                    (CochainComplex.mappingCone.inr SK.f).f 0 ≫ e0.hom ≫ fR.f (-(p : ℤ)) =
                    ((-1 : ℤ) ^ p) • J.d (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ)) := by
                  dsimp only [fR, e0]
                  simp only [eqToIso.hom, HomologicalComplex.zsmul_f_apply, HomologicalComplex.comp_f,
                    CochainComplex.shiftFunctor_map_f', Preadditive.comp_zsmul]
                  congr 1
                  rw [hf_eq q (show (0 : ℤ) = -(p : ℤ) + (p : ℤ) by omega)]
                  rw [CochainComplex.mappingCone.inr_f_descShortComplex_f_assoc SK]
                  dsimp only [SK, ShortComplex.map]
                  rw [HomologicalComplex.single_map_f_self]
                  simp only [Category.assoc, Iso.inv_hom_id_assoc]
                  rw [hshift_single (p : ℤ) (-(p : ℤ)) 0 (add_neg_cancel _) S.X₃ (-(p : ℤ))
                        (by change ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj S.X₃).X _ =
                              ((HomologicalComplex.single C (ComplexShape.up ℤ) (-(p : ℤ))).obj S.X₃).X _
                            rw [neg_add_cancel]
                            simp)]
                  simp only [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
                    eqToIso.inv, eqToHom_trans_assoc]
                  have htail : eqToHom (HomologicalComplex.single_obj_X_self (ComplexShape.up ℤ) (-(p : ℤ)) S.X₃).symm ≫
                      ip.f (-(p : ℤ)) = J.iCycles (-(p : ℤ)) := hip
                  rw [htail]
                  exact J.toCycles_i (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ))
                rw [hL2, Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_add,
                    hP2, hR2, ← add_zsmul, neg_add_cancel, zero_zsmul]
            · refine (CochainComplex.mappingCone.ext_from_iff SK.f (j + (p : ℤ) + 1) (j + (p : ℤ)) rfl _ _).mpr ⟨?_, ?_⟩
              · have hzero : IsZero (SK.X₁.X (j + (p : ℤ) + 1)) :=
                  HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 S.X₁ (j + (p : ℤ) + 1) (by omega)
                exact hzero.eq_of_src _ _
              · have hzero : IsZero (SK.X₂.X (j + (p : ℤ))) :=
                  HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 S.X₂ (j + (p : ℤ)) (by omega)
                exact hzero.eq_of_src _ _ }
    rw [← cancel_epi ((DerivedCategory.Q.map q)⟦(p : ℤ)⟧'),
        ← cancel_epi ((DerivedCategory.Q.commShiftIso (p : ℤ)).hom.app (CochainComplex.mappingCone SK.f)),
        hLHS, hRHS]
    exact DerivedCategory.Q_map_eq_of_homotopy C hHom
  let 𝒜 := Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}
  have hstep : ∀ (p : ℕ) (hp : p < n),
      ((hs p hp).singleδ)⟦(p : ℤ)⟧' ≫
        (((DerivedCategory.singleFunctors 𝒜).shiftIso 1 (-1) 0 (by omega)).hom.app
            (J.cycles (-((p + 1 : ℕ) : ℤ))))⟦(p : ℤ)⟧' ≫
        ((DerivedCategory.singleFunctors 𝒜).shiftIso (p : ℤ) (-((p + 1 : ℕ) : ℤ)) (-1) (by omega)).hom.app
            (J.cycles (-((p + 1 : ℕ) : ℤ))) ≫
        DerivedCategory.Q.map (i (p + 1)) =
      ((-1 : ℤ) ^ p) •
        (((DerivedCategory.singleFunctors 𝒜).shiftIso (p : ℤ) (-(p : ℤ)) 0 (add_neg_cancel _)).hom.app
            (J.cycles (-(p : ℤ))) ≫
          DerivedCategory.Q.map (i p)) :=
    fun p hp => hstep_gen 𝒜 J p (hs p hp) (i p) (i (p + 1)) (hi p) (hi (p + 1))
  -- Step 3: Induction on p ≤ n
  have hind : ∀ p : ℕ, p ≤ n →
      (DerivedCategory.singleFunctor 𝒜 0).map (Abelian.Ext.homEquiv₀ (g 0)) ≫
        DerivedCategory.Q.map (i 0) =
      Abelian.Ext.hom (g p) ≫
        ((DerivedCategory.singleFunctors 𝒜).shiftIso (p : ℤ) (-(p : ℤ)) 0 (add_neg_cancel _)).hom.app
          (J.cycles (-(p : ℤ))) ≫
        DerivedCategory.Q.map (i p) := by
    intro p
    induction p with
    | zero =>
      intro _
      have hzero_cancel : ∀ (X : 𝒜) (ha : ((0 : ℕ) : ℤ) = 0) (hab : ((0 : ℕ) : ℤ) + -((0 : ℕ) : ℤ) = 0),
          (shiftFunctorZero' (DerivedCategory 𝒜) ((0 : ℕ) : ℤ) ha).inv.app
              ((DerivedCategory.singleFunctor 𝒜 0).obj X) ≫
            ((DerivedCategory.singleFunctors 𝒜).shiftIso ((0 : ℕ) : ℤ) (-((0 : ℕ) : ℤ)) 0 hab).hom.app X =
          𝟙 _ := by
        intro X ha hab
        change (shiftFunctorZero' (DerivedCategory 𝒜) 0 rfl).inv.app
            ((DerivedCategory.singleFunctor 𝒜 0).obj X) ≫
          ((DerivedCategory.singleFunctors 𝒜).shiftIso 0 0 0 (zero_add 0)).hom.app X = 𝟙 _
        rw [shiftFunctorZero'_eq_shiftFunctorZero, SingleFunctors.shiftIso_zero_hom_app,
            Iso.inv_hom_id_app]
      have hg0 : Abelian.Ext.hom (g 0) =
          (DerivedCategory.singleFunctor 𝒜 0).map (Abelian.Ext.homEquiv₀ (g 0)) ≫
            (shiftFunctorZero' (DerivedCategory 𝒜) ((0 : ℕ) : ℤ) (by simp)).inv.app
              ((DerivedCategory.singleFunctor 𝒜 0).obj (J.cycles (-((0 : ℕ) : ℤ)))) := by
        conv_lhs => rw [← Abelian.Ext.mk₀_homEquiv₀_apply (g 0)]
        rw [Abelian.Ext.mk₀_hom, ShiftedHom.mk₀]
      rw [hg0, Category.assoc, ← Category.assoc ((shiftFunctorZero' _ _ _).inv.app _),
          hzero_cancel (J.cycles (-((0 : ℕ) : ℤ))) (by simp) (add_neg_cancel _),
          Category.id_comp]
    | succ p ih =>
      intro hp
      have hp' : p < n := Nat.lt_of_succ_le hp
      rw [ih (Nat.le_of_lt hp')]
      rw [hg p hp']
      have hsmul : Abelian.Ext.hom (((-1 : ℤ) ^ p) • Sheaf.H.δ (hs p hp') p (p + 1) rfl (g p)) =
          ((-1 : ℤ) ^ p) • Abelian.Ext.hom (Sheaf.H.δ (hs p hp') p (p + 1) rfl (g p)) := by
        simpa only [Abelian.Ext.homAddEquiv_apply] using
          map_zsmul (Abelian.Ext.homAddEquiv (X := _) (Y := _) (n := p + 1))
            ((-1 : ℤ) ^ p) (Sheaf.H.δ (hs p hp') p (p + 1) rfl (g p))
      rw [hsmul, Preadditive.zsmul_comp]
      have hδ : Abelian.Ext.hom (Sheaf.H.δ (hs p hp') p (p + 1) rfl (g p)) =
          (Abelian.Ext.hom (g p)).comp (hs p hp').singleδ (by omega) := by
        change ((g p).comp (hs p hp').extClass rfl).hom = _
        rw [Abelian.Ext.comp_hom, ShortComplex.ShortExact.extClass_hom]
      rw [hδ, ShiftedHom.comp]
      have hshift_add := (DerivedCategory.singleFunctors 𝒜).shiftIso_add'_hom_app
        (p : ℤ) (1 : ℤ) ((p + 1 : ℕ) : ℤ) (by omega)
        (-((p + 1 : ℕ) : ℤ)) (-1) 0 (by omega) (by omega) (J.cycles (-((p + 1 : ℕ) : ℤ)))
      rw [hshift_add]
      simp only [Category.assoc]
      have hinv :
          (shiftFunctorAdd' (DerivedCategory (Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}))
              1 (p : ℤ) ((p + 1 : ℕ) : ℤ) (by omega)).inv.app
            ((DerivedCategory.singleFunctor (Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}) 0).obj
              (J.cycles (-((p + 1 : ℕ) : ℤ)))) ≫
          (shiftFunctorAdd' (DerivedCategory 𝒜) 1 (p : ℤ) ((p + 1 : ℕ) : ℤ) (by omega)).hom.app
            (((DerivedCategory.singleFunctors 𝒜).functor 0).obj (J.cycles (-((p + 1 : ℕ) : ℤ)))) = 𝟙 _ :=
        Iso.inv_hom_id_app _ _
      rw [reassoc_of% hinv, hstep p hp', Preadditive.comp_zsmul, smul_smul, ← pow_add, ← two_mul,
          pow_mul, neg_one_sq, one_pow, one_zsmul]
  -- Finish at p = n using hn
  rw [hind n le_rfl, hn, Sheaf.H.map_apply, Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom,
      ShiftedHom.comp_mk₀]
  simp only [Category.assoc]
  rw [← NatTrans.naturality_assoc
        ((DerivedCategory.singleFunctors 𝒜).shiftIso (n : ℤ) (-(n : ℤ)) 0 (add_neg_cancel _)).hom b]
  rfl

end HodgeAtoms
