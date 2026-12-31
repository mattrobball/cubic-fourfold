module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_assembly_abstract

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite

namespace HodgeAtoms.Stack

/-- Transposition along an isomorphism, followed by transposition along its inverse, is the
identity. -/
theorem pre_iso_hom_app_comp_inv_app {B : Type*} [Category* B] [MonoidalCategory B]
    [MonoidalClosed B] (U : B) {X Y : B} (e : X ≅ Y) :
    (MonoidalClosed.pre e.hom).app U ≫ (MonoidalClosed.pre e.inv).app U = 𝟙 _ := by
  rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id, MonoidalClosed.pre_id]
  rfl

section

variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
  [MonoidalClosed A] [MonoidalClosed B] [Preadditive A] [Preadditive B]
  [HasZeroObject A] [HasZeroObject B] (T : A ⥤ B) [T.Additive] (U₀ : A) (U₁ : B)
  (μ : ∀ P : A, T.obj ((ihom P).obj U₀) ⟶ (ihom (T.obj P)).obj U₁)
  (hμ : ∀ {P Q : A} (f : P ⟶ Q), μ Q ≫ (MonoidalClosed.pre (T.map f)).app U₁ =
    T.map ((MonoidalClosed.pre f).app U₀) ≫ μ P)
  (a : Arrow A)

include hμ in
/-- Degree zero of `dualArrow_pullback_abstract`. -/
theorem dualArrow_pullback_abstract_zero
    {N₀ : A} {N₁' N₁ : B}
    (x : N₀ ⟶ ((cochainDoubleFunctor A 0).obj
      (Arrow.mk ((MonoidalClosed.pre a.hom).app U₀))).X 0)
    (y : N₁ ⟶ ((cochainDoubleFunctor B 0).obj
      (Arrow.mk ((MonoidalClosed.pre (T.map a.hom)).app U₁))).X 0)
    (w : T.obj N₀ ⟶ N₁') (u : N₁' ⟶ N₁)
    (r : N₀ ⟶ (ihom (((cochainDoubleFunctor A (-1)).obj a).X 0)).obj U₀)
    (t : N₁' ⟶ (ihom (T.obj (((cochainDoubleFunctor A (-1)).obj a).X 0))).obj U₁)
    (s : N₁ ⟶ (ihom (((cochainDoubleFunctor B (-1)).obj (T.mapArrow.obj a)).X 0)).obj U₁)
    (hx : x = r ≫
        (MonoidalClosed.pre (HomologicalComplex.doubleXIso₁ (c := ComplexShape.up ℤ)
          (i₀ := -1) (i₁ := 0) a.hom (by decide) (by decide)).inv).app U₀ ≫
        (HomologicalComplex.doubleXIso₀ (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
          ((MonoidalClosed.pre a.hom).app U₀) (by decide)).inv)
    (hy : y = s ≫
        (MonoidalClosed.pre (HomologicalComplex.doubleXIso₁ (c := ComplexShape.up ℤ)
          (i₀ := -1) (i₁ := 0) (T.map a.hom) (by decide) (by decide)).inv).app U₁ ≫
        (HomologicalComplex.doubleXIso₀ (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
          ((MonoidalClosed.pre (T.map a.hom)).app U₁) (by decide)).inv)
    (hw : w ≫ t = T.map r ≫ μ _)
    (hu : u ≫ s = t ≫
      (MonoidalClosed.pre (((cochainDoubleFunctorMapComplexIso T (-1)).hom.app a).f 0)).app U₁) :
    T.map x ≫
      ((cochainDoubleFunctorMapComplexIso T 0).inv.app
        (Arrow.mk ((MonoidalClosed.pre a.hom).app U₀))).f 0 ≫
      ((cochainDoubleFunctor B 0).map (Arrow.homMk
        (f := T.mapArrow.obj (Arrow.mk ((MonoidalClosed.pre a.hom).app U₀)))
        (g := Arrow.mk ((MonoidalClosed.pre (T.map a.hom)).app U₁))
        (μ a.right) (μ a.left) (hμ a.hom))).f 0 =
    w ≫ u ≫ y := by
  have hk := (cochainDoubleFunctorMapComplexIso_spec T (-1) a).2
  have hinv := (cochainDoubleFunctorMapComplexIso_inv_f T 0
    (Arrow.mk ((MonoidalClosed.pre a.hom).app U₀))).1
  have hmap := HodgeAtoms.cochainDoubleFunctor_map_f0 (C := B) 0 (Arrow.homMk
        (f := T.mapArrow.obj (Arrow.mk ((MonoidalClosed.pre a.hom).app U₀)))
        (g := Arrow.mk ((MonoidalClosed.pre (T.map a.hom)).app U₁))
        (μ a.right) (μ a.left) (hμ a.hom))
  let eA := HomologicalComplex.doubleXIso₁ (c := ComplexShape.up ℤ)
    (i₀ := -1) (i₁ := 0) a.hom (by decide) (by decide)
  let eB := HomologicalComplex.doubleXIso₁ (c := ComplexShape.up ℤ)
    (i₀ := -1) (i₁ := 0) (T.map a.hom) (by decide) (by decide)
  let fA := HomologicalComplex.doubleXIso₀ (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
    ((MonoidalClosed.pre a.hom).app U₀) (by decide)
  let fB := HomologicalComplex.doubleXIso₀ (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
    (T.map ((MonoidalClosed.pre a.hom).app U₀)) (by decide)
  refine assembly_zero _ _ _ _ _ _ (T.map r) (T.map ((MonoidalClosed.pre eA.inv).app U₀))
    (T.map fA.inv) (T.map fA.hom) fB.inv fB.hom (μ a.right) _ t s
    ((MonoidalClosed.pre eB.inv).app U₁) (μ _)
    ((MonoidalClosed.pre (T.map eA.inv)).app U₁) ((MonoidalClosed.pre eB.hom).app U₁) _
    ?_ hinv hmap ?_ ?_ hw hu hy ?_ (pre_iso_hom_app_comp_inv_app U₁ eB) (hμ eA.inv)
  · subst hx
    exact (T.map_comp _ _).trans (congrArg (fun q => T.map r ≫ q) (T.map_comp _ _))
  · exact (T.map_comp _ _).symm.trans ((congrArg T.map fA.inv_hom_id).trans (T.map_id _))
  · exact fB.inv_hom_id
  · refine (congrArg (fun q => (MonoidalClosed.pre q).app U₁) hk).trans ?_
    exact (congrArg (fun q => NatTrans.app q U₁)
      (MonoidalClosed.pre_map eB.hom (T.map eA.inv))).trans (NatTrans.comp_app _ _ _)

include hμ in
/-- Degree one of `dualArrow_pullback_abstract`. -/
theorem dualArrow_pullback_abstract_one
    {N₀ : A} {N₁' N₁ : B}
    (x : N₀ ⟶ ((cochainDoubleFunctor A 0).obj
      (Arrow.mk ((MonoidalClosed.pre a.hom).app U₀))).X 1)
    (y : N₁ ⟶ ((cochainDoubleFunctor B 0).obj
      (Arrow.mk ((MonoidalClosed.pre (T.map a.hom)).app U₁))).X 1)
    (w : T.obj N₀ ⟶ N₁') (u : N₁' ⟶ N₁)
    (r : N₀ ⟶ (ihom (((cochainDoubleFunctor A (-1)).obj a).X (-1))).obj U₀)
    (t : N₁' ⟶ (ihom (T.obj (((cochainDoubleFunctor A (-1)).obj a).X (-1)))).obj U₁)
    (s : N₁ ⟶ (ihom (((cochainDoubleFunctor B (-1)).obj (T.mapArrow.obj a)).X (-1))).obj U₁)
    (hx : x = -(r ≫
        (MonoidalClosed.pre (HomologicalComplex.doubleXIso₀ (c := ComplexShape.up ℤ)
          (i₀ := -1) (i₁ := 0) a.hom (by decide)).inv).app U₀ ≫
        (HomologicalComplex.doubleXIso₁ (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
          ((MonoidalClosed.pre a.hom).app U₀) (by decide) (by decide)).inv))
    (hy : y = -(s ≫
        (MonoidalClosed.pre (HomologicalComplex.doubleXIso₀ (c := ComplexShape.up ℤ)
          (i₀ := -1) (i₁ := 0) (T.map a.hom) (by decide)).inv).app U₁ ≫
        (HomologicalComplex.doubleXIso₁ (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
          ((MonoidalClosed.pre (T.map a.hom)).app U₁) (by decide) (by decide)).inv))
    (hw : w ≫ t = T.map r ≫ μ _)
    (hu : u ≫ s = t ≫
      (MonoidalClosed.pre
        (((cochainDoubleFunctorMapComplexIso T (-1)).hom.app a).f (-1))).app U₁) :
    T.map x ≫
      ((cochainDoubleFunctorMapComplexIso T 0).inv.app
        (Arrow.mk ((MonoidalClosed.pre a.hom).app U₀))).f 1 ≫
      ((cochainDoubleFunctor B 0).map (Arrow.homMk
        (f := T.mapArrow.obj (Arrow.mk ((MonoidalClosed.pre a.hom).app U₀)))
        (g := Arrow.mk ((MonoidalClosed.pre (T.map a.hom)).app U₁))
        (μ a.right) (μ a.left) (hμ a.hom))).f 1 =
    w ≫ u ≫ y := by
  have hk := (cochainDoubleFunctorMapComplexIso_spec T (-1) a).1
  have hinv := (cochainDoubleFunctorMapComplexIso_inv_f T 0
    (Arrow.mk ((MonoidalClosed.pre a.hom).app U₀))).2
  have hmap := HodgeAtoms.cochainDoubleFunctor_map_f1_zero (C := B) (Arrow.homMk
        (f := T.mapArrow.obj (Arrow.mk ((MonoidalClosed.pre a.hom).app U₀)))
        (g := Arrow.mk ((MonoidalClosed.pre (T.map a.hom)).app U₁))
        (μ a.right) (μ a.left) (hμ a.hom))
  let eA := HomologicalComplex.doubleXIso₀ (c := ComplexShape.up ℤ)
    (i₀ := -1) (i₁ := 0) a.hom (by decide)
  let eB := HomologicalComplex.doubleXIso₀ (c := ComplexShape.up ℤ)
    (i₀ := -1) (i₁ := 0) (T.map a.hom) (by decide)
  let fA := HomologicalComplex.doubleXIso₁ (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
    ((MonoidalClosed.pre a.hom).app U₀) (by decide) (by decide)
  let fB := HomologicalComplex.doubleXIso₁ (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
    (T.map ((MonoidalClosed.pre a.hom).app U₀)) (by decide) (by decide)
  refine assembly_one _ _ _ _ _ _ (T.map r) (T.map ((MonoidalClosed.pre eA.inv).app U₀))
    (T.map fA.inv) (T.map fA.hom) fB.inv fB.hom (μ a.left) _ t s
    ((MonoidalClosed.pre eB.inv).app U₁) (μ _)
    ((MonoidalClosed.pre (T.map eA.inv)).app U₁) ((MonoidalClosed.pre eB.hom).app U₁) _
    ?_ hinv hmap ?_ ?_ hw hu hy ?_ (pre_iso_hom_app_comp_inv_app U₁ eB) (hμ eA.inv)
  · subst hx
    exact (Functor.map_neg T).trans (congrArg (fun q => -q)
      ((T.map_comp _ _).trans (congrArg (fun q => T.map r ≫ q) (T.map_comp _ _))))
  · exact (T.map_comp _ _).symm.trans ((congrArg T.map fA.inv_hom_id).trans (T.map_id _))
  · exact fB.inv_hom_id
  · refine (congrArg (fun q => (MonoidalClosed.pre q).app U₁) hk).trans ?_
    exact (congrArg (fun q => NatTrans.app q U₁)
      (MonoidalClosed.pre_map eB.hom (T.map eA.inv))).trans (NatTrans.comp_app _ _ _)

include hμ in
/-- Let `𝔇₀` and `𝔇₁` be contravariant functors on cochain complexes whose terms in degrees `0`
and `1` map to the internal duals of the terms in degrees `0` and `-1`, and let `w` compare them
along an additive functor `T`. Then the comparison of the dual of a two-term complex with the
two-term complex of the dual arrow is compatible with `T`. -/
theorem dualArrow_pullback_abstract
    (𝔇₀ : (CochainComplex A ℤ)ᵒᵖ ⥤ CochainComplex A ℤ)
    (𝔇₁ : (CochainComplex B ℤ)ᵒᵖ ⥤ CochainComplex B ℤ)
    (ρ₀ : ∀ K : CochainComplex A ℤ, (𝔇₀.obj (op K)).X 0 ⟶ (ihom (K.X 0)).obj U₀)
    (ρ₀' : ∀ K : CochainComplex A ℤ, (𝔇₀.obj (op K)).X 1 ⟶ (ihom (K.X (-1))).obj U₀)
    (ρ₁ : ∀ K : CochainComplex B ℤ, (𝔇₁.obj (op K)).X 0 ⟶ (ihom (K.X 0)).obj U₁)
    (ρ₁' : ∀ K : CochainComplex B ℤ, (𝔇₁.obj (op K)).X 1 ⟶ (ihom (K.X (-1))).obj U₁)
    (hρ : ∀ {K L : CochainComplex B ℤ} (q : K ⟶ L),
      (𝔇₁.map q.op).f 0 ≫ ρ₁ K = ρ₁ L ≫ (MonoidalClosed.pre (q.f 0)).app U₁)
    (hρ' : ∀ {K L : CochainComplex B ℤ} (q : K ⟶ L),
      (𝔇₁.map q.op).f 1 ≫ ρ₁' K = ρ₁' L ≫ (MonoidalClosed.pre (q.f (-1))).app U₁)
    (w : ∀ K : CochainComplex A ℤ,
      (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj (𝔇₀.obj (op K)) ⟶
        𝔇₁.obj (op ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)))
    (hw : ∀ K : CochainComplex A ℤ, (w K).f 0 ≫
      ρ₁ ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) = T.map (ρ₀ K) ≫ μ (K.X 0))
    (hw' : ∀ K : CochainComplex A ℤ, (w K).f 1 ≫
      ρ₁' ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) = T.map (ρ₀' K) ≫ μ (K.X (-1)))
    (ε₀ : 𝔇₀.obj (op ((cochainDoubleFunctor A (-1)).obj a)) ⟶
      (cochainDoubleFunctor A 0).obj (Arrow.mk ((MonoidalClosed.pre a.hom).app U₀)))
    (hx : ε₀.f 0 = ρ₀ _ ≫
        ((MonoidalClosed.internalHom.flip).obj U₀).map (HomologicalComplex.doubleXIso₁
          (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) a.hom (by decide) (by decide)).inv.op ≫
        (HomologicalComplex.doubleXIso₀ (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
          ((MonoidalClosed.pre a.hom).app U₀) (by decide)).inv)
    (hx' : ε₀.f 1 = -(ρ₀' _ ≫
        ((MonoidalClosed.internalHom.flip).obj U₀).map (HomologicalComplex.doubleXIso₀
          (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) a.hom (by decide)).inv.op ≫
        (HomologicalComplex.doubleXIso₁ (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
          ((MonoidalClosed.pre a.hom).app U₀) (by decide) (by decide)).inv))
    (ε₁ : 𝔇₁.obj (op ((cochainDoubleFunctor B (-1)).obj (T.mapArrow.obj a))) ⟶
      (cochainDoubleFunctor B 0).obj
        (Arrow.mk ((MonoidalClosed.pre (T.mapArrow.obj a).hom).app U₁)))
    (hy : ε₁.f 0 = ρ₁ _ ≫
        ((MonoidalClosed.internalHom.flip).obj U₁).map (HomologicalComplex.doubleXIso₁
          (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) (T.mapArrow.obj a).hom
            (by decide) (by decide)).inv.op ≫
        (HomologicalComplex.doubleXIso₀ (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
          ((MonoidalClosed.pre (T.mapArrow.obj a).hom).app U₁) (by decide)).inv)
    (hy' : ε₁.f 1 = -(ρ₁' _ ≫
        ((MonoidalClosed.internalHom.flip).obj U₁).map (HomologicalComplex.doubleXIso₀
          (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) (T.mapArrow.obj a).hom
            (by decide)).inv.op ≫
        (HomologicalComplex.doubleXIso₁ (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
          ((MonoidalClosed.pre (T.mapArrow.obj a).hom).app U₁) (by decide) (by decide)).inv)) :
    (T.mapHomologicalComplex (ComplexShape.up ℤ)).map ε₀ ≫
      (cochainDoubleFunctorMapComplexIso T 0).inv.app
        (Arrow.mk ((MonoidalClosed.pre a.hom).app U₀)) ≫
      (cochainDoubleFunctor B 0).map (Arrow.homMk
        (f := T.mapArrow.obj (Arrow.mk ((MonoidalClosed.pre a.hom).app U₀)))
        (g := Arrow.mk ((MonoidalClosed.pre (T.map a.hom)).app U₁))
        (μ a.right) (μ a.left) (hμ a.hom)) =
    w ((cochainDoubleFunctor A (-1)).obj a) ≫
      𝔇₁.map ((cochainDoubleFunctorMapComplexIso T (-1)).hom.app a).op ≫ ε₁ := by
  refine HomologicalComplex.to_double_hom_ext (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
    (f := (MonoidalClosed.pre (T.map a.hom)).app U₁)
    (hi₀₁ := (rfl : (ComplexShape.up ℤ).Rel 0 1)) ?_ ?_
  · exact dualArrow_pullback_abstract_zero T U₀ U₁ μ hμ a (ε₀.f 0) (ε₁.f 0) ((w _).f 0)
      ((𝔇₁.map ((cochainDoubleFunctorMapComplexIso T (-1)).hom.app a).op).f 0)
      (ρ₀ _) (ρ₁ _) (ρ₁ _) hx hy (hw _) (hρ _)
  · exact dualArrow_pullback_abstract_one T U₀ U₁ μ hμ a (ε₀.f 1) (ε₁.f 1) ((w _).f 1)
      ((𝔇₁.map ((cochainDoubleFunctorMapComplexIso T (-1)).hom.app a).op).f 1)
      (ρ₀' _) (ρ₁' _) (ρ₁' _) hx' hy' (hw' _) (hρ' _)

end

end HodgeAtoms.Stack
