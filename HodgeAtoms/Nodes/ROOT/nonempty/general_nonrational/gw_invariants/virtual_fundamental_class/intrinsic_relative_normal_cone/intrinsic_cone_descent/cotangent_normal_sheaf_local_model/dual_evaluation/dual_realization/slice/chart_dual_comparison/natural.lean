module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_dual_comparison.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_terms_etale

/-!
# Naturality of the comparison of a restricted pulled back dual with the dual of the pullback
-/

public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- Four commuting squares in a row commute. -/
private theorem four_squares {B : Type*} [Category* B] {x₀ x₁ y₀ y₁ z₀ z₁ s₀ s₁ t₀ t₁ : B} {f : x₀ ⟶ x₁}
    {a₁ : x₁ ⟶ y₁} {a₀ : x₀ ⟶ y₀} {g : y₀ ⟶ y₁} {b₁ : y₁ ⟶ z₁} {b₀ : y₀ ⟶ z₀} {h : z₀ ⟶ z₁} {c₁ : z₁ ⟶ s₁}
    {c₀ : z₀ ⟶ s₀} {k : s₀ ⟶ s₁} {d₁ : s₁ ⟶ t₁} {d₀ : s₀ ⟶ t₀} {r : t₀ ⟶ t₁} (h₁ : f ≫ a₁ = a₀ ≫ g)
    (h₂ : g ≫ b₁ = b₀ ≫ h) (h₃ : h ≫ c₁ = c₀ ≫ k) (h₄ : k ≫ d₁ = d₀ ≫ r) :
    f ≫ a₁ ≫ b₁ ≫ c₁ ≫ d₁ = (a₀ ≫ b₀ ≫ c₀ ≫ d₀) ≫ r := by
  rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc g, h₂, Category.assoc, ← Category.assoc h, h₃,
    Category.assoc, h₄]
  simp only [Category.assoc]

/-- The image under a functor of two commuting squares in a row. -/
private theorem map_two_squares {A B : Type*} [Category* A] [Category* B] (H : A ⥤ B) {x₀ x₁ y₀ y₁ z₀ z₁ : A}
    {f : x₀ ⟶ x₁} {a₁ : x₁ ⟶ y₁} {a₀ : x₀ ⟶ y₀} {g : y₀ ⟶ y₁} {b₁ : y₁ ⟶ z₁} {b₀ : y₀ ⟶ z₀} {h : z₀ ⟶ z₁}
    (h₁ : a₀ ≫ g = f ≫ a₁) (h₂ : g ≫ b₁ = b₀ ≫ h) :
    H.map f ≫ H.map (a₁ ≫ b₁) = H.map (a₀ ≫ b₀) ≫ H.map h := by
  rw [← H.map_comp, ← H.map_comp, ← Category.assoc, ← h₁, Category.assoc, h₂, Category.assoc]

/-- The square of duals of a commuting square. -/
private theorem dual_square {A : Type*} [Category* A] [MonoidalCategory A] [MonoidalClosed A] {x₀ x₁ y₀ y₁ : A}
    {f : x₁ ⟶ x₀} {g : y₁ ⟶ y₀} {r₁ : y₁ ⟶ x₁} {r₀ : y₀ ⟶ x₀} (h : r₁ ≫ f = g ≫ r₀) :
    (pre f).app (𝟙_ A) ≫ (MonoidalClosed.internalHom.flip.obj (𝟙_ A)).map r₁.op =
      (MonoidalClosed.internalHom.flip.obj (𝟙_ A)).map r₀.op ≫ (pre g).app (𝟙_ A) :=
  ((MonoidalClosed.internalHom.flip.obj (𝟙_ A)).map_comp f.op r₁.op).symm.trans
    ((congrArg (fun k => (MonoidalClosed.internalHom.flip.obj (𝟙_ A)).map (Quiver.Hom.op k)) h).trans
      ((MonoidalClosed.internalHom.flip.obj (𝟙_ A)).map_comp r₀.op g.op))

section General

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
    [MonoidalCategory A] [MonoidalClosed A] [MonoidalCategory A'] [MonoidalClosed A'] [MonoidalCategory B']
    [MonoidalClosed B'] (F : A ⥤ B) (O L : B ⥤ B') (Oe G : A ⥤ A') (H : A' ⥤ B') [G.Monoidal] [H.Monoidal]
    (a : O ≅ L) (σ : F ⋙ L ≅ G ⋙ H) (ρ : Oe ≅ G)

/-- A composite of two transformations and two comparisons of duals is natural in the module. -/
private theorem dual_square_natural {N₁ N₀ : A} (δ : N₁ ⟶ N₀) :
    O.map (F.map ((pre δ).app (𝟙_ A))) ≫ a.hom.app _ ≫ σ.hom.app _ ≫
        H.map (monoidalInternalDualComparison G N₁ ≫
          (MonoidalClosed.internalHom.flip.obj (𝟙_ A')).map (ρ.hom.app N₁).op) ≫
        monoidalInternalDualComparison H (Oe.obj N₁) =
      (a.hom.app _ ≫ σ.hom.app _ ≫ H.map (monoidalInternalDualComparison G N₀ ≫
          (MonoidalClosed.internalHom.flip.obj (𝟙_ A')).map (ρ.hom.app N₀).op) ≫
        monoidalInternalDualComparison H (Oe.obj N₀)) ≫ (pre (H.map (Oe.map δ))).app (𝟙_ B') :=
  four_squares (a.hom.naturality _) (σ.hom.naturality _)
    (map_two_squares H (monoidalInternalDualComparison_naturality G δ) (dual_square (ρ.hom.naturality δ).symm))
    (monoidalInternalDualComparison_naturality H (Oe.map δ)).symm

/-- A composite of isomorphisms with the comparisons of duals is an isomorphism. -/
private theorem dual_square_isIso (N : A) (hc : IsIso (monoidalInternalDualComparison G N))
    (hc' : IsIso (monoidalInternalDualComparison H (Oe.obj N))) :
    IsIso (a.hom.app _ ≫ σ.hom.app _ ≫ H.map (monoidalInternalDualComparison G N ≫
          (MonoidalClosed.internalHom.flip.obj (𝟙_ A')).map (ρ.hom.app N).op) ≫
        monoidalInternalDualComparison H (Oe.obj N)) :=
  have h₁ : IsIso ((MonoidalClosed.internalHom.flip.obj (𝟙_ A')).map (ρ.hom.app N).op) := inferInstance
  have h₂ : IsIso (monoidalInternalDualComparison G N ≫
      (MonoidalClosed.internalHom.flip.obj (𝟙_ A')).map (ρ.hom.app N).op) := IsIso.comp_isIso' hc h₁
  IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' inferInstance
    (IsIso.comp_isIso' (Functor.map_isIso H _) hc'))

end General

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (U : C) (V : D)
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
  (v : RingedToposMorphism R T) (rEt : RingedToposMorphism R (R.over U))
  (rFl : RingedToposMorphism T (T.over V)) (vSlice : RingedToposMorphism (R.over U) (T.over V))
  (square : RingedToposMorphism.Iso (rEt.comp vSlice) (v.comp rFl))
  (restrictionEt : modulePullback R (R.over U) rEt ≅ SheafOfModules.overFunctor (ringCatSheaf R) U)
  (restrictionFl : modulePullback T (T.over V) rFl ≅ SheafOfModules.overFunctor (ringCatSheaf T) V)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of duals on a chart is natural: for a map `δ` of modules, the restriction of the pullback of the
dual of `δ`, followed by the comparison, is the comparison followed by the dual of the pullback of the
restriction of `δ`. -/
theorem chartDualComparison_naturality {N₁ N₀ : SheafOfModules.{w} (ringCatSheaf R)} (δ : N₁ ⟶ N₀) :
    (SheafOfModules.overFunctor (ringCatSheaf T) V).map ((modulePullback R T v).map
          ((pre δ).app (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))))) ≫
        chartDualComparison U V R T v rEt rFl vSlice square restrictionEt restrictionFl N₁ =
      chartDualComparison U V R T v rEt rFl vSlice square restrictionEt restrictionFl N₀ ≫
        (pre ((modulePullback (R.over U) (T.over V) vSlice).map
          ((SheafOfModules.overFunctor (ringCatSheaf R) U).map δ))).app
            (𝟙_ (SheafOfModules.{w} (ringCatSheaf (T.over V)))) := by
  let _ : (modulePullback R (R.over U) rEt).Monoidal := modulePullbackMonoidal R (R.over U) rEt
  let _ : (modulePullback (R.over U) (T.over V) vSlice).Monoidal :=
    modulePullbackMonoidal (R.over U) (T.over V) vSlice
  rw [chartDualComparison_eq, chartDualComparison_eq]
  exact dual_square_natural (A := SheafOfModules.{w} (ringCatSheaf R)) (B := SheafOfModules.{w} (ringCatSheaf T))
    (A' := SheafOfModules.{w} (ringCatSheaf (R.over U))) (B' := SheafOfModules.{w} (ringCatSheaf (T.over V)))
    (modulePullback R T v) (SheafOfModules.overFunctor (ringCatSheaf T) V) (modulePullback T (T.over V) rFl)
    (SheafOfModules.overFunctor (ringCatSheaf R) U) (modulePullback R (R.over U) rEt)
    (modulePullback (R.over U) (T.over V) vSlice) restrictionFl.symm
    ((modulePullbackCompIso v rFl).symm ≪≫
        (modulePullbackTwoIso.{w} (R := R) (S := T.over V) (f := rEt.comp vSlice)
          (f' := v.comp rFl) square).symm ≪≫ modulePullbackCompIso rEt vSlice) restrictionEt.symm δ

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of duals on a chart is an isomorphism for a module when the two comparisons of the pullback of
the dual with the dual of the pullback, along the projection from the slice and along the slice morphism, are. -/
theorem chartDualComparison_isIso_of (N : SheafOfModules.{w} (ringCatSheaf R))
    (h : letI : (modulePullback R (R.over U) rEt).Monoidal := modulePullbackMonoidal R (R.over U) rEt
      IsIso (monoidalInternalDualComparison (modulePullback R (R.over U) rEt) N))
    (h' : letI : (modulePullback (R.over U) (T.over V) vSlice).Monoidal :=
        modulePullbackMonoidal (R.over U) (T.over V) vSlice
      IsIso (monoidalInternalDualComparison (modulePullback (R.over U) (T.over V) vSlice)
        ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj N))) :
    IsIso (chartDualComparison U V R T v rEt rFl vSlice square restrictionEt restrictionFl N) := by
  let _ : (modulePullback R (R.over U) rEt).Monoidal := modulePullbackMonoidal R (R.over U) rEt
  let _ : (modulePullback (R.over U) (T.over V) vSlice).Monoidal :=
    modulePullbackMonoidal (R.over U) (T.over V) vSlice
  rw [chartDualComparison_eq]
  exact dual_square_isIso (A := SheafOfModules.{w} (ringCatSheaf R)) (B := SheafOfModules.{w} (ringCatSheaf T))
    (A' := SheafOfModules.{w} (ringCatSheaf (R.over U))) (B' := SheafOfModules.{w} (ringCatSheaf (T.over V)))
    (modulePullback R T v) (SheafOfModules.overFunctor (ringCatSheaf T) V) (modulePullback T (T.over V) rFl)
    (SheafOfModules.overFunctor (ringCatSheaf R) U) (modulePullback R (R.over U) rEt)
    (modulePullback (R.over U) (T.over V) vSlice) restrictionFl.symm
    ((modulePullbackCompIso v rFl).symm ≪≫
        (modulePullbackTwoIso.{w} (R := R) (S := T.over V) (f := rEt.comp vSlice)
          (f' := v.comp rFl) square).symm ≪≫ modulePullbackCompIso rEt vSlice) restrictionEt.symm N h h'

end HodgeAtoms.Stack
