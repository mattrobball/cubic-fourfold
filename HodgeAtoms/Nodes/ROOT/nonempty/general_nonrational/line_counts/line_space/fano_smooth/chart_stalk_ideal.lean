module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.scheme_vanishing_representation
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.FinitePresentation
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Stalk
public import TauCeti.CategoryTheory.Monoidal.Closed.Unit
public import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.Ideal
public import StacksFrontier.AlgebraicGeometry.AmplePowers.ModuleStalk

public section

open CategoryTheory CategoryTheory.MonoidalClosed Opposite AlgebraicGeometry
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry CategoryTheory.MonoidalCategory

namespace HodgeAtoms

noncomputable def unitStalkLinearEquiv {X : Scheme.{0}} (x : X) :
    ↑(X.presheaf.stalk x) ≃ₗ[↑(X.presheaf.stalk x)]
      ↑(TopCat.Presheaf.stalk (SheafOfModules.unit X.ringCatSheaf).val.presheaf x) where
  toFun := by
    intro a
    exact (CategoryTheory.preservesColimitIso
      (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
      ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf)).hom
      (a : ↑((forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat).obj
        (CategoryTheory.Limits.colimit
          ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf))))
  invFun := by
    intro a
    exact (CategoryTheory.preservesColimitIso
      (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
      ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf)).inv
      (a : ↑(CategoryTheory.Limits.colimit
        (((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf) ⋙
          (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat))))
  map_add' := by
    intro a b
    change (CategoryTheory.preservesColimitIso
        (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
        ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf)).hom
        ((show ↑((forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat).obj
          (CategoryTheory.Limits.colimit
            ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf))) from a) +
        (show ↑((forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat).obj
          (CategoryTheory.Limits.colimit
            ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf))) from b)) =
      (CategoryTheory.preservesColimitIso
        (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
        ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf)).hom
        (show ↑((forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat).obj
          (CategoryTheory.Limits.colimit
            ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf))) from a) +
        (CategoryTheory.preservesColimitIso
          (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
          ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf)).hom
        (show ↑((forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat).obj
          (CategoryTheory.Limits.colimit
            ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf))) from b)
    exact map_add _ _ _
  map_smul' := by
    have hgerm : ∀ (U : X.Opens) (hx : x ∈ U) (s : Γ(X, U)),
        (CategoryTheory.preservesColimitIso
          (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
          ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf)).hom
            (X.presheaf.germ U x hx s) =
          TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf U x hx s := by
      intro U hx s
      show (CategoryTheory.preservesColimitIso
          (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
          ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf)).hom
            (CategoryTheory.Limits.colimit.ι
              ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf) (op ⟨U, hx⟩) s) =
          CategoryTheory.Limits.colimit.ι ((TopologicalSpace.OpenNhds.inclusion x).op ⋙
            (SheafOfModules.unit X.ringCatSheaf).val.presheaf) (op ⟨U, hx⟩) s
      show (CategoryTheory.preservesColimitIso
          (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
          ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf)).hom
            (CategoryTheory.Limits.colimit.ι
              ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf) (op ⟨U, hx⟩) s) =
          CategoryTheory.Limits.colimit.ι
            (((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf) ⋙
              (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)) (op ⟨U, hx⟩) s
      exact ConcreteCategory.congr_hom (CategoryTheory.ι_preservesColimitIso_hom
        (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
        ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf) (op ⟨U, hx⟩)) s
    intro r m
    obtain ⟨U, hxU, a, ha⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf r
    obtain ⟨V, hxV, t, ht⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf m
    obtain ⟨Wset, ⟨W, _hWaff, hWeq⟩, hxW, hWV⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open
        (show x ∈ ↑(U ⊓ V) from ⟨hxU, hxV⟩) (U ⊓ V).isOpen
    subst Wset
    have haW : X.presheaf.germ W x hxW
        (X.presheaf.map (homOfLE (show W ≤ U from le_trans hWV inf_le_left)).op a) = r := by
      rw [TopCat.Presheaf.germ_res_apply _ (homOfLE (show W ≤ U from le_trans hWV inf_le_left)) x hxW a, ha]
    have htW : X.presheaf.germ W x hxW
        (X.presheaf.map (homOfLE (show W ≤ V from le_trans hWV inf_le_right)).op t) = m := by
      rw [TopCat.Presheaf.germ_res_apply _ (homOfLE (show W ≤ V from le_trans hWV inf_le_right)) x hxW t, ht]
    have step1 : ((CategoryTheory.preservesColimitIso
          (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
          ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf)).hom (r • m) :
          ↑(TopCat.Presheaf.stalk (SheafOfModules.unit X.ringCatSheaf).val.presheaf x)) =
        TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf W x hxW
          ((X.presheaf.map (homOfLE (show W ≤ U from le_trans hWV inf_le_left)).op a) *
            (X.presheaf.map (homOfLE (show W ≤ V from le_trans hWV inf_le_right)).op t)) := by
      rw [smul_eq_mul, ← haW, ← htW,
        ← map_mul (X.presheaf.germ W x hxW).hom]
      exact hgerm W hxW _
    have step2 : TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf W x hxW
          ((X.presheaf.map (homOfLE (show W ≤ U from le_trans hWV inf_le_left)).op a) *
            (X.presheaf.map (homOfLE (show W ≤ V from le_trans hWV inf_le_right)).op t)) =
        (X.presheaf.germ W x hxW).hom
          (X.presheaf.map (homOfLE (show W ≤ U from le_trans hWV inf_le_left)).op a) •
        TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf W x hxW
          (X.presheaf.map (homOfLE (show W ≤ V from le_trans hWV inf_le_right)).op t) := by
      show TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf W x hxW
          ((X.presheaf.map (homOfLE (show W ≤ U from le_trans hWV inf_le_left)).op a) •
            (X.presheaf.map (homOfLE (show W ≤ V from le_trans hWV inf_le_right)).op t)) = _
      exact Stacks.ModuleStalk.germ_smul _ x W hxW _ _
    have step3 : (X.presheaf.germ W x hxW).hom
          (X.presheaf.map (homOfLE (show W ≤ U from le_trans hWV inf_le_left)).op a) •
        TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf W x hxW
          (X.presheaf.map (homOfLE (show W ≤ V from le_trans hWV inf_le_right)).op t) =
        r • (show ↑(TopCat.Presheaf.stalk (SheafOfModules.unit X.ringCatSheaf).val.presheaf x)
          from (CategoryTheory.preservesColimitIso
            (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
            ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf)).hom m) := by
      rw [← haW, ← htW]
      congr 1
      exact (hgerm W hxW _).symm
    exact step1.trans (step2.trans step3)
  left_inv := by
    intro m
    show (CategoryTheory.preservesColimitIso
        (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
        ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf)).inv
      ((CategoryTheory.preservesColimitIso
        (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
        ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf)).hom
        (show ↑((forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat).obj
          (CategoryTheory.Limits.colimit
            ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf))) from m)) = m
    exact ConcreteCategory.congr_hom (CategoryTheory.Iso.hom_inv_id
      (CategoryTheory.preservesColimitIso
        (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
        ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf)))
      (show ↑((forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat).obj
        (CategoryTheory.Limits.colimit
          ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf))) from m)
  right_inv := by
    intro m
    show (CategoryTheory.preservesColimitIso
        (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
        ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf)).hom
      ((CategoryTheory.preservesColimitIso
        (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
        ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf)).inv
        (show ↑(CategoryTheory.Limits.colimit
          (((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf) ⋙
            (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat))) from m)) = m
    exact ConcreteCategory.congr_hom (CategoryTheory.Iso.inv_hom_id
      (CategoryTheory.preservesColimitIso
        (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
        ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf)))
      (show ↑(CategoryTheory.Limits.colimit
        (((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf) ⋙
          (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat))) from m)

/-- The unit-stalk identification sends ring germs to unit germs. -/
theorem unitStalkLinearEquiv_germ {X : Scheme.{0}} (x : X) (U : X.Opens) (hx : x ∈ U)
    (s : Γ(X, U)) :
    unitStalkLinearEquiv x (X.presheaf.germ U x hx s) =
      TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf U x hx s := by
  show (CategoryTheory.preservesColimitIso
      (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
      ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf)).hom
        (CategoryTheory.Limits.colimit.ι
          ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf) (op ⟨U, hx⟩) s) =
      CategoryTheory.Limits.colimit.ι ((TopologicalSpace.OpenNhds.inclusion x).op ⋙
        (SheafOfModules.unit X.ringCatSheaf).val.presheaf) (op ⟨U, hx⟩) s
  show (CategoryTheory.preservesColimitIso
      (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
      ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf)).hom
        (CategoryTheory.Limits.colimit.ι
          ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf) (op ⟨U, hx⟩) s) =
      CategoryTheory.Limits.colimit.ι
        (((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf) ⋙
          (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)) (op ⟨U, hx⟩) s
  exact ConcreteCategory.congr_hom (CategoryTheory.ι_preservesColimitIso_hom
    (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
    ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf) (op ⟨U, hx⟩)) s

/-- The stalk at `x` of the image ideal of the dual evaluation of a section `σ` of a
finite locally free sheaf is generated by the coordinates of the germ of `σ` in any
basis of the stalk. -/
theorem stalkIdeal_imageIdealSheaf_eq_span_repr {X : Scheme.{0}} (E : X.Modules)
    (hE : Scheme.Modules.isFiniteLocallyFree X E)
    (σ : SheafOfModules.unit X.ringCatSheaf ⟶ E) (x : X)
    {ι : Type} [Fintype ι]
    (b : Module.Basis ι (X.presheaf.stalk x) (E.presheaf.stalk x)) :
    letI := TauCeti.SheafOfModules.monoidalCategory X.sheaf
    letI := TauCeti.SheafOfModules.monoidalClosed X.sheaf
    letI : (SheafOfModules.dual E).IsQuasicoherent :=
      ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent X).obj
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual ⟨E, hE⟩)).property
    let Φ : SheafOfModules.dual E ⟶ SheafOfModules.unit X.ringCatSheaf :=
      (pre (C := X.Modules) (B := 𝟙_ X.Modules) σ).app (𝟙_ X.Modules) ≫
        (MonoidalClosed.unitIsoSelf
          (X := SheafOfModules.unit X.ringCatSheaf)).hom
    (Scheme.Modules.Hom.imageIdealSheaf Φ).stalkIdeal x =
      Ideal.span (Set.range fun i => b.repr
        (E.presheaf.germ ⊤ x (by simp)
          ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) σ)) i) := by
  letI := TauCeti.SheafOfModules.monoidalCategory X.sheaf
  letI := TauCeti.SheafOfModules.monoidalClosed X.sheaf
  letI : (SheafOfModules.dual E).IsQuasicoherent :=
    ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.toQuasicoherent X).obj
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual ⟨E, hE⟩)).property
  haveI : E.IsFinitePresentation := hE.2
  let Φ : SheafOfModules.dual E ⟶ SheafOfModules.unit X.ringCatSheaf :=
    (pre (C := X.Modules) (B := 𝟙_ X.Modules) σ).app (𝟙_ X.Modules) ≫
      (MonoidalClosed.unitIsoSelf
        (X := SheafOfModules.unit X.ringCatSheaf)).hom
  show (Scheme.Modules.Hom.imageIdealSheaf Φ).stalkIdeal x =
    Ideal.span (Set.range fun i => b.repr
      (E.presheaf.germ ⊤ x (by simp)
        ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) σ)) i)
  -- The affine ideals of the image ideal sheaf are spanned by the values of `Φ`.
  have hI : ∀ U : X.affineOpens, (Scheme.Modules.Hom.imageIdealSheaf Φ).ideal U =
      Ideal.span (α := Γ(X, U.val)) (Set.range (Φ.val.app (op U.val))) := by
    intro U
    have himage := Scheme.Modules.Hom.imageIdealSheaf_ideal (φ := Φ) U
    rw [himage]
    apply le_antisymm
    · intro a ha
      obtain ⟨t, rfl⟩ := (Scheme.Modules.Hom.mem_imageIdeal Φ).mp ha
      exact Ideal.subset_span ⟨t, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨t, rfl⟩
      exact (Scheme.Modules.Hom.mem_imageIdeal Φ).mpr ⟨t, rfl⟩
  -- The germ of `Φ` applied to a germ of a dual section is evaluation at the germ of `σ`.
  have hA : ∀ (U : X.Opens) (hx : x ∈ U) (ψ : Γ(SheafOfModules.dual E, U)),
      TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf U x hx
        (Φ.val.app (op U) ψ) =
        E.ihomStalkEquiv (SheafOfModules.unit X.ringCatSheaf) x
          (TopCat.Presheaf.germ ((CategoryTheory.ihom E).obj
            (SheafOfModules.unit X.ringCatSheaf)).val.presheaf U x hx ψ)
          (E.presheaf.germ ⊤ x (by simp)
            ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) σ)) := by
    intro U hx ψ
    have hΦψ : Φ.val.app (op U) ψ =
        ((E.ihomObjEquiv (SheafOfModules.unit X.ringCatSheaf) U ψ).val.app
          (op (Over.mk (𝟙 U)))) (σ.val.app (op U) (1 : Γ(X, U))) := by
      dsimp only
      show (((pre (C := X.Modules) (B := 𝟙_ X.Modules) σ).app (𝟙_ X.Modules) ≫
          (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit X.ringCatSheaf)).hom).val.app
            (op U)) ψ = _
      set θ : Γ((CategoryTheory.ihom (SheafOfModules.unit X.ringCatSheaf)).obj
          (𝟙_ X.Modules), U) :=
        ((pre (C := X.Modules) (B := 𝟙_ X.Modules) σ).app (𝟙_ X.Modules)).val.app (op U) ψ with hθdef
      have hlamInv : (λ_ ((CategoryTheory.ihom (SheafOfModules.unit X.ringCatSheaf)).obj
            (𝟙_ X.Modules))).inv.val.app (op U) θ =
          Scheme.Modules.tmulRight (𝟙_ X.Modules) θ (1 : Γ(X, U)) := by
        haveI : IsIso (Scheme.Modules.Hom.app (λ_ ((CategoryTheory.ihom
            (SheafOfModules.unit X.ringCatSheaf)).obj (𝟙_ X.Modules))).hom U) :=
          Scheme.Modules.Hom.isIso_iff_isIso_app.1 (λ_ _).isIso_hom U
        apply (ConcreteCategory.bijective_of_isIso (Scheme.Modules.Hom.app
          (λ_ ((CategoryTheory.ihom (SheafOfModules.unit X.ringCatSheaf)).obj
            (𝟙_ X.Modules))).hom U)).injective
        change Scheme.Modules.Hom.app (λ_ ((CategoryTheory.ihom (SheafOfModules.unit X.ringCatSheaf)).obj
            (𝟙_ X.Modules))).hom U (Scheme.Modules.Hom.app (λ_ ((CategoryTheory.ihom
            (SheafOfModules.unit X.ringCatSheaf)).obj (𝟙_ X.Modules))).inv U θ) = _
        have hcomp : Scheme.Modules.Hom.app (λ_ ((CategoryTheory.ihom
              (SheafOfModules.unit X.ringCatSheaf)).obj (𝟙_ X.Modules))).hom U
            (Scheme.Modules.Hom.app (λ_ ((CategoryTheory.ihom
              (SheafOfModules.unit X.ringCatSheaf)).obj (𝟙_ X.Modules))).inv U θ) = θ := by
          have e1 := ConcreteCategory.congr_hom
            (Scheme.Modules.Hom.comp_app (λ_ ((CategoryTheory.ihom
              (SheafOfModules.unit X.ringCatSheaf)).obj (𝟙_ X.Modules))).inv
              (λ_ ((CategoryTheory.ihom (SheafOfModules.unit X.ringCatSheaf)).obj
                (𝟙_ X.Modules))).hom) θ
          simp only [ConcreteCategory.comp_apply] at e1
          have e2 : Scheme.Modules.Hom.app ((λ_ ((CategoryTheory.ihom
                (SheafOfModules.unit X.ringCatSheaf)).obj (𝟙_ X.Modules))).inv ≫
              (λ_ ((CategoryTheory.ihom (SheafOfModules.unit X.ringCatSheaf)).obj
                (𝟙_ X.Modules))).hom) U θ = θ := by
            have e3 : (λ_ ((CategoryTheory.ihom (SheafOfModules.unit X.ringCatSheaf)).obj
                  (𝟙_ X.Modules))).inv ≫ (λ_ ((CategoryTheory.ihom
                  (SheafOfModules.unit X.ringCatSheaf)).obj (𝟙_ X.Modules))).hom = 𝟙 _ :=
                Iso.inv_hom_id _
            have e4 := ConcreteCategory.congr_hom
              (congrArg (fun f => Scheme.Modules.Hom.app f U) e3) θ
            have e5 : Scheme.Modules.Hom.app (𝟙 _) U θ = θ := rfl
            exact e4.trans e5
          exact e1.symm.trans e2
        rw [hcomp]
        have h2 := Scheme.Modules.leftUnitor_hom_app_tmulRight (1 : Γ(X, U)) θ
        rw [one_smul] at h2
        exact h2.symm
      have hlamInv' : (λ_ ((CategoryTheory.ihom (𝟙_ X.Modules)).obj
            (SheafOfModules.unit X.ringCatSheaf))).inv.val.app (op U) θ =
          Scheme.Modules.tmulRight (𝟙_ X.Modules) θ (1 : Γ(X, U)) := hlamInv
      have hμ : Scheme.Modules.tmulRight (𝟙_ X.Modules) θ (1 : Γ(X, U)) =
          ((Functor.LaxMonoidal.μ (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))
            (𝟙_ X.Modules) ((CategoryTheory.ihom (SheafOfModules.unit X.ringCatSheaf)).obj
              (𝟙_ X.Modules))).app (op U)
            ((1 : Γ(X, U)) ⊗ₜ[X.sheaf.obj.obj (op U)] θ) :
            Γ((𝟙_ X.Modules) ⊗ ((CategoryTheory.ihom (SheafOfModules.unit X.ringCatSheaf)).obj
              (𝟙_ X.Modules)), U)) := by
        have hiso : IsIso (C := X.Modules)
            ((𝟙_ X.Modules).tensorUnderlyingIso
              ((CategoryTheory.ihom (SheafOfModules.unit X.ringCatSheaf)).obj
                (𝟙_ X.Modules))).hom :=
          ((𝟙_ X.Modules).tensorUnderlyingIso _).isIso_hom
        have happ : IsIso (Scheme.Modules.Hom.app
            ((𝟙_ X.Modules).tensorUnderlyingIso
              ((CategoryTheory.ihom (SheafOfModules.unit X.ringCatSheaf)).obj
                (𝟙_ X.Modules))).hom U) :=
          Scheme.Modules.Hom.isIso_iff_isIso_app.1 hiso U
        refine (ConcreteCategory.bijective_of_isIso (Scheme.Modules.Hom.app
          ((𝟙_ X.Modules).tensorUnderlyingIso
            ((CategoryTheory.ihom (SheafOfModules.unit X.ringCatSheaf)).obj
              (𝟙_ X.Modules))).hom U)).injective ?_
        refine (Scheme.Modules.tensorUnderlyingIso_hom_app_tmulRight (𝟙_ X.Modules) θ
          (1 : Γ(X, U))).trans ?_
        have h := TauCeti.SheafOfModules.forget_μ_comp_tensorUnderlyingIso_hom X.sheaf
          (𝟙_ X.Modules) ((CategoryTheory.ihom (SheafOfModules.unit X.ringCatSheaf)).obj
            (𝟙_ X.Modules))
        have hu := TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app X.sheaf
          ((𝟙_ X.Modules).val ⊗ ((CategoryTheory.ihom
            (SheafOfModules.unit X.ringCatSheaf)).obj (𝟙_ X.Modules)).val)
        exact (congrArg (fun φ ↦ (φ.app (op U)).hom ((1 : Γ(X, U)) ⊗ₜ[X.sheaf.obj.obj (op U)] θ))
          (h.trans hu)).symm
      have hev : ((CategoryTheory.ihom.ev (𝟙_ X.Modules)).app
            (SheafOfModules.unit X.ringCatSheaf)).val.app (op U)
          ((Functor.LaxMonoidal.μ (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))
            (SheafOfModules.unit X.ringCatSheaf) ((CategoryTheory.ihom
              (SheafOfModules.unit X.ringCatSheaf)).obj
              (SheafOfModules.unit X.ringCatSheaf))).app (op U)
            ((1 : Γ(X, U)) ⊗ₜ[X.sheaf.obj.obj (op U)] θ)) =
          ((SheafOfModules.unit X.ringCatSheaf).ihomObjEquiv
            (SheafOfModules.unit X.ringCatSheaf) U θ).val.app (op (Over.mk (𝟙 U))) (1 : Γ(X, U)) :=
        SheafOfModules.ihom_ev_app_tmul (M := SheafOfModules.unit X.ringCatSheaf)
          (N := SheafOfModules.unit X.ringCatSheaf) U (1 : Γ(X, U)) θ
      have hpre : (SheafOfModules.unit X.ringCatSheaf).ihomObjEquiv (𝟙_ X.Modules) U θ =
          σ.over U ≫ E.ihomObjEquiv (𝟙_ X.Modules) U ψ := by
        rw [hθdef]
        apply SheafOfModules.ihomObjEquiv_pre_app_app
      have hpreunit : (SheafOfModules.unit X.ringCatSheaf).ihomObjEquiv
            (SheafOfModules.unit X.ringCatSheaf) U θ =
          σ.over U ≫ E.ihomObjEquiv (SheafOfModules.unit X.ringCatSheaf) U ψ := hpre
      have hover : (σ.over U).val.app (op (Over.mk (𝟙 U))) (1 : Γ(X, U)) =
          σ.val.app (op U) (1 : Γ(X, U)) := by
        rfl
      rw [MonoidalClosed.unitIsoSelf_hom]
      change Scheme.Modules.Hom.app ((pre (C := X.Modules) (B := 𝟙_ X.Modules) σ).app
          (𝟙_ X.Modules) ≫
        (λ_ ((CategoryTheory.ihom (𝟙_ X.Modules)).obj
          (SheafOfModules.unit X.ringCatSheaf))).inv ≫
        (CategoryTheory.ihom.ev (𝟙_ X.Modules)).app
          (SheafOfModules.unit X.ringCatSheaf)) U ψ = _
      simp only [Scheme.Modules.Hom.comp_app]
      show ((CategoryTheory.ihom.ev (𝟙_ X.Modules)).app
          (SheafOfModules.unit X.ringCatSheaf)).val.app (op U)
        ((λ_ ((CategoryTheory.ihom (𝟙_ X.Modules)).obj
          (SheafOfModules.unit X.ringCatSheaf))).inv.val.app (op U) θ) = _
      rw [hlamInv', hμ]
      refine hev.trans ?_
      rw [hpreunit]
      exact congrArg ((E.ihomObjEquiv (SheafOfModules.unit X.ringCatSheaf) U ψ).val.app
        (op (Over.mk (𝟙 U)))) hover
    have hgermσ : E.presheaf.germ U x hx (σ.val.app (op U) (1 : Γ(X, U))) =
        E.presheaf.germ ⊤ x (by simp)
          ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) σ) := by
      rw [Scheme.Modules.unitHomEquivTop_apply]
      have hnat : σ.val.app (op U) (1 : Γ(X, U)) =
          E.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (σ.val.app (op ⊤) (1 : Γ(X, ⊤))) := by
        have hσ := congrArg (fun f : SheafOfModules.unit X.ringCatSheaf ⟶ E =>
          f.val.app (op U) (1 : Γ(X, U)))
          (Equiv.symm_apply_apply (Scheme.Modules.unitHomEquivTop E) σ)
        have h2 : ((Scheme.Modules.unitHomEquivTop E).symm
            (σ.val.app (op ⊤) (1 : Γ(X, ⊤)))).val.app (op U) (1 : Γ(X, U)) =
            (1 : Γ(X, U)) • E.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
              (σ.val.app (op ⊤) (1 : Γ(X, ⊤))) :=
          Scheme.Modules.unitHomEquivTop_symm_val_app E _ U _
        rw [Scheme.Modules.unitHomEquivTop_apply] at hσ
        simp only [one_smul] at h2
        exact hσ.symm.trans h2
      rw [hnat]
      exact TopCat.Presheaf.germ_res_apply _ (homOfLE le_top) x hx _
    rw [show E.ihomStalkEquiv (SheafOfModules.unit X.ringCatSheaf) x
        (TopCat.Presheaf.germ ((CategoryTheory.ihom E).obj
          (SheafOfModules.unit X.ringCatSheaf)).val.presheaf U x hx ψ) =
      E.ihomStalkComparison (SheafOfModules.unit X.ringCatSheaf) x
        (TopCat.Presheaf.germ ((CategoryTheory.ihom E).obj
          (SheafOfModules.unit X.ringCatSheaf)).val.presheaf U x hx ψ) from
      SheafOfModules.ihomStalkEquiv_apply (M := E)
        (N := SheafOfModules.unit X.ringCatSheaf) x _,
      hΦψ, ← hgermσ]
    exact (SheafOfModules.ihomStalkComparison_germ_apply E
      (SheafOfModules.unit X.ringCatSheaf) x U hx ψ U (𝟙 U) hx
      (σ.val.app (op U) (1 : Γ(X, U)))).symm
  -- The stalk ideal is spanned by all evaluations at the germ.
  have hstalk : (Scheme.Modules.Hom.imageIdealSheaf Φ).stalkIdeal x =
      Ideal.span {a : X.presheaf.stalk x |
        ∃ φ : (E.presheaf.stalk x) →ₗ[X.presheaf.stalk x] (X.presheaf.stalk x),
          a = φ (E.presheaf.germ ⊤ x (by simp)
            ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) σ))} := by
    apply le_antisymm
    · obtain ⟨U0set, ⟨U0, hU0aff, hU0eq⟩, hxU0, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open
          (show x ∈ ↑(⊤ : X.Opens) from Set.mem_univ x) isOpen_univ
      subst U0set
      let U0aff : X.affineOpens := ⟨U0, hU0aff⟩
      rw [Scheme.IdealSheafData.stalkIdeal_eq_map
        (Scheme.Modules.Hom.imageIdealSheaf Φ) ⟨U0, hU0aff⟩ x hxU0,
        hI ⟨U0, hU0aff⟩, Ideal.map_span,
        Ideal.span_le]
      rintro _ ⟨_, ⟨ψ, rfl⟩, rfl⟩
      refine Ideal.subset_span ⟨(unitStalkLinearEquiv x).symm.toLinearMap.comp
        (E.ihomStalkEquiv (SheafOfModules.unit X.ringCatSheaf) x
          (TopCat.Presheaf.germ ((CategoryTheory.ihom E).obj
            (SheafOfModules.unit X.ringCatSheaf)).val.presheaf U0aff.val x hxU0 ψ)), ?_⟩
      exact ((unitStalkLinearEquiv x).symm_apply_eq.mpr
          (unitStalkLinearEquiv_germ x U0aff.val hxU0 _).symm).symm.trans
        (congrArg (unitStalkLinearEquiv x).symm (hA U0aff.val hxU0 ψ))
    · rw [Ideal.span_le]
      rintro a ⟨φ, rfl⟩
      obtain ⟨lam, hlam⟩ : ∃ lam : ↑(TopCat.Presheaf.stalk ((CategoryTheory.ihom E).obj
          (SheafOfModules.unit X.ringCatSheaf)).val.presheaf x),
          E.ihomStalkEquiv (SheafOfModules.unit X.ringCatSheaf) x lam =
            (unitStalkLinearEquiv x).toLinearMap.comp φ :=
        ⟨(E.ihomStalkEquiv _ x).symm ((unitStalkLinearEquiv x).toLinearMap.comp φ), by exact LinearEquiv.apply_symm_apply _ _⟩
      obtain ⟨U, hxU, ψ, hψ⟩ := TopCat.Presheaf.exists_germ_eq
        ((CategoryTheory.ihom E).obj
          (SheafOfModules.unit X.ringCatSheaf)).val.presheaf lam
      obtain ⟨Vset, ⟨V, hVaff, hWeq⟩, hxV, hVsub⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
      subst Vset
      have hgermψ : TopCat.Presheaf.germ ((CategoryTheory.ihom E).obj
            (SheafOfModules.unit X.ringCatSheaf)).val.presheaf V x hxV
          ((((CategoryTheory.ihom E).obj (SheafOfModules.unit X.ringCatSheaf)).val.presheaf.map
            (homOfLE (show V ≤ U from hVsub)).op) ψ) = lam := by
        rw [TopCat.Presheaf.germ_res_apply _ (homOfLE (show V ≤ U from hVsub)) x hxV ψ]
        exact hψ
      have hmem : (X.presheaf.germ V x hxV)
          (Φ.val.app (op V) ((((CategoryTheory.ihom E).obj (SheafOfModules.unit X.ringCatSheaf)).val.presheaf.map
            (homOfLE (show V ≤ U from hVsub)).op) ψ)) ∈
            (Scheme.Modules.Hom.imageIdealSheaf Φ).stalkIdeal x := by
        rw [Scheme.IdealSheafData.stalkIdeal_eq_map (Scheme.Modules.Hom.imageIdealSheaf Φ) ⟨V, hVaff⟩ x hxV, hI ⟨V, hVaff⟩]
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl⟩)
      have hφ : φ (E.presheaf.germ ⊤ x (by simp)
            ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop E) σ)) =
          (X.presheaf.germ V x hxV)
            (Φ.val.app (op V) ((((CategoryTheory.ihom E).obj
              (SheafOfModules.unit X.ringCatSheaf)).val.presheaf.map
              (homOfLE (show V ≤ U from hVsub)).op) ψ)) := by
        have h1 : (X.presheaf.germ V x hxV)
              (Φ.val.app (op V) ((((CategoryTheory.ihom E).obj
                (SheafOfModules.unit X.ringCatSheaf)).val.presheaf.map
                (homOfLE (show V ≤ U from hVsub)).op) ψ)) =
            (unitStalkLinearEquiv x).symm
              (TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf V x hxV
                (Φ.val.app (op V) ((((CategoryTheory.ihom E).obj
                  (SheafOfModules.unit X.ringCatSheaf)).val.presheaf.map
                  (homOfLE (show V ≤ U from hVsub)).op) ψ))) := by
          exact ((unitStalkLinearEquiv x).symm_apply_eq.mpr
            (unitStalkLinearEquiv_germ x V hxV _).symm).symm
        rw [h1, hA V hxV ((((CategoryTheory.ihom E).obj
            (SheafOfModules.unit X.ringCatSheaf)).val.presheaf.map
            (homOfLE (show V ≤ U from hVsub)).op) ψ), hgermψ, hlam]
        exact (LinearEquiv.symm_apply_apply _ _).symm
      rw [hφ]
      exact hmem
  rw [hstalk]
  exact Stacks.Chow.SectionZeroScheme.span_eval_eq_span_coord
    (fun i => b.coord i) b (fun m => (b.sum_repr m).symm) _

end HodgeAtoms
