module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_delta_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_chart_coefficient_base_change.api
public import TauCeti.Algebra.Category.Grp.ForgetCorepresentable

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.PseudoTorsor

universe w' w v u

/-- In degree zero, the value in global sections of a cohomology class `D` on an object `U` is
the underlying map of `D` evaluated on the image of `1` under the constant-presheaf
sheafification unit at `U`. -/
theorem ΓRes_hZeroEquivGamma
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{max u v w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{max u v w})]
    (F : Sheaf J AddCommGrpCat.{max u v w}) (D : Sheaf.H F 0) (U : Cᵒᵖ) :
    F.ΓRes U (hZeroEquivGamma F D) =
      (Abelian.Ext.addEquiv₀ D).hom.app U
        ((toSheafify J ((Functor.const Cᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{max u v w} ℤ)))).app U ⟨1⟩) := by
  classical
  let A := AddCommGrpCat.{max u v w}
  let G : A := AddCommGrpCat.of (ULift.{max u v w} ℤ)
  let P : Cᵒᵖ ⥤ A := (Functor.const Cᵒᵖ).obj G
  let Z : Sheaf J A := (constantSheaf J A).obj G
  let χ : Z ⟶ F := Abelian.Ext.addEquiv₀ D
  let s : G ⟶ (Sheaf.Γ J A).obj F :=
    (constantSheafΓAdj J A).homAddEquiv G F χ
  let g : P ⟶ F.obj := (sheafificationAdjunction J A).homEquiv P F χ
  have hg : g = toSheafify J P ≫ χ.hom := by
    simpa [g, χ, Z, P, G, A] using
      (sheafificationAdjunction J A).homEquiv_apply P F χ
  have hΓ : Sheaf.ΓHomEquiv (X := G) (F := F) g = s := by
    unfold Sheaf.ΓHomEquiv
    dsimp only [g, χ, s, P]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (Adjunction.homAddEquiv_apply (constantSheafΓAdj J A) G F χ).symm
  have hg_symm : g = (Sheaf.ΓHomEquiv (X := G) (F := F)).symm s := by
    rw [← hΓ, Equiv.symm_apply_apply]
  have hrestrict : ((Sheaf.ΓHomEquiv (X := G) (F := F)).symm s).app U =
      s ≫ F.ΓRes U := by
    have h1 : (Sheaf.ΓHomEquiv (X := G) (F := F)).symm s =
        (Functor.const Cᵒᵖ).map s ≫
          (Sheaf.ΓHomEquiv (X := (Sheaf.Γ J A).obj F) (F := F)).symm
            (𝟙 ((Sheaf.Γ J A).obj F)) := by
      have h := Sheaf.ΓHomEquiv_naturality_left_symm (F := F)
        (X' := G) (X := (Sheaf.Γ J A).obj F) s (𝟙 _)
      simpa using h
    calc
      ((Sheaf.ΓHomEquiv (X := G) (F := F)).symm s).app U
          = ((Functor.const Cᵒᵖ).map s).app U ≫
              ((Sheaf.ΓHomEquiv (X := (Sheaf.Γ J A).obj F) (F := F)).symm
                (𝟙 ((Sheaf.Γ J A).obj F))).app U := by
                rw [h1, NatTrans.comp_app]
      _ = s ≫ F.ΓRes U := rfl
  have hq : hZeroEquivGamma F D = s ⟨1⟩ := by
    have hD : D = Abelian.Ext.mk₀ (Abelian.Ext.addEquiv₀ D) :=
      (Abelian.Ext.mk₀_addEquiv₀_apply D).symm
    rw [hD, hZeroEquivGamma_mk₀]
    change (AddCommGrpCat.uliftZMultiplesAddEquiv ((Sheaf.Γ J A).obj F)) s = s ⟨1⟩
    rw [AddCommGrpCat.uliftZMultiplesAddEquiv_apply_eq]
  calc
    F.ΓRes U (hZeroEquivGamma F D)
        = F.ΓRes U (s ⟨1⟩) := by rw [hq]
    _ = (s ≫ F.ΓRes U) ⟨1⟩ := rfl
    _ = ((Sheaf.ΓHomEquiv (X := G) (F := F)).symm s).app U ⟨1⟩ := by
          rw [hrestrict]
    _ = g.app U ⟨1⟩ := by rw [hg_symm]
    _ = (toSheafify J P ≫ χ.hom).app U ⟨1⟩ := by rw [hg]
    _ = χ.hom.app U ((toSheafify J P).app U ⟨1⟩) := by
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]

end HodgeAtoms.PseudoTorsor

namespace HodgeAtoms.Stack

open HodgeAtoms.PseudoTorsor

universe u

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory
  (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)

/-- The restriction to a chart of the degree-zero pullback of a cohomology class along the
chart-site inverse image: it is the image under the coefficient map of the chart unit applied
to the restriction of the class. -/
theorem hZeroEquivGamma_map_pullback_restrict
    {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    [((etaleChartAbelianPullbackData X₁ X₂ c).inverseImage).Additive]
    [PreservesFiniteLimits (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage]
    [PreservesFiniteColimits (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage]
    [HasExt.{u + 1} (Sheaf (Et X₁) AddCommGrpCat.{u + 1})]
    [HasExt.{u + 1} (Sheaf (Et X₂) AddCommGrpCat.{u + 1})]
    (κ : (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage.obj
        ((constantSheaf (Et X₂) AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≅
      ((constantSheaf (Et X₁) AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ))))
    (hκ : etaleChartIntegerUnitTarget X₁ X₂ c ≫
        (etaleChartAbelianPullbackData X₁ X₂ c).chartUnit
          ((constantSheaf (Et X₂) AddCommGrpCat.{u + 1}).obj
            (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
        Functor.whiskerLeft (inverseImageSquareCategory X₁ X₂ c).2.1.op κ.hom.hom =
      etaleChartIntegerUnitSource X₁ X₂ c)
    {F₂ : Sheaf (Et X₂) AddCommGrpCat.{u + 1}}
    {F₁ : Sheaf (Et X₁) AddCommGrpCat.{u + 1}}
    (φ : (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage.obj F₂ ⟶ F₁)
    (W : (inverseImageSquareCategory X₁ X₂ c).1)
    (D : Sheaf.H F₂ 0) :
    F₁.ΓRes (op ((inverseImageSquareCategory X₁ X₂ c).2.1.obj W))
      (hZeroEquivGamma.{u + 1, 0, u + 1, u + 1} F₁ (Sheaf.H.map φ 0
        (Sheaf.H.pullback (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage
          κ.inv F₂ 0 D))) =
    φ.hom.app (op ((inverseImageSquareCategory X₁ X₂ c).2.1.obj W))
      (((etaleChartAbelianPullbackData X₁ X₂ c).chartUnit F₂).app (op W)
        (F₂.ΓRes (op ((inverseImageSquareCategory X₁ X₂ c).2.2.obj W))
          (hZeroEquivGamma.{u + 1, 0, u + 1, u + 1} F₂ D))) := by
  classical
  let B := inverseImageSquareCategory X₁ X₂ c
  let p₁ := B.2.1
  let p₂ := B.2.2
  let Dcb := etaleChartAbelianPullbackData X₁ X₂ c
  let cInv := Dcb.inverseImage
  let Z₁ := (constantSheaf (Et X₁) AddCommGrpCat.{u + 1}).obj
    (AddCommGrpCat.of (ULift.{u + 1} ℤ))
  let Z₂ := (constantSheaf (Et X₂) AddCommGrpCat.{u + 1}).obj
    (AddCommGrpCat.of (ULift.{u + 1} ℤ))
  let P₁c : (Charts X₁)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
    (Functor.const (Charts X₁)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))
  let P₂c : (Charts X₂)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
    (Functor.const (Charts X₂)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))
  let U₁ := op (p₁.obj W)
  let U₂ := op (p₂.obj W)
  let ubase : ULift.{u + 1} ℤ := ⟨1⟩
  let unit₁ := etaleChartIntegerUnitSource X₁ X₂ c
  let unit₂ := etaleChartIntegerUnitTarget X₁ X₂ c
  let t₁ := unit₁.app (op W) ubase
  let t₂ := unit₂.app (op W) ubase
  let χ₂ : Z₂ ⟶ F₂ := Abelian.Ext.addEquiv₀ D
  let D₁ := Sheaf.H.map φ 0 (Sheaf.H.pullback cInv κ.inv F₂ 0 D)
  have hD₁ : Abelian.Ext.addEquiv₀ D₁ = κ.inv ≫ cInv.map χ₂ ≫ φ := by
    dsimp only [D₁, χ₂, cInv]
    rw [Sheaf.H.addEquiv₀_map, Sheaf.H.addEquiv₀_pullback, Category.assoc]
  have ht₁ : t₁ = (toSheafify (Et X₁) P₁c).app U₁ ubase := by
    dsimp only [t₁, unit₁, U₁, P₁c, p₁, B]
    rw [etaleChartIntegerUnitSource_eq]
    simp only [Functor.whiskerLeft_app, Functor.op_obj, Opposite.unop_op]
  have ht₂ : t₂ = (toSheafify (Et X₂) P₂c).app U₂ ubase := by
    dsimp only [t₂, unit₂, U₂, P₂c, p₂, B]
    rw [etaleChartIntegerUnitTarget_eq]
    simp only [Functor.whiskerLeft_app, Functor.op_obj, Opposite.unop_op]
  have hκW : (κ.hom.hom.app U₁) ((Dcb.chartUnit Z₂).app (op W) t₂) = t₁ := by
    dsimp only [t₁, t₂, unit₁, unit₂]
    have h := congrArg (fun η => η.app (op W) ubase) hκ
    simpa [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerLeft_app,
      Dcb, B, p₁, p₂, Z₁, Z₂, P₁c, P₂c] using h
  have hκinvW :
      κ.inv.hom.app U₁ t₁ = (Dcb.chartUnit Z₂).app (op W) t₂ := by
    have hcancel : (κ.inv.hom.app U₁) ((κ.hom.hom.app U₁)
        ((Dcb.chartUnit Z₂).app (op W) t₂)) = (Dcb.chartUnit Z₂).app (op W) t₂ := by
      let x := (Dcb.chartUnit Z₂).app (op W) t₂
      have hm : (κ.hom.hom.app U₁) ≫ (κ.inv.hom.app U₁) =
          𝟙 ((cInv.obj Z₂).obj.obj U₁) := by
        have h := congrArg (fun f : cInv.obj Z₂ ⟶ cInv.obj Z₂ => f.hom.app U₁)
          κ.hom_inv_id
        simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
          ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app] at h
        exact h
      have hx := congrArg (fun φ : (cInv.obj Z₂).obj.obj U₁ ⟶ (cInv.obj Z₂).obj.obj U₁ =>
        (ConcreteCategory.hom φ) x) hm
      rw [ConcreteCategory.comp_apply, CategoryTheory.id_apply] at hx
      exact hx
    rw [← hκW]
    exact hcancel
  have hnatW :
      (Dcb.chartUnit F₂).app (op W) (χ₂.hom.app U₂ t₂) =
        (cInv.map χ₂).hom.app U₁ ((Dcb.chartUnit Z₂).app (op W) t₂) := by
    have h := congrArg (fun η => η.app (op W) t₂)
      (Dcb.chartUnit_natural Z₂ F₂ χ₂)
    simpa [Dcb, cInv, B, p₁, p₂, Z₁, Z₂, P₁c, P₂c, χ₂] using h
  have hres₂ : F₂.ΓRes U₂ (hZeroEquivGamma.{u + 1, 0, u + 1, u + 1} F₂ D) = χ₂.hom.app U₂ t₂ := by
    rw [ht₂]
    dsimp only [χ₂, ubase, U₂, p₂, B, P₂c]
    exact ΓRes_hZeroEquivGamma.{u + 1, 0, u + 1, u + 1} F₂ D
      (op ((inverseImageSquareCategory X₁ X₂ c).2.2.obj W))
  rw [ΓRes_hZeroEquivGamma.{u + 1, 0, u + 1, u + 1} F₁ D₁ U₁]
  rw [hres₂]
  rw [← ht₁]
  have hcomp : (Abelian.Ext.addEquiv₀ D₁).hom.app U₁ t₁ =
      φ.hom.app U₁ ((cInv.map χ₂).hom.app U₁ (κ.inv.hom.app U₁ t₁)) := by
    rw [hD₁]
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply]
  rw [hcomp, hκinvW, ← hnatW]

end HodgeAtoms.Stack
