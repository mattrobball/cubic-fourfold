module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_rational_section
public import StacksFrontier.AlgebraicGeometry.Duality.KoszulRegularNormalExteriorPushforward
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.nfold_pullback_iso
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.module_pullback_type_unit
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_representative.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullbackUnit.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The underlying presheaf morphism of `Sheaf.modulePullbackUnitUnderlyingMap` agrees with
`rationalSectionPullbackUnit` for every module sheaf `N` on `Y`. -/
theorem modulePullbackTypeUnit_hom_eq_rationalSectionPullbackUnit
    {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (N : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)) :
    (Sheaf.modulePullbackUnitUnderlyingMap
      (inducedEtaleRingedToposMorphism φ hY hX)
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj N)).hom =
    rationalSectionPullbackUnit φ hX hY N := by
  have h1 := modulePullbackTypeUnit_hom_eq (structureSheafCommRing Y.toSchPseudofunctor)
    (structureSheafCommRing X.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism φ hY hX)
    ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj N)
  have h2 := rationalSectionPullbackUnit_eq φ hX hY N
  dsimp only at h1 h2
  exact h1.trans h2.symm

/-- Explicit compatible family of pure tensor power sections on the exact dense open `t.1`. -/
noncomputable def explicitTensorPowerSections
    {Z : StackInGroupoids.{u}}
    (N : SheafOfModules.{u + 1} (structureSheaf Z.toSchPseudofunctor))
    (k : ℕ) (t : rationalSectionRepresentative Z N) :
    ((ObjectProperty.ι (fun V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor =>
        ∀ (T : Scheme.{u}) (g : Spaces.AlgSpace.ofScheme.obj T ⟶ V.V) (s : T),
          dmFiniteTypeProperStacks.pointOfScheme Z T
            (Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) s ∈ t.1.val)).op ⋙
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z).inv).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing Z.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z).hom).obj N) k).1).val.presheaf ⋙
      CategoryTheory.forget AddCommGrpCat.{u + 1}).sections :=
  (tensorPowerRepresentative_denseOpen N k t).rec
    (motive := fun A _ =>
      ((ObjectProperty.ι (fun V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor =>
          ∀ (T : Scheme.{u}) (g : Spaces.AlgSpace.ofScheme.obj T ⟶ V.V) (s : T),
            dmFiniteTypeProperStacks.pointOfScheme Z T
              (Pseudofunctor.StrongTrans.vcomp
                (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) s ∈ A.val)).op ⋙
        ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z).inv).obj
          (TauCeti.SheafOfModules.nFoldSheafTensorPower
            (structureSheafCommRing Z.toSchPseudofunctor)
            ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z).hom).obj N) k).1).val.presheaf ⋙
        CategoryTheory.forget AddCommGrpCat.{u + 1}).sections)
    (tensorPowerRepresentative N k t).sectionData

/-- Sectionwise formula for `explicitTensorPowerSections N k t`. -/
theorem explicitTensorPowerSections_val_apply
    {Z : StackInGroupoids.{u}}
    (N : SheafOfModules.{u + 1} (structureSheaf Z.toSchPseudofunctor))
    (k : ℕ) (t : rationalSectionRepresentative Z N)
    (W : (denseOpenEtaleSubcategory Z t.1)ᵒᵖ) :
    (explicitTensorPowerSections N k t).1 W =
      (TauCeti.SheafOfModules.nFoldSheafTensorPower
        (structureSheafCommRing Z.toSchPseudofunctor)
        ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z).hom).obj N) k).2
        (op W.unop.1) (fun _ => t.2.1 (op W.unop)) := by
  let F : {s : Set (dmFiniteTypeProperStacks.points Z) //
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Z) s ∧
          @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z) s} → Type (u + 1) :=
    fun B =>
      ((ObjectProperty.ι (fun V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor =>
          ∀ (T : Scheme.{u}) (g : Spaces.AlgSpace.ofScheme.obj T ⟶ V.V) (s : T),
            dmFiniteTypeProperStacks.pointOfScheme Z T
              (Pseudofunctor.StrongTrans.vcomp
                (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) s ∈ B.val)).op ⋙
        ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z).inv).obj
          (TauCeti.SheafOfModules.nFoldSheafTensorPower
            (structureSheafCommRing Z.toSchPseudofunctor)
            ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z).hom).obj N) k).1).val.presheaf ⋙
        CategoryTheory.forget AddCommGrpCat.{u + 1}).sections
  have hrec : ∀ {A : {s : Set (dmFiniteTypeProperStacks.points Z) //
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Z) s ∧
          @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z) s}}
      (h : (tensorPowerRepresentative N k t).denseOpen = A)
      (W' : (denseOpenEtaleSubcategory Z A)ᵒᵖ),
      ((h.rec (motive := fun B _ => F B) (tensorPowerRepresentative N k t).sectionData : F A).1 W') =
      (tensorPowerRepresentative N k t).sectionData.val
        (op ⟨W'.unop.1, fun T g s => h.symm ▸ W'.unop.2 T g s⟩) := by
    rintro A rfl W'
    rfl
  exact (hrec (tensorPowerRepresentative_denseOpen N k t) W).trans
    (tensorPowerRepresentative_sectionData_val_apply N k t W.unop.1 W.unop.2 _)

/-- The sealed `tensorPowerRepresentative` is germ-equivalent to
`⟨t.1, explicitTensorPowerSections N k t⟩`. -/
theorem tensorPowerRepresentative_germ_explicit
    {Z : StackInGroupoids.{u}}
    (N : SheafOfModules.{u + 1} (structureSheaf Z.toSchPseudofunctor))
    (k : ℕ) (t : rationalSectionRepresentative Z N) :
    rationalSectionGermRelation Z _
      (tensorPowerRepresentative N k t) ⟨t.1, explicitTensorPowerSections N k t⟩ := by
  refine ⟨t.1, fun x hx => ⟨?_, hx⟩, fun V => ?_⟩
  · rw [tensorPowerRepresentative_denseOpen]
    exact hx
  · exact (tensorPowerRepresentative_sectionData_val_apply N k t V.unop.1 V.unop.2 _).trans
      (explicitTensorPowerSections_val_apply N k t (op V.unop)).symm

/-- Abstract naturality of `rationalSectionRepresentative.toSheafHom` under postcomposition with
a sheaf-of-types morphism `g` between underlying sheaves of two module sheaves on `Z`. -/
private theorem toSheafHom_eq_comp_of_toSubterminalHom
    {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z)
    {L₁ L₂ : SheafOfModules.{u + 1} (structureSheaf Z.toSchPseudofunctor)}
    {A : {s : Set (dmFiniteTypeProperStacks.points Z) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Z) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z) s}}
    (s₁ : ((ObjectProperty.ι (fun V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor =>
        ∀ (T : Scheme.{u}) (g : Spaces.AlgSpace.ofScheme.obj T ⟶ V.V) (s : T),
          dmFiniteTypeProperStacks.pointOfScheme Z T
            (Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) s ∈ A.val)).op ⋙
      L₁.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u + 1}).sections)
    (s₂ : ((ObjectProperty.ι (fun V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor =>
        ∀ (T : Scheme.{u}) (g : Spaces.AlgSpace.ofScheme.obj T ⟶ V.V) (s : T),
          dmFiniteTypeProperStacks.pointOfScheme Z T
            (Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) s ∈ A.val)).op ⋙
      L₂.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u + 1}).sections)
    (g : (sheafCompose (etaleTopology Z.toSchPseudofunctor)
        (CategoryTheory.forget AddCommGrpCat.{u + 1})).obj
        ((SheafOfModules.toSheaf _).obj
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z).hom).obj L₁)) ⟶
      (sheafCompose (etaleTopology Z.toSchPseudofunctor)
        (CategoryTheory.forget AddCommGrpCat.{u + 1})).obj
        ((SheafOfModules.toSheaf _).obj
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z).hom).obj L₂)))
    (hSub : rationalSectionRepresentative.toSubterminalHom hZ L₂ ⟨A, s₂⟩ =
      rationalSectionRepresentative.toSubterminalHom hZ L₁ ⟨A, s₁⟩ ≫ g.hom) :
    rationalSectionRepresentative.toSheafHom hZ L₂ ⟨A, s₂⟩ =
      rationalSectionRepresentative.toSheafHom hZ L₁ ⟨A, s₁⟩ ≫ g := by
  unfold rationalSectionRepresentative.toSheafHom
  rw [hSub]
  exact (sheafificationAdjunction (etaleTopology Z.toSchPseudofunctor)
    (Type (u + 1))).homEquiv_naturality_right_symm
    (rationalSectionRepresentative.toSubterminalHom hZ L₁ ⟨A, s₁⟩) g

/-- The sheaf morphism associated to `⟨t.1, explicitTensorPowerSections N k t⟩` factors through
`toSheafHom hZ N t`, `nFoldDiagSheaf`, and `Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId`. -/
theorem toSheafHom_explicitTensorPowerRep
    {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z)
    (N : SheafOfModules.{u + 1} (structureSheaf Z.toSchPseudofunctor))
    (k : ℕ) (t : rationalSectionRepresentative Z N) :
    let R := structureSheafCommRing Z.toSchPseudofunctor
    let M := (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z).hom).obj N
    let P := (TauCeti.SheafOfModules.nFoldSheafTensorPower R M k).1
    let underR := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
      sheafCompose (etaleTopology Z.toSchPseudofunctor) (CategoryTheory.forget AddCommGrpCat.{u + 1})
    let e := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
      (structureSheafComparison Z).hom (structureSheafComparison Z).inv
      (structureSheafComparison Z).hom_inv_id P
    rationalSectionRepresentative.toSheafHom hZ _
        (⟨t.1, explicitTensorPowerSections N k t⟩ : rationalSectionRepresentative Z _) =
      rationalSectionRepresentative.toSheafHom hZ N t ≫
        (nFoldDiagSheaf R M k ≫ underR.map e.inv) := by
  dsimp only
  let R := structureSheafCommRing Z.toSchPseudofunctor
  let M := (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z).hom).obj N
  let P := (TauCeti.SheafOfModules.nFoldSheafTensorPower R M k).1
  let underR := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
    sheafCompose (etaleTopology Z.toSchPseudofunctor) (CategoryTheory.forget AddCommGrpCat.{u + 1})
  let e := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
    (structureSheafComparison Z).hom (structureSheafComparison Z).inv
    (structureSheafComparison Z).hom_inv_id P
  have hSub : rationalSectionRepresentative.toSubterminalHom hZ _
        (⟨t.1, explicitTensorPowerSections N k t⟩ : rationalSectionRepresentative Z _) =
      rationalSectionRepresentative.toSubterminalHom hZ N t ≫
        (nFoldDiagSheaf R M k ≫ underR.map e.inv).hom := by
    ext V z
    let val : M.val.obj V := ((rationalSectionRepresentative.toSubterminalHom hZ N t).app V) z
    have h1 : (explicitTensorPowerSections N k t).1 (op ⟨V.unop, z.down.down⟩) =
        (TauCeti.SheafOfModules.nFoldSheafTensorPower R M k).2 V (fun _ => val) :=
      explicitTensorPowerSections_val_apply N k t (op ⟨V.unop, z.down.down⟩)
    have h2 : (e.inv.val.app V).hom ((nFoldDiagSheaf R M k).hom.app V val) =
        (TauCeti.SheafOfModules.nFoldSheafTensorPower R M k).2 V (fun _ => val) := by
      rw [nFoldDiagSheaf_hom_app_apply R M k V val]
      rfl
    exact h1.trans h2.symm
  exact toSheafHom_eq_comp_of_toSubterminalHom hZ t.2 (explicitTensorPowerSections N k t)
    (nFoldDiagSheaf R M k ≫ underR.map e.inv) hSub

/-- Sectionwise evaluation of `rationalSectionRepresentative.pullback` in terms of
`Sheaf.modulePullbackUnitUnderlyingMap` at any section `z` of the unique-section sheaf
`f⁻¹(a Z_A)` over `W`. -/
theorem rationalSectionRepresentative_pullback_apply
    {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (N : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (fPts ⁻¹' A))
    (t : rationalSectionRepresentative Y N)
    (W : (denseOpenEtaleSubcategory X
      (rationalSectionRepresentative.pullback φ hX hY N fPts hfPts hfPtsEq hPullDense t).1)ᵒᵖ)
    (z : ((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.obj
      ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
        (denseOpenSubterminal Y t.1.1))).obj.obj (op W.unop.1)) :
    (rationalSectionRepresentative.pullback φ hX hY N fPts hfPts hfPtsEq hPullDense t).2.1 W =
    (Sheaf.modulePullbackUnitUnderlyingMap
      (inducedEtaleRingedToposMorphism φ hY hX)
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj N)).hom.app
      (op W.unop.1)
      (((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.map
        (rationalSectionRepresentative.toSheafHom hY N t)).hom.app (op W.unop.1) z) := by
  let HW := Classical.choice (inverseImage_denseOpenSubterminal_unique φ hX hY fPts hfPtsEq
    t.1.1 t.1.2.1 W.unop.1 W.unop.2)
  have hdef :
      (rationalSectionRepresentative.pullback φ hX hY N fPts hfPts hfPtsEq hPullDense t).2.1 W =
      (rationalSectionPullbackUnit φ hX hY N).app (op W.unop.1)
        (((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.map
          (rationalSectionRepresentative.toSheafHom hY N t)).hom.app (op W.unop.1)
          HW.default) := rfl
  rw [hdef, ← modulePullbackTypeUnit_hom_eq_rationalSectionPullbackUnit φ hX hY N]
  exact congrArg (fun u =>
    (Sheaf.modulePullbackUnitUnderlyingMap
      (inducedEtaleRingedToposMorphism φ hY hX)
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj N)).hom.app
      (op W.unop.1)
      (((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.map
        (rationalSectionRepresentative.toSheafHom hY N t)).hom.app (op W.unop.1) u))
    (@Subsingleton.elim _ (@Unique.instSubsingleton _ HW) _ _)

end HodgeAtoms.Stack
