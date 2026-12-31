module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_chart_coefficient_base_change
public import HodgeAtoms.Nodes.def.stack_layer.of_alg_space.algebraic_space_stack_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_chart_coefficient_base_change
import HodgeAtoms.Blueprint.Attr

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (Et X) RingCat)

/-- The inverse image of the canonical chart pullback datum is sheafification after left Kan
extension along the first projection of the square category, after restriction along the
second projection. -/
@[blueprint "HodgeAtoms.Stack.etaleChartAbelianPullbackData_inverseImage"]
theorem etaleChartAbelianPullbackData_inverseImage (X₁ X₂ : AlgSpace.{u}) (c : X₁ ⟶ X₂)
    [∀ F : (inverseImageSquareCategory X₁ X₂ c).1ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      ((inverseImageSquareCategory X₁ X₂ c).2.1).op.HasLeftKanExtension F]
    [HasSheafify (Et X₁) AddCommGrpCat.{u + 1}] :
    (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage =
      sheafToPresheaf (Et X₂) AddCommGrpCat.{u + 1} ⋙
        (Functor.whiskeringLeft (inverseImageSquareCategory X₁ X₂ c).1ᵒᵖ
          (Charts X₂)ᵒᵖ AddCommGrpCat.{u + 1}).obj
            ((inverseImageSquareCategory X₁ X₂ c).2.2).op ⋙
          ((inverseImageSquareCategory X₁ X₂ c).2.1).op.lan ⋙
            presheafToSheaf (Et X₁) AddCommGrpCat.{u + 1} := by
  rfl

/-- The chart unit of the canonical chart pullback datum, followed by transport along the
identification of the inverse image with sheafification after left Kan extension, is the
composite of the left Kan extension unit along the first projection and the whiskered
sheafification unit. -/
@[blueprint "HodgeAtoms.Stack.etaleChartAbelianPullbackData_chartUnit"]
theorem etaleChartAbelianPullbackData_chartUnit (X₁ X₂ : AlgSpace.{u}) (c : X₁ ⟶ X₂)
    [∀ F : (inverseImageSquareCategory X₁ X₂ c).1ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      ((inverseImageSquareCategory X₁ X₂ c).2.1).op.HasLeftKanExtension F]
    [HasSheafify (Et X₁) AddCommGrpCat.{u + 1}]
    (F : Sheaf (Et X₂) AddCommGrpCat.{u + 1}) :
    (etaleChartAbelianPullbackData X₁ X₂ c).chartUnit F ≫
        Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op
          ((sheafToPresheaf (Et X₁) AddCommGrpCat.{u + 1}).map
            (eqToHom (congrArg (fun G : Sheaf (Et X₂) AddCommGrpCat.{u + 1} ⥤
                Sheaf (Et X₁) AddCommGrpCat.{u + 1} => G.obj F)
              (etaleChartAbelianPullbackData_inverseImage X₁ X₂ c)))) =
      ((inverseImageSquareCategory X₁ X₂ c).2.1).op.lanUnit.app
          (((inverseImageSquareCategory X₁ X₂ c).2.2).op ⋙ F.obj) ≫
        Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op
          (toSheafify (Et X₁)
            (((inverseImageSquareCategory X₁ X₂ c).2.1).op.lan.obj
              (((inverseImageSquareCategory X₁ X₂ c).2.2).op ⋙ F.obj))) := by
  rfl

/-- For arbitrary abelian sheaves `F₂` on `X₂` and `F₁` on `X₁`, a morphism
`θ` between their whiskered presheaves on the square category comes from a unique
map `φ : c⁻¹F₂ ⟶ F₁` whose whiskered underlying presheaf map, after the chart unit,
is `θ`. -/
@[blueprint "HodgeAtoms.Stack.etaleChartAbelianPullbackData_exists_unique_hom_of_chartUnit"]
theorem etaleChartAbelianPullbackData_exists_unique_hom_of_chartUnit
    (X₁ X₂ : AlgSpace.{u}) (c : X₁ ⟶ X₂)
    [∀ F : (inverseImageSquareCategory X₁ X₂ c).1ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      ((inverseImageSquareCategory X₁ X₂ c).2.1).op.HasLeftKanExtension F]
    [HasSheafify (Et X₁) AddCommGrpCat.{u + 1}]
    {F₂ : Sheaf (Et X₂) AddCommGrpCat.{u + 1}} {F₁ : Sheaf (Et X₁) AddCommGrpCat.{u + 1}}
    (θ : ((inverseImageSquareCategory X₁ X₂ c).2.2).op ⋙ F₂.obj ⟶
      ((inverseImageSquareCategory X₁ X₂ c).2.1).op ⋙ F₁.obj) :
    ∃! φ : (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage.obj F₂ ⟶ F₁,
      (etaleChartAbelianPullbackData X₁ X₂ c).chartUnit F₂ ≫
        Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op φ.hom = θ := by
  let adjLan := ((inverseImageSquareCategory X₁ X₂ c).2.1).op.lanAdjunction AddCommGrpCat.{u + 1}
  let adjSh := sheafificationAdjunction (Et X₁) AddCommGrpCat.{u + 1}
  let β := (adjLan.homEquiv _ _).symm θ
  let φ' := (adjSh.homEquiv _ _).symm β
  let e := eqToHom (congrArg (fun G : Sheaf (Et X₂) AddCommGrpCat.{u + 1} ⥤
      Sheaf (Et X₁) AddCommGrpCat.{u + 1} => G.obj F₂)
    (etaleChartAbelianPullbackData_inverseImage X₁ X₂ c))
  have hφ' : adjSh.homEquiv _ _ φ' = β := Equiv.apply_symm_apply _ _
  have hβ1 : toSheafify (Et X₁)
        (((inverseImageSquareCategory X₁ X₂ c).2.1).op.lan.obj
          (((inverseImageSquareCategory X₁ X₂ c).2.2).op ⋙ F₂.obj)) ≫ φ'.hom = β := by
    have h := adjSh.homEquiv_apply _ _ φ'
    rw [hφ', sheafificationAdjunction_unit_app] at h
    exact h.symm
  have hβ2 : ((inverseImageSquareCategory X₁ X₂ c).2.1).op.lanUnit.app
        (((inverseImageSquareCategory X₁ X₂ c).2.2).op ⋙ F₂.obj) ≫
      Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op β = θ := by
    have h := adjLan.homEquiv_apply _ _ β
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  have hmain : (etaleChartAbelianPullbackData X₁ X₂ c).chartUnit F₂ ≫
        Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op (e ≫ φ').hom = θ := by
    calc (etaleChartAbelianPullbackData X₁ X₂ c).chartUnit F₂ ≫
          Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op (e ≫ φ').hom
        = ((etaleChartAbelianPullbackData X₁ X₂ c).chartUnit F₂ ≫
            Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op
              ((sheafToPresheaf (Et X₁) AddCommGrpCat.{u + 1}).map e)) ≫
          Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op φ'.hom := by
          simp [Functor.whiskerLeft_comp, Category.assoc]
      _ = (((inverseImageSquareCategory X₁ X₂ c).2.1).op.lanUnit.app
              (((inverseImageSquareCategory X₁ X₂ c).2.2).op ⋙ F₂.obj) ≫
            Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op
              (toSheafify (Et X₁)
                (((inverseImageSquareCategory X₁ X₂ c).2.1).op.lan.obj
                  (((inverseImageSquareCategory X₁ X₂ c).2.2).op ⋙ F₂.obj)))) ≫
          Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op φ'.hom := by
          rw [etaleChartAbelianPullbackData_chartUnit]
      _ = ((inverseImageSquareCategory X₁ X₂ c).2.1).op.lanUnit.app
              (((inverseImageSquareCategory X₁ X₂ c).2.2).op ⋙ F₂.obj) ≫
            Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op
              (toSheafify (Et X₁)
                  (((inverseImageSquareCategory X₁ X₂ c).2.1).op.lan.obj
                    (((inverseImageSquareCategory X₁ X₂ c).2.2).op ⋙ F₂.obj)) ≫ φ'.hom) := by
          simp [Functor.whiskerLeft_comp, Category.assoc]
      _ = ((inverseImageSquareCategory X₁ X₂ c).2.1).op.lanUnit.app
              (((inverseImageSquareCategory X₁ X₂ c).2.2).op ⋙ F₂.obj) ≫
            Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op β := by
          rw [hβ1]
      _ = θ := hβ2
  refine ⟨e ≫ φ', hmain, ?_⟩
  intro ψ hψ
  let ψ' := (eqToHom (congrArg (fun G : Sheaf (Et X₂) AddCommGrpCat.{u + 1} ⥤
      Sheaf (Et X₁) AddCommGrpCat.{u + 1} => G.obj F₂)
    (etaleChartAbelianPullbackData_inverseImage X₁ X₂ c)).symm) ≫ ψ
  have hψe : e ≫ ψ' = ψ := by simp [ψ', e, Category.assoc]
  have hψ'eq : ((inverseImageSquareCategory X₁ X₂ c).2.1).op.lanUnit.app
        (((inverseImageSquareCategory X₁ X₂ c).2.2).op ⋙ F₂.obj) ≫
      Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op
        (toSheafify (Et X₁)
            (((inverseImageSquareCategory X₁ X₂ c).2.1).op.lan.obj
              (((inverseImageSquareCategory X₁ X₂ c).2.2).op ⋙ F₂.obj)) ≫ ψ'.hom) = θ := by
    have h1 : (((inverseImageSquareCategory X₁ X₂ c).2.1).op.lanUnit.app
          (((inverseImageSquareCategory X₁ X₂ c).2.2).op ⋙ F₂.obj) ≫
        Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op
          (toSheafify (Et X₁)
              (((inverseImageSquareCategory X₁ X₂ c).2.1).op.lan.obj
                (((inverseImageSquareCategory X₁ X₂ c).2.2).op ⋙ F₂.obj)))) ≫
        Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op ψ'.hom = θ := by
      calc (((inverseImageSquareCategory X₁ X₂ c).2.1).op.lanUnit.app
              (((inverseImageSquareCategory X₁ X₂ c).2.2).op ⋙ F₂.obj) ≫
            Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op
              (toSheafify (Et X₁)
                  (((inverseImageSquareCategory X₁ X₂ c).2.1).op.lan.obj
                    (((inverseImageSquareCategory X₁ X₂ c).2.2).op ⋙ F₂.obj)))) ≫
            Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op ψ'.hom
          = ((etaleChartAbelianPullbackData X₁ X₂ c).chartUnit F₂ ≫
              Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op
                ((sheafToPresheaf (Et X₁) AddCommGrpCat.{u + 1}).map e)) ≫
            Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op ψ'.hom := by
            rw [etaleChartAbelianPullbackData_chartUnit]
        _ = (etaleChartAbelianPullbackData X₁ X₂ c).chartUnit F₂ ≫
              Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op ψ.hom := by
            have hcomp : (e ≫ ψ').hom = ψ.hom := by rw [hψe]
            simp only [Functor.whiskerLeft_comp, Category.assoc]
            rw [← hcomp]
            simp [Functor.whiskerLeft_comp, Category.assoc]
        _ = θ := hψ
    calc ((inverseImageSquareCategory X₁ X₂ c).2.1).op.lanUnit.app
          (((inverseImageSquareCategory X₁ X₂ c).2.2).op ⋙ F₂.obj) ≫
        Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op
          (toSheafify (Et X₁)
              (((inverseImageSquareCategory X₁ X₂ c).2.1).op.lan.obj
                (((inverseImageSquareCategory X₁ X₂ c).2.2).op ⋙ F₂.obj)) ≫ ψ'.hom)
      = (((inverseImageSquareCategory X₁ X₂ c).2.1).op.lanUnit.app
            (((inverseImageSquareCategory X₁ X₂ c).2.2).op ⋙ F₂.obj) ≫
          Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op
            (toSheafify (Et X₁)
                (((inverseImageSquareCategory X₁ X₂ c).2.1).op.lan.obj
                  (((inverseImageSquareCategory X₁ X₂ c).2.2).op ⋙ F₂.obj)))) ≫
          Functor.whiskerLeft ((inverseImageSquareCategory X₁ X₂ c).2.1).op ψ'.hom := by
          simp [Functor.whiskerLeft_comp, Category.assoc]
      _ = θ := h1
  have hψ'β : toSheafify (Et X₁)
        (((inverseImageSquareCategory X₁ X₂ c).2.1).op.lan.obj
          (((inverseImageSquareCategory X₁ X₂ c).2.2).op ⋙ F₂.obj)) ≫ ψ'.hom = β := by
    apply (adjLan.homEquiv _ _).injective
    rw [Equiv.apply_symm_apply]
    rw [adjLan.homEquiv_apply]
    exact hψ'eq
  have hψφ' : ψ' = φ' := by
    have h1 : adjSh.homEquiv _ _ ψ' = β := by
      rw [adjSh.homEquiv_apply, sheafificationAdjunction_unit_app]
      exact hψ'β
    have h2 : adjSh.homEquiv _ _ ψ' = adjSh.homEquiv _ _ φ' := h1.trans hφ'.symm
    exact (adjSh.homEquiv _ _).injective h2
  rw [← hψe, hψφ']

/-- The chartwise sheafification unit on source charts, unfolded to its definition. -/
theorem etaleChartIntegerUnitSource_eq (X₁ X₂ : AlgSpace.{u}) (c : X₁ ⟶ X₂) :
    etaleChartIntegerUnitSource X₁ X₂ c =
      Functor.whiskerLeft (inverseImageSquareCategory X₁ X₂ c).2.1.op
        (toSheafify (Et X₁)
          ((Functor.const (Charts X₁)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))) := by
  rfl

/-- The chartwise sheafification unit on target charts, unfolded to its definition. -/
theorem etaleChartIntegerUnitTarget_eq (X₁ X₂ : AlgSpace.{u}) (c : X₁ ⟶ X₂) :
    etaleChartIntegerUnitTarget X₁ X₂ c =
      Functor.whiskerLeft (inverseImageSquareCategory X₁ X₂ c).2.2.op
        (toSheafify (Et X₂)
          ((Functor.const (Charts X₂)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))) := by
  rfl

/-- The evaluation compatibility for a coefficient comparison unfolds to its pointwise
form on every square of étale charts. -/
theorem etaleChartCoefficientEvaluationCompatibility_iff
    {S Y T₁ T₂ : Scheme.{u}} (q : Y ⟶ S) [Smooth q]
    (a : T₁ ⟶ T₂) (fT₁ : T₁ ⟶ S) (fT₂ : T₂ ⟶ S)
    {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (π₁ : X₁ ⟶ AlgSpace.ofScheme.obj T₁) (f₁ : X₁ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₁ : f₁ ≫ AlgSpace.ofScheme.map q = π₁ ≫ AlgSpace.ofScheme.map fT₁)
    (π₂ : X₂ ⟶ AlgSpace.ofScheme.obj T₂) (f₂ : X₂ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₂ : f₂ ≫ AlgSpace.ofScheme.map q = π₂ ≫ AlgSpace.ofScheme.map fT₂)
    (J₁ : Scheme.Modules T₁) (hJ₁ : J₁.IsQuasicoherent)
    (J₂ : Scheme.Modules T₂) (hJ₂ : J₂.IsQuasicoherent)
    (m : (Scheme.Modules.pullback a).obj J₂ ⟶ J₁)
    (φ : (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage.obj
        ((SheafOfModules.toSheaf (O X₂)).obj
          (coefficientSheaf q fT₂ J₂ hJ₂ X₂
            (π₂ ≫ AlgSpace.ofScheme.map fT₂) π₂ rfl f₂ hf₂)) ⟶
      (SheafOfModules.toSheaf (O X₁)).obj
        (coefficientSheaf q fT₁ J₁ hJ₁ X₁
          (π₁ ≫ AlgSpace.ofScheme.map fT₁) π₁ rfl f₁ hf₁)) :
    etaleChartCoefficientEvaluationCompatibility q a fT₁ fT₂ c π₁ f₁ hf₁ π₂ f₂ hf₂
        J₁ hJ₁ J₂ hJ₂ m φ ↔
      let D := etaleChartAbelianPullbackData X₁ X₂ c
      let B := inverseImageSquareCategory X₁ X₂ c
      let Ω := (HodgeAtoms.schemeDifferentialPair q).1
      let OS₁ : Sheaf (Et X₁) CommRingCat.{u + 1} :=
        ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X₁).toSchPseudofunctor,
          (Presheaf.isSheaf_iff_isSheaf_comp _ _
            (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
              (chartRealizationStructureRingPresheaf_isSheaf X₁)⟩
      let OS₂ : Sheaf (Et X₂) CommRingCat.{u + 1} :=
        ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X₂).toSchPseudofunctor,
          (Presheaf.isSheaf_iff_isSheaf_comp _ _
            (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
              (chartRealizationStructureRingPresheaf_isSheaf X₂)⟩
      let Ω₁ : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS₁) :=
        quasiCoherentPullback X₁ Y f₁ Ω
          (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
      let Ω₂ : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS₂) :=
        quasiCoherentPullback X₂ Y f₂ Ω
          (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
      let M₁ : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS₁) :=
        quasiCoherentPullback X₁ T₁ π₁ J₁ hJ₁
      let M₂ : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS₂) :=
        quasiCoherentPullback X₂ T₂ π₂ J₂ hJ₂
      let F₁ := (SheafOfModules.toSheaf (O X₁)).obj
        (coefficientSheaf q fT₁ J₁ hJ₁ X₁ (π₁ ≫ AlgSpace.ofScheme.map fT₁) π₁ rfl f₁ hf₁)
      let F₂ := (SheafOfModules.toSheaf (O X₂)).obj
        (coefficientSheaf q fT₂ J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map fT₂) π₂ rfl f₂ hf₂)
      ∀ W : B.1,
        let U₁ := W.obj.left
        let U₂ := W.obj.right
        let s : U₁.U ⟶ U₂.U := AlgSpace.ofScheme.preimage
          (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom)
        let y₁ := schemeChartToBase U₁ (algebraicSpaceStackMap f₁)
        let y₂ := schemeChartToBase U₂ (algebraicSpaceStackMap f₂)
        let t₁ := schemeChartToBase U₁ (algebraicSpaceStackMap π₁)
        let t₂ := schemeChartToBase U₂ (algebraicSpaceStackMap π₂)
        ∃ (ey : s ≫ y₂ = y₁) (et : s ≫ t₂ = t₁ ≫ a),
          let pullΩ := (Scheme.Modules.pullbackComp s y₂).hom.app Ω ≫
            (Scheme.Modules.pullbackCongr ey).hom.app Ω
          let pullJ := (Scheme.Modules.pullbackComp s t₂).hom.app J₂ ≫
            (Scheme.Modules.pullbackCongr et).hom.app J₂ ≫
            (Scheme.Modules.pullbackComp t₁ a).inv.app J₂ ≫
            (Scheme.Modules.pullback t₁).map m
          ∀ (D₂ : F₂.obj.obj (op U₂)) (x : Ω₂.val.obj (op U₂)),
            let D₁ : F₁.obj.obj (op U₁) := φ.hom.app (op U₁) ((D.chartUnit F₂).app (op W) D₂)
            let eval₁ := (SheafOfModules.ihomObjEquiv (R := OS₁) Ω₁ M₁ U₁ D₁).val.app
              (op (Over.mk (𝟙 U₁)))
            let eval₂ := (SheafOfModules.ihomObjEquiv (R := OS₂) Ω₂ M₂ U₂ D₂).val.app
              (op (Over.mk (𝟙 U₂)))
            eval₁ (ULift.up (pullΩ.app ⊤
              (((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app
                ((Scheme.Modules.pullback y₂).obj Ω)).app ⊤ x.down))) =
            ULift.up (pullJ.app ⊤
              (((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app
                ((Scheme.Modules.pullback t₂).obj J₂)).app ⊤ (eval₂ x).down)) := by
  rfl

end HodgeAtoms.Stack
