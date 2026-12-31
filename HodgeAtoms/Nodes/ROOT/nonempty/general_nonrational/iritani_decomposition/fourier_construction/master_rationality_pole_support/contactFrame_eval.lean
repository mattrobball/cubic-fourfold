module

public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark
public import HodgeAtoms.Nodes.Concepts.stable_map_chow_evaluation.eval.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_torsor_charts
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_scheme_eval
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_action_equivariant_maps.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite TopologicalSpace
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj MonoidalCategory Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

theorem contactFrame_eval
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    {n : ℕ} {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (k : Fin n) :
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let Xs := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let Z := schemeActionEquivariantChowStack T Y.over (𝟙 T)
    let αk := stableMapChowEvaluation Y T hT n β (𝟙 T) k
    let Efunc := torsorTotalSpace T ⋙ CategoryTheory.Mod.forget (T).X
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ (rep : Z.stack.val = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.over))
      (wX : StackActionQuotientTotal T Xs.action)
      (wZ : StackActionQuotientTotal T Z.action)
      (eW : wZ ≅ (stackActionQuotientTotalMap T αk).obj wX)
      (sec : wZ.base.base ⟶ Efunc.obj wZ.base)
      (t₀ : wX.base.base ⟶ Efunc.obj wX.base)
      (_ : sec ≫ Efunc.map eW.hom.base = eW.hom.base.base ≫ t₀),
      let yC : Z.stack.val.obj ⟨op wZ.base.base⟩ :=
        coherentEquivariantMap_at T Z.action ((torsorTotalSpace T).obj wZ.base) wZ.base.base
          sec wZ.fiber
      let fMix : wZ.base.base ⟶ Y.over :=
        ((eqToHom (congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
          K.obj ⟨op wZ.base.base⟩) rep)).toFunctor.obj yC).down.as
      let ξ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (wX.base.base)⟩ :=
        coherentEquivariantMap_at T Xs.action ((torsorTotalSpace T).obj wX.base) (wX.base.base)
          t₀ wX.fiber
      fMix = eW.hom.base.base ≫ markedMapMark n k ξ.obj := by
  intro hT Xs Z αk Efunc rep wX wZ eW sec t₀ htk yC fMix ξ
  let _ := degreeStableMapProperty_isClosed Y n β
  obtain ⟨v,hv,hAt⟩ := contact_torsor_evaluation T Y.over Z.action rep
    (schemeActionEquivariantChowStack_id_action_action (R := ℂ) (r := 1) Y.over)
  let w := (stackActionQuotientTotalMap T αk).obj wX
  have hm : Efunc.map eW.hom.base ≫ (v w).hom = (v wZ).hom :=
    congrArg CategoryTheory.Mod.Hom.hom (hv eW.hom)
  have he : t₀ ≫ (v w).hom = markedMapMark n k ξ.obj :=
    (hAt w _ t₀).symm.trans ((stableMapChowEvaluation_at_totalMap Y n β k rep wX _ t₀).trans
      (degreeEvaluationOver_eq_markedMapMark Y n β _ k ξ))
  change fMix = _
  exact (hAt wZ _ sec).trans (by rw [← hm, ← Category.assoc, htk, Category.assoc, he])

theorem contactFrame_marking {U U' X : Scheme.{0}} {n : ℕ} (k : Fin n) (h : U = U')
    (P : PointedPrestableFamily U n) (P' : PointedPrestableFamily U' n)
    (f : P.total ⟶ X) (f' : P'.total ⟶ X) (hP : HEq P P') (hf : HEq f f')
    (Ω : P.total.Opens) (s : U ⟶ Ω.toScheme) (hs : s ≫ Ω.ι = P.marking k) :
    eqToHom h ≫ P'.marking k ≫ f' = s ≫ Ω.ι ≫ f := by
  subst U'
  cases eq_of_heq hP
  cases eq_of_heq hf
  rw [← Category.assoc s, hs, eqToHom_refl, Category.id_comp]

end HodgeAtoms
