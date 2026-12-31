module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Sites.Equivalence
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InternalHomSiteEquivalence
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedDuality.ChartTransport

public section

open CategoryTheory Opposite Limits

namespace HodgeAtoms.Stack

universe u₁ v₁ u₂ v₂ w

set_option backward.isDefEq.respectTransparency false

/-- Finite local freeness is preserved by module pushforward along an equivalence of ringed sites
with invertible structure map (continuous in both directions). -/
theorem isFiniteLocallyFree_pushforward_of_siteEquiv
    {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
    {R : Sheaf J RingCat.{w}} {S : Sheaf K RingCat.{w}}
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ Y : D, HasWeakSheafify (K.over Y) AddCommGrpCat.{w}]
    [∀ Y : D, (K.over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (e : D ≌ C)
    [e.functor.IsContinuous K J] [e.inverse.IsContinuous J K]
    (φ : S ⟶ (e.functor.sheafPushforwardContinuous RingCat.{w} K J).obj R)
    [IsIso φ]
    (M : SheafOfModules.{w} R)
    (hM : SheafOfModules.isFiniteLocallyFree R M) :
    SheafOfModules.isFiniteLocallyFree S ((SheafOfModules.pushforward.{w} φ).obj M) := by
  have : ∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{w} := fun _ =>
    Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have : ∀ Y : D, HasSheafify (K.over Y) AddCommGrpCat.{w} := fun _ =>
    Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have : e.functor.IsCocontinuous K J := by
    rw [e.toAdjunction.isCocontinuous_iff_coverPreserving]
    exact Functor.isContinuous_iff_coverPreserving.mp inferInstance
  let adj := e.toAdjunction
  let shAdj := adj.sheafPushforwardContinuous (E := RingCat.{w}) K J
  let ψ : R ⟶ (e.inverse.sheafPushforwardContinuous RingCat.{w} J K).obj S :=
    shAdj.unit.app R ≫ (e.inverse.sheafPushforwardContinuous RingCat.{w} J K).map (inv φ)
  have H₁ : Functor.whiskerRight (NatTrans.op e.counit) R.obj =
      ψ.hom ≫ e.inverse.op.whiskerLeft φ.hom := by
    ext U : 2
    simp [ψ, shAdj, adj, Adjunction.sheafPushforwardContinuous_unit_app_hom_app]
  have H₂ : φ.hom ≫ e.functor.op.whiskerLeft ψ.hom ≫
      Functor.whiskerRight (NatTrans.op e.unit) S.obj = 𝟙 S.obj := by
    ext U : 2
    have hn := (inv φ).hom.naturality
    simp only [ObjectProperty.hom_inv, NatIso.isIso_inv_app, IsIso.eq_inv_comp] at hn
    have htri : e.functor.map (e.unit.app (Opposite.unop U)) ≫
        adj.counit.app (e.functor.obj (Opposite.unop U)) = 𝟙 _ :=
      adj.left_triangle_components _
    simp [ψ, shAdj, ← hn, ← Functor.map_comp_assoc, ← op_comp, htri]
  have hCovLift : ∀ {ι : Type u₁} {X : ι → C}, J.CoversTop X →
      K.CoversTop (fun i => e.inverse.obj (X i)) := by
    intro ι X hX W
    refine K.superset_covering (fun Z g hg => ?_)
      (e.functor.cover_lift K J (hX (e.functor.obj W)))
    obtain ⟨i, ⟨h⟩⟩ := (Sieve.mem_ofObjects_iff X (e.functor.map g)).mp hg
    exact (Sieve.mem_ofObjects_iff (fun i => e.inverse.obj (X i)) g).mpr
      ⟨i, ⟨e.unit.app Z ≫ e.inverse.map h⟩⟩
  let sliceData (X : C) :
      Σ' (F : SheafOfModules.{w} (R.over X) ⥤ SheafOfModules.{w} (S.over (e.inverse.obj X))),
        PLift F.IsEquivalence ×
        (SheafOfModules.unit (S.over (e.inverse.obj X)) ≅ F.obj (SheafOfModules.unit (R.over X))) ×
        (F.obj (M.over X) ≅ ((SheafOfModules.pushforward.{w} φ).obj M).over (e.inverse.obj X)) := by
    let Y := e.inverse.obj X
    let isoX : e.functor.obj Y ≅ X := e.counitIso.app X
    let e₂ : Over (e.functor.obj Y) ≌ Over X := Over.mapIso isoX
    let cX : e.functor.obj Y ⟶ X := isoX.hom
    let cXinv : X ⟶ e.functor.obj Y := isoX.inv
    haveI : e₂.functor.IsContinuous (J.over (e.functor.obj Y)) (J.over X) :=
      inferInstanceAs ((Over.map cX).IsContinuous _ _)
    haveI : e₂.inverse.IsContinuous (J.over X) (J.over (e.functor.obj Y)) :=
      inferInstanceAs ((Over.map cXinv).IsContinuous _ _)
    let φ₂ : R.over (e.functor.obj Y) ⟶
        (e₂.functor.sheafPushforwardContinuous RingCat.{w}
          (J.over (e.functor.obj Y)) (J.over X)).obj (R.over X) := ⟨𝟙 _⟩
    let ψ₂ : R.over X ⟶
        (e₂.inverse.sheafPushforwardContinuous RingCat.{w}
          (J.over X) (J.over (e.functor.obj Y))).obj (R.over (e.functor.obj Y)) := ⟨𝟙 _⟩
    have H₁_2 : Functor.whiskerRight (NatTrans.op e₂.counit) (R.over X).obj =
        ψ₂.hom ≫ e₂.inverse.op.whiskerLeft φ₂.hom := by
      ext U : 2
      simp [e₂, φ₂, ψ₂, Over.mapIso]
      rfl
    have H₂_2 : φ₂.hom ≫ e₂.functor.op.whiskerLeft ψ₂.hom ≫
        Functor.whiskerRight (NatTrans.op e₂.unit) (R.over (e.functor.obj Y)).obj =
        𝟙 (R.over (e.functor.obj Y)).obj := by
      ext U : 2
      simp [e₂, φ₂, ψ₂, Over.mapIso]
      exact Category.id_comp _
    let eq₂ := SheafOfModules.pushforwardPushforwardEquivalence e₂ φ₂ ψ₂ H₁_2 H₂_2
    haveI : IsIso ((sheafToPresheaf (J.over (e.functor.obj Y)) RingCat.{w}).map φ₂) := by
      change IsIso (𝟙 _)
      infer_instance
    haveI : IsIso φ₂ :=
      isIso_of_fully_faithful (sheafToPresheaf (J.over (e.functor.obj Y)) RingCat.{w}) φ₂
    let F₂ := SheafOfModules.pushforward.{w} φ₂
    haveI : F₂.IsEquivalence := eq₂.isEquivalence_functor
    let η₂ : SheafOfModules.unit (R.over (e.functor.obj Y)) ≅
        F₂.obj (SheafOfModules.unit (R.over X)) :=
      (Stacks.SheafOfModules.ModelFinitePresentation.pushforwardUnitIsoOfIso e₂.functor φ₂).symm
    let e₁ : Over Y ≌ Over (e.functor.obj Y) := Over.postEquiv (X := Y) e
    haveI : e₁.functor.IsContinuous (K.over Y) (J.over (e.functor.obj Y)) :=
      Stacks.CategoryTheory.Over.postEquivFunctorIsContinuous e Y
    haveI : e₁.inverse.IsContinuous (J.over (e.functor.obj Y)) (K.over Y) :=
      Stacks.CategoryTheory.Over.postEquivInverseIsContinuous e Y
    let φ₁ : S.over Y ⟶
        (e₁.functor.sheafPushforwardContinuous RingCat.{w}
          (K.over Y) (J.over (e.functor.obj Y))).obj (R.over (e.functor.obj Y)) :=
      ⟨Functor.whiskerLeft (Over.forget Y).op φ.hom⟩
    let ψ₁ : R.over (e.functor.obj Y) ⟶
        (e₁.inverse.sheafPushforwardContinuous RingCat.{w}
          (J.over (e.functor.obj Y)) (K.over Y)).obj (S.over Y) :=
      ⟨Functor.whiskerLeft (Over.forget (e.functor.obj Y)).op ψ.hom⟩
    have H₁_1 : Functor.whiskerRight (NatTrans.op e₁.counit) (R.over (e.functor.obj Y)).obj =
        ψ₁.hom ≫ e₁.inverse.op.whiskerLeft φ₁.hom := by
      ext U : 2
      exact congrArg (fun t => NatTrans.app t (op U.unop.left)) H₁
    have H₂_1 : φ₁.hom ≫ e₁.functor.op.whiskerLeft ψ₁.hom ≫
        Functor.whiskerRight (NatTrans.op e₁.unit) (S.over Y).obj = 𝟙 (S.over Y).obj := by
      ext U : 2
      exact congrArg (fun t => NatTrans.app t (op U.unop.left)) H₂
    let eq₁ := SheafOfModules.pushforwardPushforwardEquivalence e₁ φ₁ ψ₁ H₁_1 H₂_1
    haveI : IsIso ((sheafToPresheaf (K.over Y) RingCat.{w}).map φ₁) := by
      change IsIso (Functor.whiskerLeft (Over.forget Y).op φ.hom)
      have : IsIso φ.hom := inferInstanceAs (IsIso ((sheafToPresheaf K RingCat.{w}).map φ))
      infer_instance
    haveI : IsIso φ₁ :=
      isIso_of_fully_faithful (sheafToPresheaf (K.over Y) RingCat.{w}) φ₁
    let F₁ := SheafOfModules.pushforward.{w} φ₁
    haveI : F₁.IsEquivalence := eq₁.isEquivalence_functor
    let η₁ : SheafOfModules.unit (S.over Y) ≅
        F₁.obj (SheafOfModules.unit (R.over (e.functor.obj Y))) :=
      (Stacks.SheafOfModules.ModelFinitePresentation.pushforwardUnitIsoOfIso e₁.functor φ₁).symm
    let F := F₂ ⋙ F₁
    let η : SheafOfModules.unit (S.over Y) ≅ F.obj (SheafOfModules.unit (R.over X)) :=
      η₁ ≪≫ F₁.mapIso η₂
    let isoMX : F.obj (M.over X) ≅ ((SheafOfModules.pushforward.{w} φ).obj M).over Y :=
      (SheafOfModules.fullyFaithfulForget _).preimageIso
        (PresheafOfModules.isoMk (fun _ => Iso.refl _) (by cat_disch))
    exact ⟨F, ⟨inferInstance⟩, η, isoMX⟩
  constructor
  · obtain ⟨q, hq⟩ := hM.1.exists_isLocallyFreeData
    let q' : ((SheafOfModules.pushforward.{w} φ).obj M).LocalGeneratorsData :=
      { I := q.I
        X := fun i => e.inverse.obj (q.X i)
        coversTop := hCovLift (X := q.X) q.coversTop
        generators := fun i =>
          let d := sliceData (q.X i)
          have : d.1.IsEquivalence := d.2.1.down
          ((q.generators i).map d.1 d.2.2.1).ofEpi d.2.2.2.hom }
    have : q'.IsLocallyFreeData := ⟨fun i => by
      dsimp only [q']
      let d := sliceData (q.X i)
      have : d.1.IsEquivalence := d.2.1.down
      refine SheafOfModules.GeneratingSections.isIso_ofEpi_π _ _ ?_
      rw [SheafOfModules.GeneratingSections.map_π_eq]
      have : IsIso (q.generators i).π := hq.isIso i
      infer_instance⟩
    exact q'.isLocallyFree
  · obtain ⟨p, hp⟩ := hM.2.exists_quasicoherentData
    let p' : ((SheafOfModules.pushforward.{w} φ).obj M).QuasicoherentData :=
      { I := p.I
        X := fun i => e.inverse.obj (p.X i)
        coversTop := hCovLift (X := p.X) p.coversTop
        presentation := fun i =>
          let d := sliceData (p.X i)
          have : d.1.IsEquivalence := d.2.1.down
          ((p.presentation i).map d.1 d.2.2.1).ofIsIso d.2.2.2.hom }
    have hp' : p'.IsFinitePresentation := ⟨fun i => by
      dsimp only [p']
      let d := sliceData (p.X i)
      have : d.1.IsEquivalence := d.2.1.down
      have hfi : (p.presentation i).IsFinite := hp.isFinite_presentation i
      have : ((p.presentation i).map d.1 d.2.2.1).IsFinite :=
        { isFiniteType_generators := ⟨hfi.isFiniteType_generators.finite⟩
          isFiniteType_relations := ⟨hfi.isFiniteType_relations.finite⟩ }
      infer_instance⟩
    have : p'.shrink.IsFinitePresentation := ⟨fun i => by
      dsimp only [SheafOfModules.QuasicoherentData.shrink]
      exact hp'.isFinite_presentation i.property.choose⟩
    exact ⟨p'.shrink, inferInstance⟩

end HodgeAtoms.Stack
