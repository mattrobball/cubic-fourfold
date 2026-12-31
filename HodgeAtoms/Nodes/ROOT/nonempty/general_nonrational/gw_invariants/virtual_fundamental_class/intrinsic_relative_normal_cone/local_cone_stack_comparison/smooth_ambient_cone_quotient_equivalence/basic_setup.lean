module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheafify
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_quotient_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy_public.IsDualLinearFormsMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.quotient_factorization_is_stack

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

/-- Every slice of the big fppf site over a scheme `X` admits weak sheafification for `Type 0`
and its sheafification equivalences are precisely locally bijective maps. -/
theorem fppfOver_sheafify_and_locallyBijective (X : Scheme.{0}) :
    (∀ T : Over X, HasWeakSheafify ((Scheme.fppfTopology.over X).over T) (Type 0)) ∧
    (∀ T : Over X, ((Scheme.fppfTopology.over X).over T).WEqualsLocallyBijective (Type 0)) := by
  refine ⟨fun T => ?_, fun T => ?_⟩
  · exact (CategoryTheory.GrothendieckTopology.HasCofinalSmallCovers.hasSheafify
      (J := (Scheme.fppfTopology.over X).over T)).isRightAdjoint
  · exact CategoryTheory.GrothendieckTopology.HasCofinalSmallCovers.wEqualsLocallyBijective
      (J := (Scheme.fppfTopology.over X).over T)

/-- On any site with cofinal `w`-small covers, every fibre `sliceQuotientObjects J A B d U`
is locally `w`-small. -/
theorem sliceQuotientObjects_locallySmall {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [J.HasCofinalSmallCovers.{w}]
    (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) (U : C) :
    LocallySmall.{w} (sliceQuotientObjects J A B d U) := by
  constructor
  intro x y
  obtain ⟨ι, Y, f, hf⟩ :=
    CategoryTheory.GrothendieckTopology.HasCofinalSmallCovers.exists_ofArrows_mem.{w}
      (J := J.over U) (Over.mk (𝟙 U))
  let R : Sieve (Over.mk (𝟙 U)) :=
    Sieve.ofObjects (fun (W : {W : Over U // Nonempty (x.torsor.sheaf.obj.obj (op W))}) => W.val)
      (Over.mk (𝟙 U))
  have hcov : R ∈ (J.over U) (Over.mk (𝟙 U)) := x.torsor.coversTop (Over.mk (𝟙 U))
  let ι' : Type w := { i : ι // R (f i) }
  have hS : Sieve.ofArrows (fun i : ι' => Y i.1) (fun i : ι' => f i.1) ∈
      (J.over U) (Over.mk (𝟙 U)) := hf R hcov
  have hY_nonempty : ∀ i : ι', Nonempty (x.torsor.sheaf.obj.obj (op (Y i.1))) := by
    intro i
    rcases i.2 with ⟨W, ⟨h⟩⟩
    exact ⟨x.torsor.sheaf.obj.map h.op (Classical.choice W.2)⟩
  let sec : ∀ i : ι', x.torsor.sheaf.obj.obj (op (Y i.1)) :=
    fun i => Classical.choice (hY_nonempty i)
  have hCovers : (J.over U).CoversTop (fun i : ι' => Y i.1) := by
    intro W
    have hW := (J.over U).pullback_stable (Over.homMk W.hom (by simp) : W ⟶ Over.mk (𝟙 U)) hS
    refine (J.over U).superset_covering ?_ hW
    rintro V g ⟨_, k, _, ⟨i⟩, _⟩
    exact ⟨i, ⟨k⟩⟩
  let evalOn : (x ⟶ y) → (∀ i : ι', y.torsor.sheaf.obj.obj (op (Y i.1))) :=
    fun φ i => φ.toIso.hom.hom.hom.app (op (Y i.1)) (sec i)
  refine small_of_injective (f := evalOn) fun φ₁ φ₂ hφ => ?_
  apply QuotientIso.ext
  apply Iso.ext
  exact Sheaf.Torsor.hom_ext_of_coversTop hCovers sec (fun i => congrFun hφ i)

/-- On a site `(C, J)` with cofinal `w`-small covers, for sheaves `A` and `B` of additive
commutative groups in universe `w`, a morphism `d : A ⟶ B`, a functor `Hval` and functions
`jval`, every fibre of `normalConeQuotientSubstack J A B d Hval jval` is locally `w`-small. -/
theorem normalConeQuotientSubstack_locallySmall {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [J.HasCofinalSmallCovers.{w}]
    (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)
    (Hval : Cᵒᵖ ⥤ Type z) (jval : ∀ T : C, Hval.obj (op T) → B.obj.obj (op T))
    (T : LocallyDiscrete Cᵒᵖ) :
    LocallySmall.{w} ((normalConeQuotientSubstack J A B d Hval jval).obj T) := by
  have hS : LocallySmall.{w} (sliceQuotientObjects J A B d T.as.unop) :=
    sliceQuotientObjects_locallySmall J A B d T.as.unop
  refine ⟨fun x y => ?_⟩
  have : Small.{w} (x.obj ⟶ y.obj) := @LocallySmall.hom_small _ _ hS x.obj y.obj
  exact small_of_injective (f := fun φ : x ⟶ y => φ.hom)
    (fun φ₁ φ₂ h => by cases φ₁; cases φ₂; congr)

/-- Hom-shrinking preserves the groupoid property on fibres of `normalConeQuotientSubstack`. -/
theorem normalConeQuotientSubstack_shrinkHoms_isGroupoid {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [J.HasCofinalSmallCovers.{w}]
    (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)
    (Hval : Cᵒᵖ ⥤ Type z) (jval : ∀ T : C, Hval.obj (op T) → B.obj.obj (op T))
    (T : Cᵒᵖ) :
    letI := normalConeQuotientSubstack_locallySmall J A B d Hval jval
    IsGroupoid ((Pseudofunctor.shrinkHoms.{w}
      (normalConeQuotientSubstack J A B d Hval jval)).obj ⟨T⟩) := by
  let _ := normalConeQuotientSubstack_locallySmall J A B d Hval jval
  have hG : IsGroupoid ((abelianQuotientStack J A B d).obj ⟨T⟩) :=
    inferInstanceAs (IsGroupoid (sliceQuotientObjects J A B d T.unop))
  have hSub : IsGroupoid ((normalConeQuotientSubstack J A B d Hval jval).obj ⟨T⟩) :=
    ⟨fun {x y} f => by
      have : IsIso f.hom := @IsGroupoid.all_isIso _ _ hG _ _ f.hom
      refine ⟨⟨ObjectProperty.homMk (inv f.hom), ?_, ?_⟩⟩
      · have h : f.hom ≫ inv f.hom = 𝟙 x.obj := IsIso.hom_inv_id f.hom
        exact congrArg ObjectProperty.homMk h
      · have h : inv f.hom ≫ f.hom = 𝟙 y.obj := IsIso.inv_hom_id f.hom
        exact congrArg ObjectProperty.homMk h⟩
  refine ⟨fun {x y} f => ?_⟩
  let Qobj := (normalConeQuotientSubstack J A B d Hval jval).obj ⟨T⟩
  have hIso : IsIso ((ShrinkHoms.inverse.{w} Qobj).map f) := @IsGroupoid.all_isIso _ _ hSub _ _ _
  let gInv := @inv _ _ _ _ ((ShrinkHoms.inverse.{w} Qobj).map f) hIso
  refine ⟨⟨(ShrinkHoms.functor.{w} Qobj).map gInv, ?_, ?_⟩⟩
  · apply (ShrinkHoms.inverse.{w} Qobj).map_injective
    erw [CategoryTheory.Functor.map_comp, shrinkHoms_inverse_map_functor_map]
    exact (@IsIso.hom_inv_id _ _ _ _ _ hIso).trans (CategoryTheory.Functor.map_id _ _).symm
  · apply (ShrinkHoms.inverse.{w} Qobj).map_injective
    erw [CategoryTheory.Functor.map_comp, shrinkHoms_inverse_map_functor_map]
    exact (@IsIso.inv_hom_id _ _ _ _ _ hIso).trans (CategoryTheory.Functor.map_id _ _).symm

/-- Hom-shrinking preserves `IsStack` for any locally `w`-small pseudofunctor. -/
theorem shrinkHoms_isStack_of_isStack {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C)
    (Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    [∀ T, LocallySmall.{w} (Q.obj T)]
    (hQ : Q.IsStack J) :
    (Pseudofunctor.shrinkHoms.{w} Q).IsStack J := by
  have hcomp : ∀ {Y' Y Z : C} (g : Y' ⟶ Y) (a : Y ⟶ Z) (ga : Y' ⟶ Z) (hga : g ≫ a = ga)
      (m : (Pseudofunctor.shrinkHoms.{w} Q).obj ⟨op Z⟩),
      (ShrinkHoms.inverse.{w} (Q.obj ⟨op Y'⟩)).map
          (((Pseudofunctor.shrinkHoms.{w} Q).mapComp' a.op.toLoc g.op.toLoc ga.op.toLoc (by aesop)).hom.toNatTrans.app m) =
        (Q.mapComp' a.op.toLoc g.op.toLoc ga.op.toLoc (by aesop)).hom.toNatTrans.app
          ((ShrinkHoms.inverse.{w} (Q.obj ⟨op Z⟩)).obj m) ∧
      (ShrinkHoms.inverse.{w} (Q.obj ⟨op Y'⟩)).map
          (((Pseudofunctor.shrinkHoms.{w} Q).mapComp' a.op.toLoc g.op.toLoc ga.op.toLoc (by aesop)).inv.toNatTrans.app m) =
        (Q.mapComp' a.op.toLoc g.op.toLoc ga.op.toLoc (by aesop)).inv.toNatTrans.app
          ((ShrinkHoms.inverse.{w} (Q.obj ⟨op Z⟩)).obj m) := by
    intro Y' Y Z g a ga hga m
    subst hga
    have h1 : ((Pseudofunctor.shrinkHoms.{w} Q).mapComp' a.op.toLoc g.op.toLoc (g ≫ a).op.toLoc rfl).hom.toNatTrans.app m =
        ((Pseudofunctor.shrinkHoms.{w} Q).mapComp a.op.toLoc g.op.toLoc).hom.toNatTrans.app m := by
      simp [Pseudofunctor.mapComp']; erw [Category.id_comp]
    have h2 : ((Pseudofunctor.shrinkHoms.{w} Q).mapComp' a.op.toLoc g.op.toLoc (g ≫ a).op.toLoc rfl).inv.toNatTrans.app m =
        ((Pseudofunctor.shrinkHoms.{w} Q).mapComp a.op.toLoc g.op.toLoc).inv.toNatTrans.app m := by
      simp [Pseudofunctor.mapComp']; erw [Category.comp_id]
    have h3 : (Q.mapComp' a.op.toLoc g.op.toLoc (g ≫ a).op.toLoc rfl).hom.toNatTrans.app
          ((ShrinkHoms.inverse.{w} (Q.obj ⟨op Z⟩)).obj m) =
        (Q.mapComp a.op.toLoc g.op.toLoc).hom.toNatTrans.app
          ((ShrinkHoms.inverse.{w} (Q.obj ⟨op Z⟩)).obj m) := by
      simp [Pseudofunctor.mapComp']; erw [Category.id_comp]
    have h4 : (Q.mapComp' a.op.toLoc g.op.toLoc (g ≫ a).op.toLoc rfl).inv.toNatTrans.app
          ((ShrinkHoms.inverse.{w} (Q.obj ⟨op Z⟩)).obj m) =
        (Q.mapComp a.op.toLoc g.op.toLoc).inv.toNatTrans.app
          ((ShrinkHoms.inverse.{w} (Q.obj ⟨op Z⟩)).obj m) := by
      simp [Pseudofunctor.mapComp']; erw [Category.comp_id]
    rw [h1, h2, h3, h4]
    exact ⟨shrinkHoms_inverse_map_functor_map _, shrinkHoms_inverse_map_functor_map _⟩
  have hPullHom : ∀ {X₁ X₂ Y Y' : C}
      (M₁ : (Pseudofunctor.shrinkHoms.{w} Q).obj ⟨op X₁⟩)
      (M₂ : (Pseudofunctor.shrinkHoms.{w} Q).obj ⟨op X₂⟩)
      (f₁ : Y ⟶ X₁) (f₂ : Y ⟶ X₂)
      (φ : ((Pseudofunctor.shrinkHoms.{w} Q).map f₁.op.toLoc).toFunctor.obj M₁ ⟶
        ((Pseudofunctor.shrinkHoms.{w} Q).map f₂.op.toLoc).toFunctor.obj M₂)
      (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂)
      (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂),
      (ShrinkHoms.inverse.{w} (Q.obj ⟨op Y'⟩)).map
          (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Pseudofunctor.shrinkHoms.{w} Q)
            φ g gf₁ gf₂ hgf₁ hgf₂) =
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Q)
          (M₁ := (ShrinkHoms.inverse.{w} (Q.obj ⟨op X₁⟩)).obj M₁)
          (M₂ := (ShrinkHoms.inverse.{w} (Q.obj ⟨op X₂⟩)).obj M₂)
          ((ShrinkHoms.inverse.{w} (Q.obj ⟨op Y⟩)).map φ) g gf₁ gf₂ hgf₁ hgf₂ := by
    intro X₁ X₂ Y Y' M₁ M₂ f₁ f₂ φ g gf₁ gf₂ hgf₁ hgf₂
    dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
    have hm1 := CategoryTheory.Functor.map_comp (ShrinkHoms.inverse.{w} (Q.obj ⟨op Y'⟩))
      (((Pseudofunctor.shrinkHoms.{w} Q).mapComp' f₁.op.toLoc g.op.toLoc gf₁.op.toLoc (by aesop)).hom.toNatTrans.app M₁)
      (((Pseudofunctor.shrinkHoms.{w} Q).map g.op.toLoc).toFunctor.map φ ≫
        ((Pseudofunctor.shrinkHoms.{w} Q).mapComp' f₂.op.toLoc g.op.toLoc gf₂.op.toLoc (by aesop)).inv.toNatTrans.app M₂)
    have hm2 := CategoryTheory.Functor.map_comp (ShrinkHoms.inverse.{w} (Q.obj ⟨op Y'⟩))
      (((Pseudofunctor.shrinkHoms.{w} Q).map g.op.toLoc).toFunctor.map φ)
      (((Pseudofunctor.shrinkHoms.{w} Q).mapComp' f₂.op.toLoc g.op.toLoc gf₂.op.toLoc (by aesop)).inv.toNatTrans.app M₂)
    refine hm1.trans ?_
    rw [hm2, (hcomp g f₁ gf₁ hgf₁ M₁).1, (hcomp g f₂ gf₂ hgf₂ M₂).2]
    congr 1
    congr 1
    exact shrinkHoms_inverse_map_functor_map _
  have hPre : (Pseudofunctor.shrinkHoms.{w} Q).IsPrestack J := by
    refine ⟨fun {S} M N => ?_⟩
    let M' : Q.obj ⟨op S⟩ := (ShrinkHoms.inverse.{w} (Q.obj ⟨op S⟩)).obj M
    let N' : Q.obj ⟨op S⟩ := (ShrinkHoms.inverse.{w} (Q.obj ⟨op S⟩)).obj N
    have hSheaf : Presieve.IsSheaf (J.over S) (Q.presheafHom M' N') :=
      (isSheaf_iff_isSheaf_of_type (J.over S) _).mp (hQ.toIsPrestack.isSheaf M' N')
    have hIso : (Pseudofunctor.shrinkHoms.{w} Q).presheafHom M N ⋙ uliftFunctor.{max v' w, w} ≅
        Q.presheafHom M' N' ⋙ uliftFunctor.{max v' w, v'} := by
      refine NatIso.ofComponents (fun T => ?_) (fun {T₁ T₂} f => ?_)
      · refine Equiv.toIso ?_
        refine (Equiv.ulift.trans ?_).trans Equiv.ulift.symm
        exact {
          toFun := fun φ => (ShrinkHoms.inverse.{w} (Q.obj ⟨op T.unop.left⟩)).map φ
          invFun := fun φ => (ShrinkHoms.functor.{w} (Q.obj ⟨op T.unop.left⟩)).map φ
          left_inv := fun φ => by
            apply (ShrinkHoms.inverse.{w} _).map_injective
            exact shrinkHoms_inverse_map_functor_map _
          right_inv := fun φ => shrinkHoms_inverse_map_functor_map _ }
      · ext ⟨φ⟩
        apply ULift.ext
        exact hPullHom M N T₁.unop.hom T₁.unop.hom φ f.unop.left T₂.unop.hom T₂.unop.hom
          (Over.w f.unop) (Over.w f.unop)
    rw [isSheaf_iff_isSheaf_of_type, ← Presieve.isSheaf_comp_uliftFunctor_iff.{w, max v' w}]
    refine Presieve.isSheaf_iso (J.over S) hIso.symm ?_
    exact (Presieve.isSheaf_comp_uliftFunctor_iff.{v', max v' w} (J.over S)).mpr hSheaf
  refine ⟨fun {S} R hR => ⟨fun D => ?_⟩⟩
  let f : ∀ (g : R.arrows.category), g.obj.left ⟶ S := fun g => g.obj.hom
  let D' : Q.DescentData f := {
    obj := fun i => (ShrinkHoms.inverse.{w} (Q.obj ⟨op i.obj.left⟩)).obj (D.obj i)
    hom := fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ =>
      (ShrinkHoms.inverse.{w} (Q.obj ⟨op Y⟩)).map (D.hom q f₁ f₂ hf₁ hf₂)
    pullHom_hom := fun Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ => by
      have h := congrArg (ShrinkHoms.inverse.{w} (Q.obj ⟨op Y'⟩)).map
        (D.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂)
      exact (hPullHom (D.obj i₁) (D.obj i₂) f₁ f₂ (D.hom q f₁ f₂ hf₁ hf₂)
        g gf₁ gf₂ hgf₁ hgf₂).symm.trans h
    hom_self := fun Y q i g hg => by
      have h := congrArg (ShrinkHoms.inverse.{w} (Q.obj ⟨op Y⟩)).map (D.hom_self q g hg)
      exact h.trans (CategoryTheory.Functor.map_id _ _)
    hom_comp := fun Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ => by
      have h := congrArg (ShrinkHoms.inverse.{w} (Q.obj ⟨op Y⟩)).map (D.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃)
      exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans h }
  have hEss := hQ.essSurj_of_sieve R hR
  obtain ⟨x, ⟨e⟩⟩ := hEss.mem_essImage D'
  let x₀ : (Pseudofunctor.shrinkHoms.{w} Q).obj ⟨op S⟩ := (ShrinkHoms.functor.{w} (Q.obj ⟨op S⟩)).obj x
  have hToDescentHom : ∀ {Y : C} (q : Y ⟶ S) {i₁ i₂ : R.arrows.category}
      (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q),
      (ShrinkHoms.inverse.{w} (Q.obj ⟨op Y⟩)).map
          ((((Pseudofunctor.shrinkHoms.{w} Q).toDescentData f).obj x₀).hom q f₁ f₂ hf₁ hf₂) =
        ((Q.toDescentData f).obj x).hom q f₁ f₂ hf₁ hf₂ := by
    intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
    have h₁ : (f i₁).op.toLoc ≫ f₁.op.toLoc = q.op.toLoc := by
      rw [← hf₁]; rfl
    have h₂ : (f i₂).op.toLoc ≫ f₂.op.toLoc = q.op.toLoc := by
      rw [← hf₂]; rfl
    change (ShrinkHoms.inverse.{w} (Q.obj ⟨op Y⟩)).map
        (((Pseudofunctor.shrinkHoms.{w} Q).mapComp' (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc h₁).inv.toNatTrans.app x₀ ≫
          ((Pseudofunctor.shrinkHoms.{w} Q).mapComp' (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc h₂).hom.toNatTrans.app x₀) = _
    refine (CategoryTheory.Functor.map_comp (ShrinkHoms.inverse.{w} (Q.obj ⟨op Y⟩)) _ _).trans ?_
    rw [(hcomp f₁ (f i₁) q hf₁ x₀).2, (hcomp f₂ (f i₂) q hf₂ x₀).1]
    rfl
  refine ⟨x₀, ⟨?_⟩⟩
  refine {
    hom := {
      hom := fun i => (ShrinkHoms.functor.{w} (Q.obj ⟨op i.obj.left⟩)).map (e.hom.hom i)
      comm := fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ => by
        apply (ShrinkHoms.inverse.{w} (Q.obj ⟨op Y⟩)).map_injective
        have hc := e.hom.comm q f₁ f₂ hf₁ hf₂
        have h1 : (ShrinkHoms.inverse.{w} (Q.obj ⟨op Y⟩)).map
            (((Pseudofunctor.shrinkHoms.{w} Q).map f₁.op.toLoc).toFunctor.map
              ((ShrinkHoms.functor.{w} (Q.obj ⟨op i₁.obj.left⟩)).map (e.hom.hom i₁))) =
            (Q.map f₁.op.toLoc).toFunctor.map (e.hom.hom i₁) := by
          exact (shrinkHoms_inverse_map_functor_map _).trans
            (congrArg (Q.map f₁.op.toLoc).toFunctor.map (shrinkHoms_inverse_map_functor_map _))
        have h2 : (ShrinkHoms.inverse.{w} (Q.obj ⟨op Y⟩)).map
            (((Pseudofunctor.shrinkHoms.{w} Q).map f₂.op.toLoc).toFunctor.map
              ((ShrinkHoms.functor.{w} (Q.obj ⟨op i₂.obj.left⟩)).map (e.hom.hom i₂))) =
            (Q.map f₂.op.toLoc).toFunctor.map (e.hom.hom i₂) := by
          exact (shrinkHoms_inverse_map_functor_map _).trans
            (congrArg (Q.map f₂.op.toLoc).toFunctor.map (shrinkHoms_inverse_map_functor_map _))
        refine (CategoryTheory.Functor.map_comp (ShrinkHoms.inverse.{w} (Q.obj ⟨op Y⟩)) _ _).trans ?_
        refine Eq.trans ?_ (CategoryTheory.Functor.map_comp (ShrinkHoms.inverse.{w} (Q.obj ⟨op Y⟩)) _ _).symm
        exact (congrArg (· ≫ _) h1).trans (hc.trans (congrArg₂ (· ≫ ·) (hToDescentHom q f₁ f₂ hf₁ hf₂).symm h2.symm)) }
    inv := {
      hom := fun i => (ShrinkHoms.functor.{w} (Q.obj ⟨op i.obj.left⟩)).map (e.inv.hom i)
      comm := fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ => by
        apply (ShrinkHoms.inverse.{w} (Q.obj ⟨op Y⟩)).map_injective
        have hc := e.inv.comm q f₁ f₂ hf₁ hf₂
        have h1 : (ShrinkHoms.inverse.{w} (Q.obj ⟨op Y⟩)).map
            (((Pseudofunctor.shrinkHoms.{w} Q).map f₁.op.toLoc).toFunctor.map
              ((ShrinkHoms.functor.{w} (Q.obj ⟨op i₁.obj.left⟩)).map (e.inv.hom i₁))) =
            (Q.map f₁.op.toLoc).toFunctor.map (e.inv.hom i₁) := by
          exact (shrinkHoms_inverse_map_functor_map _).trans
            (congrArg (Q.map f₁.op.toLoc).toFunctor.map (shrinkHoms_inverse_map_functor_map _))
        have h2 : (ShrinkHoms.inverse.{w} (Q.obj ⟨op Y⟩)).map
            (((Pseudofunctor.shrinkHoms.{w} Q).map f₂.op.toLoc).toFunctor.map
              ((ShrinkHoms.functor.{w} (Q.obj ⟨op i₂.obj.left⟩)).map (e.inv.hom i₂))) =
            (Q.map f₂.op.toLoc).toFunctor.map (e.inv.hom i₂) := by
          exact (shrinkHoms_inverse_map_functor_map _).trans
            (congrArg (Q.map f₂.op.toLoc).toFunctor.map (shrinkHoms_inverse_map_functor_map _))
        refine (CategoryTheory.Functor.map_comp (ShrinkHoms.inverse.{w} (Q.obj ⟨op Y⟩)) _ _).trans ?_
        refine Eq.trans ?_ (CategoryTheory.Functor.map_comp (ShrinkHoms.inverse.{w} (Q.obj ⟨op Y⟩)) _ _).symm
        exact (congrArg₂ (· ≫ ·) h1 (hToDescentHom q f₁ f₂ hf₁ hf₂)).trans (hc.trans (congrArg (_ ≫ ·) h2.symm)) }
    hom_inv_id := by
      ext i
      change (ShrinkHoms.functor.{w} _).map (e.hom.hom i) ≫ (ShrinkHoms.functor.{w} _).map (e.inv.hom i) = 𝟙 _
      erw [← CategoryTheory.Functor.map_comp]
      exact (congrArg (ShrinkHoms.functor.{w} _).map
        (congrFun (congrArg Pseudofunctor.DescentData.Hom.hom e.hom_inv_id) i)).trans
        (CategoryTheory.Functor.map_id _ _)
    inv_hom_id := by
      ext i
      change (ShrinkHoms.functor.{w} _).map (e.inv.hom i) ≫ (ShrinkHoms.functor.{w} _).map (e.hom.hom i) = 𝟙 _
      erw [← CategoryTheory.Functor.map_comp]
      exact (congrArg (ShrinkHoms.functor.{w} _).map
        (congrFun (congrArg Pseudofunctor.DescentData.Hom.hom e.inv_hom_id) i)).trans
        (CategoryTheory.Functor.map_id _ _) }

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
