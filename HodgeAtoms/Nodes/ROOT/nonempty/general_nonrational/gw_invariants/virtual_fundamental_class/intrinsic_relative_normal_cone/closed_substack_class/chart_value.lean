module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.closed_substack_class.roof_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.roof_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.value

/-!
# The class of a point of a chart in the homology of the dual complex

A comparison of the quotient stack of an arrow on a slice site with the restriction of the Picard
stack of a complex, given by a roof, acts on classes by a map of homology sheaves.
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

/-- Maps of cokernels are equal when they agree on the target of the arrow. -/
private theorem roof_cokernel_eq {S : Type*} [Category* S] [HasZeroMorphisms S] [HasCokernels S]
    {r a b d : Arrow S} (l : r ⟶ a) (m : r ⟶ b) (e : b ⟶ d) {H : S} (Θ : cokernel a.hom ⟶ H)
    (Γ : cokernel d.hom ⟶ H)
    (h : l.right ≫ cokernel.π a.hom ≫ Θ = m.right ≫ e.right ≫ cokernel.π d.hom ≫ Γ) :
    cokernel.map r.hom a.hom l.left l.right l.w.symm.symm ≫ Θ =
      cokernel.map r.hom b.hom m.left m.right m.w.symm.symm ≫
        cokernel.map b.hom d.hom e.left e.right e.w.symm.symm ≫ Γ := by
  apply (cancel_epi (cokernel.π r.hom)).1
  rw [cokernel.π_desc_assoc, cokernel.π_desc_assoc, Category.assoc, Category.assoc,
    cokernel.π_desc_assoc, Category.assoc]
  exact h

/-- A composite of images under a functor, regrouped. -/
private theorem comp_map_eq {S S' : Type*} [Category* S] [Category* S'] (R : S ⥤ S')
    {X₀ Y : S'} {X₁ X₂ X₃ X₄ X₅ : S} (s : X₀ ⟶ R.obj X₁) (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃)
    (p : X₃ ⟶ X₄) (g : X₄ ⟶ X₅) {z : X₂ ⟶ X₅} (hz : b ≫ p ≫ g = z) {e : X₀ ⟶ R.obj X₃}
    (he : e = s ≫ R.map (a ≫ b)) {q : R.obj X₃ ⟶ Y} {c : Y ⟶ R.obj X₄}
    (hq : q ≫ c = R.map p) : s ≫ R.map a ≫ R.map z = e ≫ q ≫ c ≫ R.map g := by
  subst hz he
  rw [reassoc_of% hq]
  simp only [Functor.map_comp, Category.assoc]

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {V : C}
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify (J.over V) AddCommGrpCat.{w}]
  [∀ W : Over V, HasWeakSheafify ((J.over V).over W) (Type w)]
  [∀ W : Over V, ((J.over V).over W).WEqualsLocallyBijective (Type w)]
  {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
  (G₁ : A ⥤ B) (G₂ : B ⥤ Sheaf (J.over V) AddCommGrpCat.{w}) (G₃ : A ⥤ Sheaf J AddCommGrpCat.{w})
  [G₁.Additive] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  [G₃.Additive] [PreservesFiniteLimits G₃] [PreservesFiniteColimits G₃]

/-- Let `K` represent an object `Z`, and let a roof from an arrow `d` to the image of the good
truncation of `K` under an exact functor `G₁` represent the truncation of a map `θ` from the
two-term complex of `d` to the image of `Z`. On the slice site over `V` let a map from the quotient
stack of `d` to the restriction of the Picard stack of the complex of sheaves of `K` be a composite
of a map which completes the roof with the comparison on the slice. Then the image of an object `y`
in the homology in degree one of the sheaf object of `Z` is the image of the class of `y` under the
map which `θ` induces. -/
theorem quotientObjectValue_of_chart_roof
    (σ : G₁ ⋙ G₂ ≅ G₃ ⋙ J.overPullback AddCommGrpCat.{w} V) (K : CochainComplex A ℤ)
    {Z : DerivedCategory A} (eK : DerivedCategory.Q.obj K ≅ Z) {r d : Arrow B} (l : r ⟶ d)
    (m : r ⟶ G₁.mapArrow.obj ((goodTruncationArrow A).obj K))
    {iso : DerivedCategory.Q.obj ((cochainDoubleFunctor B 0).obj
        (G₁.mapArrow.obj ((goodTruncationArrow A).obj K))) ≅
      (DerivedCategory.TStructure.t.truncGE 0 ⋙ DerivedCategory.TStructure.t.truncLE 1).obj
        (G₁.mapDerivedCategory.obj Z)}
    (h : isGoodTruncationComparison ((G₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      (G₁.mapDerivedCategory.obj Z)
      (G₁.mapDerivedCategoryFactors.symm.app K ≪≫ G₁.mapDerivedCategory.mapIso eK)
      (G₁.mapArrow.obj ((goodTruncationArrow A).obj K)) (goodTruncationArrowMapIso G₁ K) iso)
    (δ : DerivedCategory.Q.obj ((cochainDoubleFunctor B 0).obj d) ⟶
      (DerivedCategory.TStructure.t.truncGE 0 ⋙ DerivedCategory.TStructure.t.truncLE 1).obj
        (DerivedCategory.Q.obj ((cochainDoubleFunctor B 0).obj d)))
    (hδ : δ ≫ (DerivedCategory.TStructure.t.truncLEι 1).app
        ((DerivedCategory.TStructure.t.truncGE 0).obj
          (DerivedCategory.Q.obj ((cochainDoubleFunctor B 0).obj d))) =
      (DerivedCategory.TStructure.t.truncGEπ 0).app
        (DerivedCategory.Q.obj ((cochainDoubleFunctor B 0).obj d)))
    (θ : DerivedCategory.Q.obj ((cochainDoubleFunctor B 0).obj d) ⟶ G₁.mapDerivedCategory.obj Z)
    (hθ : DerivedCategory.Q.map ((cochainDoubleFunctor B 0).map l) ≫ δ ≫
        (DerivedCategory.TStructure.t.truncGE 0 ⋙ DerivedCategory.TStructure.t.truncLE 1).map θ =
      DerivedCategory.Q.map ((cochainDoubleFunctor B 0).map m) ≫ iso.hom)
    {t : Arrow (Sheaf J AddCommGrpCat.{w})}
    (ht : (goodTruncationArrow (Sheaf J AddCommGrpCat.{w})).obj
      ((G₃.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅ t)
    {e : G₂.mapArrow.obj (G₁.mapArrow.obj ((goodTruncationArrow A).obj K)) ≅
      (J.overPullback AddCommGrpCat.{w} V).mapArrow.obj t}
    (he : e.hom.right = σ.hom.app (kernel (K.d 1 2)) ≫
      (J.overPullback AddCommGrpCat.{w} V).map
        ((goodTruncationArrowMapIso G₃ K).hom.right ≫ ht.hom.right))
    {left : abelianQuotientStack (J.over V) (G₂.obj r.left) (G₂.obj r.right) (G₂.map r.hom) ⟶
      abelianQuotientStack (J.over V) (G₂.obj d.left) (G₂.obj d.right) (G₂.map d.hom)}
    {right : abelianQuotientStack (J.over V) (G₂.obj r.left) (G₂.obj r.right) (G₂.map r.hom) ⟶
      abelianQuotientStack (J.over V)
        (G₂.mapArrow.obj (G₁.mapArrow.obj ((goodTruncationArrow A).obj K))).left
        (G₂.mapArrow.obj (G₁.mapArrow.obj ((goodTruncationArrow A).obj K))).right
        (G₂.mapArrow.obj (G₁.mapArrow.obj ((goodTruncationArrow A).obj K))).hom}
    {F : abelianQuotientStack (J.over V) (G₂.obj d.left) (G₂.obj d.right) (G₂.map d.hom) ⟶
      abelianQuotientStack (J.over V)
        (G₂.mapArrow.obj (G₁.mapArrow.obj ((goodTruncationArrow A).obj K))).left
        (G₂.mapArrow.obj (G₁.mapArrow.obj ((goodTruncationArrow A).obj K))).right
        (G₂.mapArrow.obj (G₁.mapArrow.obj ((goodTruncationArrow A).obj K))).hom}
    {G : abelianQuotientStack (J.over V)
        (G₂.mapArrow.obj (G₁.mapArrow.obj ((goodTruncationArrow A).obj K))).left
        (G₂.mapArrow.obj (G₁.mapArrow.obj ((goodTruncationArrow A).obj K))).right
        (G₂.mapArrow.obj (G₁.mapArrow.obj ((goodTruncationArrow A).obj K))).hom ⟶
      (Over.forget V).op.toPseudofunctor.comp (abelianQuotientStack J t.left t.right t.hom)}
    (hF : Nonempty (left ≫ F ≅ right))
    (hG : isPicardQuotientSliceComparison J V t
      (G₂.mapArrow.obj (G₁.mapArrow.obj ((goodTruncationArrow A).obj K))) e G)
    (W : Over V)
    (hl : (left.app ⟨op W⟩).toFunctor =
      QuotientObject.slicePushforward (G₂.mapArrow.map l).left (G₂.mapArrow.map l).right
        (G₂.mapArrow.map l).w.symm W)
    (hm : (right.app ⟨op W⟩).toFunctor =
      QuotientObject.slicePushforward (G₂.mapArrow.map m).left (G₂.mapArrow.map m).right
        (G₂.mapArrow.map m).w.symm W)
    (hE : (left.app ⟨op W⟩).toFunctor.IsEquivalence)
    (γ : cokernel t.hom ⟶ (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj
      (G₃.mapDerivedCategory.obj Z))
    (hγ : ht.hom.right ≫ cokernel.π t.hom ≫ γ =
      derivedCycleClass ((G₃.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          (kernel.ι (((G₃.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d 1 2))
          (kernel.condition _) ≫
        (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map
          (G₃.mapDerivedCategoryFactors.inv.app K ≫ G₃.mapDerivedCategory.map eK.hom))
    (Θ : cokernel (G₂.map d.hom) ⟶ (J.overPullback AddCommGrpCat.{w} V).obj
      ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj
        (G₃.mapDerivedCategory.obj Z)))
    (hΘ : cokernel.π (G₂.map d.hom) ≫ Θ =
      G₂.map (derivedCycleClass ((cochainDoubleFunctor B 0).obj d) (doubleInclusion d)
          (doubleInclusion_d d) ≫ (DerivedCategory.homologyFunctor B 1).map θ) ≫
        homologySquare G₁ G₂ G₃ (J.overPullback AddCommGrpCat.{w} V) σ Z)
    (y : sliceQuotientObjects (J.over V) (G₂.obj d.left) (G₂.obj d.right) (G₂.map d.hom) W) :
    quotientObjectValue γ W.left (show sliceQuotientObjects J t.left t.right t.hom W.left from
        ((F ≫ G).app ⟨op W⟩).toFunctor.obj y) =
      Θ.hom.app (op W) (quotientObjectClass W y) := by
  let R := J.overPullback AddCommGrpCat.{w} V
  have hE' : (QuotientObject.slicePushforward (G₂.mapArrow.map l).left (G₂.mapArrow.map l).right
      (G₂.mapArrow.map l).w.symm W).IsEquivalence := hl ▸ hE
  obtain ⟨c, h₁, h₂⟩ := exists_class_of_restricted_roof (r := G₂.mapArrow.obj r)
    (a := G₂.mapArrow.obj d) (G₂.mapArrow.map l) (G₂.mapArrow.map m) hF hG W hl hm hE' y
    (cokernelComparison t.hom R) (π_comp_cokernelComparison t.hom R)
  have h₃ := roof_cokernel_eq (G₂.mapArrow.map l) (G₂.mapArrow.map m) e.hom Θ
    (cokernelComparison t.hom R ≫ R.map γ) (by
      refine (congrArg (G₂.map l.right ≫ ·) hΘ).trans
        ((roof_square_class G₁ G₂ G₃ R σ K eK l m h δ hδ θ hθ).trans
          (congrArg (G₂.map m.right ≫ ·) ?_))
      exact comp_map_eq R _ _ _ _ _ hγ he (π_comp_cokernelComparison t.hom R))
  have h₄ := ConcreteCategory.congr_hom (congrArg (fun q => q.hom.app (op W)) h₃) c
  rw [quotientObjectValue_eq, ← h₂, ← h₁]
  exact h₄.symm

end HodgeAtoms.Stack
