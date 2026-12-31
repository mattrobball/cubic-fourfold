module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Stacks.ProperAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.PointsTopologyRepresentable
public import StacksFrontier.AlgebraicGeometry.Spaces.PointsRepresented
public import StacksFrontier.AlgebraicGeometry.Stacks.ClosureImageValuativePoint
public import StacksFrontier.AlgebraicGeometry.Stacks.QuasiCompactPointRepresentative
import StacksFrontier.AlgebraicGeometry.Stacks.ValuativeExistenceUniversallyClosed
import StacksFrontier.AlgebraicGeometry.Stacks.FieldValuedPointStackMorphismIso
import StacksFrontier.AlgebraicGeometry.Stacks.ClosedSubsetSeparationAlgebraicStack
import StacksFrontier.AlgebraicGeometry.Stacks.Surjective

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u w

private theorem eqToHom_aux {C : Type*} [Category C] {P1 T P2 Q P3 L : C}
    (h1 : P1 = T) (h2 : T = P2) (h3 : P2 = T) (g : T ⟶ Q) (h4 : P3 = Q) (h5 : L = Q) :
    (eqToHom h1 ≫ eqToHom h2) ≫ (eqToHom h3 ≫ g ≫ eqToHom h4.symm) =
      eqToHom h1 ≫ (g ≫ eqToHom h5.symm) ≫ eqToHom (h4.trans h5.symm).symm := by
  cases h1; cases h2; cases h3; cases h4; cases h5; simp

private theorem eqToHom_aux2 {C : Type*} [Category C] {P1 T P2 : C}
    (h1 : P1 = T) (h2 : P2 = T) :
    eqToHom h1.symm ≫ (eqToHom h1 ≫ eqToHom h2.symm) ≫ eqToHom h2 = 𝟙 T := by
  cases h1; cases h2; simp

/-- For a 1-morphism `a` from the algebraic stack of a site object `V` to an algebraic stack
`𝒴` (StacksFrontier, over the big fppf site `B` of `S`), two points of the stack of `V` have
the same image under `a` exactly when there are a site object `T` whose scheme is the spectrum
of a field, a point `l` of it and morphisms `t₁ t₂ : T ⟶ V` sending `l` to the two scheme points
of `V`, such that the composites `h_T ⟶ h_V ⟶ 𝒴` along `t₁` and `t₂` are 2-isomorphic. -/
@[blueprint "def.stack_layer.stacks_bridge.scheme_stack_points_eq_iff"]
theorem pointsMap_schemeStack_eq_iff
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒴 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS} {V : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (a : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS V ⟶ 𝒴)
    (p₁ p₂ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.points B S hS
      (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS V)) :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS a p₁ =
        Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS a p₂ ↔
      ∃ (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (K : Type u) (_ : Field K)
        (_ : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of K))
        (l : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T) (t₁ t₂ : T ⟶ V),
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₁ l =
            Stacks.AlgebraicGeometry.Stack.schemePoint B S hS V p₁ ∧
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₂ l =
            Stacks.AlgebraicGeometry.Stack.schemePoint B S hS V p₂ ∧
          Nonempty (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t₁ ≫ a ≅
            Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t₂ ≫ a) := by
  obtain ⟨q₁, rfl⟩ := Quotient.exists_rep p₁
  obtain ⟨q₂, rfl⟩ := Quotient.exists_rep p₂
  constructor
  · intro h
    have hclass : Stacks.AlgebraicGeometry.Stack.pointClass B S hS 𝒴.val.val
        (Classical.choose 𝒴.property)
        (Stacks.AlgebraicGeometry.Stack.fieldValuedPointMap B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val a.hom.hom q₁) =
        Stacks.AlgebraicGeometry.Stack.pointClass B S hS 𝒴.val.val
        (Classical.choose 𝒴.property)
        (Stacks.AlgebraicGeometry.Stack.fieldValuedPointMap B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val a.hom.hom q₂) := h
    obtain ⟨r, ⟨α₁⟩, ⟨α₂⟩⟩ :=
      (Stacks.AlgebraicGeometry.Stack.class_eq_class_iff_hasCommonExtension B S hS 𝒴.val.val
        (Classical.choose 𝒴.property) _ _).1 hclass
    have hmap : ∀ (q : Stacks.AlgebraicGeometry.Stack.FieldValuedPoint B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val)
        (α : r.obj ⟶ (Stacks.AlgebraicGeometry.Stack.fieldValuedPointMap B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val a.hom.hom q).obj),
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
            (Stacks.AlgebraicGeometry.Stack.fieldValuedPointBaseMap B S hS α ≫
              Stacks.AlgebraicGeometry.Stack.fieldValuedPointSchemeArrow B S hS q)
            (r.isSpec.inv (IsLocalRing.closedPoint r.carrier)) =
          Stacks.AlgebraicGeometry.Stack.schemePointOfField B S hS q := by
      intro q α
      have hsub : Subsingleton ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj q.base) :=
        ⟨fun x y => q.isSpec.schemeIsoToHomeo.injective (Subsingleton.elim _ _)⟩
      change (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
            (Stacks.AlgebraicGeometry.Stack.fieldValuedPointBaseMap B S hS α ≫
              Stacks.AlgebraicGeometry.Stack.fieldValuedPointSchemeArrow B S hS q) _ =
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (eqToHom q.over.symm ≫ q.obj.hom)
            (q.isSpec.inv (IsLocalRing.closedPoint q.carrier))
      have hcomp : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
            (Stacks.AlgebraicGeometry.Stack.fieldValuedPointBaseMap B S hS α ≫
              Stacks.AlgebraicGeometry.Stack.fieldValuedPointSchemeArrow B S hS q)
            (r.isSpec.inv (IsLocalRing.closedPoint r.carrier)) =
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
            (Stacks.AlgebraicGeometry.Stack.fieldValuedPointSchemeArrow B S hS q)
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
              (Stacks.AlgebraicGeometry.Stack.fieldValuedPointBaseMap B S hS α)
              (r.isSpec.inv (IsLocalRing.closedPoint r.carrier))) := by
        exact CategoryTheory.ConcreteCategory.comp_apply _ _ _
      rw [hcomp]
      change (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (eqToHom q.over.symm ≫ q.obj.hom) _ = _
      exact congrArg _ (hsub.elim _ _)
    have key : ∀ (q : Stacks.AlgebraicGeometry.Stack.FieldValuedPoint B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val)
        (α : r.obj ⟶ (Stacks.AlgebraicGeometry.Stack.fieldValuedPointMap B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val a.hom.hom q).obj),
        Nonempty (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS
            (Stacks.AlgebraicGeometry.Stack.fieldValuedPointBaseMap B S hS α ≫
              Stacks.AlgebraicGeometry.Stack.fieldValuedPointSchemeArrow B S hS q) ≫ a ≅
          Stacks.AlgebraicGeometry.Stack.fieldValuedPointStackMorphism B S hS 𝒴 r) := by
      intro q α
      let t : r.base ⟶ V := Stacks.AlgebraicGeometry.Stack.fieldValuedPointBaseMap B S hS α ≫
        Stacks.AlgebraicGeometry.Stack.fieldValuedPointSchemeArrow B S hS q
      let s := Stacks.AlgebraicGeometry.Stack.fieldValuedPointMap B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS r.base).val
        (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t ≫ a).hom.hom
        (Stacks.AlgebraicGeometry.Stack.tautologicalFieldValuedPoint B S hS r.base r.carrier r.isSpec)
      let γ : (Over.map t).obj (Over.mk (𝟙 r.base)) ⟶ q.obj :=
        Over.homMk (Stacks.AlgebraicGeometry.Stack.fieldValuedPointBaseMap B S hS α ≫
          eqToHom q.over.symm) (by
          change (Stacks.AlgebraicGeometry.Stack.fieldValuedPointBaseMap B S hS α ≫
              eqToHom q.over.symm) ≫ q.obj.hom =
            (𝟙 r.base ≫ (Stacks.AlgebraicGeometry.Stack.fieldValuedPointBaseMap B S hS α ≫
              Stacks.AlgebraicGeometry.Stack.fieldValuedPointSchemeArrow B S hS q)) ≫ 𝟙 V
          simp only [Category.id_comp, Category.comp_id,
            Stacks.AlgebraicGeometry.Stack.fieldValuedPointSchemeArrow]
          exact Category.assoc _ _ _)
      have hγleft : γ.left = Stacks.AlgebraicGeometry.Stack.fieldValuedPointBaseMap B S hS α ≫
          eqToHom q.over.symm := rfl
      let β : s.obj ⟶ (Stacks.AlgebraicGeometry.Stack.fieldValuedPointMap B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val a.hom.hom q).obj :=
        a.hom.hom.map γ
      have hbase : (eqToHom s.over ≫ eqToHom r.over.symm) ≫ 𝒴.val.val.p.map α =
          𝒴.val.val.p.map β := by
        have : (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS V).val.val.p.IsHomLift γ.left γ :=
          IsHomLift.map (Over.forget V) γ
        have : 𝒴.val.val.p.IsHomLift γ.left β :=
          BasedFunctor.preserves_isHomLift a.hom.hom γ.left γ
        have hβ : 𝒴.val.val.p.map β = eqToHom s.over ≫ γ.left ≫
            eqToHom ((Stacks.AlgebraicGeometry.Stack.fieldValuedPointMap B S hS
              (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val a.hom.hom q).over.trans
              q.over.symm).symm :=
          IsHomLift.fac' 𝒴.val.val.p γ.left β
        have hα : 𝒴.val.val.p.map α = eqToHom r.over ≫
            Stacks.AlgebraicGeometry.Stack.fieldValuedPointBaseMap B S hS α ≫
            eqToHom (Stacks.AlgebraicGeometry.Stack.fieldValuedPointMap B S hS
              (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val a.hom.hom q).over.symm := by
          simp [Stacks.AlgebraicGeometry.Stack.fieldValuedPointBaseMap]
        rw [hα, hβ, hγleft]
        exact eqToHom_aux s.over r.over.symm r.over _
          (Stacks.AlgebraicGeometry.Stack.fieldValuedPointMap B S hS
            (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val a.hom.hom q).over q.over
      obtain ⟨χ, ⟨hχmap, -⟩, -⟩ := (Classical.choose 𝒴.property).unique_lift α β
        (eqToHom s.over ≫ eqToHom r.over.symm) hbase
      have hχbase : Stacks.AlgebraicGeometry.Stack.fieldValuedPointBaseMap B S hS χ = 𝟙 r.base := by
        simp only [Stacks.AlgebraicGeometry.Stack.fieldValuedPointBaseMap, hχmap]
        exact eqToHom_aux2 s.over r.over
      have e2 : Stacks.AlgebraicGeometry.Stack.fieldValuedPointStackMorphism B S hS 𝒴 s ≅
          Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS
            (Stacks.AlgebraicGeometry.Stack.fieldValuedPointBaseMap B S hS χ) ≫
            Stacks.AlgebraicGeometry.Stack.fieldValuedPointStackMorphism B S hS 𝒴 r :=
        Bicategory.InducedBicategory.isoMk (Bicategory.InducedBicategory.isoMk
          (Stacks.AlgebraicGeometry.Stack.fieldValuedPointMorphismBaseMapIso B S hS 𝒴.val χ))
      have e2 : Stacks.AlgebraicGeometry.Stack.fieldValuedPointStackMorphism B S hS 𝒴 s ≅
          Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS (𝟙 r.base) ≫
            Stacks.AlgebraicGeometry.Stack.fieldValuedPointStackMorphism B S hS 𝒴 r := hχbase ▸ e2
      have hid : Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS (𝟙 r.base) =
          𝟙 (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS r.base) := by
        apply Bicategory.InducedBicategory.hom_ext
        apply Bicategory.InducedBicategory.hom_ext
        exact Stacks.CategoryTheory.BasedCategory.BasedFunctor.ext' (Over.mapId_eq r.base)
      have e2 : Stacks.AlgebraicGeometry.Stack.fieldValuedPointStackMorphism B S hS 𝒴 s ≅
          𝟙 (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS r.base) ≫
            Stacks.AlgebraicGeometry.Stack.fieldValuedPointStackMorphism B S hS 𝒴 r := hid ▸ e2
      have e1 : Stacks.AlgebraicGeometry.Stack.fieldValuedPointStackMorphism B S hS 𝒴 s ≅
          Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t ≫ a :=
        Bicategory.InducedBicategory.isoMk
          (Stacks.AlgebraicGeometry.Stack.twoIso_fieldValuedPointStackMorphism_fieldValuedPointMap
            B S hS 𝒴 r.base r.carrier r.isSpec
            (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t ≫ a))
      exact ⟨e1.symm ≪≫ e2 ≪≫ Bicategory.leftUnitor _⟩
    refine ⟨r.base, r.carrier, inferInstance, r.isSpec,
      r.isSpec.inv (IsLocalRing.closedPoint r.carrier),
      Stacks.AlgebraicGeometry.Stack.fieldValuedPointBaseMap B S hS α₁ ≫
        Stacks.AlgebraicGeometry.Stack.fieldValuedPointSchemeArrow B S hS q₁,
      Stacks.AlgebraicGeometry.Stack.fieldValuedPointBaseMap B S hS α₂ ≫
        Stacks.AlgebraicGeometry.Stack.fieldValuedPointSchemeArrow B S hS q₂,
      hmap q₁ α₁, hmap q₂ α₂, ?_⟩
    exact ⟨(key q₁ α₁).some ≪≫ (key q₂ α₂).some.symm⟩
  · rintro ⟨T, K, hK, hiso, l, t₁, t₂, hl₁, hl₂, ⟨eiso⟩⟩
    let _ : Field K := hK
    let taut := Stacks.AlgebraicGeometry.Stack.tautologicalFieldValuedPoint B S hS T K hiso
    let pt : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.points B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS T) :=
      Stacks.AlgebraicGeometry.Stack.pointClass B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS T).val
        (Classical.choose (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS T).property) taut
    have hpt : ∀ (t : T ⟶ V), Stacks.AlgebraicGeometry.Stack.schemePoint B S hS V
        (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t) pt) =
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t l := by
      intro t
      have hsub : Subsingleton ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T) :=
        ⟨fun x y => hiso.schemeIsoToHomeo.injective (Subsingleton.elim _ _)⟩
      have hl' : l = hiso.inv (IsLocalRing.closedPoint K) := Subsingleton.elim _ _
      have h2 : Stacks.AlgebraicGeometry.Stack.schemePoint B S hS T pt =
          hiso.inv (IsLocalRing.closedPoint K) := by
        change (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (eqToHom (rfl : T = T).symm ≫ 𝟙 T)
            (hiso.inv (IsLocalRing.closedPoint K)) = hiso.inv (IsLocalRing.closedPoint K)
        simp
      have h1 : Stacks.AlgebraicGeometry.Stack.schemePoint B S hS V
          (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
            (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t) pt) =
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
            (Stacks.AlgebraicGeometry.Stack.schemeMapOfFunctor B S hS
              (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t).hom.hom)
            (Stacks.AlgebraicGeometry.Stack.schemePoint B S hS T pt) :=
        Stacks.AlgebraicGeometry.Stack.schemePoint_naturality B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t).hom.hom pt
      have ht : Stacks.AlgebraicGeometry.Stack.schemeMapOfFunctor B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t).hom.hom = t :=
        Stacks.AlgebraicGeometry.Stack.siteMap_schemeStackMap.{u, w} B S hS t
      exact h1.trans ((congrArg (fun k => (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map k
          (Stacks.AlgebraicGeometry.Stack.schemePoint B S hS T pt)) ht).trans
        ((congrArg ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t) h2).trans
          (congrArg ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t) hl'.symm)))
    have hid₁ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t₁) pt = ⟦q₁⟧ :=
      Stacks.AlgebraicGeometry.Stack.schemePoint_injective B S hS V ((hpt t₁).trans hl₁)
    have hid₂ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t₂) pt = ⟦q₂⟧ :=
      Stacks.AlgebraicGeometry.Stack.schemePoint_injective B S hS V ((hpt t₂).trans hl₂)
    have heq : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t₁ ≫ a) pt =
        Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t₂ ≫ a) pt :=
      congrFun (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap_eq_of_hom₂ B S hS eiso.hom) pt
    have hcomp₁ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t₁ ≫ a) pt =
        Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS a
          (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
            (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t₁) pt) :=
      congrFun (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap_comp B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t₁) a) pt
    have hcomp₂ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t₂ ≫ a) pt =
        Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS a
          (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
            (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t₂) pt) :=
      congrFun (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap_comp B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t₂) a) pt
    exact (congrArg (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS a)
        hid₁.symm).trans ((hcomp₁.symm.trans heq).trans
          (hcomp₂.trans (congrArg (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS a)
            hid₂)))

end HodgeAtoms.Stack.StacksBridge
