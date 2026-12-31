module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.ConcreteCategory.Basic

public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack.CotangentLocal

/-- A square of sheaves of abelian groups is transported along a functor of sites
and identifications of four point functors with the four sheaves: composing points
with a change map, natural and multiplicative in the test object and compatible
with the two arrows, gives a commuting square of sheaf maps, read on points by
the change map and the identifications of the target sheaves. -/
theorem exists_sheafMap_square_of_pointIso
    {C' C : Type*} [Category* C'] [Category* C]
    {J' : GrothendieckTopology C'} {J : GrothendieckTopology C}
    (Φ : C' ⥤ C)
    {H' E' Hhat Ehat : Sheaf J' AddCommGrpCat.{1}}
    {H'' E'' : Sheaf J AddCommGrpCat.{1}}
    (d' : H' ⟶ E') (d : H'' ⟶ E'') (dhat : Hhat ⟶ Ehat)
    {PH' PE' : C'ᵒᵖ ⥤ Type 1} {PH PE : Cᵒᵖ ⥤ Type 1}
    (pH' : PH' ≅ H'.obj ⋙ forget AddCommGrpCat.{1})
    (pE' : PE' ≅ E'.obj ⋙ forget AddCommGrpCat.{1})
    (pH : PH ≅ H''.obj ⋙ forget AddCommGrpCat.{1})
    (pE : PE ≅ E''.obj ⋙ forget AddCommGrpCat.{1})
    (mulH' : ∀ X : C'ᵒᵖ, PH'.obj X → PH'.obj X → PH'.obj X)
    (mulE' : ∀ X : C'ᵒᵖ, PE'.obj X → PE'.obj X → PE'.obj X)
    (mulH : ∀ Y : Cᵒᵖ, PH.obj Y → PH.obj Y → PH.obj Y)
    (mulE : ∀ Y : Cᵒᵖ, PE.obj Y → PE.obj Y → PE.obj Y)
    (addH' : ∀ (X : C'ᵒᵖ) (x y : PH'.obj X),
      pH'.hom.app X (mulH' X x y) =
        pH'.hom.app X x + pH'.hom.app X y)
    (addE' : ∀ (X : C'ᵒᵖ) (x y : PE'.obj X),
      pE'.hom.app X (mulE' X x y) =
        pE'.hom.app X x + pE'.hom.app X y)
    (addH : ∀ (Y : Cᵒᵖ) (x y : PH.obj Y),
      pH.hom.app Y (mulH Y x y) =
        pH.hom.app Y x + pH.hom.app Y y)
    (addE : ∀ (Y : Cᵒᵖ) (x y : PE.obj Y),
      pE.hom.app Y (mulE Y x y) =
        pE.hom.app Y x + pE.hom.app Y y)
    (cH : ∀ X : C'ᵒᵖ, PH'.obj X → PH.obj (Φ.op.obj X))
    (cE : ∀ X : C'ᵒᵖ, PE'.obj X → PE.obj (Φ.op.obj X))
    (hcH_nat : ∀ {X Y : C'ᵒᵖ} (φ : X ⟶ Y) (x : PH'.obj X),
      cH Y (PH'.map φ x) = PH.map (Φ.op.map φ) (cH X x))
    (hcE_nat : ∀ {X Y : C'ᵒᵖ} (φ : X ⟶ Y) (x : PE'.obj X),
      cE Y (PE'.map φ x) = PE.map (Φ.op.map φ) (cE X x))
    (hcH_mul : ∀ (X : C'ᵒᵖ) (x y : PH'.obj X),
      cH X (mulH' X x y) = mulH (Φ.op.obj X) (cH X x) (cH X y))
    (hcE_mul : ∀ (X : C'ᵒᵖ) (x y : PE'.obj X),
      cE X (mulE' X x y) = mulE (Φ.op.obj X) (cE X x) (cE X y))
    (δ' : ∀ X : C'ᵒᵖ, PH'.obj X → PE'.obj X)
    (δ : ∀ Y : Cᵒᵖ, PH.obj Y → PE.obj Y)
    (hnat' : ∀ (X : C'ᵒᵖ) (v : PH'.obj X),
      d'.hom.app X (pH'.hom.app X v) = pE'.hom.app X (δ' X v))
    (hnat : ∀ (Y : Cᵒᵖ) (v : PH.obj Y),
      d.hom.app Y (pH.hom.app Y v) = pE.hom.app Y (δ Y v))
    (hcδ : ∀ (X : C'ᵒᵖ) (x : PH'.obj X), δ (Φ.op.obj X) (cH X x) = cE X (δ' X x))
    (σH : Φ.op ⋙ H''.obj ≅ Hhat.obj)
    (σE : Φ.op ⋙ E''.obj ≅ Ehat.obj)
    (hσ : ∀ (X : C'ᵒᵖ) (s : H''.obj.obj (Φ.op.obj X)),
      dhat.hom.app X (σH.hom.app X s) =
        σE.hom.app X (d.hom.app (Φ.op.obj X) s)) :
    ∃ (l : H' ⟶ Hhat) (r : E' ⟶ Ehat), d' ≫ r = l ≫ dhat ∧
      (∀ (X : C'ᵒᵖ) (x : PH'.obj X),
        l.hom.app X (pH'.hom.app X x) =
          σH.hom.app X (pH.hom.app (Φ.op.obj X) (cH X x))) ∧
      (∀ (X : C'ᵒᵖ) (x : PE'.obj X),
        r.hom.app X (pE'.hom.app X x) =
          σE.hom.app X (pE.hom.app (Φ.op.obj X) (cE X x))) := by
  -- The inverse identifications are additive for the point multiplications.
  have hinvH' : ∀ (X : C'ᵒᵖ) (s t : H'.obj.obj X),
      pH'.inv.app X (s + t) =
        mulH' X (pH'.inv.app X s) (pH'.inv.app X t) := by
    intro X s t
    have e1 : ∀ u : H'.obj.obj X, pH'.hom.app X (pH'.inv.app X u) = u :=
      fun u => by have h : (pH'.inv ≫ pH'.hom).app X = 𝟙 ((H'.obj ⋙ forget AddCommGrpCat.{1}).obj X) := congrArg (fun η : (H'.obj ⋙ forget AddCommGrpCat.{1}) ⟶ (H'.obj ⋙ forget AddCommGrpCat.{1}) => η.app X) pH'.inv_hom_id; exact ConcreteCategory.congr_hom h u
    have e2 : pH'.hom.app X (pH'.inv.app X (s + t)) =
        pH'.hom.app X (mulH' X (pH'.inv.app X s) (pH'.inv.app X t)) := by
      have h2 := addH' X (pH'.inv.app X s) (pH'.inv.app X t)
      rw [e1, e1] at h2
      rw [e1]
      exact h2.symm
    have e3 : ∀ u : PH'.obj X, pH'.inv.app X (pH'.hom.app X u) = u :=
      fun u => by have h : (pH'.hom ≫ pH'.inv).app X = 𝟙 (PH'.obj X) := congrArg (fun η : (PH') ⟶ (PH') => η.app X) pH'.hom_inv_id; exact ConcreteCategory.congr_hom h u
    rw [← e3 (pH'.inv.app X (s + t)), e2, e3]
  have hinvE' : ∀ (X : C'ᵒᵖ) (s t : E'.obj.obj X),
      pE'.inv.app X (s + t) =
        mulE' X (pE'.inv.app X s) (pE'.inv.app X t) := by
    intro X s t
    have e1 : ∀ u : E'.obj.obj X, pE'.hom.app X (pE'.inv.app X u) = u :=
      fun u => by have h : (pE'.inv ≫ pE'.hom).app X = 𝟙 ((E'.obj ⋙ forget AddCommGrpCat.{1}).obj X) := congrArg (fun η : (E'.obj ⋙ forget AddCommGrpCat.{1}) ⟶ (E'.obj ⋙ forget AddCommGrpCat.{1}) => η.app X) pE'.inv_hom_id; exact ConcreteCategory.congr_hom h u
    have e2 : pE'.hom.app X (pE'.inv.app X (s + t)) =
        pE'.hom.app X (mulE' X (pE'.inv.app X s) (pE'.inv.app X t)) := by
      have h2 := addE' X (pE'.inv.app X s) (pE'.inv.app X t)
      rw [e1, e1] at h2
      rw [e1]
      exact h2.symm
    have e3 : ∀ u : PE'.obj X, pE'.inv.app X (pE'.hom.app X u) = u :=
      fun u => by have h : (pE'.hom ≫ pE'.inv).app X = 𝟙 (PE'.obj X) := congrArg (fun η : (PE') ⟶ (PE') => η.app X) pE'.hom_inv_id; exact ConcreteCategory.congr_hom h u
    rw [← e3 (pE'.inv.app X (s + t)), e2, e3]
  -- The transported point maps are additive and vanish at zero.
  have hmidH_add : ∀ (X : C'ᵒᵖ) (s t : H'.obj.obj X),
      pH.hom.app (Φ.op.obj X) (cH X (pH'.inv.app X (s + t))) =
        pH.hom.app (Φ.op.obj X) (cH X (pH'.inv.app X s)) +
          pH.hom.app (Φ.op.obj X) (cH X (pH'.inv.app X t)) := by
    intro X s t
    rw [hinvH', hcH_mul, addH]
  have hmidE_add : ∀ (X : C'ᵒᵖ) (s t : E'.obj.obj X),
      pE.hom.app (Φ.op.obj X) (cE X (pE'.inv.app X (s + t))) =
        pE.hom.app (Φ.op.obj X) (cE X (pE'.inv.app X s)) +
          pE.hom.app (Φ.op.obj X) (cE X (pE'.inv.app X t)) := by
    intro X s t
    rw [hinvE', hcE_mul, addE]
  have hmidH_zero : ∀ X : C'ᵒᵖ,
      pH.hom.app (Φ.op.obj X) (cH X (pH'.inv.app X 0)) = 0 := by
    intro X
    have h00 := hmidH_add X 0 0
    rw [add_zero] at h00
    exact add_eq_left.mp h00.symm
  have hmidE_zero : ∀ X : C'ᵒᵖ,
      pE.hom.app (Φ.op.obj X) (cE X (pE'.inv.app X 0)) = 0 := by
    intro X
    have h00 := hmidE_add X 0 0
    rw [add_zero] at h00
    exact add_eq_left.mp h00.symm
  -- The two sheaf maps.
  let l : H' ⟶ Hhat := { hom := {
    app := fun T => AddCommGrpCat.ofHom {
      toFun := fun s => σH.hom.app T (pH.hom.app _ (cH T (pH'.inv.app T s)))
      map_add' := fun s t => by
        show σH.hom.app T (pH.hom.app (Φ.op.obj T) (cH T (pH'.inv.app T (s + t)))) =
          σH.hom.app T (pH.hom.app (Φ.op.obj T) (cH T (pH'.inv.app T s))) +
            σH.hom.app T (pH.hom.app (Φ.op.obj T) (cH T (pH'.inv.app T t)))
        rw [hmidH_add, map_add]
      map_zero' := by
        show σH.hom.app T (pH.hom.app (Φ.op.obj T) (cH T (pH'.inv.app T 0))) = 0
        rw [hmidH_zero, map_zero] }
    naturality := by
      intro T₁ T₂ φ
      ext s
      have hinv : pH'.inv.app T₂ (H'.obj.map φ s) =
          PH'.map φ (pH'.inv.app T₁ s) := by
        have e1 : ∀ u : H'.obj.obj T₁, pH'.hom.app T₁ (pH'.inv.app T₁ u) = u :=
          fun u => by have h : (pH'.inv ≫ pH'.hom).app T₁ = 𝟙 ((H'.obj ⋙ forget AddCommGrpCat.{1}).obj T₁) := congrArg (fun η : (H'.obj ⋙ forget AddCommGrpCat.{1}) ⟶ (H'.obj ⋙ forget AddCommGrpCat.{1}) => η.app T₁) pH'.inv_hom_id; exact ConcreteCategory.congr_hom h u
        have e3 : ∀ (X : C'ᵒᵖ) (u : PH'.obj X), pH'.inv.app X (pH'.hom.app X u) = u :=
          fun X u => by have h : (pH'.hom ≫ pH'.inv).app X = 𝟙 (PH'.obj X) := congrArg (fun η : (PH') ⟶ (PH') => η.app X) pH'.hom_inv_id; exact ConcreteCategory.congr_hom h u
        have hnat : pH'.hom.app T₂ (PH'.map φ (pH'.inv.app T₁ s)) = H'.obj.map φ s := by
          have h : pH'.hom.app T₂ (PH'.map φ (pH'.inv.app T₁ s)) =
              H'.obj.map φ (pH'.hom.app T₁ (pH'.inv.app T₁ s)) :=
            ConcreteCategory.congr_hom (pH'.hom.naturality φ) _
          rw [e1] at h
          exact h
        rw [← hnat, e3]
      have hnatp : pH.hom.app (Φ.op.obj T₂) (PH.map (Φ.op.map φ) (cH T₁ (pH'.inv.app T₁ s))) =
          H''.obj.map (Φ.op.map φ) (pH.hom.app (Φ.op.obj T₁) (cH T₁ (pH'.inv.app T₁ s))) := by
        have h : PH.map (Φ.op.map φ) ≫ pH.hom.app (Φ.op.obj T₂) =
            pH.hom.app (Φ.op.obj T₁) ≫
              (H''.obj ⋙ forget AddCommGrpCat.{1}).map (Φ.op.map φ) :=
          pH.hom.naturality (Φ.op.map φ)
        exact ConcreteCategory.congr_hom h _
      show σH.hom.app T₂ (pH.hom.app (Φ.op.obj T₂)
          (cH T₂ (pH'.inv.app T₂ (H'.obj.map φ s)))) =
        Hhat.obj.map φ (σH.hom.app T₁ (pH.hom.app (Φ.op.obj T₁)
          (cH T₁ (pH'.inv.app T₁ s))))
      rw [hinv, hcH_nat φ, hnatp]
      exact ConcreteCategory.congr_hom (σH.hom.naturality φ) _ } }
  let r : E' ⟶ Ehat := { hom := {
    app := fun T => AddCommGrpCat.ofHom {
      toFun := fun s => σE.hom.app T (pE.hom.app _ (cE T (pE'.inv.app T s)))
      map_add' := fun s t => by
        show σE.hom.app T (pE.hom.app (Φ.op.obj T) (cE T (pE'.inv.app T (s + t)))) =
          σE.hom.app T (pE.hom.app (Φ.op.obj T) (cE T (pE'.inv.app T s))) +
            σE.hom.app T (pE.hom.app (Φ.op.obj T) (cE T (pE'.inv.app T t)))
        rw [hmidE_add, map_add]
      map_zero' := by
        show σE.hom.app T (pE.hom.app (Φ.op.obj T) (cE T (pE'.inv.app T 0))) = 0
        rw [hmidE_zero, map_zero] }
    naturality := by
      intro T₁ T₂ φ
      ext s
      have hinv : pE'.inv.app T₂ (E'.obj.map φ s) =
          PE'.map φ (pE'.inv.app T₁ s) := by
        have e1 : ∀ u : E'.obj.obj T₁, pE'.hom.app T₁ (pE'.inv.app T₁ u) = u :=
          fun u => by have h : (pE'.inv ≫ pE'.hom).app T₁ = 𝟙 ((E'.obj ⋙ forget AddCommGrpCat.{1}).obj T₁) := congrArg (fun η : (E'.obj ⋙ forget AddCommGrpCat.{1}) ⟶ (E'.obj ⋙ forget AddCommGrpCat.{1}) => η.app T₁) pE'.inv_hom_id; exact ConcreteCategory.congr_hom h u
        have e3 : ∀ (X : C'ᵒᵖ) (u : PE'.obj X), pE'.inv.app X (pE'.hom.app X u) = u :=
          fun X u => by have h : (pE'.hom ≫ pE'.inv).app X = 𝟙 (PE'.obj X) := congrArg (fun η : (PE') ⟶ (PE') => η.app X) pE'.hom_inv_id; exact ConcreteCategory.congr_hom h u
        have hnat : pE'.hom.app T₂ (PE'.map φ (pE'.inv.app T₁ s)) = E'.obj.map φ s := by
          have h : pE'.hom.app T₂ (PE'.map φ (pE'.inv.app T₁ s)) =
              E'.obj.map φ (pE'.hom.app T₁ (pE'.inv.app T₁ s)) :=
            ConcreteCategory.congr_hom (pE'.hom.naturality φ) _
          rw [e1] at h
          exact h
        rw [← hnat, e3]
      have hnatp : pE.hom.app (Φ.op.obj T₂) (PE.map (Φ.op.map φ) (cE T₁ (pE'.inv.app T₁ s))) =
          E''.obj.map (Φ.op.map φ) (pE.hom.app (Φ.op.obj T₁) (cE T₁ (pE'.inv.app T₁ s))) := by
        have h : PE.map (Φ.op.map φ) ≫ pE.hom.app (Φ.op.obj T₂) =
            pE.hom.app (Φ.op.obj T₁) ≫
              (E''.obj ⋙ forget AddCommGrpCat.{1}).map (Φ.op.map φ) :=
          pE.hom.naturality (Φ.op.map φ)
        exact ConcreteCategory.congr_hom h _
      show σE.hom.app T₂ (pE.hom.app (Φ.op.obj T₂)
          (cE T₂ (pE'.inv.app T₂ (E'.obj.map φ s)))) =
        Ehat.obj.map φ (σE.hom.app T₁ (pE.hom.app (Φ.op.obj T₁)
          (cE T₁ (pE'.inv.app T₁ s))))
      rw [hinv, hcE_nat φ, hnatp]
      exact ConcreteCategory.congr_hom (σE.hom.naturality φ) _ } }
  have hl : ∀ (X : C'ᵒᵖ) (x : PH'.obj X),
      l.hom.app X (pH'.hom.app X x) =
        σH.hom.app X (pH.hom.app (Φ.op.obj X) (cH X x)) := by
    intro X x
    have e3 : ∀ u : PH'.obj X, pH'.inv.app X (pH'.hom.app X u) = u :=
      fun u => by have h : (pH'.hom ≫ pH'.inv).app X = 𝟙 (PH'.obj X) := congrArg (fun η : (PH') ⟶ (PH') => η.app X) pH'.hom_inv_id; exact ConcreteCategory.congr_hom h u
    show σH.hom.app X (pH.hom.app (Φ.op.obj X)
      (cH X (pH'.inv.app X (pH'.hom.app X x)))) = _
    rw [e3]
  have hr : ∀ (X : C'ᵒᵖ) (x : PE'.obj X),
      r.hom.app X (pE'.hom.app X x) =
        σE.hom.app X (pE.hom.app (Φ.op.obj X) (cE X x)) := by
    intro X x
    have e3 : ∀ u : PE'.obj X, pE'.inv.app X (pE'.hom.app X u) = u :=
      fun u => by have h : (pE'.hom ≫ pE'.inv).app X = 𝟙 (PE'.obj X) := congrArg (fun η : (PE') ⟶ (PE') => η.app X) pE'.hom_inv_id; exact ConcreteCategory.congr_hom h u
    show σE.hom.app X (pE.hom.app (Φ.op.obj X)
      (cE X (pE'.inv.app X (pE'.hom.app X x)))) = _
    rw [e3]
  have hw : d' ≫ r = l ≫ dhat := by
    ext T s
    have e1 : ∀ u : H'.obj.obj T, pH'.hom.app T (pH'.inv.app T u) = u :=
      fun u => by have h : (pH'.inv ≫ pH'.hom).app T = 𝟙 ((H'.obj ⋙ forget AddCommGrpCat.{1}).obj T) := congrArg (fun η : (H'.obj ⋙ forget AddCommGrpCat.{1}) ⟶ (H'.obj ⋙ forget AddCommGrpCat.{1}) => η.app T) pH'.inv_hom_id; exact ConcreteCategory.congr_hom h u
    show r.hom.app T (d'.hom.app T s) =
      dhat.hom.app T (l.hom.app T s)
    conv_lhs => rw [← e1 s]
    rw [hnat', hr, ← hcδ, ← hnat, ← hσ]
    have hls := hl T (pH'.inv.app T s)
    rw [e1] at hls
    exact congrArg (dhat.hom.app T) hls.symm
  exact ⟨l, r, hw, hl, hr⟩

end HodgeAtoms.Stack.CotangentLocal
