module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids

/-! # A morphism of stacks which is an equivalence of total categories is a fibrewise equivalence -/

public section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The unit isomorphisms of two pseudofunctors are compatible with a strong transformation. -/
theorem strongTrans_map_mapId_inv_comp_nat {C : Type*} [Category C]
    {F H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (γ : F ⟶ H) (a : LocallyDiscrete Cᵒᵖ) (y : F.obj a) :
    (γ.app a).toFunctor.map ((F.mapId a).inv.toNatTrans.app y) ≫
      (γ.naturality (𝟙 a)).hom.toNatTrans.app y =
      (H.mapId a).inv.toNatTrans.app ((γ.app a).toFunctor.obj y) := by
  rw [Pseudofunctor.StrongTrans.naturality_id_hom_app γ a y, ← Category.assoc,
    ← Functor.map_comp]
  have hih : (F.mapId a).inv.toNatTrans.app y ≫ (F.mapId a).hom.toNatTrans.app y = 𝟙 y := by
    simp
  rw [hih]
  exact (congrArg (fun k => k ≫ _) ((γ.app a).toFunctor.map_id y)).trans (Category.id_comp _)

/-- A morphism of stacks in groupoids is a fibrewise equivalence if the functor it induces on total
categories is an equivalence. -/
theorem isFiberwiseEquiv_of_map_isEquivalence
    {V L : StackInGroupoids.{u}} (e : StackInGroupoids.Hom V L)
    (he : (Pseudofunctor.CoGrothendieck.map e).IsEquivalence) :
    e.IsFiberwiseEquiv := by
  rw [TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T
  let F := (e.app ⟨op T⟩).toFunctor
  let vId := (V.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans
  let vIdH := (V.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans
  let lId := (L.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans
  let lIdH := (L.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans
  have hFaithful : F.Faithful := ⟨fun {v₁ v₂} φ₁ φ₂ hφ => by
    let m₁ : (⟨T, v₁⟩ : V.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨T, v₂⟩ :=
      { base := 𝟙 T, fiber := φ₁ ≫ vId.app v₂ }
    let m₂ : (⟨T, v₁⟩ : V.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨T, v₂⟩ :=
      { base := 𝟙 T, fiber := φ₂ ≫ vId.app v₂ }
    have hm : (Pseudofunctor.CoGrothendieck.map e).map m₁ =
        (Pseudofunctor.CoGrothendieck.map e).map m₂ := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
      dsimp [Pseudofunctor.CoGrothendieck.map, m₁, m₂, F]
      simp only [Functor.map_comp, Category.assoc]
      exact (congrArg (fun k => k ≫ _) hφ).trans (Category.comp_id _).symm
    have h12 := (Pseudofunctor.CoGrothendieck.map e).map_injective hm
    have hfib : m₁.fiber = m₂.fiber := by
      simpa using Pseudofunctor.CoGrothendieck.Hom.congr h12
    exact (cancel_mono (vId.app v₂)).mp hfib⟩
  have hFull : F.Full := ⟨fun {v₁ v₂} ψ => by
    let g : (Pseudofunctor.CoGrothendieck.map e).obj ⟨T, v₁⟩ ⟶
        (Pseudofunctor.CoGrothendieck.map e).obj ⟨T, v₂⟩ :=
      { base := 𝟙 T, fiber := ψ ≫ lId.app (F.obj v₂) }
    obtain ⟨m, hm⟩ := (Pseudofunctor.CoGrothendieck.map e).map_surjective g
    have hb : m.base = 𝟙 T := congrArg Pseudofunctor.CoGrothendieck.Hom.base hm
    have haux : ∀ (mb : T ⟶ T)
        (mf : v₁ ⟶ (V.toSchPseudofunctor.map mb.op.toLoc).toFunctor.obj v₂)
        (hmb : mb = 𝟙 T)
        (hm' : (Pseudofunctor.CoGrothendieck.map e).map
          ({ base := mb, fiber := mf } :
            (⟨T, v₁⟩ : V.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨T, v₂⟩) = g),
        ∃ φ : v₁ ⟶ v₂, F.map φ = ψ := by
      intro mb mf hmb hm'
      subst hmb
      let φ : v₁ ⟶ v₂ := mf ≫ vIdH.app v₂
      refine ⟨φ, ?_⟩
      have hfib_eq : (e.app ⟨op T⟩).toFunctor.map mf ≫
          (e.naturality (𝟙 (⟨op T⟩ : LocallyDiscrete Schemeᵒᵖ))).hom.toNatTrans.app v₂ =
          ψ ≫ lId.app (F.obj v₂) := by
        have h := Pseudofunctor.CoGrothendieck.Hom.congr hm'
        dsimp [g, Pseudofunctor.CoGrothendieck.map] at h
        exact h.trans (Category.comp_id _)
      have hmf_eq : mf = φ ≫ vId.app v₂ := by
        change mf = (mf ≫ vIdH.app v₂) ≫ vId.app v₂
        have hhi : vIdH.app v₂ ≫ vId.app v₂ = 𝟙 _ := by
          dsimp [vIdH, vId]; simp
        exact (Category.comp_id mf).symm.trans
          ((congrArg (mf ≫ ·) hhi.symm).trans (Category.assoc _ _ _).symm)
      have hleft : (e.app ⟨op T⟩).toFunctor.map mf ≫
          (e.naturality (𝟙 (⟨op T⟩ : LocallyDiscrete Schemeᵒᵖ))).hom.toNatTrans.app v₂ =
          F.map φ ≫ lId.app (F.obj v₂) := by
        calc (e.app ⟨op T⟩).toFunctor.map mf ≫
                (e.naturality (𝟙 (⟨op T⟩ : LocallyDiscrete Schemeᵒᵖ))).hom.toNatTrans.app v₂
            = (e.app ⟨op T⟩).toFunctor.map (φ ≫ vId.app v₂) ≫
                (e.naturality (𝟙 (⟨op T⟩ : LocallyDiscrete Schemeᵒᵖ))).hom.toNatTrans.app v₂ :=
              congrArg (fun k => (e.app ⟨op T⟩).toFunctor.map k ≫ _) hmf_eq
          _ = F.map φ ≫ ((e.app ⟨op T⟩).toFunctor.map (vId.app v₂) ≫
                (e.naturality (𝟙 (⟨op T⟩ : LocallyDiscrete Schemeᵒᵖ))).hom.toNatTrans.app v₂) := by
              rw [Functor.map_comp, Category.assoc]
          _ = F.map φ ≫ lId.app (F.obj v₂) := by
              congr 1
              exact strongTrans_map_mapId_inv_comp_nat e ⟨op T⟩ v₂
      exact (cancel_mono (lId.app (F.obj v₂))).mp (hleft.symm.trans hfib_eq)
    exact haux m.base m.fiber hb hm⟩
  have hEssSurj : F.EssSurj := ⟨fun w => by
    let x := (Pseudofunctor.CoGrothendieck.map e).objPreimage ⟨T, w⟩
    let α : (Pseudofunctor.CoGrothendieck.map e).obj x ≅ ⟨T, w⟩ :=
      (Pseudofunctor.CoGrothendieck.map e).objObjPreimageIso ⟨T, w⟩
    let uIso : x.base ≅ T :=
      (Pseudofunctor.CoGrothendieck.forget L.toSchPseudofunctor).mapIso α
    let v' : V.toSchPseudofunctor.obj ⟨op T⟩ :=
      (V.toSchPseudofunctor.map uIso.inv.op.toLoc).toFunctor.obj x.fiber
    let c : (⟨T, v'⟩ : V.toSchPseudofunctor.CoGrothendieck) ⟶ x :=
      { base := uIso.inv, fiber := 𝟙 v' }
    let k : (⟨T, F.obj v'⟩ : L.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨T, w⟩ :=
      (Pseudofunctor.CoGrothendieck.map e).map c ≫ α.hom
    have hk_base : k.base = 𝟙 T := by
      dsimp [k, c, uIso]
      exact uIso.inv_hom_id
    let iso_hom : F.obj v' ⟶ w :=
      k.fiber ≫ eqToHom (by rw [hk_base]; rfl) ≫ lIdH.app w
    have : IsGroupoid (L.toSchPseudofunctor.obj ⟨op T⟩) := L.isGroupoid T
    exact ⟨v', ⟨asIso iso_hom⟩⟩⟩
  exact {}

end HodgeAtoms.Stack
