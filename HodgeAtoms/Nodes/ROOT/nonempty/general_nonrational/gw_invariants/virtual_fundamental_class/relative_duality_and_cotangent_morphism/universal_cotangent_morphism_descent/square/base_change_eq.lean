module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.projection_morphism_monoidal_mate_square
public import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms.Stack

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-- Compatibility of the differential--projection--trace composite with a
cartesian base-change square of monoidal pullback/pushforward adjunctions:
an abstract mate-square computation. -/
theorem compositeBaseChangeEq
    {𝒮 : Type u₁} {𝒳 : Type u₂} {𝒯 : Type u₃} {𝒲 : Type u₄}
    [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] [Category.{v₃} 𝒯] [Category.{v₄} 𝒲]
    [MonoidalCategory 𝒮] [MonoidalCategory 𝒳] [MonoidalCategory 𝒯] [MonoidalCategory 𝒲]
    [BraidedCategory 𝒮] [BraidedCategory 𝒳] [BraidedCategory 𝒯] [BraidedCategory 𝒲]
    (Lf : 𝒮 ⥤ 𝒳) (Rf : 𝒳 ⥤ 𝒮) (Lg : 𝒮 ⥤ 𝒯) (Lp : 𝒳 ⥤ 𝒲) (Lq : 𝒯 ⥤ 𝒲) (Rq : 𝒲 ⥤ 𝒯)
    [Lf.Monoidal] [Lg.Monoidal] [Lq.Monoidal] [Lp.Braided]
    (af : Lf ⊣ Rf) (aq : Lq ⊣ Rq)
    (θ : Lg ⋙ Lq ≅ Lf ⋙ Lp) [NatTrans.IsMonoidal θ.hom]
    (A H Lᵤ : 𝒳) (H' : 𝒲) (K : 𝒮) (ℓ : Lp.obj H ⟶ H')
    (d : A ⟶ Lᵤ) (c : Lf.obj K ⟶ Lᵤ) [IsIso c]
    (trace : Rf.obj H ⟶ 𝟙_ 𝒮) (trace' : Rq.obj H' ⟶ 𝟙_ 𝒯)
    (u : Lg.obj (𝟙_ 𝒮) ⟶ 𝟙_ 𝒯)
    (htrace : (mateEquiv af aq θ.hom).app H ≫ Rq.map ℓ ≫ trace' = Lg.map trace ≫ u)
    (hu : (Functor.Monoidal.μIso Lg (𝟙_ 𝒮) K).hom ≫ Lg.map (λ_ K).hom =
      (u ▷ Lg.obj K) ≫ (λ_ (Lg.obj K)).hom)
    [IsIso (af.homEquiv _ _ ((Functor.Monoidal.μIso Lf (Rf.obj H) K).inv ≫
      tensorHom (af.counit.app H) (𝟙 (Lf.obj K))))]
    [IsIso (aq.homEquiv _ _ ((Functor.Monoidal.μIso Lq (Rq.obj H') (Lg.obj K)).inv ≫
      tensorHom (aq.counit.app H') (𝟙 (Lq.obj (Lg.obj K)))))] :
    (let γ := af.homEquiv _ _ ((Functor.Monoidal.μIso Lf (Rf.obj H) K).inv ≫
      tensorHom (af.counit.app H) (𝟙 (Lf.obj K)))
     let γ' := aq.homEquiv _ _ ((Functor.Monoidal.μIso Lq (Rq.obj H') (Lg.obj K)).inv ≫
      tensorHom (aq.counit.app H') (𝟙 (Lq.obj (Lg.obj K))))
     let b := mateEquiv af aq θ.hom
     let c' := θ.hom.app K ≫ Lp.map c
     haveI : IsIso c' := by
       rw [show c' = θ.hom.app K ≫ Lp.map c from rfl]
       infer_instance
     Lg.map (Rf.map ((β_ A H).hom ≫ (H ◁ (d ≫ inv c))) ≫ inv γ ≫
        ((trace ▷ K) ≫ (λ_ K).hom)) =
      b.app (A ⊗ H) ≫ Rq.map (Functor.OplaxMonoidal.δ Lp A H ≫ (Lp.obj A ◁ ℓ)) ≫
        Rq.map ((β_ (Lp.obj A) H').hom ≫ (H' ◁ (Lp.map d ≫ inv c'))) ≫
        inv γ' ≫ ((trace' ▷ Lg.obj K) ≫ (λ_ (Lg.obj K)).hom)) := by
  intro γ γ' b c'
  have key := projectionMorphismMonoidalMateSquare Lf Rf Lg Lp Lq Rq af aq θ H K
  -- Basic inverse facts
  have hinvγ : Lg.map (inv γ) ≫ Lg.map γ =
      𝟙 (Lg.obj (Rf.obj ((𝟭 𝒳).obj H ⊗ Lf.obj K))) := by
    rw [← Functor.map_comp, IsIso.inv_hom_id, Functor.map_id]
  have hinvγ' : γ' ≫ inv γ' = 𝟙 (Rq.obj H' ⊗ Lg.obj K) := IsIso.hom_inv_id γ'
  -- Key relation, left-composed with the inverse of the projection on the source side
  have hkey' :
      b.app (H ⊗ Lf.obj K) ≫ Rq.map ((Functor.Monoidal.μIso Lp H (Lf.obj K)).inv ≫
        tensorHom (𝟙 (Lp.obj H)) (θ.inv.app K)) =
      Lg.map (inv γ) ≫ (Functor.Monoidal.μIso Lg (Rf.obj H) K).inv ≫
        tensorHom (b.app H) (𝟙 (Lg.obj K)) ≫
        aq.homEquiv _ _ ((Functor.Monoidal.μIso Lq (Rq.obj (Lp.obj H)) (Lg.obj K)).inv ≫
          tensorHom (aq.counit.app (Lp.obj H)) (𝟙 (Lq.obj (Lg.obj K)))) := by
    calc b.app (H ⊗ Lf.obj K) ≫ Rq.map ((Functor.Monoidal.μIso Lp H (Lf.obj K)).inv ≫
          tensorHom (𝟙 (Lp.obj H)) (θ.inv.app K))
        = (Lg.map (inv γ) ≫ Lg.map γ) ≫
            (b.app (H ⊗ Lf.obj K) ≫ Rq.map ((Functor.Monoidal.μIso Lp H (Lf.obj K)).inv ≫
              tensorHom (𝟙 (Lp.obj H)) (θ.inv.app K))) := by
          simp [hinvγ]
      _ = Lg.map (inv γ) ≫ (Lg.map γ ≫
            (b.app (H ⊗ Lf.obj K) ≫ Rq.map ((Functor.Monoidal.μIso Lp H (Lf.obj K)).inv ≫
              tensorHom (𝟙 (Lp.obj H)) (θ.inv.app K)))) := by
          simp only [Category.assoc]
      _ = Lg.map (inv γ) ≫
            ((Functor.Monoidal.μIso Lg (Rf.obj H) K).inv ≫
              tensorHom (b.app H) (𝟙 (Lg.obj K)) ≫
              aq.homEquiv _ _ ((Functor.Monoidal.μIso Lq (Rq.obj (Lp.obj H)) (Lg.obj K)).inv ≫
                tensorHom (aq.counit.app (Lp.obj H)) (𝟙 (Lq.obj (Lg.obj K))))) := by
          rw [key]
      _ = Lg.map (inv γ) ≫ (Functor.Monoidal.μIso Lg (Rf.obj H) K).inv ≫
            tensorHom (b.app H) (𝟙 (Lg.obj K)) ≫
            aq.homEquiv _ _ ((Functor.Monoidal.μIso Lq (Rq.obj (Lp.obj H)) (Lg.obj K)).inv ≫
              tensorHom (aq.counit.app (Lp.obj H)) (𝟙 (Lq.obj (Lg.obj K)))) := by
          simp only [Category.assoc]
  -- Naturality of the target projection in the object
  have hγnat :
      aq.homEquiv _ _ ((Functor.Monoidal.μIso Lq (Rq.obj (Lp.obj H)) (Lg.obj K)).inv ≫
          tensorHom (aq.counit.app (Lp.obj H)) (𝟙 (Lq.obj (Lg.obj K)))) ≫
        Rq.map (tensorHom ℓ (𝟙 (Lq.obj (Lg.obj K)))) =
      tensorHom (Rq.map ℓ) (𝟙 (Lg.obj K)) ≫ γ' := by
    let X := Rq.obj (Lp.obj H) ⊗ Lg.obj K
    let X' := Rq.obj H' ⊗ Lg.obj K
    let Y' := H' ⊗ Lq.obj (Lg.obj K)
    let h0 := (Functor.Monoidal.μIso Lq (Rq.obj (Lp.obj H)) (Lg.obj K)).inv ≫
      tensorHom (aq.counit.app (Lp.obj H)) (𝟙 (Lq.obj (Lg.obj K)))
    let h1 := (Functor.Monoidal.μIso Lq (Rq.obj H') (Lg.obj K)).inv ≫
      tensorHom (aq.counit.app H') (𝟙 (Lq.obj (Lg.obj K)))
    have hred : h0 ≫ tensorHom ℓ (𝟙 (Lq.obj (Lg.obj K))) =
        Lq.map (tensorHom (Rq.map ℓ) (𝟙 (Lg.obj K))) ≫ h1 := by
      have hleft : h0 ≫ tensorHom ℓ (𝟙 (Lq.obj (Lg.obj K))) =
          (Functor.Monoidal.μIso Lq (Rq.obj (Lp.obj H)) (Lg.obj K)).inv ≫
            tensorHom (aq.counit.app (Lp.obj H) ≫ ℓ) (𝟙 (Lq.obj (Lg.obj K))) := by
        dsimp only [h0]
        rw [Category.assoc]
        rw [tensorHom_comp_tensorHom]
        simp
      have hmap : Lq.map (tensorHom (Rq.map ℓ) (𝟙 (Lg.obj K))) =
          (Functor.Monoidal.μIso Lq (Rq.obj (Lp.obj H)) (Lg.obj K)).inv ≫
            tensorHom (Lq.map (Rq.map ℓ)) (𝟙 (Lq.obj (Lg.obj K))) ≫
            (Functor.Monoidal.μIso Lq (Rq.obj H') (Lg.obj K)).hom := by
        have hδ := CategoryTheory.Functor.OplaxMonoidal.δ_natural (F := Lq)
          (f := Rq.map ℓ) (g := 𝟙 (Lg.obj K))
        rw [Functor.map_id] at hδ
        simp only [← Functor.Monoidal.μIso_inv] at hδ
        calc Lq.map (tensorHom (Rq.map ℓ) (𝟙 (Lg.obj K)))
            = (Lq.map (tensorHom (Rq.map ℓ) (𝟙 (Lg.obj K))) ≫
                (Functor.Monoidal.μIso Lq (Rq.obj H') (Lg.obj K)).inv) ≫
                (Functor.Monoidal.μIso Lq (Rq.obj H') (Lg.obj K)).hom := by
                rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          _ = ((Functor.Monoidal.μIso Lq (Rq.obj (Lp.obj H)) (Lg.obj K)).inv ≫
                tensorHom (Lq.map (Rq.map ℓ)) (𝟙 (Lq.obj (Lg.obj K)))) ≫
                (Functor.Monoidal.μIso Lq (Rq.obj H') (Lg.obj K)).hom := by rw [hδ]
          _ = (Functor.Monoidal.μIso Lq (Rq.obj (Lp.obj H)) (Lg.obj K)).inv ≫
                tensorHom (Lq.map (Rq.map ℓ)) (𝟙 (Lq.obj (Lg.obj K))) ≫
                (Functor.Monoidal.μIso Lq (Rq.obj H') (Lg.obj K)).hom := by
                simp only [Category.assoc]
      calc h0 ≫ tensorHom ℓ (𝟙 (Lq.obj (Lg.obj K)))
          = (Functor.Monoidal.μIso Lq (Rq.obj (Lp.obj H)) (Lg.obj K)).inv ≫
              tensorHom (aq.counit.app (Lp.obj H) ≫ ℓ) (𝟙 (Lq.obj (Lg.obj K))) := hleft
        _ = (Functor.Monoidal.μIso Lq (Rq.obj (Lp.obj H)) (Lg.obj K)).inv ≫
              tensorHom (Lq.map (Rq.map ℓ) ≫ aq.counit.app H')
                (𝟙 (Lq.obj (Lg.obj K))) := by
              rw [show aq.counit.app (Lp.obj H) ≫ ℓ =
                    Lq.map (Rq.map ℓ) ≫ aq.counit.app H' from
                  (aq.counit.naturality ℓ).symm]
        _ = (Functor.Monoidal.μIso Lq (Rq.obj (Lp.obj H)) (Lg.obj K)).inv ≫
              (tensorHom (Lq.map (Rq.map ℓ)) (𝟙 (Lq.obj (Lg.obj K))) ≫
                tensorHom (aq.counit.app H') (𝟙 (Lq.obj (Lg.obj K)))) := by
              rw [tensorHom_comp_tensorHom]
              simp
        _ = ((Functor.Monoidal.μIso Lq (Rq.obj (Lp.obj H)) (Lg.obj K)).inv ≫
              tensorHom (Lq.map (Rq.map ℓ)) (𝟙 (Lq.obj (Lg.obj K)))) ≫
              ((Functor.Monoidal.μIso Lq (Rq.obj H') (Lg.obj K)).hom ≫
                (Functor.Monoidal.μIso Lq (Rq.obj H') (Lg.obj K)).inv) ≫
              tensorHom (aq.counit.app H') (𝟙 (Lq.obj (Lg.obj K))) := by
              simp only [Iso.hom_inv_id, Category.id_comp, Category.assoc]
        _ = (Lq.map (tensorHom (Rq.map ℓ) (𝟙 (Lg.obj K)))) ≫
              ((Functor.Monoidal.μIso Lq (Rq.obj H') (Lg.obj K)).inv ≫
                tensorHom (aq.counit.app H') (𝟙 (Lq.obj (Lg.obj K)))) := by
              rw [hmap]
              simp only [Category.assoc]
        _ = Lq.map (tensorHom (Rq.map ℓ) (𝟙 (Lg.obj K))) ≫ h1 := rfl
    change aq.homEquiv X ((𝟭 𝒲).obj (Lp.obj H) ⊗ Lq.obj (Lg.obj K)) h0 ≫
        Rq.map (tensorHom ℓ (𝟙 (Lq.obj (Lg.obj K)))) =
      tensorHom (Rq.map ℓ) (𝟙 (Lg.obj K)) ≫ aq.homEquiv X' Y' h1
    rw [← CategoryTheory.Adjunction.homEquiv_naturality_right]
    rw [hred]
    rw [CategoryTheory.Adjunction.homEquiv_naturality_left]
  -- The target projection comparison after transport along `ℓ`
  have hN : tensorHom (Rq.map ℓ) (𝟙 (Lg.obj K)) =
      aq.homEquiv _ _ ((Functor.Monoidal.μIso Lq (Rq.obj (Lp.obj H)) (Lg.obj K)).inv ≫
          tensorHom (aq.counit.app (Lp.obj H)) (𝟙 (Lq.obj (Lg.obj K)))) ≫
        Rq.map (tensorHom ℓ (𝟙 (Lq.obj (Lg.obj K)))) ≫ inv γ' := by
    calc tensorHom (Rq.map ℓ) (𝟙 (Lg.obj K))
        = (tensorHom (Rq.map ℓ) (𝟙 (Lg.obj K)) ≫ γ') ≫ inv γ' := by
            rw [Category.assoc, hinvγ', Category.comp_id]
      _ = (aq.homEquiv _ _ ((Functor.Monoidal.μIso Lq (Rq.obj (Lp.obj H)) (Lg.obj K)).inv ≫
              tensorHom (aq.counit.app (Lp.obj H)) (𝟙 (Lq.obj (Lg.obj K)))) ≫
            Rq.map (tensorHom ℓ (𝟙 (Lq.obj (Lg.obj K))))) ≫ inv γ' := by
            rw [← hγnat]
      _ = aq.homEquiv _ _ ((Functor.Monoidal.μIso Lq (Rq.obj (Lp.obj H)) (Lg.obj K)).inv ≫
            tensorHom (aq.counit.app (Lp.obj H)) (𝟙 (Lq.obj (Lg.obj K)))) ≫
            Rq.map (tensorHom ℓ (𝟙 (Lq.obj (Lg.obj K)))) ≫ inv γ' := by
            simp only [Category.assoc]
  -- Naturality of the mate
  have hnat := b.naturality ((β_ A H).hom ≫ (H ◁ (d ≫ inv c)))
  simp only [Functor.comp_obj, Functor.comp_map] at hnat
  -- Rewriting the source map in terms of the inverse laxator
  have hterm : Lp.map (H ◁ (d ≫ inv c)) =
      (Functor.Monoidal.μIso Lp H A).inv ≫
        (Lp.obj H ◁ Lp.map (d ≫ inv c)) ≫
        (Functor.Monoidal.μIso Lp H (Lf.obj K)).hom := by
    have hδ := CategoryTheory.Functor.OplaxMonoidal.δ_natural (F := Lp)
      (f := 𝟙 H) (g := d ≫ inv c)
    simp only [Functor.map_id, id_tensorHom, tensorHom_id] at hδ
    simp only [← Functor.Monoidal.μIso_inv] at hδ
    calc Lp.map (H ◁ (d ≫ inv c))
        = (Lp.map (H ◁ (d ≫ inv c)) ≫
            (Functor.Monoidal.μIso Lp H (Lf.obj K)).inv) ≫
            (Functor.Monoidal.μIso Lp H (Lf.obj K)).hom := by
            rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = ((Functor.Monoidal.μIso Lp H A).inv ≫
            (Lp.obj H ◁ Lp.map (d ≫ inv c))) ≫
            (Functor.Monoidal.μIso Lp H (Lf.obj K)).hom := by rw [hδ]
      _ = (Functor.Monoidal.μIso Lp H A).inv ≫
            (Lp.obj H ◁ Lp.map (d ≫ inv c)) ≫
            (Functor.Monoidal.μIso Lp H (Lf.obj K)).hom := by
            simp only [Category.assoc]
  have hθinv : inv (θ.hom.app K) = θ.inv.app K := by
    apply IsIso.inv_eq_of_hom_inv_id
    exact θ.hom_inv_id_app K
  have hinvc' : inv c' = Lp.map (inv c) ≫ θ.inv.app K := by
    apply IsIso.inv_eq_of_hom_inv_id
    change (θ.hom.app K ≫ Lp.map c) ≫ (Lp.map (inv c) ≫ θ.inv.app K) = 𝟙 _
    simp only [Category.assoc]
    rw [← Category.assoc (Lp.map c) (Lp.map (inv c)) (θ.inv.app K)]
    rw [← Functor.map_comp, IsIso.hom_inv_id, Functor.map_id, Category.id_comp]
    exact θ.hom_inv_id_app K
  have hqeq : Lp.map (d ≫ inv c) ≫ θ.inv.app K = Lp.map d ≫ inv c' := by
    rw [Functor.map_comp, Category.assoc, hinvc']
  -- Combination of the source inverse laxators
  have hmid :
      Lp.map ((β_ A H).hom ≫ (H ◁ (d ≫ inv c))) ≫
        ((Functor.Monoidal.μIso Lp H (Lf.obj K)).inv ≫
          tensorHom (𝟙 (Lp.obj H)) (θ.inv.app K)) ≫
        tensorHom ℓ (𝟙 (Lq.obj (Lg.obj K))) =
      Lp.map (β_ A H).hom ≫ (Functor.Monoidal.μIso Lp H A).inv ≫
        tensorHom ℓ (Lp.map d ≫ inv c') := by
    have hH : Lp.map (H ◁ (d ≫ inv c)) ≫
        ((Functor.Monoidal.μIso Lp H (Lf.obj K)).inv ≫
          tensorHom (𝟙 (Lp.obj H)) (θ.inv.app K)) ≫
        tensorHom ℓ (𝟙 (Lq.obj (Lg.obj K))) =
        (Functor.Monoidal.μIso Lp H A).inv ≫
          tensorHom ℓ (Lp.map d ≫ inv c') := by
      rw [hterm]
      simp only [Category.assoc]
      rw [Iso.hom_inv_id_assoc]
      rw [← id_tensorHom (Lp.obj H) (Lp.map (d ≫ inv c))]
      rw [← Category.assoc (tensorHom (𝟙 (Lp.obj H)) (Lp.map (d ≫ inv c)))
        (tensorHom (𝟙 (Lp.obj H)) (θ.inv.app K))
        (tensorHom ℓ (𝟙 (Lq.obj (Lg.obj K))))]
      rw [tensorHom_comp_tensorHom]
      simp only [Category.id_comp, Category.comp_id]
      rw [hqeq]
      rw [tensorHom_comp_tensorHom]
      simp
    rw [Functor.map_comp]
    calc (Lp.map (β_ A H).hom ≫ Lp.map (H ◁ (d ≫ inv c))) ≫
          ((Functor.Monoidal.μIso Lp H (Lf.obj K)).inv ≫
            tensorHom (𝟙 (Lp.obj H)) (θ.inv.app K)) ≫
          tensorHom ℓ (𝟙 (Lq.obj (Lg.obj K)))
        = Lp.map (β_ A H).hom ≫
            (Lp.map (H ◁ (d ≫ inv c)) ≫
              ((Functor.Monoidal.μIso Lp H (Lf.obj K)).inv ≫
                tensorHom (𝟙 (Lp.obj H)) (θ.inv.app K)) ≫
              tensorHom ℓ (𝟙 (Lq.obj (Lg.obj K)))) := by
            simp only [Category.assoc]
      _ = Lp.map (β_ A H).hom ≫
            ((Functor.Monoidal.μIso Lp H A).inv ≫
              tensorHom ℓ (Lp.map d ≫ inv c')) := by rw [hH]
      _ = Lp.map (β_ A H).hom ≫ (Functor.Monoidal.μIso Lp H A).inv ≫
            tensorHom ℓ (Lp.map d ≫ inv c') := by simp only [Category.assoc]
  -- Compatibility of the source projection with the braiding
  have hβδ : Lp.map (β_ A H).hom ≫ (Functor.Monoidal.μIso Lp H A).inv =
      (Functor.Monoidal.μIso Lp A H).inv ≫ (β_ (Lp.obj A) (Lp.obj H)).hom := by
    have hb : CategoryTheory.Functor.LaxMonoidal.μ Lp A H ≫ Lp.map (β_ A H).hom =
        (β_ (Lp.obj A) (Lp.obj H)).hom ≫ CategoryTheory.Functor.LaxMonoidal.μ Lp H A :=
      CategoryTheory.Functor.LaxBraided.braided A H
    rw [show CategoryTheory.Functor.LaxMonoidal.μ Lp A H =
          (Functor.Monoidal.μIso Lp A H).hom from rfl,
        show CategoryTheory.Functor.LaxMonoidal.μ Lp H A =
          (Functor.Monoidal.μIso Lp H A).hom from rfl] at hb
    calc Lp.map (β_ A H).hom ≫ (Functor.Monoidal.μIso Lp H A).inv
        = ((Functor.Monoidal.μIso Lp A H).inv ≫ (Functor.Monoidal.μIso Lp A H).hom) ≫
            Lp.map (β_ A H).hom ≫ (Functor.Monoidal.μIso Lp H A).inv := by
            rw [Iso.inv_hom_id, Category.id_comp]
      _ = (Functor.Monoidal.μIso Lp A H).inv ≫
            (((Functor.Monoidal.μIso Lp A H).hom ≫ Lp.map (β_ A H).hom) ≫
              (Functor.Monoidal.μIso Lp H A).inv) := by
            simp only [Category.assoc]
      _ = (Functor.Monoidal.μIso Lp A H).inv ≫
            (((β_ (Lp.obj A) (Lp.obj H)).hom ≫ (Functor.Monoidal.μIso Lp H A).hom) ≫
              (Functor.Monoidal.μIso Lp H A).inv) := by rw [hb]
      _ = (Functor.Monoidal.μIso Lp A H).inv ≫ (β_ (Lp.obj A) (Lp.obj H)).hom := by
            simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hB :
      Lp.map ((β_ A H).hom ≫ (H ◁ (d ≫ inv c))) ≫
        ((Functor.Monoidal.μIso Lp H (Lf.obj K)).inv ≫
          tensorHom (𝟙 (Lp.obj H)) (θ.inv.app K)) ≫
        tensorHom ℓ (𝟙 (Lq.obj (Lg.obj K))) =
      Functor.OplaxMonoidal.δ Lp A H ≫ (Lp.obj A ◁ ℓ) ≫
        ((β_ (Lp.obj A) H').hom ≫ (H' ◁ (Lp.map d ≫ inv c'))) := by
    have hbraid : (β_ (Lp.obj A) (Lp.obj H)).hom ≫
          tensorHom ℓ (Lp.map d ≫ inv c') =
        (Lp.obj A ◁ ℓ) ≫ (β_ (Lp.obj A) H').hom ≫
          (H' ◁ (Lp.map d ≫ inv c')) := by
      have htens : tensorHom ℓ (Lp.map d ≫ inv c') =
          (ℓ ▷ Lp.obj A) ≫ (H' ◁ (Lp.map d ≫ inv c')) := by
        rw [tensorHom_def', whisker_exchange]
      calc (β_ (Lp.obj A) (Lp.obj H)).hom ≫ tensorHom ℓ (Lp.map d ≫ inv c')
          = (β_ (Lp.obj A) (Lp.obj H)).hom ≫
              ((ℓ ▷ Lp.obj A) ≫ (H' ◁ (Lp.map d ≫ inv c'))) := by rw [htens]
        _ = ((β_ (Lp.obj A) (Lp.obj H)).hom ≫ (ℓ ▷ Lp.obj A)) ≫
              (H' ◁ (Lp.map d ≫ inv c')) := by simp only [Category.assoc]
        _ = ((Lp.obj A ◁ ℓ) ≫ (β_ (Lp.obj A) H').hom) ≫
              (H' ◁ (Lp.map d ≫ inv c')) := by
              rw [← CategoryTheory.BraidedCategory.braiding_naturality_right
                (Lp.obj A) (Y := Lp.obj H) (Z := H') ℓ]
        _ = (Lp.obj A ◁ ℓ) ≫ (β_ (Lp.obj A) H').hom ≫
              (H' ◁ (Lp.map d ≫ inv c')) := by simp only [Category.assoc]
    rw [hmid]
    calc Lp.map (β_ A H).hom ≫ (Functor.Monoidal.μIso Lp H A).inv ≫
          tensorHom ℓ (Lp.map d ≫ inv c')
        = (Lp.map (β_ A H).hom ≫ (Functor.Monoidal.μIso Lp H A).inv) ≫
            tensorHom ℓ (Lp.map d ≫ inv c') := by simp only [Category.assoc]
      _ = ((Functor.Monoidal.μIso Lp A H).inv ≫ (β_ (Lp.obj A) (Lp.obj H)).hom) ≫
            tensorHom ℓ (Lp.map d ≫ inv c') := by rw [hβδ]
      _ = (Functor.Monoidal.μIso Lp A H).inv ≫
            ((β_ (Lp.obj A) (Lp.obj H)).hom ≫ tensorHom ℓ (Lp.map d ≫ inv c')) := by
            simp only [Category.assoc]
      _ = (Functor.Monoidal.μIso Lp A H).inv ≫
            ((Lp.obj A ◁ ℓ) ≫ (β_ (Lp.obj A) H').hom ≫
              (H' ◁ (Lp.map d ≫ inv c'))) := by rw [hbraid]
      _ = Functor.OplaxMonoidal.δ Lp A H ≫ (Lp.obj A ◁ ℓ) ≫
            ((β_ (Lp.obj A) H').hom ≫ (H' ◁ (Lp.map d ≫ inv c'))) := by
            rw [Functor.Monoidal.μIso_inv]
  -- Contraction at the source is compatible with the target
  have hA :
      (Functor.Monoidal.μIso Lg (Rf.obj H) K).inv ≫ (Lg.map trace ▷ Lg.obj K) =
        Lg.map (trace ▷ K) ≫ (Functor.Monoidal.μIso Lg (𝟙_ 𝒮) K).inv := by
    have h1 : (Lg.map trace ▷ Lg.obj K) ≫ (Functor.Monoidal.μIso Lg (𝟙_ 𝒮) K).hom =
        (Functor.Monoidal.μIso Lg (Rf.obj H) K).hom ≫ Lg.map (trace ▷ K) := by
      simpa [Functor.Monoidal.μIso_hom, tensorHom_id] using
        (CategoryTheory.Functor.LaxMonoidal.μ_natural (F := Lg)
          (X := Rf.obj H) (Y := 𝟙_ 𝒮) (X' := K) (Y' := K) trace (𝟙 K))
    have h2 : (Lg.map trace ▷ Lg.obj K) =
        (Functor.Monoidal.μIso Lg (Rf.obj H) K).hom ≫ Lg.map (trace ▷ K) ≫
          (Functor.Monoidal.μIso Lg (𝟙_ 𝒮) K).inv := by
      calc (Lg.map trace ▷ Lg.obj K)
          = (Lg.map trace ▷ Lg.obj K) ≫
              ((Functor.Monoidal.μIso Lg (𝟙_ 𝒮) K).hom ≫
                (Functor.Monoidal.μIso Lg (𝟙_ 𝒮) K).inv) := by
              rw [Iso.hom_inv_id, Category.comp_id]
        _ = ((Lg.map trace ▷ Lg.obj K) ≫ (Functor.Monoidal.μIso Lg (𝟙_ 𝒮) K).hom) ≫
              (Functor.Monoidal.μIso Lg (𝟙_ 𝒮) K).inv := by
              simp only [Category.assoc]
        _ = ((Functor.Monoidal.μIso Lg (Rf.obj H) K).hom ≫ Lg.map (trace ▷ K)) ≫
              (Functor.Monoidal.μIso Lg (𝟙_ 𝒮) K).inv := by rw [h1]
        _ = (Functor.Monoidal.μIso Lg (Rf.obj H) K).hom ≫ Lg.map (trace ▷ K) ≫
              (Functor.Monoidal.μIso Lg (𝟙_ 𝒮) K).inv := by simp only [Category.assoc]
    calc (Functor.Monoidal.μIso Lg (Rf.obj H) K).inv ≫ (Lg.map trace ▷ Lg.obj K)
        = (Functor.Monoidal.μIso Lg (Rf.obj H) K).inv ≫
            ((Functor.Monoidal.μIso Lg (Rf.obj H) K).hom ≫ Lg.map (trace ▷ K) ≫
              (Functor.Monoidal.μIso Lg (𝟙_ 𝒮) K).inv) := by rw [h2]
      _ = ((Functor.Monoidal.μIso Lg (Rf.obj H) K).inv ≫
            (Functor.Monoidal.μIso Lg (Rf.obj H) K).hom) ≫ Lg.map (trace ▷ K) ≫
              (Functor.Monoidal.μIso Lg (𝟙_ 𝒮) K).inv := by
            simp only [Category.assoc]
      _ = Lg.map (trace ▷ K) ≫ (Functor.Monoidal.μIso Lg (𝟙_ 𝒮) K).inv := by
            rw [Iso.inv_hom_id, Category.id_comp]
  have hBlam :
      (Functor.Monoidal.μIso Lg (𝟙_ 𝒮) K).inv ≫ (u ▷ Lg.obj K) ≫
        (λ_ (Lg.obj K)).hom = Lg.map (λ_ K).hom := by
    have h := congrArg (fun t => (Functor.Monoidal.μIso Lg (𝟙_ 𝒮) K).inv ≫ t) hu
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h
    exact h.symm
  have hcomp :
      (Functor.Monoidal.μIso Lg (Rf.obj H) K).inv ≫
        tensorHom (b.app H) (𝟙 (Lg.obj K)) ≫
        tensorHom (Rq.map ℓ) (𝟙 (Lg.obj K)) ≫
        ((trace' ▷ Lg.obj K) ≫ (λ_ (Lg.obj K)).hom) =
      Lg.map ((trace ▷ K) ≫ (λ_ K).hom) := by
    have hCN : tensorHom (b.app H) (𝟙 (Lg.obj K)) ≫
        tensorHom (Rq.map ℓ) (𝟙 (Lg.obj K)) =
        tensorHom (b.app H ≫ Rq.map ℓ) (𝟙 (Lg.obj K)) := by
      rw [tensorHom_comp_tensorHom]
      simp
    have hCNT : tensorHom (b.app H ≫ Rq.map ℓ) (𝟙 (Lg.obj K)) ≫
        ((trace' ▷ Lg.obj K) ≫ (λ_ (Lg.obj K)).hom) =
        ((Lg.map trace ≫ u) ▷ Lg.obj K) ≫ (λ_ (Lg.obj K)).hom := by
      rw [tensorHom_id]
      calc (b.app H ≫ Rq.map ℓ) ▷ Lg.obj K ≫
            ((trace' ▷ Lg.obj K) ≫ (λ_ (Lg.obj K)).hom)
          = ((b.app H ≫ Rq.map ℓ) ▷ Lg.obj K ≫ trace' ▷ Lg.obj K) ≫
              (λ_ (Lg.obj K)).hom := by rw [Category.assoc]
        _ = (((b.app H ≫ Rq.map ℓ) ≫ trace') ▷ Lg.obj K) ≫
              (λ_ (Lg.obj K)).hom := by
              rw [← MonoidalCategory.comp_whiskerRight]
        _ = ((Lg.map trace ≫ u) ▷ Lg.obj K) ≫ (λ_ (Lg.obj K)).hom := by
              rw [Category.assoc, htrace]
    calc (Functor.Monoidal.μIso Lg (Rf.obj H) K).inv ≫
          tensorHom (b.app H) (𝟙 (Lg.obj K)) ≫
          tensorHom (Rq.map ℓ) (𝟙 (Lg.obj K)) ≫
          ((trace' ▷ Lg.obj K) ≫ (λ_ (Lg.obj K)).hom)
        = (Functor.Monoidal.μIso Lg (Rf.obj H) K).inv ≫
            ((tensorHom (b.app H) (𝟙 (Lg.obj K)) ≫
              tensorHom (Rq.map ℓ) (𝟙 (Lg.obj K))) ≫
              ((trace' ▷ Lg.obj K) ≫ (λ_ (Lg.obj K)).hom)) := by
            simp only [Category.assoc]
      _ = (Functor.Monoidal.μIso Lg (Rf.obj H) K).inv ≫
            (tensorHom (b.app H ≫ Rq.map ℓ) (𝟙 (Lg.obj K)) ≫
              ((trace' ▷ Lg.obj K) ≫ (λ_ (Lg.obj K)).hom)) := by rw [hCN]
      _ = (Functor.Monoidal.μIso Lg (Rf.obj H) K).inv ≫
            (((Lg.map trace ≫ u) ▷ Lg.obj K) ≫ (λ_ (Lg.obj K)).hom) := by rw [hCNT]
      _ = (Functor.Monoidal.μIso Lg (Rf.obj H) K).inv ≫
            ((Lg.map trace ▷ Lg.obj K) ≫ (u ▷ Lg.obj K) ≫
              (λ_ (Lg.obj K)).hom) := by
            rw [MonoidalCategory.comp_whiskerRight]
            simp only [Category.assoc]
      _ = (Functor.Monoidal.μIso Lg (Rf.obj H) K).inv ≫
            ((Lg.map trace ▷ Lg.obj K) ≫
              ((u ▷ Lg.obj K) ≫ (λ_ (Lg.obj K)).hom)) := by
            simp only [Category.assoc]
      _ = ((Functor.Monoidal.μIso Lg (Rf.obj H) K).inv ≫
            (Lg.map trace ▷ Lg.obj K)) ≫
            ((u ▷ Lg.obj K) ≫ (λ_ (Lg.obj K)).hom) := by
            simp only [Category.assoc]
      _ = (Lg.map (trace ▷ K) ≫ (Functor.Monoidal.μIso Lg (𝟙_ 𝒮) K).inv) ≫
            ((u ▷ Lg.obj K) ≫ (λ_ (Lg.obj K)).hom) := by rw [hA]
      _ = Lg.map (trace ▷ K) ≫
            ((Functor.Monoidal.μIso Lg (𝟙_ 𝒮) K).inv ≫
              (u ▷ Lg.obj K) ≫ (λ_ (Lg.obj K)).hom) := by
            simp only [Category.assoc]
      _ = Lg.map (trace ▷ K) ≫ Lg.map (λ_ K).hom := by rw [hBlam]
      _ = Lg.map ((trace ▷ K) ≫ (λ_ K).hom) := by rw [Functor.map_comp]
  -- Assemble
  let S := (β_ A H).hom ≫ (H ◁ (d ≫ inv c))
  let S' := (β_ (Lp.obj A) H').hom ≫ (H' ◁ (Lp.map d ≫ inv c'))
  let X0 := (Functor.Monoidal.μIso Lp H (Lf.obj K)).inv ≫
    tensorHom (𝟙 (Lp.obj H)) (θ.inv.app K)
  let Y0 := (Functor.Monoidal.μIso Lg (Rf.obj H) K).inv
  let C := tensorHom (b.app H) (𝟙 (Lg.obj K))
  let N := tensorHom (Rq.map ℓ) (𝟙 (Lg.obj K))
  let δ := aq.homEquiv _ _ ((Functor.Monoidal.μIso Lq (Rq.obj (Lp.obj H)) (Lg.obj K)).inv ≫
    tensorHom (aq.counit.app (Lp.obj H)) (𝟙 (Lq.obj (Lg.obj K))))
  let T := (trace ▷ K) ≫ (λ_ K).hom
  let T' := (trace' ▷ Lg.obj K) ≫ (λ_ (Lg.obj K)).hom
  have hS : S = (β_ A H).hom ≫ (H ◁ (d ≫ inv c)) := rfl
  have hS' : S' = (β_ (Lp.obj A) H').hom ≫ (H' ◁ (Lp.map d ≫ inv c')) := rfl
  have hcomp' : Y0 ≫ C ≫ N ≫ T' = Lg.map T := hcomp
  have hkey'' : b.app (H ⊗ Lf.obj K) ≫ Rq.map X0 =
      Lg.map (inv γ) ≫ Y0 ≫ C ≫ δ := hkey'
  have hB' : Lp.map S ≫ X0 ≫ tensorHom ℓ (𝟙 (Lq.obj (Lg.obj K))) =
      Functor.OplaxMonoidal.δ Lp A H ≫ (Lp.obj A ◁ ℓ) ≫ S' := hB
  have hCompEq : Lg.map (Rf.map S ≫ inv γ ≫ T) =
      b.app (A ⊗ H) ≫ Rq.map (Functor.OplaxMonoidal.δ Lp A H ≫ (Lp.obj A ◁ ℓ)) ≫
        Rq.map S' ≫ inv γ' ≫ T' := by
    calc Lg.map (Rf.map S ≫ inv γ ≫ T)
        = Lg.map (Rf.map S) ≫ Lg.map (inv γ) ≫ Lg.map T := by
            simp only [Functor.map_comp]
      _ = Lg.map (Rf.map S) ≫ Lg.map (inv γ) ≫ Y0 ≫ C ≫ N ≫ T' := by
            rw [hcomp']
      _ = Lg.map (Rf.map S) ≫ Lg.map (inv γ) ≫ Y0 ≫ C ≫ δ ≫
            Rq.map (tensorHom ℓ (𝟙 (Lq.obj (Lg.obj K)))) ≫ inv γ' ≫ T' := by
            have hN' : N = δ ≫ Rq.map (tensorHom ℓ (𝟙 (Lq.obj (Lg.obj K)))) ≫ inv γ' := hN
            rw [hN']
            simp only [Category.assoc]
      _ = Lg.map (Rf.map S) ≫ (Lg.map (inv γ) ≫ Y0 ≫ C ≫ δ) ≫
            Rq.map (tensorHom ℓ (𝟙 (Lq.obj (Lg.obj K)))) ≫ inv γ' ≫ T' := by
            simp only [Category.assoc]
      _ = Lg.map (Rf.map S) ≫ (b.app (H ⊗ Lf.obj K) ≫ Rq.map X0) ≫
            Rq.map (tensorHom ℓ (𝟙 (Lq.obj (Lg.obj K)))) ≫ inv γ' ≫ T' := by
            rw [← hkey'']
      _ = (Lg.map (Rf.map S) ≫ b.app (H ⊗ Lf.obj K)) ≫ Rq.map X0 ≫
            Rq.map (tensorHom ℓ (𝟙 (Lq.obj (Lg.obj K)))) ≫ inv γ' ≫ T' := by
            simp only [Category.assoc]
      _ = (b.app (A ⊗ H) ≫ Rq.map (Lp.map S)) ≫ Rq.map X0 ≫
            Rq.map (tensorHom ℓ (𝟙 (Lq.obj (Lg.obj K)))) ≫ inv γ' ≫ T' := by
            rw [hnat]
      _ = b.app (A ⊗ H) ≫
            Rq.map (Lp.map S ≫ X0 ≫ tensorHom ℓ (𝟙 (Lq.obj (Lg.obj K)))) ≫
            inv γ' ≫ T' := by
            simp only [Category.assoc, Functor.map_comp]
      _ = b.app (A ⊗ H) ≫
            Rq.map (Functor.OplaxMonoidal.δ Lp A H ≫ (Lp.obj A ◁ ℓ) ≫ S') ≫
            inv γ' ≫ T' := by rw [hB']
      _ = b.app (A ⊗ H) ≫ Rq.map (Functor.OplaxMonoidal.δ Lp A H ≫ (Lp.obj A ◁ ℓ)) ≫
            Rq.map S' ≫ inv γ' ≫ T' := by
            simp only [Functor.map_comp, Category.assoc]
  exact hCompEq

end HodgeAtoms.Stack
