module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_map
import HodgeAtoms.Nodes.«def».chow.two_cartesian_square_paste_exact
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- Paste two marked squares, recording the components of the resulting cell. -/
theorem withCell_paste_components {A B C D E F : StackInGroupoids.{u}}
    {i : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {j : A.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    {p : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {q : C.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {r : E.toSchPseudofunctor ⟶ A.toSchPseudofunctor}
    {s : E.toSchPseudofunctor ⟶ F.toSchPseudofunctor}
    {t : F.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    {β : i ≫ p ≅ j ≫ q} {α : r ≫ j ≅ s ≫ t}
    (hβ : IsTwoCartesianWithCell (F := B) (X := D) (F' := A) (X' := C) p q i j β)
    (hα : IsTwoCartesianWithCell (F := A) (X := C) (F' := E) (X' := F) j t r s α) :
    ∃ ρ : (r ≫ i) ≫ p ≅ s ≫ (t ≫ q),
      IsTwoCartesianWithCell (F := B) (X := D) (F' := E) (X' := F) p (t ≫ q) (r ≫ i) s ρ ∧
      ∀ V x, cellAt ρ.hom V x = cellAt β.hom V ((r.app V).toFunctor.obj x) ≫
        (q.app V).toFunctor.map (cellAt α.hom V x) := by
  obtain ⟨b, hb, b₁, b₂, b₃⟩ := hβ.exists_square
  obtain ⟨a, ha, a₁, a₂, a₃⟩ := hα.exists_square
  obtain ⟨d, hd, d₁, d₂, d₃⟩ := twoCartesianSquare_paste_exact
    (A := A) (A' := E) (B := B) (C := C) (C' := F) (D := D)
    (top := i) (left := j) (right := p) (bottom := q) (mA := r) (left' := s) (mC := t)
    b hb b₁ b₂ a ha a₁ a₂ β b₃ α a₃
  refine ⟨α_ r i p ≪≫ Bicategory.whiskerLeftIso r β ≪≫ (α_ r j q).symm ≪≫
    Bicategory.whiskerRightIso α q ≪≫ α_ s t q,
    IsTwoCartesianWithCell.of_square d hd d₁ d₂ d₃, ?_⟩
  intro V x
  change 𝟙 _ ≫ cellAt β.hom V ((r.app V).toFunctor.obj x) ≫ 𝟙 _ ≫
    (q.app V).toFunctor.map (cellAt α.hom V x) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- Complete the two pullback squares at the common corner of two
factorizations of the same map to the base. The lift and both cells
satisfy the component equation around the outer diagram. -/
theorem withCell_corner_coherence {P Z U B Q X S D : StackInGroupoids.{u}}
    {v : P.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {w : P.toSchPseudofunctor ⟶ U.toSchPseudofunctor}
    {z : Z.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {π : U.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {s : U.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {c : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {t : S.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {f : Z.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}
    {q : Q.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {i : X.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}
    {l : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {δ : w ≫ π ≅ v ≫ z} {η : s ≫ t ≅ π ≫ c}
    {α : z ≫ c ≅ f ≫ q} {β : i ≫ q ≅ l ≫ t}
    (hδ : IsTwoCartesianWithCell (F := U) (X := B) (F' := P) (X' := Z) π z w v δ)
    (hη : IsTwoCartesianWithCell (F := S) (X := D) (F' := U) (X' := B) t c s π η)
    (hα : IsTwoCartesianWithCell (F := B) (X := D) (F' := Z) (X' := Q) c q z f α)
    (hβ : IsTwoCartesianWithCell (F := Q) (X := D) (F' := X) (X' := S) q t i l β) :
    ∃ (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (γ : v ≫ f ≅ p ≫ i)
      (e : p ≫ l ≅ w ≫ s),
      IsTwoCartesianWithCell (F := Z) (X := Q) (F' := P) (X' := X) f i v p γ ∧
      IsTwoCartesianWithCell (F := X) (X := S) (F' := P) (X' := U) l s p w e ∧
      ∀ V x, (q.app V).toFunctor.map (cellAt γ.hom V x) ≫
          cellAt β.hom V ((p.app V).toFunctor.obj x) ≫
          (t.app V).toFunctor.map (cellAt e.hom V x) ≫
          cellAt η.hom V ((w.app V).toFunctor.obj x) ≫
          (c.app V).toFunctor.map (cellAt δ.hom V x) =
        cellAt α.inv V ((v.app V).toFunctor.obj x) := by
  obtain ⟨ρ, hρ, r⟩ := withCell_paste_components hη hδ
  let θ := α_ v f q ≪≫ Bicategory.whiskerLeftIso v α.symm ≪≫ ρ.symm
  obtain ⟨p, a, e, H⟩ := exists_lift_of_withCell hβ (v ≫ f) (w ≫ s) θ
  have hc (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : P.toSchPseudofunctor.obj V) :
      (q.app V).toFunctor.map (cellAt a.hom V x) ≫
        cellAt α.inv V ((v.app V).toFunctor.obj x) ≫ cellAt ρ.inv V x =
      cellAt β.hom V ((p.app V).toFunctor.obj x) ≫ (t.app V).toFunctor.map (cellAt e.hom V x) := by
    have ht : cellAt θ.hom V x = 𝟙 _ ≫ cellAt α.inv V ((v.app V).toFunctor.obj x) ≫
        cellAt ρ.inv V x := rfl
    rw [Category.id_comp] at ht
    exact (congrArg ((q.app V).toFunctor.map (cellAt a.hom V x) ≫ ·) ht.symm).trans (H V x)
  have hγ := withCell_cancel hβ (withCell_symm hρ) α.inv e.hom a.symm (by
    intro V x
    change (q.app V).toFunctor.map (cellAt a.inv V x) ≫ _ ≫ _ =
      cellAt α.inv V ((v.app V).toFunctor.obj x) ≫ cellAt ρ.inv V x
    rw [← hc V x, ← Category.assoc, ← Functor.map_comp]
    have ha : cellAt a.inv V x ≫ cellAt a.hom V x = 𝟙 _ :=
      congrArg (fun m => cellAt m V x) a.inv_hom_id
    rw [ha, CategoryTheory.Functor.map_id, Category.id_comp])
  refine ⟨p, a.symm, e, hγ, ?_, ?_⟩
  case refine_2 =>
    intro V x
    have ha : cellAt a.inv V x ≫ cellAt a.hom V x = 𝟙 _ :=
      congrArg (fun m => cellAt m V x) a.inv_hom_id
    have hr : cellAt ρ.inv V x ≫ cellAt ρ.hom V x = 𝟙 _ :=
      congrArg (fun m => cellAt m V x) ρ.inv_hom_id
    change (q.app V).toFunctor.map (cellAt a.inv V x) ≫ _ ≫ _ ≫ _ ≫ _ = _
    rw [← r V x, ← Category.assoc (cellAt β.hom V _), ← hc V x,
      ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ha,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, hr]
    exact Category.comp_id _
  obtain ⟨σ, hσ, k⟩ := withCell_paste_components hα hγ
  refine withCell_cancel hη (withCell_symm hσ) β.inv δ.hom e ?_
  intro V x
  have hk : cellAt σ.inv V x = (q.app V).toFunctor.map (cellAt a.hom V x) ≫
      cellAt α.inv V ((v.app V).toFunctor.obj x) := by
    have hi : cellAt σ.inv V x ≫ cellAt σ.hom V x = 𝟙 _ :=
      congrArg (fun m => cellAt m V x) σ.inv_hom_id
    have h₁ : cellAt α.hom V ((v.app V).toFunctor.obj x) ≫
        cellAt α.inv V ((v.app V).toFunctor.obj x) = 𝟙 _ :=
      congrArg (fun m => cellAt m V ((v.app V).toFunctor.obj x)) α.hom_inv_id
    have h₂ : cellAt a.inv V x ≫ cellAt a.hom V x = 𝟙 _ :=
      congrArg (fun m => cellAt m V x) a.inv_hom_id
    conv => rhs; erw [← Category.id_comp ((q.app V).toFunctor.map _ ≫ _), ← hi]
    rw [Category.assoc, k V x, Category.assoc, ← Category.assoc
      ((q.app V).toFunctor.map (cellAt a.symm.hom V x)), ← Functor.map_comp]
    change _ = _ ≫ _ ≫ (q.app V).toFunctor.map (cellAt a.inv V x ≫ cellAt a.hom V x) ≫ _
    rw [h₂, CategoryTheory.Functor.map_id, Category.id_comp, h₁]
    exact (Category.comp_id _).symm
  have hr : cellAt ρ.inv V x ≫ cellAt ρ.hom V x = 𝟙 _ :=
    congrArg (fun m => cellAt m V x) ρ.inv_hom_id
  have hb : cellAt β.inv V ((p.app V).toFunctor.obj x) ≫
      cellAt β.hom V ((p.app V).toFunctor.obj x) = 𝟙 _ :=
    congrArg (fun m => cellAt m V ((p.app V).toFunctor.obj x)) β.inv_hom_id
  change _ = cellAt β.inv V ((p.app V).toFunctor.obj x) ≫ cellAt σ.inv V x
  rw [← r V x, hk]
  have H' := congrArg (fun m => cellAt β.inv V ((p.app V).toFunctor.obj x) ≫ m ≫
    cellAt ρ.hom V x) (hc V x)
  simp only [Category.assoc, hr] at H'
  erw [Category.comp_id, ← Category.assoc (cellAt β.inv V _) (cellAt β.hom V _), hb, Category.id_comp] at H'
  exact H'.symm

/-- Complete the two pullback squares at the common corner of two
factorizations of the same map to the base. The lift and both cells
are chosen simultaneously. -/
theorem withCell_corner {P Z U B Q X S D : StackInGroupoids.{u}}
    {v : P.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {w : P.toSchPseudofunctor ⟶ U.toSchPseudofunctor}
    {z : Z.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {π : U.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {s : U.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {c : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {t : S.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {f : Z.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}
    {q : Q.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {i : X.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}
    {l : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {δ : w ≫ π ≅ v ≫ z} {η : s ≫ t ≅ π ≫ c}
    {α : z ≫ c ≅ f ≫ q} {β : i ≫ q ≅ l ≫ t}
    (hδ : IsTwoCartesianWithCell (F := U) (X := B) (F' := P) (X' := Z) π z w v δ)
    (hη : IsTwoCartesianWithCell (F := S) (X := D) (F' := U) (X' := B) t c s π η)
    (hα : IsTwoCartesianWithCell (F := B) (X := D) (F' := Z) (X' := Q) c q z f α)
    (hβ : IsTwoCartesianWithCell (F := Q) (X := D) (F' := X) (X' := S) q t i l β) :
    ∃ (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (γ : v ≫ f ≅ p ≫ i)
      (e : p ≫ l ≅ w ≫ s),
      IsTwoCartesianWithCell (F := Z) (X := Q) (F' := P) (X' := X) f i v p γ ∧
      IsTwoCartesianWithCell (F := X) (X := S) (F' := P) (X' := U) l s p w e := by
  obtain ⟨p, γ, e, h₁, h₂, _⟩ := withCell_corner_coherence hδ hη hα hβ
  exact ⟨p, γ, e, h₁, h₂⟩

end HodgeAtoms.Stack
