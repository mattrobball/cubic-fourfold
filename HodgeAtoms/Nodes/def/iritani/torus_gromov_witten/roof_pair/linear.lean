module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_linear_action
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import HodgeAtoms.Nodes.«def».chow.edidin_graham_linear_action.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.diagonal
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.blocks
import Mathlib.LinearAlgebra.Pi

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

local notation "V(" S "," m ")" => Over.mk (AffineSpace (ULift (Fin m)) S ↘ S)

set_option backward.isDefEq.respectTransparency false in
/-- The product representation of two linear actions is linear in block coordinates. -/
theorem edidinGrahamLinearAction_product {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {m n : ℕ} {a : ModObj G V(S,m)} {b : ModObj G V(S,n)}
    (ha : EdidinGrahamLinearAction S G m a) (hb : EdidinGrahamLinearAction S G n b) :
    let X := V(S,m)
    let Y := V(S,n)
    let Z := V(S,m+n)
    ∃ (e : X ⊗ Y ≅ Z) (c : ModObj G Z), EdidinGrahamLinearAction S G (m+n) c ∧
      G ◁ e.hom ≫ c.smul =
        lift (G ◁ fst X Y ≫ a.smul) (G ◁ snd X Y ≫ b.smul) ≫ e.hom := by
  intro X Y Z
  let := a
  let := b
  let σ : (ULift.{u} (Fin m)) ⊕ (ULift.{u} (Fin n)) ≃ (ULift.{u} (Fin (m+n))) :=
    (Equiv.ulift.sumCongr Equiv.ulift).trans (finSumFinEquiv.trans Equiv.ulift.symm)
  obtain ⟨e,he₁,he₂⟩ := affineSpaceBlockIso S σ
  obtain ⟨d,hd⟩ := exists_modObj_product G X Y
  have : IsMonHom (Iso.refl G).hom := inferInstanceAs (IsMonHom (𝟙 G))
  let c : ModObj G Z := ModObj.ofIso (Iso.refl G) e.symm
  have h : c.smul = G ◁ e.hom ≫ d.smul ≫ e.inv := by
    change (𝟙 G ⊗ₘ e.hom) ≫ d.smul ≫ e.inv = _
    rw [id_tensorHom]
  refine ⟨e.symm,c,?_,?_⟩
  · apply EdidinGrahamLinearAction.iff_exists_linearMap.mpr
    intro T g
    obtain ⟨A,hA⟩ := EdidinGrahamLinearAction.iff_exists_linearMap.mp ha T g
    obtain ⟨B,hB⟩ := EdidinGrahamLinearAction.iff_exists_linearMap.mp hb T g
    let R := Γ(T.left, ⊤)
    let L := (LinearEquiv.funCongrLeft R R σ).trans
      (LinearEquiv.sumArrowLequivProdArrow (ULift.{u} (Fin m)) (ULift.{u} (Fin n)) R R)
    let coords {k : ℕ} (v : T ⟶ V(S,k)) := fun i : (ULift.{u} (Fin k)) => v.left.appTop (AffineSpace.coord S i)
    let p := e.hom ≫ fst X Y
    let q := e.hom ≫ snd X Y
    have hc (v : T ⟶ Z) : L (coords v) = (coords (v ≫ p), coords (v ≫ q)) := by
      apply Prod.ext
      · funext i
        change v.left.appTop (AffineSpace.coord S (σ (.inl i))) = (v ≫ p).left.appTop _
        rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          show p.left = _ from he₁]
        exact congrArg (fun z => v.left.appTop z) (AffineSpace.reindex_appTop_coord (fun k => σ (Sum.inl k)) S i).symm
      · funext i
        change v.left.appTop (AffineSpace.coord S (σ (.inr i))) = (v ≫ q).left.appTop _
        rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          show q.left = _ from he₂]
        exact congrArg (fun z => v.left.appTop z) (AffineSpace.reindex_appTop_coord (fun k => σ (Sum.inr k)) S i).symm
    refine ⟨L.symm.toLinearMap.comp ((A.prodMap B).comp L.toLinearMap), fun v => ?_⟩
    change L.symm ((A.prodMap B) (L (coords v))) = coords (lift g v ≫ c.smul)
    apply L.injective
    rw [LinearEquiv.apply_symm_apply, hc, hc]
    have hp : (lift g v ≫ c.smul) ≫ p = lift g (v ≫ p) ≫ a.smul := by
      dsimp only [p]
      rw [h, hd, Category.assoc, Category.assoc, Category.assoc, e.inv_hom_id_assoc, lift_fst]
      simp only [lift_whiskerLeft_assoc, Category.assoc]
    have hq : (lift g v ≫ c.smul) ≫ q = lift g (v ≫ q) ≫ b.smul := by
      dsimp only [q]
      rw [h, hd, Category.assoc, Category.assoc, Category.assoc, e.inv_hom_id_assoc, lift_snd]
      simp only [lift_whiskerLeft_assoc, Category.assoc]
    rw [hp,hq]
    exact Prod.ext (hA (v ≫ p)) (hB (v ≫ q))
  · change G ◁ e.inv ≫ c.smul = _ ≫ e.inv
    rw [h, ← whiskerLeft_comp_assoc, e.inv_hom_id, whiskerLeft_id, Category.id_comp, hd]

end HodgeAtoms.Stack
