module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_squares
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cgMap_iota_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.mul_fibre

public noncomputable section
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

namespace HodgeAtoms.Stack

universe vc uc w

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (LP : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)
  (LQ : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ Q)
  (F : PicardStackMorphism P Q
    (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
    (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
    (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))

set_option quotPrecheck false

set_option hygiene false in
local notation "D(" P ")" =>
  TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

local notation "Fₑ" => totalStackMorphism F.toStrongTrans
local notation "F₀(" c ")" => (F.toStrongTrans.app ⟨op c⟩).toFunctor
local notation "γ(" L ")" => nativeScalarAction L
local notation "z(" L ")" => scalarZeroSection L


variable (K : PicardStackScalarCompatibility LP LQ F)

set_option backward.isDefEq.respectTransparency false in
theorem normalPostMulCell (a : (D(P)).CoGrothendieck) (s : R.obj (op a.base)) :
    let S := map (scalarDomainMorphism (R := R) F.toStrongTrans)
    let T := map (totalStackMorphism F.toStrongTrans)
    let A := map (nativeScalarAction LQ)
    let p := map (TauCeti.Stack.twoFiberProduct.snd.{w+1,w,vc,uc}
      (scalarProdSnd R X) (totalStackProj Q))
    let q := map (TauCeti.Stack.twoFiberProduct.snd.{w+1,w,vc,uc}
      (scalarProdSnd R X) (totalStackProj P))
    ∀ (σ : q ⋙ T ≅ S ⋙ p) (β : map (nativeScalarAction LP) ⋙ T ≅ S ⋙ A),
    (∀ x, σ.hom.app x = 𝟙 (T.obj (q.obj x))) →
    (∀ x, β.hom.app x = (coGrothendieckMapIso (totalStackEquivariance LP LQ F K)).hom.app x) →
    let n := nativeScalarMultiplicationAt LP a s
    let n' := nativeScalarMultiplicationAt LQ (S.obj a) s
    ∃ (j : S.obj n.product ≅ n'.product) (k : S.obj n.iterated ≅ n'.iterated),
      T.map (eqToHom n.productProjection) ≫ σ.hom.app n.product ≫ p.map j.hom = σ.hom.app a ≫ eqToHom n'.productProjection ∧
      T.map (eqToHom n.iteratedProjection) ≫ σ.hom.app n.iterated ≫ p.map k.hom =
        β.hom.app a ≫ eqToHom n'.iteratedProjection ∧
      T.map n.cell ≫ β.hom.app n.iterated ≫ A.map k.hom =
        β.hom.app n.product ≫ A.map j.hom ≫ n'.cell := by
  intro S T A p q σ β hs hb n n'
  let U := a.base
  let i := totalStackEquivarianceApp LP LQ F K ⟨op U⟩ a.fiber
  let k : (S.obj n.iterated).fiber ≅ n'.iterated.fiber :=
    CategoricalPullback.mkIso (Iso.refl _) i (by
      change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
      rfl)
  refine ⟨Iso.refl _, (ι (D(Q)) U).mapIso k, ?_, ?_, ?_⟩
  · rw [hs, hs]
    simp only [n, n', nativeScalarMultiplicationAt, Iso.refl_hom, eqToHom_refl]
    erw [T.map_id, p.map_id, Category.id_comp, Category.id_comp]
  · rw [hs, hb]
    simp only [n, n', nativeScalarMultiplicationAt, eqToHom_refl,
      Category.comp_id, Functor.mapIso_hom, p, coGrothendieckMapIso_hom_app, cgMap_ι_map]
    erw [T.map_id, Category.id_comp, Category.id_comp]
    rfl
  · rw [hb, hb]
    have h := normalPostMulFibre LP LQ F K U a.fiber s
    have h' := congrArg (fun z => (ι (totalStack Q) U).map z) h
    simp only [Functor.map_comp] at h'
    simp only [n, n', nativeScalarMultiplicationAt, Functor.mapIso_hom,
      coGrothendieckMapIso_hom_app, T, A, cgMap_ι_map, Iso.refl_hom]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    have hk : k.hom = scalarPointMap (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) s i.hom := rfl
    rw [hk]
    have hi : i.hom = ((totalStackEquivariance LP LQ F K).hom.as.app ⟨op U⟩).toNatTrans.app a.fiber := rfl
    rw [hi]
    dsimp only [S, Pseudofunctor.CoGrothendieck.map]
    with_reducible assumption

end HodgeAtoms.Stack
