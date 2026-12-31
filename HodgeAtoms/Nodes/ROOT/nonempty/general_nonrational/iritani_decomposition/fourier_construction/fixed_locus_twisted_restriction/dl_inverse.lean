module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_translation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translation_inverse
import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- For the absolute cotangent complex the differential of translation
at a fixed point is the inverse of the point linearization. -/
theorem bigJFixed_dl_inverse {M U V Q : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hQ : IsDeligneMumford Q)
    (hS : IsAlgebraicStack (schemeStack S)) (hV : IsAlgebraicStack V)
    {g : St M ⟶ St (schemeStack S)} {f : St U ⟶ St V}
    {p a : St U ⟶ St M} {P : St V ⟶ St (schemeStack S)} {σ : St M ⟶ St U}
    {i : St (schemeStack S) ⟶ St V} {k : St M ⟶ St M} {r : St Q ⟶ St M}
    (cp : p ≫ g ≅ f ≫ P) (ca : a ≫ g ≅ f ≫ P) (s : σ ≫ f ≅ g ≫ i)
    (ep : σ ≫ p ≅ 𝟙 _) (ea : σ ≫ a ≅ k) (β : i ≫ P ≅ 𝟙 _) (ck : k ≫ g ≅ g ≫ 𝟙 _)
    (b : r ≫ k ≅ r)
    (A : RelativeDmCotangentPresentation g) (R : RelativeDmCotangentPresentation f)
    (δ : (dmStackDerivedPullback p hM hU).obj (A.cotangentObject hM hS) ≅
      (dmStackDerivedPullback a hM hU).obj (A.cotangentObject hM hS))
    (hm : δ.hom ≫ (RelativeDmCotangentDescent hM hU hS hV g f a P ca A R).val =
      (RelativeDmCotangentDescent hM hU hS hV g f p P cp A R).val) :
    let K := A.cotangentObject hM hS
    let l := r.vcomp σ
    let c := (α_ r σ p) ≪≫ whiskerLeftIso r ep ≪≫ (ρ_ r)
    let e := (α_ r σ a) ≪≫ whiskerLeftIso r ea ≪≫ b
    (dmEtaleDerivedTriangleComparison k r r b hM hM hQ).inv.app K ≫
      (dmStackDerivedPullback r hM hQ).map
        (RelativeDmCotangentDescent hM hM hS hS g g k (𝟙 _) ck A A).val =
    (dmEtaleDerivedTriangleComparison a l r e hU hM hQ).inv.app K ≫
      (dmStackDerivedPullback l hU hQ).map δ.inv ≫
      (dmEtaleDerivedTriangleComparison p l r c hU hM hQ).hom.app K := by
  intro K l c e
  have hd := bigJFixed_dl_translation hM hU hS hV cp ca s ep ea β ck
    (fun T _ => HodgeAtoms.schemeStack_hom_subsingleton T _ _)
    (fun T _ => HodgeAtoms.schemeStack_hom_subsingleton T _ _) A R δ.hom hm
  let D := (RelativeDmCotangentDescent hM hM hS hS g g k (𝟙 _) ck A A).val
  have hi := bigJFixed_translation_inverse hM hU hQ ep ea b K δ.hom D hd
  let z := (dmEtaleDerivedTriangleComparison p l r c hU hM hQ).symm.app K ≪≫
    (dmStackDerivedPullback l hU hQ).mapIso δ ≪≫
    (dmEtaleDerivedTriangleComparison a l r e hU hM hQ).app K
  exact (z.eq_inv_comp.mpr hi).trans (by rw [Category.comp_id]; simp only [z, Iso.trans_inv, Iso.app_inv, Iso.symm_inv, Functor.mapIso_inv, Category.assoc])
end HodgeAtoms.Stack
