module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_point
public import Mathlib.CategoryTheory.Monoidal.Grp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixing_family_loop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public section

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

/-- The group coordinate of the family map, followed by a group endomorphism, is the group
coordinate followed by one map of groups; along a section with a given group point it is
the image of that point. -/
theorem bigJFixed_family_parameter {S : Scheme.{u}} {G T : Grp (Over S)} (ι : G ≅ T)
    (σ δ b : T ⟶ T) (hb : σ ≫ δ = b) {Q P X : StackOver S}
    (w : StackOver.Hom Q P) (i : StackOver.Hom P X) :
    let ρ : G.X ⟶ T.X := ι.hom.hom.hom
    let τ : G.X ⟶ G.X := (ρ ≫ σ.hom.hom) ≫ ι.inv.hom.hom
    let l := groupSchemeActionProductChangeGroup τ Q ≫ₛ (groupSchemeActionProductMap G.X w).left
    let h := groupSchemeActionProductChangeGroup ρ P ≫ₛ (groupSchemeActionProductMap T.X i).left
    let t := actFst (G := G.X) Q.toBase ≫ₛ schemeStackMap (ρ.left ≫ b.hom.hom.left)
    (((l ≫ₛ h) ≫ₛ actFst (G := T.X) X.toBase) ≫ₛ schemeStackMap δ.hom.hom.left = t) ∧
      ∀ (z : Over.mk (𝟙 S) ⟶ G.X)
        (sQ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct G.X Q).X),
        sQ ≫ₛ actFst (G := G.X) Q.toBase = Q.toBase ≫ₛ schemeStackMap z.left →
        sQ ≫ₛ t = Q.toBase ≫ₛ schemeStackMap ((z ≫ ρ) ≫ b.hom.hom).left := by
  intro ρ τ l h t
  have va : ∀ {A B C D : StackInGroupoids.{u}} (a : StackInGroupoids.Hom A B)
      (b : StackInGroupoids.Hom B C) (c : StackInGroupoids.Hom C D),
      (a ≫ₛ b) ≫ₛ c = a ≫ₛ (b ≫ₛ c) :=
    fun a b c => Category.assoc (obj := StackInGroupoids.{u}) a b c
  have h1 : ι.inv.hom.hom ≫ ρ = 𝟙 T.X := congrArg (fun k : T ⟶ T => k.hom.hom) ι.inv_hom_id
  have h2 : σ.hom.hom ≫ δ.hom.hom = b.hom.hom := congrArg (fun k : T ⟶ T => k.hom.hom) hb
  have h3 : (τ ≫ ρ) ≫ δ.hom.hom = ρ ≫ b.hom.hom := by
    change (((ρ ≫ σ.hom.hom) ≫ ι.inv.hom.hom) ≫ ρ) ≫ δ.hom.hom = _
    rw [Category.assoc (ρ ≫ σ.hom.hom), h1, Category.comp_id, Category.assoc, h2]
  have hτ : (τ.left ≫ ρ.left) ≫ δ.hom.hom.left = ρ.left ≫ b.hom.hom.left :=
    congrArg (fun k => k.left) h3
  refine ⟨?_, ?_⟩
  · exact (congrArg (fun k => k ≫ₛ schemeStackMap δ.hom.hom.left)
      (bigJFixed_family_point_fst_comp τ ρ w i)).trans ((va _ _ _).trans
        (congrArg (fun k => actFst (G := G.X) Q.toBase ≫ₛ k)
          ((schemeStackMap_comp_eq (τ.left ≫ ρ.left) δ.hom.hom.left).symm.trans
            (congrArg schemeStackMap hτ))))
  · intro z sQ hQ
    exact (va _ _ _).symm.trans ((congrArg
      (fun k => k ≫ₛ schemeStackMap (ρ.left ≫ b.hom.hom.left)) hQ).trans ((va _ _ _).trans
        (congrArg (fun k => Q.toBase ≫ₛ k)
          ((schemeStackMap_comp_eq z.left (ρ.left ≫ b.hom.hom.left)).symm.trans
            (congrArg schemeStackMap (Category.assoc z.left ρ.left b.hom.hom.left).symm)))))

end HodgeAtoms.Stack
