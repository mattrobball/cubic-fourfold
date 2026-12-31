module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.character_line_trivial_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.quotient_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.section_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.translation_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twist_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.carrier_scalar

/-! # Scalars of character lines and of their twists at translations -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- An automorphism of a point of the classifying stack that is conjugate, by an isomorphism over
the base, to the translation of the trivial torsor by a point of the torus acts on each character
line by the value of the character at that point. -/
theorem torusCharacterLine_scalar_of_translation {k : Type u} [Field k]
    (G : Grp (Over (Spec (CommRingCat.of k)))) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom]
    (split : G ≅ splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1)))
    (χ : ULift.{u} (Fin 1) →₀ ℤ)
    (y : (quotientStackOver G.X
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))).X.toSchPseudofunctor.CoGrothendieck)
    (α : y ⟶ y) (hα : α.base = 𝟙 y.base)
    (U : Over (Spec (CommRingCat.of k))) (g : U ⟶ G.X)
    (ε : (sliceExtensionTotalComparison
        (quotientSlice G.X (Over.mk (𝟙 (Spec (CommRingCat.of k)))))).obj y ≅
      (trivialTorsorFunctor G).obj U)
    (hε : ∃ h, ε.hom.base = eqToHom h)
    (h : (sliceExtensionTotalComparison
        (quotientSlice G.X (Over.mk (𝟙 (Spec (CommRingCat.of k)))))).map α =
      ε.hom ≫ trivialTorsorRightTranslation G g ≫ ε.inv)
    (x : y.base ⟶ Spec (CommRingCat.of k)) (hx : Over.mk x = U) :
    bigJFixed_scalar_action (torusCharacterLine split χ) α hα
      (charUnit split χ (eqToHom hx ≫ g)).val := by
  subst hx
  rw [eqToHom_refl, Category.id_comp]
  have he : ∃ r, (totalProj (quotientSlice G.X
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))))).map ε.hom = eqToHom r := by
    obtain ⟨r, hr⟩ := hε
    exact ⟨congrArg (fun U => U.left) r,
      (congrArg (fun f => f.left) hr).trans (Over.eqToHom_left r)⟩
  unfold bigJFixed_scalar_action
  apply (cancel_epi ((Scheme.Modules.pullbackCongr hα).hom.app
    ((torusCharacterLine split χ).pullback y).obj)).mp
  rw [bigJFixed_transition_hom, bigJFixed_transition_id]
  exact torusCharacterLine_trivial_rightTranslation_action split χ y x ε he g α hα h

set_option backward.isDefEq.respectTransparency false in
/-- If the first map kills an automorphism over the identity and a bundle has a scalar action at
its image under the second map, then the automorphism acts on the external product by that
scalar. -/
theorem stackFiniteLocallyFree_external_scalar {A B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom A B) (q : StackInGroupoids.Hom A C)
    (E : StackFiniteLocallyFreeModule B) (L : StackFiniteLocallyFreeModule C)
    {z : A.toSchPseudofunctor.CoGrothendieck} (a : z ⟶ z) (ha : a.base = 𝟙 z.base)
    (hp : (Pseudofunctor.CoGrothendieck.map p).map a = 𝟙 _) (r : Γ(z.base, ⊤))
    (hq : bigJFixed_scalar_action L ((Pseudofunctor.CoGrothendieck.map q).map a) ha r)
    (m : (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p E)
      (stackFiniteLocallyFree_pullback q L)).carrier.val.obj (op z)) :
    (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p E)
      (stackFiniteLocallyFree_pullback q L)).carrier.val.map a.op m =
        gammaSmul' (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p E)
          (stackFiniteLocallyFree_pullback q L)) r m := by
  have h₁ : ∀ (b : (Pseudofunctor.CoGrothendieck.map p).obj z ⟶
      (Pseudofunctor.CoGrothendieck.map p).obj z) (hb : b.base = 𝟙 _), b = 𝟙 _ →
      bigJFixed_scalar_action E b hb 1 := by
    rintro b hb rfl
    unfold bigJFixed_scalar_action
    rw [Scheme.Modules.globalSectionsSmul_one]
    exact (Category.comp_id _).symm
  exact bigJFixed_carrier_scalar _ a ha r (bigJFixed_twist_scalar _ _ a ha r
    (bigJFixed_pull_scalar p E a ha 1 (h₁ _ ha hp)) (bigJFixed_pull_scalar q L a ha r hq))
    m

end HodgeAtoms
