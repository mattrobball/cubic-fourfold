module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_naturality
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "D[" X "]" =>
  DerivedCategory (DifferentialStackModules X)

/-- Naturality of the obstruction morphism for a map of coefficients and
a change of curve base. Neither comparison has to be invertible. -/
theorem verticalObstructionMorphism
    {U M : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (A A' H X X' : D[U]) (K K' : D[M])
    (f : A ⟶ A') (l : X ⟶ X') (m : K ⟶ K')
    (d : A ⟶ X) (d' : A' ⟶ X')
    (c : (dmStackDerivedPullback π hM hU).obj K ⟶ X)
    (c' : (dmStackDerivedPullback π hM hU).obj K' ⟶ X')
    [IsIso c] [IsIso c']
    (trace : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj H ⟶ 𝟙_ D[M])
    [hγ : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H K)]
    [hγ' : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H K')]
    (hd : f ≫ d' = d ≫ l)
    (hc : (dmStackDerivedPullback π hM hU).map m ≫ c' = c ≫ l) :
    (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).map (f ▷ H) ≫
        universalCotangentMorphismComposite π hU hM A' H X' K' d' c' trace =
      universalCotangentMorphismComposite π hU hM A H X K d c trace ≫ m := by
  let R := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)
  let L := dmStackDerivedPullback π hM hU
  let γ := canonicalProjectionMorphism (Ret[M]) (Ret[U])
    (inducedEtaleRingedToposMorphism π hM hU)
  have hi : l ≫ inv c' = inv c ≫ L.map m := by
    apply (cancel_epi c).mp
    rw [IsIso.hom_inv_id_assoc, ← Category.assoc, ← hc, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  have hb := BraidedCategory.braiding_naturality f (𝟙 H)
  rw [tensorHom_id, id_tensorHom] at hb
  have he : (f ▷ H) ≫ (β_ A' H).hom ≫ (H ◁ (d' ≫ inv c')) =
      ((β_ A H).hom ≫ (H ◁ (d ≫ inv c))) ≫ (H ◁ L.map m) := by
    rw [← Category.assoc, hb, Category.assoc, ← whiskerLeft_comp, ← Category.assoc f,
      hd, Category.assoc, hi, ← Category.assoc d, whiskerLeft_comp H (d ≫ inv c),
      Category.assoc]
  have hn : γ.1 H K ≫ R.map (H ◁ L.map m) = (R.obj H ◁ m) ≫ γ.1 H K' := by
    have ht := γ.2.2.2 (K0 := K) (K0' := K') H m
    rw [id_tensorHom, id_tensorHom] at ht
    exact ht
  have hg : R.map (H ◁ L.map m) ≫ inv (γ.1 H K') = inv (γ.1 H K) ≫ (R.obj H ◁ m) := by
    apply (cancel_epi (γ.1 H K)).mp
    rw [IsIso.hom_inv_id_assoc, ← Category.assoc, hn, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  have ht := cotangentTraceUnitor (𝟙 (R.obj H)) m trace trace (Category.id_comp _)
  rw [id_tensorHom] at ht
  rw [universalCotangentMorphismComposite_def, universalCotangentMorphismComposite_def,
    ← Category.assoc, ← CategoryTheory.Functor.map_comp, he, CategoryTheory.Functor.map_comp,
    Category.assoc, reassoc_of% hg, ht]
  simp only [Category.assoc, γ]

end HodgeAtoms.Stack
