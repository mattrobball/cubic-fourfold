module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map
import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_source
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.base_descent_compat

public noncomputable section


open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z


set_option backward.isDefEq.respectTransparency false

/-- Transport both absolute presentations and compare the relative presentations through
a common lift. The two change-of-base arrows form a commutative square. -/
theorem relativeDmCotangentChangeBaseMap_transport_lifts
    {B : Scheme.{u}} {M S : StackInGroupoids.{u}}
    (hM : IsDeligneMumford M) (hS : IsAlgebraicStack S)
    (hB : IsAlgebraicStack (schemeStack B))
    (f g₁ g₂ : St M ⟶ St (schemeStack B)) (p₁ p₂ q : St M ⟶ St S)
    (b : St S ⟶ St (schemeStack B))
    (hf₁ : f = g₁) (hf₂ : f = g₂)
    (e₁ : 𝟙 (St M) ≫ g₁ ≅ p₁ ≫ b) (e₂ : 𝟙 (St M) ≫ g₂ ≅ p₂ ≫ b)
    (a₁ : 𝟙 (St M) ≫ p₁ ≅ q ≫ 𝟙 (St S)) (a₂ : 𝟙 (St M) ≫ p₂ ≅ q ≫ 𝟙 (St S))
    (t : 𝟙 (St M) ≫ f ≅ q ≫ b)
    (F₁ F₂ : RelativeDmCotangentPresentation f)
    (P₁ I₁ : RelativeDmCotangentPresentation p₁)
    (P₂ I₂ : RelativeDmCotangentPresentation p₂)
    (Q : RelativeDmCotangentPresentation q)
    (h₁ : P₁ = I₁) (h₂ : P₂ = I₂)
    (c₁ : RelativeDmCotangentPresentationMap (hf₁ ▸ F₁ : RelativeDmCotangentPresentation g₁)
      P₁ (𝟙 (St M)) b e₁)
    (c₂ : RelativeDmCotangentPresentationMap (hf₂ ▸ F₂ : RelativeDmCotangentPresentation g₂)
      P₂ (𝟙 (St M)) b e₂)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (Ring[M])))]
    (i₁ : I₁.cotangentObject hM hS ≅ Q.cotangentObject hM hS)
    (i₂ : I₂.cotangentObject hM hS ≅ Q.cotangentObject hM hS)
    (hi₁ : i₁.hom = (dmDerivedPullbackIdentityIso M hM).inv.app _ ≫
      (RelativeDmCotangentDescent hM hM hS hS p₁ q (𝟙 (St M)) (𝟙 (St S)) a₁ I₁ Q).val)
    (hi₂ : i₂.hom = (dmDerivedPullbackIdentityIso M hM).inv.app _ ≫
      (RelativeDmCotangentDescent hM hM hS hS p₂ q (𝟙 (St M)) (𝟙 (St S)) a₂ I₂ Q).val)
    (d₁ : (hf₁ ▸ F₁ : RelativeDmCotangentPresentation g₁).cotangentObject hM hB =
      F₁.cotangentObject hM hB)
    (d₂ : (hf₂ ▸ F₂ : RelativeDmCotangentPresentation g₂).cotangentObject hM hB =
      F₂.cotangentObject hM hB) :
    (eqToIso d₁ ≪≫ dmCotangentIdentitySquareIso hM hB f F₁ F₂ ≪≫ (eqToIso d₂).symm).hom ≫
      relativeDmCotangentChangeBaseMap b e₂ c₂ hM hS hB =
    relativeDmCotangentChangeBaseMap b e₁ c₁ hM hS hB ≫
      (eqToIso (congrArg (fun P => P.cotangentObject hM hS) h₁) ≪≫ (i₁ ≪≫ i₂.symm) ≪≫
        (eqToIso (congrArg (fun P => P.cotangentObject hM hS) h₂)).symm).hom := by
  cases hf₁
  cases hf₂
  cases h₁
  cases h₂
  have h := relativeDmCotangentChangeBaseMap_compare_lifts hM hS hB f p₁ p₂ q b e₁ e₂
    a₁ a₂ t F₁ F₂ P₁ P₂ Q c₁ c₂
  have he : (dmCotangentIdentitySquareIso hM hB f F₁ F₂).hom ≫
      relativeDmCotangentChangeBaseMap b e₂ c₂ hM hS hB ≫ i₂.hom =
      relativeDmCotangentChangeBaseMap b e₁ c₁ hM hS hB ≫ i₁.hom := by
    rw [hi₁, hi₂]
    exact h
  apply (cancel_mono i₂.hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, eqToHom_refl,
    Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id]
  exact he

end HodgeAtoms.Stack
