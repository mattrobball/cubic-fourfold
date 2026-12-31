module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.fibrewise_lift
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.maps
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.maps.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.product_stack
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.product_dm
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_totspace
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k]

local notation "S" => Spec (CommRingCat.of k)

/-- The 2-fibre product of two equivariant maps of fppf stacks, with its two projections: it is a
fibrewise 2-pullback, and passing to quotients gives a 2-Cartesian square. -/
theorem exists_equivariant_fibreProduct (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X₀ X₁ X₂ : FppfSliceStack S)
    (A₀ : CoherentGroupPresheafAction (yonedaGrp.obj G) X₀.val)
    (A₁ : CoherentGroupPresheafAction (yonedaGrp.obj G) X₁.val)
    (A₂ : CoherentGroupPresheafAction (yonedaGrp.obj G) X₂.val)
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action) :
    ∃ (W : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) W.val)
      (p₁ : A.action ⟶ A₁.action) (p₂ : A.action ⟶ A₂.action) (ε : p₁ ≫ f ≅ p₂ ≫ g),
      IsFibrewisePullback p₁ p₂ f g ε ∧
      IsTwoCartesian (stackActionQuotientMap G W X₁ A A₁ p₁).left
        (stackActionQuotientMap G W X₂ A A₂ p₂).left
        (stackActionQuotientMap G X₁ X₀ A₁ A₀ f).left
        (stackActionQuotientMap G X₂ X₀ A₂ A₀ g).left := by
  let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
  let W : FppfSliceStack S :=
    ⟨TauCeti.Stack.twoFiberProduct.{u + 1, u} (J.whiskerLeft f) (J.whiskerLeft g),
      coherentActionTwoFibreProduct_isFppfSliceStack G X₀ X₁ X₂ A₀ A₁ A₂ f g⟩
  let A : CoherentGroupPresheafAction (yonedaGrp.obj G) W.val :=
    ⟨(coherentActionTwoFibreProductAction G f g).action,
      (coherentActionTwoFibreProductAction G f g).restrict.trans
        (singleObjSection_comp_coherentActionTwoFibreProduct_slice
          (Γ := yonedaGrp.obj G) (A₀ := A₀) (A₁ := A₁) (A₂ := A₂) f g)⟩
  obtain ⟨ε, h₁, h₂⟩ := exists_coherentActionTwoFibreProduct_square G f g
  refine ⟨W, A, coherentActionTwoFibreProductFst G f g, coherentActionTwoFibreProductSnd G f g, ε,
    ⟨fun b => h₁ b, h₂⟩, ?_⟩
  have h := stackActionQuotient_twoFibreProduct_isTwoCartesian G X₀ X₁ X₂ W A₀ A₁ A₂ A f g
    (𝟙 (coherentActionTwoFibreProductAction G f g).action)
    (fun x => inferInstanceAs (𝟭 _).IsEquivalence)
  obtain ⟨e₁⟩ := stackActionQuotientMap_congr G W X₁ A A₁
    (𝟙 (coherentActionTwoFibreProductAction G f g).action ≫ coherentActionTwoFibreProductFst G f g)
    (coherentActionTwoFibreProductFst G f g) (Bicategory.leftUnitor _)
  obtain ⟨e₂⟩ := stackActionQuotientMap_congr G W X₂ A A₂
    (𝟙 (coherentActionTwoFibreProductAction G f g).action ≫ coherentActionTwoFibreProductSnd G f g)
    (coherentActionTwoFibreProductSnd G f g) (Bicategory.leftUnitor _)
  exact isTwoCartesian_swap (isTwoCartesian_of_iso_top_bot e₂ (Iso.refl _)
    (isTwoCartesian_swap (isTwoCartesian_of_iso_top_bot e₁ (Iso.refl _) h)))

variable {r : ℕ}

/-- The 2-fibre product of equivariant maps of separated finite-type Deligne–Mumford stacks is
again one, and is a fibrewise 2-pullback. -/
theorem exists_equivariantDMStack_fibreProduct (X Y Z : AffineEquivariantDMStack k r)
    (f : X.action.action ⟶ Z.action.action) (g : Y.action.action ⟶ Z.action.action) :
    ∃ (E : AffineEquivariantDMStack k r) (p₁ : E.action.action ⟶ X.action.action)
      (p₂ : E.action.action ⟶ Y.action.action) (ε : p₁ ≫ f ≅ p₂ ≫ g),
      IsFibrewisePullback p₁ p₂ f g ε := by
  obtain ⟨E, hE⟩ := equivariantDMStack_twoFibreProduct_exists X Y Z f g
  let T := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))
  have h : ∀ F, F = (coherentActionTwoFibreProductAction T (A₀ := Z.action) (A₁ := X.action)
      (A₂ := Y.action) f g).action →
      ∃ (p₁ : F ⟶ X.action.action) (p₂ : F ⟶ Y.action.action) (ε : p₁ ≫ f ≅ p₂ ≫ g),
        IsFibrewisePullback p₁ p₂ f g ε := by
    rintro _ rfl
    obtain ⟨ε, h₁, h₂⟩ := exists_coherentActionTwoFibreProduct_square T (A₀ := Z.action)
      (A₁ := X.action) (A₂ := Y.action) f g
    exact ⟨coherentActionTwoFibreProductFst T f g, coherentActionTwoFibreProductSnd T f g, ε,
      ⟨fun b => h₁ b, h₂⟩⟩
  exact ⟨E, h _ (hE.trans (coherentActionTwoFibreProductAction_action T (A₀ := Z.action)
    (A₁ := X.action) (A₂ := Y.action) f g).symm)⟩

end HodgeAtoms.Stack
