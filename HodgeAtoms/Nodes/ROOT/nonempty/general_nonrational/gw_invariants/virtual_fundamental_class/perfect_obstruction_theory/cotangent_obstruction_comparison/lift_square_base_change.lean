module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.algebraic_space_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.two_fibre_product_space_map_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.induced_cell_square

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

local notation "Asc" => Pseudofunctor.StrongTrans.associator

/-- Let `U` be a stack over `M ×_N C`, with projections `πU`, `s` and 2-cell `κ`. Let `X₁`, `X₂` be algebraic-space models of `U ×_M T₁`, `U ×_M T₂` and `W₁`, `W₂`
models of `C ×_N T₁'`, `C ×_N T₂'`. If `c` and `c'` satisfy the base-change equations over `a` and `a'`,
if `j₁` and `j₂` satisfy the lift-square equations over `i₁` and `i₂`, and if the comparison
2-cells of the four base maps commute (`hγ`), then the square of `j₁`, `c'`, `c`, `j₂` commutes. -/
theorem algSpaceMap_comp_eq_of_liftSquares
    {U M N C : StackInGroupoids.{u}} (πU : StackInGroupoids.Hom U M) (s : StackInGroupoids.Hom U C)
    (p : StackInGroupoids.Hom M N) (q : StackInGroupoids.Hom C N)
    (κ : Cell(U, N; πU.vcomp p, s.vcomp q))
    {T₁ T₂ T₁' T₂' : Scheme.{u}} (a : T₁ ⟶ T₂) (a' : T₁' ⟶ T₂') (i₁ : T₁ ⟶ T₁') (i₂ : T₂ ⟶ T₂')
    (g₁ : StackInGroupoids.Hom (schemeStack T₁) M) (g₂ : StackInGroupoids.Hom (schemeStack T₂) M)
    (h₁' : StackInGroupoids.Hom (schemeStack T₁') N) (h₂' : StackInGroupoids.Hom (schemeStack T₂') N)
    (γ₁ : Cell(schemeStack T₁, N; g₁.vcomp p, (schemeStackMap i₁).vcomp h₁'))
    (γ₂ : Cell(schemeStack T₂, N; g₂.vcomp p, (schemeStackMap i₂).vcomp h₂'))
    (αg : Cell(schemeStack T₁, M; (schemeStackMap a).vcomp g₂, g₁))
    (αh' : Cell(schemeStack T₁', N; (schemeStackMap a').vcomp h₂', h₁'))
    (θ : Cell(schemeStack T₁, schemeStack T₂'; (schemeStackMap a).vcomp (schemeStackMap i₂),
      (schemeStackMap i₁).vcomp (schemeStackMap a')))
    (hγ : (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) αg p ≪≫ γ₁).hom =
      (Asc (schemeStackMap a) g₂ p ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap a) γ₂ ≪≫
        (Asc (schemeStackMap a) (schemeStackMap i₂) h₂').symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ h₂' ≪≫
        Asc (schemeStackMap i₁) (schemeStackMap a') h₂' ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap i₁) αh').hom)
    {X₁ X₂ W₁ W₂ : AlgSpace.{u}}
    (r₁ : StackInGroupoids.Hom (ofAlgSpace X₁) (twoFibreProductStack πU g₁))
    (r₂ : StackInGroupoids.Hom (ofAlgSpace X₂) (twoFibreProductStack πU g₂))
    (r₁' : StackInGroupoids.Hom (ofAlgSpace W₁) (twoFibreProductStack q h₁'))
    (r₂' : StackInGroupoids.Hom (ofAlgSpace W₂) (twoFibreProductStack q h₂'))
    (e₂' : Bicategory.Equivalence (ofAlgSpace W₂).toSchPseudofunctor
      (twoFibreProductStack q h₂').toSchPseudofunctor)
    (hr₂' : r₂' = e₂'.hom)
    (π₁ : X₁ ⟶ AlgSpace.ofScheme.obj T₁) (π₂ : X₂ ⟶ AlgSpace.ofScheme.obj T₂)
    (π₁' : W₁ ⟶ AlgSpace.ofScheme.obj T₁') (π₂' : W₂ ⟶ AlgSpace.ofScheme.obj T₂')
    (c : X₁ ⟶ X₂) (c' : W₁ ⟶ W₂) (j₁ : X₁ ⟶ W₁) (j₂ : X₂ ⟶ W₂)
    (eE : Cell(ofAlgSpace X₁, U;
      (algebraicSpaceStackMap c).vcomp (r₂.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU g₂)), r₁.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU g₁)))
    (eT : Cell(ofAlgSpace X₁, schemeStack T₂;
      (algebraicSpaceStackMap c).vcomp (r₂.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU g₂)),
      (r₁.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU g₁)).vcomp (schemeStackMap a)))
    (hc : (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eE πU ≪≫ Asc r₁ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU g₁) πU ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₁ (twoFibreProductComm.{u, u + 1} πU g₁) ≪≫
        (Asc r₁ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU g₁) g₁).symm).hom =
      (Asc (algebraicSpaceStackMap c) (r₂.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU g₂)) πU ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (algebraicSpaceStackMap c) (Asc r₂ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU g₂) πU) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (algebraicSpaceStackMap c)
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₂ (twoFibreProductComm.{u, u + 1} πU g₂)) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (algebraicSpaceStackMap c) (Asc r₂ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU g₂) g₂).symm ≪≫
        (Asc (algebraicSpaceStackMap c) (r₂.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU g₂)) g₂).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eT g₂ ≪≫
        Asc (r₁.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU g₁)) (schemeStackMap a) g₂ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (r₁.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU g₁)) αg).hom)
    (eE' : Cell(ofAlgSpace W₁, C;
      (algebraicSpaceStackMap c').vcomp (r₂'.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h₂')), r₁'.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h₁')))
    (eT' : Cell(ofAlgSpace W₁, schemeStack T₂';
      (algebraicSpaceStackMap c').vcomp (r₂'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h₂')),
      (r₁'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h₁')).vcomp (schemeStackMap a')))
    (hc' : (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eE' q ≪≫ Asc r₁' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h₁') q ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₁' (twoFibreProductComm.{u, u + 1} q h₁') ≪≫
        (Asc r₁' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h₁') h₁').symm).hom =
      (Asc (algebraicSpaceStackMap c') (r₂'.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h₂')) q ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (algebraicSpaceStackMap c') (Asc r₂' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h₂') q) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (algebraicSpaceStackMap c')
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₂' (twoFibreProductComm.{u, u + 1} q h₂')) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (algebraicSpaceStackMap c') (Asc r₂' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h₂') h₂').symm ≪≫
        (Asc (algebraicSpaceStackMap c') (r₂'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h₂')) h₂').symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eT' h₂' ≪≫
        Asc (r₁'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h₁')) (schemeStackMap a') h₂' ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (r₁'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h₁')) αh').hom)
    (eπ₁ : Cell(ofAlgSpace X₁, schemeStack T₁; r₁.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU g₁), algebraicSpaceStackMap π₁))
    (eπ₁' : Cell(ofAlgSpace W₁, schemeStack T₁'; r₁'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h₁'), algebraicSpaceStackMap π₁'))
    (sq₁ : Cell(ofAlgSpace X₁, schemeStack T₁';
      (algebraicSpaceStackMap π₁).vcomp (schemeStackMap i₁),
      (algebraicSpaceStackMap j₁).vcomp (algebraicSpaceStackMap π₁')))
    (eC₁ : Cell(ofAlgSpace X₁, C;
      ((algebraicSpaceStackMap j₁).vcomp r₁').vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h₁'),
      r₁.vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU g₁).vcomp s)))
    (hj₁ : (Asc ((algebraicSpaceStackMap j₁).vcomp r₁') (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h₁') q ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) ((algebraicSpaceStackMap j₁).vcomp r₁') (twoFibreProductComm.{u, u + 1} q h₁') ≪≫
        (Asc ((algebraicSpaceStackMap j₁).vcomp r₁') (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h₁') h₁').symm).hom =
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eC₁ q ≪≫ Asc r₁ ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU g₁).vcomp s) q ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₁ (Asc (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU g₁) s q) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₁ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU g₁) κ.symm) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₁ (Asc (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU g₁) πU p).symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₁ (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (twoFibreProductComm.{u, u + 1} πU g₁) p) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₁ (Asc (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU g₁) g₁ p) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₁ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU g₁) γ₁) ≪≫
        (Asc r₁ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU g₁) ((schemeStackMap i₁).vcomp h₁')).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eπ₁ ((schemeStackMap i₁).vcomp h₁') ≪≫
        (Asc (algebraicSpaceStackMap π₁) (schemeStackMap i₁) h₁').symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sq₁ h₁' ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (algebraicSpaceStackMap j₁) eπ₁'.symm) h₁' ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Asc (algebraicSpaceStackMap j₁) r₁' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h₁')).symm h₁').hom)
    (eπ₂ : Cell(ofAlgSpace X₂, schemeStack T₂; r₂.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU g₂), algebraicSpaceStackMap π₂))
    (eπ₂' : Cell(ofAlgSpace W₂, schemeStack T₂'; r₂'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h₂'), algebraicSpaceStackMap π₂'))
    (sq₂ : Cell(ofAlgSpace X₂, schemeStack T₂';
      (algebraicSpaceStackMap π₂).vcomp (schemeStackMap i₂),
      (algebraicSpaceStackMap j₂).vcomp (algebraicSpaceStackMap π₂')))
    (eC₂ : Cell(ofAlgSpace X₂, C;
      ((algebraicSpaceStackMap j₂).vcomp r₂').vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h₂'),
      r₂.vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU g₂).vcomp s)))
    (hj₂ : (Asc ((algebraicSpaceStackMap j₂).vcomp r₂') (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h₂') q ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) ((algebraicSpaceStackMap j₂).vcomp r₂') (twoFibreProductComm.{u, u + 1} q h₂') ≪≫
        (Asc ((algebraicSpaceStackMap j₂).vcomp r₂') (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h₂') h₂').symm).hom =
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eC₂ q ≪≫ Asc r₂ ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU g₂).vcomp s) q ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₂ (Asc (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU g₂) s q) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₂ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU g₂) κ.symm) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₂ (Asc (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU g₂) πU p).symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₂ (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (twoFibreProductComm.{u, u + 1} πU g₂) p) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₂ (Asc (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU g₂) g₂ p) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₂ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU g₂) γ₂) ≪≫
        (Asc r₂ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU g₂) ((schemeStackMap i₂).vcomp h₂')).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eπ₂ ((schemeStackMap i₂).vcomp h₂') ≪≫
        (Asc (algebraicSpaceStackMap π₂) (schemeStackMap i₂) h₂').symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sq₂ h₂' ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (algebraicSpaceStackMap j₂) eπ₂'.symm) h₂' ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Asc (algebraicSpaceStackMap j₂) r₂' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h₂')).symm h₂').hom) :
    j₁ ≫ c' = c ≫ j₂ := by
  obtain ⟨m₁, m₂, hm⟩ := exists_iso_of_liftSquares (B := SchPseudofunctor.{u})
    κ γ₁ γ₂ αg αh' θ hγ
    (twoFibreProductComm.{u, u + 1} πU g₁) (twoFibreProductComm.{u, u + 1} πU g₂) (twoFibreProductComm.{u, u + 1} q h₁') (twoFibreProductComm.{u, u + 1} q h₂')
    eE eT hc eE' eT' hc' eπ₁ eπ₁' sq₁ eC₁ hj₁ eπ₂ eπ₂' sq₂ eC₂ hj₂
  exact twoFibreProductSpaceMap_eq_of_proj_iso q h₂' r₂' e₂' hr₂'
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (CategoryTheory.Pseudofunctor.ofPresheafMapComp j₁.hom c'.hom) r₂')
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (CategoryTheory.Pseudofunctor.ofPresheafMapComp c.hom j₂.hom) r₂')
    m₁ m₂ hm

end HodgeAtoms.Stack
