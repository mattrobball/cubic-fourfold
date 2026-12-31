module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.section_scalar
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.atlas_map_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.section_smul_laws

/-! # Descent of the factors of a weight projector -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- Let `f` be an endomorphism of the pullback of a bundle `B` to the atlas of a quotient by a
trivial action, commuting with the cell, such that the cell acts on its image by the inverse of a
function `s`. Let `K` be a bundle on whose pullback the cell acts by the inverse of the same
function. If the pullback of `B` is a direct summand of the pullback of `K`, then the inclusion
and the projection, composed with `f`, descend to the quotient. -/
theorem exists_descended_factor {F Q P : StackInGroupoids.{u}} (t : StackInGroupoids.Hom F Q)
    (p : StackInGroupoids.Hom P F)
    (cell : (p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ p ≫ t)
    (cart : IsTwoCartesianWithCell (F := F) (X := Q) (F' := P) (X' := F) t t p p cell)
    (cover : ∀ x : Q.toSchPseudofunctor.CoGrothendieck,
      ∃ (y : F.toSchPseudofunctor.CoGrothendieck)
        (f : (Pseudofunctor.CoGrothendieck.map t).obj y ⟶ x),
        Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base)
    (B K : StackFiniteLocallyFreeModule Q)
    (f : (stackFiniteLocallyFree_pullback t B).carrier ⟶
      (stackFiniteLocallyFree_pullback t B).carrier)
    (i : (stackFiniteLocallyFree_pullback t B).carrier ⟶
      (stackFiniteLocallyFree_pullback t K).carrier)
    (r : (stackFiniteLocallyFree_pullback t K).carrier ⟶
      (stackFiniteLocallyFree_pullback t B).carrier)
    (s s' : ∀ x : P.toSchPseudofunctor.CoGrothendieck, Γ(x.base, ⊤)) (hs : ∀ x, s' x * s x = 1)
    (h₁ : stackFiniteLocallyFree_pullbackMap p f ≫
        stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q) p t p t cell B =
      stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q) p t p t cell B ≫
        stackFiniteLocallyFree_pullbackMap p f)
    (h₂ : ∀ (x : P.toSchPseudofunctor.CoGrothendieck)
      (m : (stackFiniteLocallyFree_pullback p
        (stackFiniteLocallyFree_pullback t B)).carrier.val.obj (op x)),
      gammaSmul' (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_pullback t B)) (s x)
        ((stackFiniteLocallyFree_pullbackMap p f).val.app (op x)
          ((stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q) p t p t cell B).val.app
            (op x) m)) = (stackFiniteLocallyFree_pullbackMap p f).val.app (op x) m)
    (hK : ∀ (x : P.toSchPseudofunctor.CoGrothendieck)
      (m : (stackFiniteLocallyFree_pullback p
        (stackFiniteLocallyFree_pullback t K)).carrier.val.obj (op x)),
      gammaSmul' (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_pullback t K)) (s x)
        ((stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q) p t p t cell K).val.app
          (op x) m) = m) :
    ∃ (u : B.carrier ⟶ K.carrier) (v : K.carrier ⟶ B.carrier),
      stackFiniteLocallyFree_pullbackMap t u = f ≫ i ∧
      stackFiniteLocallyFree_pullbackMap t v = r ≫ f := by
  let D₁ := stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_pullback t B)
  let D₂ := stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_pullback t K)
  let c₁ : D₁.carrier ⟶ D₁.carrier :=
    stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q) p t p t cell B
  let c₂ : D₂.carrier ⟶ D₂.carrier :=
    stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q) p t p t cell K
  let f' : D₁.carrier ⟶ D₁.carrier := stackFiniteLocallyFree_pullbackMap p f
  let i' : D₁.carrier ⟶ D₂.carrier := stackFiniteLocallyFree_pullbackMap p i
  let r' : D₂.carrier ⟶ D₁.carrier := stackFiniteLocallyFree_pullbackMap p r
  have h₁' : f' ≫ c₁ = c₁ ≫ f' := h₁
  have ext {D D' : StackFiniteLocallyFreeModule P} {a b : D.carrier ⟶ D'.carrier}
      (h : ∀ (x : P.toSchPseudofunctor.CoGrothendieck) (m : D.carrier.val.obj (op x)),
        gammaSmul' D' (s x) (a.val.app (op x) m) = gammaSmul' D' (s x) (b.val.app (op x) m)) :
      a = b := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro x
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    exact gammaSmul'_injective D' (hs x.unop) (h x.unop m)
  have hu : (f' ≫ i') ≫ c₂ = c₁ ≫ f' ≫ i' := by
    refine ext fun x m => ?_
    refine (hK x _).trans ?_
    refine Eq.trans ?_ (carrierMap_gammaSmul' i' (s x) (f'.val.app (op x) (c₁.val.app (op x) m)))
    exact (congrArg (fun n => i'.val.app (op x) n) (h₂ x m)).symm
  have hv : (r' ≫ f') ≫ c₁ = c₂ ≫ r' ≫ f' := by
    rw [Category.assoc, h₁']
    refine ext fun x m => ?_
    refine (h₂ x (r'.val.app (op x) m)).trans ?_
    refine Eq.trans ?_ (carrierMap_gammaSmul' (r' ≫ f') (s x) (c₂.val.app (op x) m))
    exact (congrArg (fun n => (r' ≫ f').val.app (op x) n) (hK x m)).symm
  have hcomp : ∀ {D₁ D₂ D₃ : StackFiniteLocallyFreeModule F} (g : D₁.carrier ⟶ D₂.carrier)
      (h : D₂.carrier ⟶ D₃.carrier), stackFiniteLocallyFree_pullbackMap p (g ≫ h) =
        stackFiniteLocallyFree_pullbackMap p g ≫ stackFiniteLocallyFree_pullbackMap p h := by
    intro D₁ D₂ D₃ g h
    apply SheafOfModules.hom_ext
    simp only [stackFiniteLocallyFree_pullbackMap_val, SheafOfModules.comp_val, Functor.map_comp]
  have hu'' : stackFiniteLocallyFree_pullbackMap p (f ≫ i) ≫ c₂ =
      c₁ ≫ stackFiniteLocallyFree_pullbackMap p (f ≫ i) := by
    rw [hcomp]; exact hu
  have hv'' : stackFiniteLocallyFree_pullbackMap p (r ≫ f) ≫ c₁ =
      c₂ ≫ stackFiniteLocallyFree_pullbackMap p (r ≫ f) := by
    rw [hcomp]; exact hv
  obtain ⟨u, hu'⟩ := exists_carrierMap_of_atlasMap t p p cell cart cover B K (f ≫ i) hu''
  obtain ⟨v, hv'⟩ := exists_carrierMap_of_atlasMap t p p cell cart cover K B (r ≫ f) hv''
  exact ⟨u, v, hu', hv'⟩

end HodgeAtoms
