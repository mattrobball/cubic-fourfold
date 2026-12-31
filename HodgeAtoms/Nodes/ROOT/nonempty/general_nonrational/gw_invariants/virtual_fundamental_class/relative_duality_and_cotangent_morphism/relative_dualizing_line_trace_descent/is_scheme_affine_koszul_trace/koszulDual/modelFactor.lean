module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
public import Mathlib.RingTheory.Regular.RegularSequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation.surjective.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.etaIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.modelEquation.api
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import StacksFrontier.AlgebraicGeometry.Perfect.PerfectApproximation.KoszulLiftSheaf

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f

/-- Every map of sheaves between the two shifted model modules of a weakly regular sequence is a
multiple of the model of the normalized Koszul class. -/
theorem exists_smul_comp_isSchemeAffineKoszulModelMap
    {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A)
    (hr : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r))
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
        (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj (ModuleCat.of A A))
    (hσ : IsKoszulTopEvaluation A r (ModuleCat.of A A) ((-1 : A) ^ (c * (c - 1) / 2)) σ)
    (s : (D[Spec (CommRingCat.of A), -1]).obj ((tilde.functor (CommRingCat.of A)).obj
        (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) ⟶
      (D[Spec (CommRingCat.of A), -1 - c]).obj ((tilde.functor (CommRingCat.of A)).obj
        (ModuleCat.of A A))) :
    ∃ x : A, s = (D[Spec (CommRingCat.of A), -1]).map ((tilde.functor (CommRingCat.of A)).map
      (x • 𝟙 _)) ≫ isSchemeAffineKoszulModelMap A r σ := by
  let F := tilde.functor (CommRingCat.of A)
  have : F.Additive := ⟨fun {X Y} f g => tilde.map_add f g⟩
  have : Limits.PreservesFiniteLimits F := preservesFiniteLimits_tildeFunctor
  have : F.IsLeftAdjoint := (tilde.adjunction (R := CommRingCat.of A)).isLeftAdjoint
  have : Limits.PreservesFiniteColimits F := inferInstance
  let B := ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
  let e := F.mapDerivedCategorySingleFunctor (-1)
  let d := F.mapDerivedCategorySingleFunctor (-1 - c)
  let G := F.mapDerivedCategory
  let J := DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)
  let H := D[Spec (CommRingCat.of A), -1]
  obtain ⟨τ, hτ⟩ := (Stacks.AffineTilde.mapDerivedCategoryTildeFullyFaithful
    (CommRingCat.of A)).map_surjective (e.hom.app B ≫ s ≫ d.inv.app (ModuleCat.of A A))
  obtain ⟨x, hx⟩ := IsKoszulTopEvaluation.exists_eq_smul_comp r hr σ τ hσ
  refine ⟨x, ?_⟩
  have hn : H.map (F.map (x • 𝟙 B)) ≫ e.inv.app B = e.inv.app B ≫ G.map (J.map (x • 𝟙 B)) :=
    e.inv.naturality (x • 𝟙 B)
  have h1 : s = e.inv.app B ≫ G.map τ ≫ d.hom.app (ModuleCat.of A A) := by
    change G.map τ = _ at hτ
    rw [hτ]
    simp only [Category.assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc]
    exact (Category.comp_id _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (isSchemeAffineKoszulModelMap_eq A r σ).symm)
  change s = H.map (F.map (x • 𝟙 B)) ≫ e.inv.app B ≫ G.map σ ≫ d.hom.app (ModuleCat.of A A)
  rw [h1, hx, G.map_comp, reassoc_of% hn, Category.assoc]

/-- For a weakly regular sequence, every map from the direct image of the shifted structure sheaf of
the closed subscheme to the shifted structure sheaf factors through a map that corresponds to the
normalized Koszul class. -/
theorem exists_eq_map_comp_of_koszulModel
    {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A)
    (hr : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r)) :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := A ⧸ I
    let X := Spec (CommRingCat.of A)
    let Y := Spec (CommRingCat.of B)
    let i' := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    let L' := ModuleCat.of B (ULift.{u} B)
    let Lt : Y.Modules := (tilde.functor (CommRingCat.of B)).obj L'
    let T : DerivedCategory X.Modules := (D[X, -1 - c]).obj ((tilde.functor (CommRingCat.of A)).obj
      (ModuleCat.of A A))
    ∀ (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
        (ModuleCat.of A (ULift.{u} B)) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj (ModuleCat.of A A)),
      IsKoszulTopEvaluation A r (ModuleCat.of A A) ((-1 : A) ^ (c * (c - 1) / 2)) σ →
      ∀ (κ s : R[i'].obj ((D[Y, -1]).obj Lt) ⟶ T),
        isSchemeAffineKoszulEta r ≫ κ = isSchemeAffineKoszulModelMap A r σ →
        ∃ f : Lt ⟶ Lt, s = R[i'].map ((D[Y, -1]).map f) ≫ κ := by
  intro I B X Y i' L' Lt T σ hσ κ s hκ
  obtain ⟨x, hx⟩ := exists_smul_comp_isSchemeAffineKoszulModelMap r hr σ hσ
    (isSchemeAffineKoszulEta r ≫ s)
  let f : L' ⟶ L' := (Ideal.Quotient.mk I x : B) • 𝟙 L'
  have hf : (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).map f =
      x • 𝟙 (ModuleCat.of A (ULift.{u} B)) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    rfl
  refine ⟨(tilde.functor (CommRingCat.of B)).map f, ?_⟩
  have hη := isSchemeAffineKoszulEta_natural r f
  have hi := isSchemeAffineKoszulEta_isIso r
  refine (cancel_epi (isSchemeAffineKoszulEta r)).mp (hx.trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ κ) hη).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) hκ).symm
  exact congrArg (fun z => (D[X, -1]).map ((tilde.functor (CommRingCat.of A)).map z) ≫ _) hf.symm

end HodgeAtoms
