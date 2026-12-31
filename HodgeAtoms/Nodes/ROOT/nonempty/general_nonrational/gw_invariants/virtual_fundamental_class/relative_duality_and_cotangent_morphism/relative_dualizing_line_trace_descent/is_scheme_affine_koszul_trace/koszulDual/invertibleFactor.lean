module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.koszulDual.modelFactor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.koszulDual.invertibleFrame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.quotientRigidity
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.Exactness

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f

/-- If maps out of one object factor through a fixed map after an additive functor, so do maps out of
any object whose identity is a finite sum of maps through that object. -/
theorem exists_factor_of_sum_comp_eq_id {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] (G : C ⥤ D) [G.Additive] {L N : C} {T : D} (κ : G.obj L ⟶ T)
    (h : ∀ s : G.obj L ⟶ T, ∃ f : L ⟶ L, s = G.map f ≫ κ) {n : ℕ} (a : Fin n → (N ⟶ L))
    (b : Fin n → (L ⟶ N)) (hab : ∑ j, a j ≫ b j = 𝟙 N) (s : G.obj N ⟶ T) :
    ∃ g : N ⟶ L, s = G.map g ≫ κ := by
  choose f hf using fun j => h (G.map (b j) ≫ s)
  refine ⟨∑ j, a j ≫ f j, ?_⟩
  rw [G.map_sum, Preadditive.sum_comp]
  calc s = G.map (∑ j, a j ≫ b j) ≫ s := by rw [hab, G.map_id, Category.id_comp]
    _ = ∑ j, G.map (a j) ≫ G.map (b j) ≫ s := by
        rw [G.map_sum, Preadditive.sum_comp]
        simp only [G.map_comp, Category.assoc]
    _ = _ := Finset.sum_congr rfl fun j _ => by rw [hf j, G.map_comp, Category.assoc]

/-- If maps out of one object factor through a fixed map after an additive functor and only the
identity fixes that map, then a map from this object that carries some map to the fixed map has a
one-sided inverse. -/
theorem exists_comp_eq_id_of_rigid {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] (G : C ⥤ D) [G.Additive] {L N : C} {T : D} (κ : G.obj L ⟶ T)
    (h : ∀ s : G.obj L ⟶ T, ∃ f : L ⟶ L, s = G.map f ≫ κ)
    (hid : ∀ f : L ⟶ L, G.map f ≫ κ = κ → f = 𝟙 L) {n : ℕ} (a : Fin n → (N ⟶ L))
    (b : Fin n → (L ⟶ N)) (hab : ∑ j, a j ≫ b j = 𝟙 N) (u : L ⟶ N) (s : G.obj N ⟶ T)
    (hs : G.map u ≫ s = κ) : ∃ g : N ⟶ L, u ≫ g = 𝟙 L := by
  obtain ⟨g, hg⟩ := exists_factor_of_sum_comp_eq_id G κ h a b hab s
  exact ⟨g, hid _ (by rw [G.map_comp, Category.assoc, ← hg, hs])⟩

/-- The structure sheaf of an affine scheme, written as the sheaf of the ring in the bigger universe,
is invertible. -/
theorem isInvertible_tilde_ulift (B : CommRingCat.{u}) :
    SheafOfModules.isInvertible (Spec B)
      ((tilde.functor B).obj (ModuleCat.of B (ULift.{u} B))) :=
  (isInvertible_tilde_iff (ModuleCat.of B (ULift.{u} B))).mpr
    (Module.Invertible.congr (ULift.moduleEquiv (R := B) (M := B)).symm)

/-- A map between invertible sheaves with a one-sided inverse is an isomorphism. -/
theorem isIso_of_comp_eq_id_of_isInvertible {Y : Scheme.{u}} {L N : Y.Modules}
    (hL : SheafOfModules.isInvertible Y L) (hN : SheafOfModules.isInvertible Y N)
    (u : L ⟶ N) (g : N ⟶ L) (h : u ≫ g = 𝟙 L) : IsIso u := by
  have : Epi g := epi_of_epi_fac h
  have : SheafOfModules.isInvertible Y L := hL
  have : SheafOfModules.isInvertible Y N := hN
  have hgi : IsIso g := Scheme.Modules.Hom.isIso_of_epi_of_isInvertible g
  have h2 : u = inv g := IsIso.eq_inv_of_inv_hom_id h
  rw [h2]
  infer_instance

/-- Only the identity of the structure sheaf of the closed subscheme fixes a map that corresponds to
the normalized Koszul class. -/
theorem eq_id_of_map_comp_koszulModel
    {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := A ⧸ I
    let X := Spec (CommRingCat.of A)
    let Y := Spec (CommRingCat.of B)
    let i' := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    let Lt : Y.Modules := (tilde.functor (CommRingCat.of B)).obj (ModuleCat.of B (ULift.{u} B))
    let T : DerivedCategory X.Modules := (D[X, -1 - c]).obj ((tilde.functor (CommRingCat.of A)).obj
      (ModuleCat.of A A))
    ∀ (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
        (ModuleCat.of A (ULift.{u} B)) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj (ModuleCat.of A A)),
      IsKoszulTopEvaluation A r (ModuleCat.of A A) ((-1 : A) ^ (c * (c - 1) / 2)) σ →
      ∀ (κ : R[i'].obj ((D[Y, -1]).obj Lt) ⟶ T),
        isSchemeAffineKoszulEta r ≫ κ = isSchemeAffineKoszulModelMap A r σ →
        ∀ f : Lt ⟶ Lt, R[i'].map ((D[Y, -1]).map f) ≫ κ = κ → f = 𝟙 Lt := by
  intro I B X Y i' Lt T σ hσ κ hκ f h
  obtain ⟨f', rfl⟩ := (tilde.fullyFaithfulFunctor (R := CommRingCat.of B)).map_surjective f
  have h2 : f' = 𝟙 _ :=
    IsKoszulTopEvaluation.quotient_rigid r σ hσ (Iso.refl _) κ (𝟙 _)
      (R[i'].map ((D[Y, -1]).map ((tilde.functor (CommRingCat.of B)).map f'))) f'
      ((Category.id_comp _).trans (Category.comp_id _).symm) h
      ((congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))).trans hκ)
  rw [h2, CategoryTheory.Functor.map_id]

/-- If a map from the structure sheaf of the closed subscheme to an invertible sheaf carries some
map out of the direct image of that sheaf to a map that corresponds to the normalized Koszul class,
then it is an isomorphism. -/
theorem isIso_of_map_comp_eq_koszulModel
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
      ∀ (N : Y.Modules) (_ : SheafOfModules.isInvertible Y N) (u : Lt ⟶ N)
        (s : R[i'].obj ((D[Y, -1]).obj N) ⟶ T),
        isSchemeAffineKoszulEta r ≫ R[i'].map ((D[Y, -1]).map u) ≫ s =
          isSchemeAffineKoszulModelMap A r σ → IsIso u := by
  intro I B X Y i' L' Lt T σ hσ N hN u s hs
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = R[i'].map ((D[Y, -1]).map u) ≫ s := ⟨_, rfl⟩
  have hκ' : isSchemeAffineKoszulEta r ≫ κ = isSchemeAffineKoszulModelMap A r σ :=
    (congrArg (_ ≫ ·) hκ).trans hs
  obtain ⟨n, a, b, hab⟩ := exists_sum_comp_eq_id_of_isInvertible (CommRingCat.of B) N hN
  have : (R[i']).Additive := CategoryTheory.Functor.additive_of_preserves_binary_products _
  obtain ⟨g, hg⟩ := exists_comp_eq_id_of_rigid (D[Y, -1] ⋙ R[i']) κ
    (fun s' => exists_eq_map_comp_of_koszulModel r hr σ hσ κ s' hκ')
    (eq_id_of_map_comp_koszulModel r σ hσ κ hκ') a b hab u s hκ.symm
  exact isIso_of_comp_eq_id_of_isInvertible
    (isInvertible_tilde_ulift (CommRingCat.of B)) hN u g hg

end HodgeAtoms
