module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_scheme_compare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_arrow_tests
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "dm" => schemeStack_isDeligneMumford
local notation "sm" => HodgeAtoms.schemeStackMap
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "Mod(" T ")" => SheafOfModules.{1} (ringCatSheaf
  (structureSheafCommRing (schemeStack T).toSchPseudofunctor))

theorem forgettingCartier_scheme_pull {X B T : Scheme.{0}} (i : B ⟶ X) (z : T ⟶ B)
    {M N : Mod(X)} {P Q : Mod(B)} (D : M ⟶ N) (f : P ⟶ Q)
    (h : Nonempty (Arrow.mk ((dmModulePullback (sm i) (dm X) (dm B)).map D) ≅ Arrow.mk f)) :
    (dmModulePullback (sm z) (dm B) (dm T)).map f = 0 ↔
      (dmModulePullback (sm (z ≫ i)) (dm X) (dm T)).map D = 0 := by
  exact (forgettingCartier_arrow_tests
    (dmModulePullbackComp (sm z) (sm i) (dm T) (dm B) (dm X) ≪≫
      etalePullbackTwoIso (dm X) (dm T) (schemeStackMapCompIso z i _ rfl)) D f h).2.2.symm

theorem forgettingCartier_scheme_tests {A : Type} [CommRing A] (a : A)
    (h : Polynomial A →ₐ[A] Polynomial A)
    (hx : h Polynomial.X = algebraMap A (Polynomial A) a * Polynomial.X)
    (hreg : Function.Injective (fun y => y * (Scheme.ΓSpecIso (.of A)).inv.hom a))
    {C : Scheme.{0}} (δ μ : Spec (.of A) ⟶ C)
    (htest : ∀ {T : Scheme.{0}} (z : T ⟶ Spec (.of A)), z ≫ δ = z ≫ μ ↔
        z.appTop ((Scheme.ΓSpecIso (.of A)).inv.hom a) = 0) :
    let B := Spec (CommRingCat.of A)
    let X := Spec (CommRingCat.of (Polynomial A))
    let p := Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A)))
    let g := Spec.map (CommRingCat.ofHom h.toRingHom)
    ∀ (i : B ⟶ X), i ≫ p = 𝟙 B →
    ∀ D, DmRelativeDifferentialOnSections (dm B) (dm X) (dm B) (dm X) (sm p) (sm p) (sm g) D →
    ∀ {P Q : Mod(B)} (f : P ⟶ Q),
    Nonempty (Arrow.mk ((dmModulePullback (sm i) (dm X) (dm B)).map D) ≅ Arrow.mk f) →
    Mono f ∧ ∀ (T : Scheme.{0}) (z : T ⟶ B),
      (dmModulePullback (sm z) (dm B) (dm T)).map f = 0 ↔ z ≫ δ = z ≫ μ := by
  intro B X p g i hi D hD P Q f hf
  have hm := (forgettingCartier_scaling_sheaf a h hx i D hD).2
  dsimp only at hm
  rw [hi] at hm
  have inj : Mono ((dmModulePullback (sm i) (dm X) (dm B)).map D) :=
    hm inferInstance hreg
  obtain ⟨e⟩ := hf
  have w : e.inv.left ≫ (dmModulePullback (sm i) (dm X) (dm B)).map D =
      f ≫ e.inv.right := Arrow.w e.inv
  refine ⟨mono_of_mono_fac w.symm, ?_⟩
  intro T z
  constructor
  · intro hz
    apply T.affineCover.hom_ext
    intro j
    let u := T.affineCover.f j
    have hadd := dmModulePullback_additive (sm u) (dm T) (dm _)
    have hzero := (forgettingCartier_scheme_pull z u f ((dmModulePullback (sm z) (dm B) (dm T)).map f)
      ⟨Iso.refl _⟩).mp (by rw [hz, Functor.map_zero])
    have hzero' := (forgettingCartier_scheme_pull i (u ≫ z) D f ⟨e⟩).mp hzero
    have ht := (forgettingCartier_polynomial_tests a h hx ((u ≫ z) ≫ i) D hD).2
    dsimp only at ht
    rw [Category.assoc (u ≫ z), hi, Category.comp_id] at ht
    rw [← Category.assoc, ← Category.assoc]
    apply (htest (u ≫ z)).mpr
    apply ht.mp
    rw [hzero']
    rfl
  · intro hz
    apply (forgettingCartier_scheme_pull i z D f ⟨e⟩).mpr
    apply (forgettingCartier_scaling_sheaf a h hx (z ≫ i) D hD).1
    rw [Category.assoc, hi, Category.comp_id]
    exact (htest z).mp hz

end HodgeAtoms.Stack
