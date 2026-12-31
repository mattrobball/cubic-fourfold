module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torsion_germ
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Stalk
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

public section
open AlgebraicGeometry CategoryTheory IsLocalRing
namespace HodgeAtoms

/-- The local endomorphism at a fixed point intertwines the local
spectrum projection with the given global endomorphism. -/
theorem bigJFixed_germ_projection {X : Scheme.{0}} (e : X ⟶ X) (x : X) (hx : e x = x) :
    let f := (X.presheaf.stalkCongr (Inseparable.of_eq hx.symm)).hom ≫ e.stalkMap x
    Spec.map f ≫ X.fromSpecStalk x = X.fromSpecStalk x ≫ e := by
  intro f
  unfold f
  rw [Spec.map_comp,Category.assoc,← Scheme.SpecMap_stalkMap_fromSpecStalk e]
  have aux (y : X) (h : y = x) :
      Spec.map (X.presheaf.stalkCongr (Inseparable.of_eq h.symm)).hom ≫ X.fromSpecStalk x =
        X.fromSpecStalk y := by
    subst y
    have eq : (X.presheaf.stalkCongr (Inseparable.of_eq (rfl : x = x))).hom = 𝟙 _ := by simp
    rw [eq,Spec.map_id,Category.id_comp]
  rw [aux _ hx]

/-- A finite period on the curve gives the same period on the local ring. -/
theorem bigJFixed_germ_iterate {X : Scheme.{0}} (e : End X) (x : X)
    (f : End (X.presheaf.stalk x)) (h : Spec.map f.asHom ≫ X.fromSpecStalk x = X.fromSpecStalk x ≫ e.asHom)
    (N : ℕ) (he : e ^ N = 1) : ∀ a, f.asHom.hom^[N] a = a := by
  have aux (k : ℕ) : Spec.map (f ^ k).asHom ≫ X.fromSpecStalk x = X.fromSpecStalk x ≫ (e ^ k).asHom := by
    induction k with
    | zero =>
      rw [pow_zero,pow_zero,End.one_asHom,End.one_asHom,Spec.map_id,Category.id_comp,Category.comp_id]
    | succ k ih =>
      rw [pow_succ f,pow_succ' e,End.mul_asHom,End.mul_asHom,Spec.map_comp,Category.assoc,h,
        ← Category.assoc,ih,Category.assoc]
  have eq : (f ^ N).asHom = (1 : End (X.presheaf.stalk x)).asHom := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk x)).mp
    rw [aux,he,End.one_asHom,End.one_asHom,Spec.map_id,Category.id_comp,Category.comp_id]
  have iter (k : ℕ) (a) : f.asHom.hom^[k] a = (f ^ k).asHom.hom a := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,pow_succ',End.mul_asHom]
      rfl
  intro a
  rw [iter,eq]; rfl

/-- A tame finite-order source symmetry fixing a rational point and
acting trivially on its cotangent space fixes every integral component
through it, including as a map from its normalization. -/
theorem bigJFixed_fixed_component {X S : Scheme.{0}} (p : X ⟶ S) [IsSeparated p]
    (e : X ⟶ X) (he : e ≫ p = p) (x : X) (hx : e x = x)
    [IsNoetherianRing (X.presheaf.stalk x)] (N : ℕ) (period : End.of e ^ N = 1)
    (unit : IsUnit (N : X.presheaf.stalk x)) :
    let R := X.presheaf.stalk x
    let f : R ⟶ R := (X.presheaf.stalkCongr (Inseparable.of_eq hx.symm)).hom ≫ e.stalkMap x
    (∀ a, f.hom a - a ∈ maximalIdeal R) →
    (∀ a ∈ maximalIdeal R, f.hom a - a ∈ maximalIdeal R ^ 2) →
    ∀ {Z : Scheme.{0}} [IsIntegral Z] (j : Z ⟶ X), x ∈ Set.range j → j ≫ e = j := by
  intro R f res cot Z _ j h
  have fac : Spec.map f ≫ X.fromSpecStalk x = X.fromSpecStalk x ≫ e :=
    bigJFixed_germ_projection e x hx
  have idf : f = 𝟙 _ := by
    apply CommRingCat.hom_ext
    exact bigJFixed_torsion_germ f.hom res cot N unit (bigJFixed_germ_iterate (End.of e) x (End.of f) fac N period)
  rw [idf,Spec.map_id,Category.id_comp] at fac
  obtain ⟨z,hz⟩ := h
  have hz' : X.fromSpecStalk (j z) ≫ e = X.fromSpecStalk (j z) := by rw [hz]; exact fac.symm
  have : IsDominant (Z.fromSpecStalk z) := Z.isDominant_fromSpecStalk z
  apply ext_of_isDominant_of_isSeparated p (by rw [Category.assoc,he]) (Z.fromSpecStalk z)
  rw [← Category.assoc,← Scheme.SpecMap_stalkMap_fromSpecStalk j,Category.assoc,hz']

end HodgeAtoms
