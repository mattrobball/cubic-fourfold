module

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_chart_smul
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.associated_bundle_smul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.borel_lambda_stage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj

attribute [local instance high] SubMulAction.mulAction

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "H_ℂ[" q "](" X ")" => TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X q
local notation "capℂ" => fun (X : TopCat) (p q n : ℕ) (h : p + q = n) (u : H_ℂ[p](X)) =>
  ModuleCat.Hom.hom (TopCat.singularCap X ℂ (Iso.inv (λ_ (ModuleCat.of ℂ ℂ))) (Iso.hom (λ_ (ModuleCat.of ℂ ℂ))) p q n h u)

/-- In marked coordinates, an orbit map induced by extension by zero and one constant element of
the torus is the inclusion of finite Borel stages after the action of that element. -/
theorem borelAssociatedBundleChart_comp_inclusion {s t : ℕ} (hst : s ≤ t) {G U U' X B B' : Over S}
    [GrpObj G] [ModObj G X] [MulAction ℂˣ (ComplexPoint X)] [ContinuousSMul ℂˣ (ComplexPoint X)]
    {Y : Over B.left} {Y' : Over B'.left} {π : U ⟶ B} {π' : U' ⟶ B'}
    {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y} {cover' : U' ⊗ X ⟶ (Over.map B'.hom).obj Y'}
    {coordinates : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))}
    {coordinates' : ComplexPoint U' ≃ₜ (Units.nonZeroSubMul ℂ (Fin (t + 1) → ℂ))}
    {eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s}
    {eB' : ComplexPoint B' ≃ₜ borelApproximation PUnit.{1} t}
    {eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint X) s}
    {eY' : ComplexPoint ((Over.map B'.hom).obj Y') ≃ₜ borelApproximation (ComplexPoint X) t}
    (h : BorelAssociatedBundleChart s U X B Y π cover coordinates eB eY)
    (h' : BorelAssociatedBundleChart t U' X B' Y' π' cover' coordinates' eB' eY')
    (i : U ⟶ U') (j : B ⟶ B') (hj : π ≫ j = i ≫ π')
    (hi : ∀ (u : ComplexPoint U) (k : Fin (t + 1)), (coordinates' (Point.map i u)).val k =
      if hk : k.val < s + 1 then (coordinates u).val ⟨k.val, hk⟩ else 0)
    (f : (Over.map B.hom).obj Y ⟶ (Over.map B'.hom).obj Y') (g : 𝟙_ (Over S) ⟶ G) (g' : ℂˣ)
    (hg : ∀ x : ComplexPoint X, g' • x = lift g x ≫ γ[G, X])
    (hf : cover ≫ f = lift (fst U X ≫ i) (lift (toUnit (U ⊗ X) ≫ g) (snd U X) ≫ γ[G, X]) ≫ cover') :
    (∀ b : ComplexPoint B, eB' (Point.map j b) = finiteModelInclusion PUnit.{1} s t hst (eB b)) ∧
    ∀ y : ComplexPoint ((Over.map B.hom).obj Y),
      eY' (Point.map f y) = finiteModelInclusion (ComplexPoint X) s t hst
        (borelApproximationSmul (ComplexPoint X) s g' (eY y)) := by
  have hnum : ∀ u : ComplexPoint U,
      (coordinates' (Point.map i u)).val =
        Function.ExtendByZero.continuousLinearMap ℂ ℂ
          (Fin.castLE (Nat.add_le_add_right hst 1)) (coordinates u).val := by
    intro u
    funext k
    rw [Function.ExtendByZero.continuousLinearMap_apply, hi u k]
    by_cases hk : k.val < s + 1
    · rw [dite_eq_left hk]
      have hval : Function.extend (Fin.castLE (Nat.add_le_add_right hst 1))
          (coordinates u).val (0 : Fin (t + 1) → ℂ) k =
          (coordinates u).val ⟨k.val, hk⟩ := by
        have hk_eq : k = Fin.castLE (Nat.add_le_add_right hst 1) ⟨k.val, hk⟩ := by
          apply Fin.ext
          rw [Fin.val_castLE]
        have hstep : Function.extend (Fin.castLE (Nat.add_le_add_right hst 1))
            (coordinates u).val (0 : Fin (t + 1) → ℂ) k =
            Function.extend (Fin.castLE (Nat.add_le_add_right hst 1))
              (coordinates u).val (0 : Fin (t + 1) → ℂ)
              (Fin.castLE (Nat.add_le_add_right hst 1) ⟨k.val, hk⟩) :=
          congrArg (fun z => Function.extend (Fin.castLE (Nat.add_le_add_right hst 1))
            (coordinates u).val (0 : Fin (t + 1) → ℂ) z) hk_eq
        exact hstep.trans (Function.Injective.extend_apply
          (f := Fin.castLE (Nat.add_le_add_right hst 1))
          (Fin.castLE_injective _) (coordinates u).val
          (0 : Fin (t + 1) → ℂ) ⟨k.val, hk⟩)
      exact hval.symm
    · rw [dite_eq_right hk]
      have hnotmem : k ∉ Set.range (Fin.castLE (Nat.add_le_add_right hst 1)) := by
        rintro ⟨i, rfl⟩
        exact hk (by rw [Fin.val_castLE]; exact i.isLt)
      exact (Function.extend_apply' (f := Fin.castLE (Nat.add_le_add_right hst 1))
        (coordinates u).val (0 : Fin (t + 1) → ℂ) k hnotmem).symm
  constructor
  · intro b
    have hrep : ∃ (v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (p : PUnit.{1}),
        eB b = TauCeti.BalancedProduct.mk ℂˣ v p :=
      TauCeti.BalancedProduct.ind (fun v p => ⟨v, p, rfl⟩) (eB b)
    obtain ⟨v, p, hv⟩ := hrep
    cases p
    let u := coordinates.symm v
    have hcu : coordinates u = v := coordinates.apply_symm_apply v
    have h1 := ((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp h).2 u
    have h2 := ((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp h').2 (Point.map i u)
    have hbu : Point.map π u = b := by
      apply eB.injective
      rw [h1.1, hv, hcu]
    rw [← hbu, ← Point.map_comp_apply π j u, hj, Point.map_comp_apply i π' u]
    rw [h2.1, h1.1, hcu, finiteModelInclusion_mk]
    congr 1
    apply Subtype.ext
    rw [hnum u, hcu]
  · intro y
    obtain ⟨u, x, rfl⟩ := BorelAssociatedBundleChart.cover_surjective h y
    have h1 := ((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp h).2 u
    have h2 := ((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp h').2 (Point.map i u)
    have hmap : Point.map f (Point.map cover (lift u x)) =
        Point.map cover' (lift (Point.map i u) (g' • x)) := by
      rw [← Point.map_comp_apply cover f (lift u x), hf, Point.map_comp_apply]
      congr 1
      change lift u x ≫ lift (fst U X ≫ i)
        (lift (toUnit (U ⊗ X) ≫ g) (snd U X) ≫ γ[G, X]) =
        lift (Point.map i u) (g' • x)
      rw [comp_lift]
      have hfirst : (lift u x) ≫ (fst U X ≫ i) = Point.map i u := by
        rw [← Category.assoc, lift_fst]
        rfl
      rw [hfirst]
      congr 1
      rw [← Category.assoc, comp_lift, ← Category.assoc,
        toUnit_unique (lift u x ≫ toUnit (U ⊗ X)) (𝟙 (𝟙_ (Over S))), lift_snd]
      exact (congrArg (fun k => lift k x ≫ γ[G, X]) (Category.id_comp g)).trans (hg x).symm
    rw [hmap, h2.2 (g' • x), h1.2 x, borelApproximationSmul_mk, finiteModelInclusion_mk]
    congr 1
    apply Subtype.ext
    exact hnum u

end HodgeAtoms
