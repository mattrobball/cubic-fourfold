module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_equal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_point
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "G₀" => splitTorusOver Ground (ULift.{0} (Fin 1))

/-- The value of a character at coordinate two over a geometric point determines its exponent. -/
theorem bigJFixed_survivor_monomial {Q : StackOver Ground} (gp : GeometricPoint Q.X)
    (z₀ : Over.mk (𝟙 Ground) ⟶ (G₀).X)
    (hz : ∀ a : Fin 1 → ℤ, (Scheme.Γ.map z₀.left.op) (splitTorusMonomial Ground a) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ a 0))
    (κ₁ κ₂ : Fin 1 →₀ ℤ)
    (he : ∀ (R : CommRingCat.{0}) (u : (St Q.X).obj ⟨op (Spec R)⟩),
      (fun R u => (Scheme.Γ.map ((ap(Q.toBase.vcomp (schemeStackMap z₀.left),Spec R)).obj u).down.as.op)
        (splitTorusMonomial Ground κ₁)) R u =
      (fun R u => (Scheme.Γ.map ((ap(Q.toBase.vcomp (schemeStackMap z₀.left),Spec R)).obj u).down.as.op)
        (splitTorusMonomial Ground κ₂)) R u) : κ₁ = κ₂ := by
  let R := CommRingCat.of gp.K
  let u := (ap(gp.point,Spec R)).obj ⟨⟨𝟙 _⟩⟩
  let g : Spec R ⟶ Ground := ((ap(Q.toBase,Spec R)).obj u).down.as
  have h := he R u
  dsimp only at h
  rw [schemeStackMap_def] at h
  change (Scheme.Γ.map (g ≫ z₀.left).op) (splitTorusMonomial Ground κ₁) =
    (Scheme.Γ.map (g ≫ z₀.left).op) (splitTorusMonomial Ground κ₂) at h
  rw [op_comp,Functor.map_comp] at h
  change (Scheme.Γ.map g.op) ((Scheme.Γ.map z₀.left.op) (splitTorusMonomial Ground κ₁)) =
    (Scheme.Γ.map g.op) ((Scheme.Γ.map z₀.left.op) (splitTorusMonomial Ground κ₂)) at h
  erw [hz,hz] at h
  let f : ℂ →+* gp.K := ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
    Scheme.Γ.map g.op ≫ (Scheme.ΓSpecIso R).hom).hom
  have eq : (2 : ℂ) ^ κ₁ 0 = (2 : ℂ) ^ κ₂ 0 :=
    f.injective (congrArg (fun a => (Scheme.ΓSpecIso R).hom a) h)
  have hn := congrArg norm eq
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  simp only [norm_zpow,htwo] at hn
  apply Finsupp.ext
  intro i
  rw [Subsingleton.elim i 0]
  exact (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective hn

/-- Comparison at the chosen point recovers both the weight and the underlying line. -/
theorem bigJFixed_survivor_compare {Q : StackOver Ground} (gp : GeometricPoint Q.X)
    (z₀ : Over.mk (𝟙 Ground) ⟶ (G₀).X)
    (hz : ∀ a : Fin 1 → ℤ, (Scheme.Γ.map z₀.left.op) (splitTorusMonomial Ground a) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ a 0))
    {B : StackInGroupoids.{0}} {n : ℕ}
    (x : St Q.X ⟶ St B) (v : x ≅ x) (b : St B ⟶ markedCurveStack n)
    (i : Fin n) (E₁ E₂ : StackFiniteLocallyFreeModule Q.X)
    (κ₁ κ₂ : Fin 1 →₀ ℤ)
    (h₁ : BigJFixedSurvivor x v b i E₁ (fun R u => (Scheme.Γ.map ((ap(Q.toBase.vcomp (schemeStackMap z₀.left),Spec R)).obj u).down.as.op)
        (splitTorusMonomial Ground κ₁)))
    (h₂ : BigJFixedSurvivor x v b i E₂ (fun R u => (Scheme.Γ.map ((ap(Q.toBase.vcomp (schemeStackMap z₀.left),Spec R)).obj u).down.as.op)
        (splitTorusMonomial Ground κ₂))) :
    κ₁ = κ₂ ∧ Nonempty (E₁.carrier ≅ E₂.carrier) := by
  obtain ⟨e,h⟩ := bigJFixed_survivor_equal x v b i E₁ E₂ _ _ h₁ h₂
  exact ⟨bigJFixed_survivor_monomial gp z₀ hz κ₁ κ₂ h,e⟩

/-- A survivor with trivial loop forces the compared weight to vanish. -/
theorem bigJFixed_survivor_compare_zero {Q : StackOver Ground} (gp : GeometricPoint Q.X)
    (z₀ : Over.mk (𝟙 Ground) ⟶ (G₀).X)
    (hz : ∀ a : Fin 1 → ℤ, (Scheme.Γ.map z₀.left.op) (splitTorusMonomial Ground a) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ a 0))
    {B : StackInGroupoids.{0}} {n : ℕ}
    (x : St Q.X ⟶ St B) (v : x ≅ x) (b : St B ⟶ markedCurveStack n)
    (i : Fin n) (E₁ E₂ : StackFiniteLocallyFreeModule Q.X)
    (κ₁ : Fin 1 →₀ ℤ)
    (h₁ : BigJFixedSurvivor x v b i E₁ (fun R u => (Scheme.Γ.map ((ap(Q.toBase.vcomp (schemeStackMap z₀.left),Spec R)).obj u).down.as.op)
        (splitTorusMonomial Ground κ₁)))
    (h₂ : BigJFixedSurvivor x v b i E₂ (fun _ _ => 1)) :
    κ₁ = 0 ∧ Nonempty (E₁.carrier ≅ E₂.carrier) := by
  refine bigJFixed_survivor_compare gp z₀ hz x v b i E₁ E₂ κ₁ 0 h₁ ?_
  refine (congrArg (BigJFixedSurvivor x v b i E₂) ?_).mpr h₂
  funext R u
  simp only [Finsupp.coe_zero,splitTorusMonomial_zero_eq_one,map_one]
  rfl
end HodgeAtoms.Stack
