module
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_row
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_map_simplicial
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stage_lift
public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
open PresheafPolynomial
universe w
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "vars(" A ")" =>
  (Arrow.leftFunc ⋙ forgetFunctor A).prod' (Arrow.rightFunc ⋙ forgetFunctor A)
open TauCeti.PolynomialResolution
local notation "alg(" u "," i ")" =>
  (@CommAlgCat.of _ _ _ _ ((u).app i).hom.toAlgebra)

/-- The first-coordinate comparison can be chosen with its action on
evaluated polynomial generators prescribed in all degrees. -/
theorem bigJFixed_tower_left_stages {C : Type w} [SmallCategory C]
    {A P R : Cᵒᵖ ⥤ CommRingCat.{w}}
    {L : (Cᵒᵖ ⥤ Type w) × (Cᵒᵖ ⥤ Type w) ⥤ Arrow (Under A)}
    (a : L ⊣ vars(A)) (u : A ⟶ P) (v : P ⟶ R) :
    let G := a.toComonad
    let X := towerTarget u v
    let S := presheafCotangentAugmentedStages u
    let T := G.simplicialResolution.obj X
    ∃ (ℓ : ∀ n, (S.obj n).left.right ⟶ (T.obj n).left.right),
    (∀ {n m} (θ : n ⟶ m), (S.map θ).left.right ≫ ℓ m = ℓ n ≫ (T.map θ).left.right) ∧
    (∀ n, (S.obj n).left.hom ≫ ℓ n = (T.obj n).left.hom) ∧
    (∀ n, ℓ n ≫ ((G.simplicialResolutionAugmentation X).app n).left.right =
      (S.obj n).hom.right) ∧
    ∀ i : Cᵒᵖ, ∃ t : ∀ n, stage (A.obj i) alg(u,i) n →+*
        ((G.resolutionStage n).obj X).left.right.obj i,
      (∀ x, t 0 x = x) ∧
      (∀ n c, t (n+1) (MvPolynomial.C c) =
        (((G.resolutionStage (n+1)).obj X).left.hom.app i) c) ∧
      (∀ n x, t (n+1) (MvPolynomial.X x) =
        (a.unit.app (vars(A).obj ((G.resolutionStage n).obj X))).1.app i (t n x)) ∧
      ∀ n x, t (n+1) x = (ℓ (op (SimplexCategory.mk n))).app i
        ((stageEquiv u i (n+1)).symm x) := by
  intro G X S T
  let U := (Arrow.leftFunc ⋙ forgetFunctor A).prod' (Arrow.rightFunc ⋙ forgetFunctor A)
  let F : Arrow (Under A) ⥤ Under A := Arrow.leftFunc
  let J := Adjunction.adjunctionOfEquivLeft (homEquiv A) (homEquiv_natural A)
  let H := a.toComonad
  let k : ∀ Y, (forgetFunctor A).obj (F.obj Y) ⟶ (forgetFunctor A).obj (F.obj (H.obj Y)) :=
    fun Y => (a.unit.app (U.obj Y)).1
  have kn {Y Z} (g : Y ⟶ Z) : (forgetFunctor A).map (F.map g) ≫ k Z =
      k Y ≫ (forgetFunctor A).map (F.map (H.map g)) :=
    congrArg Prod.fst (a.unit.naturality (U.map g))
  have ke (Y) : k Y ≫ (forgetFunctor A).map (F.map (H.ε.app Y)) = 𝟙 _ :=
    congrArg Prod.fst (a.right_triangle_components Y)
  have kd (Y) : k Y ≫ k (H.obj Y) = k Y ≫ (forgetFunctor A).map (F.map (H.δ.app Y)) :=
    congrArg Prod.fst (a.unit.naturality (a.unit.app (U.obj Y)))
  obtain ⟨p,hp,hs,r,hr,hc⟩ := adjunctionResolutionComparison_stages J H F k kn ke kd X
  refine ⟨fun n => (r.app n).right, fun θ => congrArg (fun f => f.right) (r.naturality θ),
    fun n => Under.w (r.app n), fun n => congrArg (fun f => f.right) (hr n).symm, ?_⟩
  intro i
  let t : ∀ n, stage (A.obj i) alg(u,i) n →+*
      ((G.resolutionStage n).obj X).left.right.obj i
    | 0 => RingHom.id _
    | n+1 => ((p (n+1)).right.app i).hom.comp (stageEquiv u i (n+1)).symm.toRingHom
  refine ⟨t, fun _ => rfl, ?_, ?_, ?_⟩
  · intro n c
    have e := congrArg (fun f => f.app i c) (Under.w (p (n+1)))
    change (p (n+1)).right.app i ((stageEquiv u i (n+1)).symm (MvPolynomial.C c)) = _
    rw [presheafPolynomialStageMapAuxCsymm u i.unop]
    exact e
  · intro n x
    have h := hs n
    rw [J.homEquiv_unit] at h
    cases n
    all_goals
      first | rename_i m; let n := m+1 | let n := 0
      have e := congrArg (fun f => f.app i ((stageEquiv u i n).symm x)) h
      have ex : (stageEquiv u i (n+1)).symm (MvPolynomial.X x) =
          MvPolynomial.X ((stageEquiv u i n).symm x) := by
        apply (stageEquiv u i (n+1)).injective
        rw [RingEquiv.apply_symm_apply]
        change _ = (MvPolynomial.renameEquiv (A.obj i) (stageEquiv u i n).toEquiv).toRingEquiv _
        simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply,
          MvPolynomial.rename_X]
        exact congrArg MvPolynomial.X ((stageEquiv u i n).apply_symm_apply x).symm
      change (p (n+1)).right.app i ((stageEquiv u i (n+1)).symm (MvPolynomial.X x)) = _
      rw [ex]
      first | exact e | rw [hp] at e; exact e
  · intro n x
    change _ = (r.app (op (SimplexCategory.mk n))).right.app i _
    rw [hc]
    rfl

end HodgeAtoms.Stack
