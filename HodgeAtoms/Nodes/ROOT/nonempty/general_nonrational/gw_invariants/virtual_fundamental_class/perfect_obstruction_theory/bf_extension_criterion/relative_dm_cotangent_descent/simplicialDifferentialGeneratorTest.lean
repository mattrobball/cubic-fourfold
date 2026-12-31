module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.ringedToposCotangentSimplicialMap_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator.api
import Mathlib.Logic.Equiv.Defs

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

section

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {J' : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]

variable {B : Sheaf J CommRingCat.{w}} {B' : Sheaf J' CommRingCat.{w}}

local notation "Poly" φ:arg n:arg =>
  Functor.obj (presheafCotangentAugmentedStages (Sheaf.homEquiv φ))
    (op (SimplexCategory.mk n))

/-- Evaluating the simplicial mate after transport on the source and target modules. -/
@[blueprint "simplicial_differential_mate_evaluation"]
private theorem simplicialDifferentialMateEvaluation
    (g : Sheaf.RingedToposMorphism B B')
    (N : SimplicialObject (SheafOfModules.{w} (ringCatSheaf B)))
    (M : SimplicialObject (SheafOfModules.{w} (ringCatSheaf B')))
    (j : SimplexCategoryᵒᵖ)
    (Mn : SheafOfModules.{w} (ringCatSheaf B))
    (Mk : SheafOfModules.{w} (ringCatSheaf B')) :
    let G := modulePullback B B' g
    let adj := modulePullbackDirectImageAdjunction B B' g
    let F := SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose J' (forget AddCommGrpCat.{w})
    ∀ (L : N ⋙ G ⟶ M) (b : N.obj j ⟶ Mn) (c : Mk ⟶ M.obj j)
      (t₀ : G.obj Mn ⟶ Mk), L.app j = G.map b ≫ t₀ ≫ c →
      ∀ (V : C) (U : D)
        (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj
          (yoneda.obj V))).obj.obj (op U))
        (x : (N.obj j).val.obj (op V)),
        evaluateDirectImageSection (F := F.obj (M.obj j)) g.geometric p
          (((((adj.whiskerRight _).homEquiv N M) L).app j).val.app (op V) x) =
        c.val.app (op U) (evaluateDirectImageSection (F := F.obj Mk) g.geometric p
          ((modulePullbackMateOnTypes g Mn Mk t₀).hom.app (op V) (b.val.app (op V) x))) := by
  intro G adj F L b c t₀ hfactor V U p x
  let H := SheafOfModules.toSheaf (ringCatSheaf B) ⋙
    sheafCompose J (forget AddCommGrpCat.{w})
  let t := modulePullbackMateOnTypes g Mn Mk t₀
  let r := b.val.app (op V) x
  have he : t = H.map (adj.homEquiv Mn Mk t₀) := by
    refine (modulePullbackMateOnTypes_apply g Mn Mk t₀).trans ?_
    exact Category.comp_id _
  have hcomp : (((adj.whiskerRight _).homEquiv N M) L).app j =
      b ≫ adj.homEquiv Mn Mk t₀ ≫ (moduleDirectImage g).map c := by
    have h₀ : (((adj.whiskerRight _).homEquiv N M) L).app j =
        adj.homEquiv (N.obj j) (M.obj j) (L.app j) := by
      rw [Adjunction.homEquiv_apply, NatTrans.comp_app, Adjunction.whiskerRight_unit_app_app]
      exact (adj.homEquiv_apply _ _ _).symm
    refine h₀.trans ?_
    rw [hfactor]
    exact (adj.homEquiv_naturality_left b (t₀ ≫ c)).trans
      (congrArg (fun l => b ≫ l) (adj.homEquiv_naturality_right t₀ c))
  have hnat : H.map ((moduleDirectImage g).map c) = g.geometric.R.map (F.map c) := by
    let i := eqToIso (moduleDirectImage_comp_underlying g)
    exact (Category.comp_id _).symm.trans ((i.hom.naturality c).trans (Category.id_comp _))
  have hm : ((((adj.whiskerRight _).homEquiv N M) L).app j).val.app (op V) x =
      (g.geometric.R.map (F.map c)).hom.app (op V) (t.hom.app (op V) r) := by
    have h : H.map ((((adj.whiskerRight _).homEquiv N M) L).app j) =
        H.map b ≫ t ≫ g.geometric.R.map (F.map c) := by
      rw [hcomp, H.map_comp, H.map_comp, he, hnat]
      rfl
    have h' := congrArg (fun l => l.hom.app (op V) x) h
    exact h'
  refine Eq.trans (congrArg (evaluateDirectImageSection (F := F.obj (M.obj j))
    g.geometric p) hm) ?_
  exact evaluateDirectImageSection_map g.geometric (F.map c) p (t.hom.app (op V) r)

variable {A : Sheaf J CommRingCat.{w}} {A' : Sheaf J' CommRingCat.{w}}

/-- The generator property follows from the factorization and its test equation. -/
private theorem simplicialDifferentialGeneratorProperty
    (g : Sheaf.RingedToposMorphism B B')
    (N : SimplicialObject (SheafOfModules.{w} (ringCatSheaf B)))
    (M : SimplicialObject (SheafOfModules.{w} (ringCatSheaf B')))
    (I : ℕ → C → Type w)
    (x₀ : ∀ (n : ℕ) (V : C), I n V →
      (N.obj (op (SimplexCategory.mk n))).val.obj (op V))
    (rhs : ∀ (n : ℕ) (V : C) (U : D)
      (_p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj
        (yoneda.obj V))).obj.obj (op U)), I n V →
        (M.obj (op (SimplexCategory.mk n))).val.obj (op U)) :
    let G := modulePullback B B' g
    let adj := modulePullbackDirectImageAdjunction B B' g
    let F := SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose J' (forget AddCommGrpCat.{w})
    ∀ (L : N ⋙ G ⟶ M)
      (Mn : SimplexCategoryᵒᵖ → SheafOfModules.{w} (ringCatSheaf B))
      (Mk : SimplexCategoryᵒᵖ → SheafOfModules.{w} (ringCatSheaf B'))
      (b : ∀ j, N.obj j ⟶ Mn j) (c : ∀ j, Mk j ⟶ M.obj j)
      (t : ∀ j, G.obj (Mn j) ⟶ Mk j),
      (∀ j, L.app j = G.map (b j) ≫ t j ≫ c j) →
      (∀ (n : ℕ) (V : C) (U : D)
        (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj
          (yoneda.obj V))).obj.obj (op U))
        (x : I n V),
        (c (op (SimplexCategory.mk n))).val.app (op U)
          (evaluateDirectImageSection (F := F.obj (Mk (op (SimplexCategory.mk n))))
            g.geometric p
            ((modulePullbackMateOnTypes g (Mn (op (SimplexCategory.mk n)))
              (Mk (op (SimplexCategory.mk n))) (t (op (SimplexCategory.mk n)))).hom.app
              (op V) ((b (op (SimplexCategory.mk n))).val.app (op V) (x₀ n V x)))) =
          rhs n V U p x) →
      ∀ (n : ℕ) (V : C) (U : D)
        (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj
          (yoneda.obj V))).obj.obj (op U))
        (x : I n V),
        evaluateDirectImageSection (F := F.obj (M.obj (op (SimplexCategory.mk n))))
          g.geometric p
          (((((adj.whiskerRight _).homEquiv N M) L).app
            (op (SimplexCategory.mk n))).val.app (op V) (x₀ n V x)) = rhs n V U p x := by
  intro G adj F L Mn Mk b c t hfactor htest n V U p x
  have hmate := simplicialDifferentialMateEvaluation g N M
    (op (SimplexCategory.mk n)) (Mn (op (SimplexCategory.mk n)))
    (Mk (op (SimplexCategory.mk n))) L (b (op (SimplexCategory.mk n)))
    (c (op (SimplexCategory.mk n))) (t (op (SimplexCategory.mk n)))
    (hfactor (op (SimplexCategory.mk n))) V U p (x₀ n V x)
  exact hmate.trans (htest n V U p x)

/-- Reduce the transported simplicial cotangent comparison to its generator test. -/
@[blueprint "simplicial_differential_generator_test"]
theorem simplicialDifferentialGeneratorTest
    (φ : A ⟶ B) (φ' : A' ⟶ B')
    (g : Sheaf.RingedToposMorphism B B')
    (a : (Sheaf.ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (Sheaf.ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ') :
    let G := modulePullback B B' g
    let adj := modulePullbackDirectImageAdjunction B B' g
    let N := cotangentSimplicialModuleOfSheafMap φ
    let M := cotangentSimplicialModuleOfSheafMap φ'
    let F := SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose J' (forget AddCommGrpCat.{w})
    ∀ (L : N ⋙ G ⟶ M)
      (Mn : SimplexCategoryᵒᵖ → SheafOfModules.{w} (ringCatSheaf B))
      (Mk : SimplexCategoryᵒᵖ → SheafOfModules.{w} (ringCatSheaf B'))
      (b : ∀ j, N.obj j ⟶ Mn j) (c : ∀ j, Mk j ⟶ M.obj j)
      (t : ∀ j, G.obj (Mn j) ⟶ Mk j),
      (∀ j, L.app j = G.map (b j) ≫ t j ≫ c j) →
      (∀ (n : ℕ) (V : C) (U : D)
        (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj
          (yoneda.obj V))).obj.obj (op U))
        (x : (Poly φ n).left.right.obj (op V)),
        let j := op (SimplexCategory.mk n)
        let α := cotangentPulledBackRingSections g.geometric a p
        let β := cotangentPulledBackRingSections g.geometric g.structureMap p
        (c j).val.app (op U)
          (evaluateDirectImageSection (F := F.obj (Mk j)) g.geometric p
            ((modulePullbackMateOnTypes g (Mn j) (Mk j) (t j)).hom.app (op V)
              ((b j).val.app (op V) (cotangentSheafGenerator φ n V x)))) =
          cotangentSheafGenerator φ' n U
            ((PresheafPolynomial.stageEquiv (Sheaf.homEquiv φ') (op U) (n+1)).symm
              (TauCeti.PolynomialResolution.map α β (n+1)
                (PresheafPolynomial.stageEquiv (Sheaf.homEquiv φ) (op V) (n+1) x)))) →
      L = ((adj.whiskerRight _).homEquiv N M).symm
        (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose := by
  intro G adj N M F L Mn Mk b c t hfactor htest
  refine (Equiv.eq_symm_apply ((adj.whiskerRight _).homEquiv N M)).mpr ?_
  apply (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose_spec.2
  exact simplicialDifferentialGeneratorProperty g N M
    (fun n V => (Poly φ n).left.right.obj (op V))
    (fun n V x => cotangentSheafGenerator φ n V x)
    (fun n V U p x => cotangentSheafGenerator φ' n U
      ((PresheafPolynomial.stageEquiv (Sheaf.homEquiv φ') (op U) (n+1)).symm
        (TauCeti.PolynomialResolution.map
          (cotangentPulledBackRingSections g.geometric a p)
          (cotangentPulledBackRingSections g.geometric g.structureMap p) (n+1)
          (PresheafPolynomial.stageEquiv (Sheaf.homEquiv φ) (op V) (n+1) x))))
    L Mn Mk b c t hfactor htest

end

end HodgeAtoms.Stack
