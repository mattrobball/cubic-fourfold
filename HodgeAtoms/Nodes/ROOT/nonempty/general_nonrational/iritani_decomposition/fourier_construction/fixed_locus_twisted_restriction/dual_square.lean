module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_face
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
public section
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
/-- Derived pullback along a map of Deligne–Mumford stacks. -/
local notation "pull(" f "," hX "," hY ")" => dmStackDerivedPullback f hX hY

/-- **The comparison of two equal composites is natural.** For maps with
`g₁ ≫ t₁ = g₂ ≫ t₂`, the isomorphism between the two iterated pullbacks, made of the two
composition isomorphisms and the equality, commutes with the pullback of any map. -/
theorem bigJFixed_dual_square_natural {N M₁ M₂ Y : StackInGroupoids.{0}}
    (hN : IsDeligneMumford N) (hM₁ : IsDeligneMumford M₁) (hM₂ : IsDeligneMumford M₂)
    (hY : IsDeligneMumford Y) (g₁ : St N ⟶ St M₁) (t₁ : St M₁ ⟶ St Y) (g₂ : St N ⟶ St M₂)
    (t₂ : St M₂ ⟶ St Y) (h : (g₁ ≫ t₁ : St N ⟶ St Y) = g₂ ≫ t₂)
    {Z Z' : D[Y]} (f : Z ⟶ Z') :
    (pull(g₁,hM₁,hN)).map ((pull(t₁,hY,hM₁)).map f) ≫
        (((dmDerivedPullbackCompIso t₁ g₁ hY hM₁ hN).app Z').symm ≪≫
        eqToIso (congrArg (fun c : St N ⟶ St Y => (pull(c,hY,hN)).obj Z') h) ≪≫
        (dmDerivedPullbackCompIso t₂ g₂ hY hM₂ hN).app Z').hom =
      (((dmDerivedPullbackCompIso t₁ g₁ hY hM₁ hN).app Z).symm ≪≫
        eqToIso (congrArg (fun c : St N ⟶ St Y => (pull(c,hY,hN)).obj Z) h) ≪≫
        (dmDerivedPullbackCompIso t₂ g₂ hY hM₂ hN).app Z).hom ≫
        (pull(g₂,hM₂,hN)).map ((pull(t₂,hY,hM₂)).map f) := by
  have gen : ∀ {a b : St N ⟶ St Y} (hab : a = b)
      (c₁ : pull(a,hY,hN) ≅ pull(t₁,hY,hM₁) ⋙ pull(g₁,hM₁,hN))
      (c₂ : pull(b,hY,hN) ≅ pull(t₂,hY,hM₂) ⋙ pull(g₂,hM₂,hN)),
      (pull(g₁,hM₁,hN)).map ((pull(t₁,hY,hM₁)).map f) ≫
          ((c₁.app Z').symm ≪≫
            eqToIso (congrArg (fun c : St N ⟶ St Y => (pull(c,hY,hN)).obj Z') hab) ≪≫
            c₂.app Z').hom =
        ((c₁.app Z).symm ≪≫
            eqToIso (congrArg (fun c : St N ⟶ St Y => (pull(c,hY,hN)).obj Z) hab) ≪≫
            c₂.app Z).hom ≫
          (pull(g₂,hM₂,hN)).map ((pull(t₂,hY,hM₂)).map f) := by
    intro a b hab c₁ c₂
    subst hab
    have n₁ := c₁.inv.naturality f
    have n₂ := c₂.hom.naturality f
    simp only [CategoryTheory.Functor.comp_map] at n₁ n₂
    simp only [eqToIso_refl, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom, Iso.refl_hom,
      Category.id_comp, Category.assoc]
    rw [← Category.assoc, n₁, Category.assoc, n₂]
  exact gen h (dmDerivedPullbackCompIso t₁ g₁ hY hM₁ hN) (dmDerivedPullbackCompIso t₂ g₂ hY hM₂ hN)

/-- **Dual comparisons along two equal composites.** For maps with `g₁ ≫ t₁ = g₂ ≫ t₂`,
the comparison of the dual with the iterated pullback along `t₁` then `g₁` equals the one
along `t₂` then `g₂`, through the isomorphisms between the two iterated pullbacks. -/
theorem bigJFixed_dual_square {N M₁ M₂ Y : StackInGroupoids.{0}}
    (hN : IsDeligneMumford N) (hM₁ : IsDeligneMumford M₁) (hM₂ : IsDeligneMumford M₂)
    (hY : IsDeligneMumford Y) (g₁ : St N ⟶ St M₁) (t₁ : St M₁ ⟶ St Y) (g₂ : St N ⟶ St M₂)
    (t₂ : St M₂ ⟶ St Y) (h : (g₁ ≫ t₁ : St N ⟶ St Y) = g₂ ≫ t₂)
    (A : D[Y]) :
    (pull(g₁,hM₁,hN)).map (dualPullback hY hM₁ t₁ A) ≫
        dualPullback hM₁ hN g₁ ((pull(t₁,hY,hM₁)).obj A) =
      (((dmDerivedPullbackCompIso t₁ g₁ hY hM₁ hN).app (complexDual A)).symm ≪≫
        eqToIso (congrArg (fun c : St N ⟶ St Y => (pull(c,hY,hN)).obj (complexDual A)) h) ≪≫
        (dmDerivedPullbackCompIso t₂ g₂ hY hM₂ hN).app (complexDual A)).hom ≫
      (pull(g₂,hM₂,hN)).map (dualPullback hY hM₂ t₂ A) ≫
        dualPullback hM₂ hN g₂ ((pull(t₂,hY,hM₂)).obj A) ≫
      complexDualMap (((dmDerivedPullbackCompIso t₁ g₁ hY hM₁ hN).app A).symm ≪≫
        eqToIso (congrArg (fun c : St N ⟶ St Y => (pull(c,hY,hN)).obj A) h) ≪≫
        (dmDerivedPullbackCompIso t₂ g₂ hY hM₂ hN).app A).hom := by
  have gen : ∀ {a b : St N ⟶ St Y} (hab : a = b) {P₁ P₁' P₂ P₂' : D[N]}
      (x₁ : P₁ ≅ (pull(a,hY,hN)).obj (complexDual A)) (y₁ : P₁' ≅ (pull(a,hY,hN)).obj A)
      (x₂ : (pull(b,hY,hN)).obj (complexDual A) ≅ P₂) (y₂ : (pull(b,hY,hN)).obj A ≅ P₂')
      (X₁ : P₁ ⟶ complexDual P₁') (X₂ : P₂ ⟶ complexDual P₂')
      (_ : X₁ = x₁.hom ≫ dualPullback hY hN a A ≫ complexDualMap y₁.hom)
      (_ : X₂ = x₂.inv ≫ dualPullback hY hN b A ≫ complexDualMap y₂.inv),
      X₁ = (x₁ ≪≫
          eqToIso (congrArg (fun c : St N ⟶ St Y => (pull(c,hY,hN)).obj (complexDual A)) hab) ≪≫
          x₂).hom ≫ X₂ ≫
        complexDualMap (y₁ ≪≫
          eqToIso (congrArg (fun c : St N ⟶ St Y => (pull(c,hY,hN)).obj A) hab) ≪≫ y₂).hom := by
    intro a b hab P₁ P₁' P₂ P₂' x₁ y₁ x₂ y₂ X₁ X₂ h₁ h₂
    subst hab
    rw [h₁, h₂]
    simp only [eqToIso_refl, Iso.trans_hom, Iso.refl_hom, Category.id_comp, Category.assoc,
      Iso.hom_inv_id_assoc, complexDualMap_comp]
    rw [← Category.assoc (complexDualMap y₂.inv), ← complexDualMap_comp, Iso.hom_inv_id,
      complexDualMap_id, Category.id_comp]
  have hf₁ := bigJFixed_dual_comp hM₁ hN hY g₁ t₁ (u := g₁.vcomp t₁) (Iso.refl _) A
  have hf₂ := bigJFixed_dual_comp hM₂ hN hY g₂ t₂ (u := g₂.vcomp t₂) (Iso.refl _) A
  simp only [dmEtaleDerivedTriangleComparison_eq,
    dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, dmEtaleDerivedTwoMorphism_refl_app,
    Category.comp_id] at hf₁ hf₂
  refine (gen h ((dmDerivedPullbackCompIso t₁ g₁ hY hM₁ hN).app (complexDual A)).symm
    ((dmDerivedPullbackCompIso t₁ g₁ hY hM₁ hN).app A).symm
    ((dmDerivedPullbackCompIso t₂ g₂ hY hM₂ hN).app (complexDual A))
    ((dmDerivedPullbackCompIso t₂ g₂ hY hM₂ hN).app A) _ _ hf₁ hf₂).trans ?_
  simp only [Category.assoc]

/-- **A coordinate of the dual of a pulled back map.** For maps with `g₁ ≫ t₁ = g₂ ≫ t₂`, an
isomorphism `φY : BY ≅ KY`, maps `m₁`, `m₂` from the pullback of `KY` along `t₂` to `K`, and
a map `ρ` from the dual of the pullback of `K` along `g₂` whose composite with the dual
comparisons along `t₁` then `g₁` is the dual of the pullback of `m₁ ≫ m₂` (through the
isomorphism between the iterated pullbacks): the dual comparison along `g₂`, then `ρ`, then
the isomorphism between the iterated pullbacks and the dual comparison along `t₂`, is the
pullback along `g₂` of the dual of the pullback of `φY` followed by `m₁ ≫ m₂`. -/
theorem bigJFixed_dual_square_coordinate {N M₁ M₂ Y : StackInGroupoids.{0}}
    (hN : IsDeligneMumford N) (hM₁ : IsDeligneMumford M₁) (hM₂ : IsDeligneMumford M₂)
    (hY : IsDeligneMumford Y) (g₁ : St N ⟶ St M₁) (t₁ : St M₁ ⟶ St Y) (g₂ : St N ⟶ St M₂)
    (t₂ : St M₂ ⟶ St Y) (h : (g₁ ≫ t₁ : St N ⟶ St Y) = g₂ ≫ t₂)
    {BY KY : D[Y]} (φY : BY ≅ KY) {L K : D[M₂]}
    (m₁ : (pull(t₂,hY,hM₂)).obj KY ⟶ L) (m₂ : L ⟶ K)
    (e : (pull(t₁,hY,hM₁)).obj (complexDual BY) ≅ complexDual ((pull(t₁,hY,hM₁)).obj KY))
    (he : e.hom = dualPullback hY hM₁ t₁ BY ≫ complexDualMap ((pull(t₁,hY,hM₁)).map φY.inv))
    (ρ : complexDual ((pull(g₂,hM₂,hN)).obj K) ⟶
      (pull(g₁,hM₁,hN)).obj ((pull(t₁,hY,hM₁)).obj (complexDual BY)))
    (hρ : ρ ≫ (pull(g₁,hM₁,hN)).map e.hom ≫
        dualPullback hM₁ hN g₁ ((pull(t₁,hY,hM₁)).obj KY) =
      complexDualMap (((((dmDerivedPullbackCompIso t₁ g₁ hY hM₁ hN).app KY).symm ≪≫
        eqToIso (congrArg (fun c : St N ⟶ St Y => (pull(c,hY,hN)).obj KY) h) ≪≫
        (dmDerivedPullbackCompIso t₂ g₂ hY hM₂ hN).app KY).hom ≫
        (pull(g₂,hM₂,hN)).map m₁) ≫ (pull(g₂,hM₂,hN)).map m₂))
    (hmono : Mono (dualPullback hM₂ hN g₂ ((pull(t₂,hY,hM₂)).obj BY))) :
    dualPullback hM₂ hN g₂ K ≫ ρ ≫
        (((dmDerivedPullbackCompIso t₁ g₁ hY hM₁ hN).app (complexDual BY)).symm ≪≫
        eqToIso (congrArg (fun c : St N ⟶ St Y => (pull(c,hY,hN)).obj (complexDual BY)) h) ≪≫
        (dmDerivedPullbackCompIso t₂ g₂ hY hM₂ hN).app (complexDual BY)).hom ≫
        (pull(g₂,hM₂,hN)).map (dualPullback hY hM₂ t₂ BY) =
      (pull(g₂,hM₂,hN)).map (complexDualMap ((pull(t₂,hY,hM₂)).map φY.hom ≫ m₁ ≫ m₂)) := by
  have paste : ∀ {a₀ PK R S Q₂ B₂ Q₁ B₁ Q₁' K₁ K₂ LL : D[N]}
      (d : a₀ ⟶ complexDual PK) (ρ : complexDual PK ⟶ R) (T' : R ≅ S) (q : S ⟶ Q₂)
      (d₂ : Q₂ ⟶ complexDual B₂) (p : R ⟶ Q₁) (d₁ : Q₁ ⟶ complexDual B₁) (T : B₁ ≅ B₂)
      (E : R ⟶ Q₁') (d₁' : Q₁' ⟶ complexDual K₁) (TK : K₁ ≅ K₂) (n₁ : K₂ ⟶ LL) (n₂ : LL ⟶ PK)
      (x : Q₁ ⟶ Q₁') (fi : K₁ ⟶ B₁) (fh : B₁ ⟶ K₁) (f₂ : B₂ ⟶ K₂) (cl : a₀ ⟶ Q₂)
      (_ : p ≫ d₁ = T'.hom ≫ q ≫ d₂ ≫ complexDualMap T.hom)
      (_ : ρ ≫ E ≫ d₁' = complexDualMap ((TK.hom ≫ n₁) ≫ n₂))
      (_ : E = p ≫ x) (_ : x ≫ d₁' = d₁ ≫ complexDualMap fi)
      (_ : cl ≫ d₂ = d ≫ complexDualMap (f₂ ≫ n₁ ≫ n₂))
      (_ : fh ≫ TK.hom = T.hom ≫ f₂) (_ : fh ≫ fi = 𝟙 B₁),
      (d ≫ ρ ≫ T'.hom ≫ q) ≫ d₂ = cl ≫ d₂ := by
    intro a₀ PK R S Q₂ B₂ Q₁ B₁ Q₁' K₁ K₂ LL d ρ T' q d₂ p d₁ T E d₁' TK n₁ n₂ x fi fh f₂ cl sq hρ
      hE nat₁ nat₂ natΘ hfi
    have s1 : T'.hom ≫ q ≫ d₂ = p ≫ d₁ ≫ complexDualMap T.inv := by
      have h0 := congrArg (fun y => y ≫ complexDualMap T.inv) sq
      simp only [Category.assoc, ← complexDualMap_comp, Iso.inv_hom_id, complexDualMap_id,
        Category.comp_id] at h0
      exact h0.symm
    have s2 : ρ ≫ p ≫ d₁ = complexDualMap (fh ≫ TK.hom ≫ n₁ ≫ n₂) := by
      have h1 : ρ ≫ p ≫ d₁ ≫ complexDualMap fi = complexDualMap ((TK.hom ≫ n₁) ≫ n₂) := by
        rw [← nat₁, ← hρ, hE, Category.assoc]
      have h2 := congrArg (fun y => y ≫ complexDualMap fh) h1
      simpa only [Category.assoc, ← complexDualMap_comp, hfi, complexDualMap_id,
        Category.comp_id] using h2
    rw [nat₂]
    calc (d ≫ ρ ≫ T'.hom ≫ q) ≫ d₂ = d ≫ ρ ≫ T'.hom ≫ q ≫ d₂ := by
          simp only [Category.assoc]
      _ = d ≫ (ρ ≫ p ≫ d₁) ≫ complexDualMap T.inv := by
          rw [s1]
          simp only [Category.assoc]
      _ = d ≫ complexDualMap (T.inv ≫ fh ≫ TK.hom ≫ n₁ ≫ n₂) := by
          rw [s2, ← complexDualMap_comp]
      _ = d ≫ complexDualMap (f₂ ≫ n₁ ≫ n₂) := by
          rw [← Category.assoc fh, natΘ, Category.assoc, Iso.inv_hom_id_assoc]
  have sq := bigJFixed_dual_square hN hM₁ hM₂ hY g₁ t₁ g₂ t₂ h BY
  have hE : (pull(g₁,hM₁,hN)).map e.hom = (pull(g₁,hM₁,hN)).map (dualPullback hY hM₁ t₁ BY) ≫
      (pull(g₁,hM₁,hN)).map (complexDualMap ((pull(t₁,hY,hM₁)).map φY.inv)) := by
    rw [he, CategoryTheory.Functor.map_comp]
  have nat₁ := dualPullback_naturality hM₁ hN g₁ ((pull(t₁,hY,hM₁)).map φY.inv)
  have nat₂ : (pull(g₂,hM₂,hN)).map (complexDualMap ((pull(t₂,hY,hM₂)).map φY.hom ≫ m₁ ≫ m₂)) ≫
      dualPullback hM₂ hN g₂ ((pull(t₂,hY,hM₂)).obj BY) =
      dualPullback hM₂ hN g₂ K ≫
        complexDualMap ((pull(g₂,hM₂,hN)).map ((pull(t₂,hY,hM₂)).map φY.hom) ≫
          (pull(g₂,hM₂,hN)).map m₁ ≫ (pull(g₂,hM₂,hN)).map m₂) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    exact dualPullback_naturality hM₂ hN g₂ _
  have natΘ := bigJFixed_dual_square_natural hN hM₁ hM₂ hY g₁ t₁ g₂ t₂ h φY.hom
  have hfi : (pull(g₁,hM₁,hN)).map ((pull(t₁,hY,hM₁)).map φY.hom) ≫
      (pull(g₁,hM₁,hN)).map ((pull(t₁,hY,hM₁)).map φY.inv) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  refine (cancel_mono (dualPullback hM₂ hN g₂ ((pull(t₂,hY,hM₂)).obj BY))).mp ?_
  exact paste _ ρ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sq hρ hE nat₁ nat₂ natΘ hfi

end HodgeAtoms.Stack
