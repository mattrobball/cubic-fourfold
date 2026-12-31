module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_product_rest
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.theory_sum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_evaluation_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.theory_sum_rest
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.summand_explicit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.seed_dual_components
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_retract_split
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf MonoidalCategory
open HodgeAtoms.Stack DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

set_option quotPrecheck false
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "dm" Y:max => schemeStack_isDeligneMumford Y
local notation "bas" => (dm SC).isAlgebraicStack
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "rep" X:max => St (schemeStack X)
local notation "sm" f:max => schemeStackMap f
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

set_option cleanup.letToHave false in
/-- The arm side of the final product has an evaluation with prescribed
coordinates, in the seed-last order. Keep the full moving complement. -/
theorem bigJFixed_arm_product_coordinates
    {C₀ : StackOver SC} {n : ℕ} {R : Fin n → StackOver SC}
    {hC₀ : IsSeparatedDMFiniteType C₀} {hR : ∀ j, IsSeparatedDMFiniteType (R j)}
    {A₀ : StackOver SC} {l₀ : ℤ} {hA₀ : SmoothAlgebraicStackOfDimension A₀ l₀}
    {i₀ : StackOver.Hom C₀ A₀}
    {E₀ : RelativePerfectObstructionTheory i₀.left hC₀.1 hA₀.1}
    {A : Fin n → StackOver SC} {l : Fin n → ℤ}
    {hA : ∀ j, SmoothAlgebraicStackOfDimension (A j) (l j)}
    {i : ∀ j, StackOver.Hom (R j) (A j)}
    {E : ∀ j, RelativePerfectObstructionTheory (i j).left (hR j).1 (hA j).1}
    {ρ₁ ρ₀ : ℕ} {s₁ s₀ : Fin n → ℕ}
    {T : StackOver SC} {hT : IsSeparatedDMFiniteType T}
    {τ₀ : StackOver.Hom T C₀} {τ : ∀ j, StackOver.Hom T (R j)}
    {U : Σ d : ℤ, rationalChowGroup T.X d}
    (th : BigJProductTheory hC₀ hR hA₀ E₀ hA E ρ₁ ρ₀ s₁ s₀ hT τ₀ τ U)
    -- the sum with the theory of the centre
    {P D Kc Ac : StackInGroupoids.{0}} {hP : IsDeligneMumford P} {hD : IsAlgebraicStack D}
    {hKc : IsDeligneMumford Kc} {hAc : IsAlgebraicStack Ac}
    {k : St P ⟶ St D} {ic : St Kc ⟶ St Ac}
    {G : RelativePerfectObstructionTheory k hP hD}
    {Ec : RelativePerfectObstructionTheory ic hKc hAc}
    {x : St P ⟶ St T.toOver.left} {y : St P ⟶ St Kc}
    {L : TheorySummand th.G G x} {Rc : TheorySummand Ec G y} (h : L.IsSum Rc)
    {V₂ M₂ : D[Kc]} (k₂ : V₂ ⊞ M₂ ≅ Q.obj Ec.resolution)
    -- the target, its power and the evaluation on the product
    (Y : Over SC) [Smooth Y.hom]
    (PY : RelativeDmCotangentPresentation (sm Y.hom))
    (Lp : RelativeDmCotangentPresentation (sm (schemePower Y (n + 1)).hom))
    (t : St P ⟶ rep (schemePower Y (n + 1)).left) (b : St D ⟶ rep SC)
    (e : t ≫ sm (schemePower Y (n + 1)).hom ≅ k ≫ b)
    (ei : ∀ j : Fin (n + 1), (t ≫ sm pr(Y,n + 1,j)) ≫ sm Y.hom ≅ k ≫ b)
    {Kb : D[schemeStack (schemePower Y (n + 1)).left]}
    (φ : Kb ≅ Lp.cotangentObject (dm (schemePower Y (n + 1)).left) bas)
    (hU : IsBundleComplex (PY.cotangentObject (dm Y.left) bas))
    -- the seed: its split, its dual and its evaluation identity
    {V₀ M₀ X₀ : D[C₀.toOver.left]} (k₀ : V₀ ⊞ M₀ ≅ Q.obj E₀.resolution)
    (Θ₀ : V₀ ≅ complexDual X₀) (ev₀ : St C₀.toOver.left ⟶ rep Y.left)
    (dt₀ : ev₀ ≫ sm Y.hom ≅ i₀.left ≫ A₀.toBase)
    (a₀ : X₀ ⟶ (dmStackDerivedPullback ev₀ (dm Y.left) hC₀.1).obj (complexDual (PY.cotangentObject (dm Y.left) bas)))
    (h₀ : pullbackToDual hC₀.1 (dm Y.left) ev₀ (PY.cotangentObject (dm Y.left) bas) ≫ complexDualMap a₀ ≫ Θ₀.inv ≫
        ((biprod.inl : V₀ ⟶ V₀ ⊞ M₀) ≫ k₀.hom ≫ E₀.morphism) =
      (RelativeDmCotangentDescent (dm Y.left) hC₀.1 bas hA₀.1 (sm Y.hom) i₀.left ev₀
          A₀.toBase dt₀ PY E₀.presentation).val)
    (ε₀ : (x ≫ τ₀.left) ≫ ev₀ ≅ t ≫ sm pr(Y,n + 1,Fin.last n))
    (β₀ : (L.base ≫ th.seed.base) ≫ A₀.toBase ≅ b)
    (Z : Fin (n+1) → D[P])
    (z₀ : Z (Fin.last n) ≅ (dmStackDerivedPullback (x ≫ τ₀.left) hC₀.1 hP).obj X₀)
    (c₀ : (dmStackDerivedPullback (x ≫ τ₀.left) hC₀.1 hP).obj (complexDual X₀) ≅
      complexDual ((dmStackDerivedPullback (x ≫ τ₀.left) hC₀.1 hP).obj X₀))
    (hc₀ : c₀.hom = dualPullback hC₀.1 hP (x ≫ τ₀.left) X₀)
    -- the arms: their splits, duals and evaluation identities
    {V N X : ∀ j, D[(R j).toOver.left]} (kk : ∀ j, V j ⊞ N j ≅ Q.obj (E j).resolution)
    (Θ : ∀ j, V j ≅ complexDual (X j)) (ev : ∀ j, St (R j).toOver.left ⟶ rep Y.left)
    (dt : ∀ j, ev j ≫ sm Y.hom ≅ (i j).left ≫ (A j).toBase)
    (a : ∀ j, X j ⟶ (dmStackDerivedPullback (ev j) (dm Y.left) (hR j).1).obj (complexDual (PY.cotangentObject (dm Y.left) bas)))
    (ha : ∀ j, pullbackToDual (hR j).1 (dm Y.left) (ev j) (PY.cotangentObject (dm Y.left) bas) ≫ complexDualMap (a j) ≫
        (Θ j).inv ≫ ((biprod.inl : V j ⟶ V j ⊞ N j) ≫ (kk j).hom ≫ (E j).morphism) =
      (RelativeDmCotangentDescent (dm Y.left) (hR j).1 bas (hA j).1 (sm Y.hom) (i j).left
          (ev j) (A j).toBase (dt j) PY (E j).presentation).val)
    (εr : ∀ j : Fin n, (x ≫ (τ j).left) ≫ ev j ≅ t ≫ sm pr(Y,n + 1,j.castSucc))
    (β : ∀ j, (L.base ≫ (th.arm j).base) ≫ (A j).toBase ≅ b)
    (z : ∀ j : Fin n, Z j.castSucc ≅ (dmStackDerivedPullback (x ≫ (τ j).left) (hR j).1 hP).obj (X j))
    (c : ∀ j, (dmStackDerivedPullback (x ≫ (τ j).left) (hR j).1 hP).obj (complexDual (X j)) ≅
      complexDual ((dmStackDerivedPullback (x ≫ (τ j).left) (hR j).1 hP).obj (X j)))
    (hc : ∀ j, (c j).hom = dualPullback (hR j).1 hP (x ≫ (τ j).left) (X j)) :
    let Zp := schemePower Y (n + 1)
    let ep := fun i : Fin (n+1) => (bigJFixed_cotan_cell pr(Y,n+1,i) Y.hom Zp.hom
      (WidePullback.π_arrow _ _)).some
    let F := dmStackDerivedPullback t (dm Zp.left) hP
    let J := PY.cotangentObject (dm Y.left) bas
    let d := fun i : Fin (n+1) =>
      (RelativeDmCotangentDescent (dm Y.left) (dm Zp.left) bas bas
        (sm Y.hom) (sm Zp.hom) (sm pr(Y,n+1,i)) (𝟙 _) (ep i) PY Lp).val
    ∀ pT : ∀ i : Fin (n+1), complexDual Kb ⟶
        (dmStackDerivedPullback (sm pr(Y,n+1,i)) (dm Y.left) (dm Zp.left)).obj (complexDual J),
    (∀ i, pT i ≫ dualPullback (dm Y.left) (dm Zp.left) (sm pr(Y,n+1,i)) J =
      complexDualMap (d i ≫ φ.inv)) →
    ∀ w : ∀ i : Fin (n+1), Z i ⟶ (dmStackDerivedPullback (t ≫ sm pr(Y,n+1,i)) (dm Y.left) hP).obj (complexDual J),
    w (Fin.last n) = z₀.hom ≫ (dmStackDerivedPullback (x ≫ τ₀.left) hC₀.1 hP).map a₀ ≫
      ((dmDerivedPullbackCompIso ev₀ (x ≫ τ₀.left) (dm Y.left) hC₀.1 hP).symm ≪≫
        dmEtaleDerivedTwoMorphism (dm Y.left) hP ε₀).hom.app (complexDual J) →
    (∀ j : Fin n, w j.castSucc = (z j).hom ≫ (dmStackDerivedPullback (x ≫ (τ j).left) (hR j).1 hP).map (a j) ≫
      ((dmDerivedPullbackCompIso (ev j) (x ≫ (τ j).left) (dm Y.left) (hR j).1 hP).symm ≪≫
        dmEtaleDerivedTwoMorphism (dm Y.left) hP (εr j)).hom.app (complexDual J)) →
    let M' := (dmStackDerivedPullback x hT.1 hP).obj
      ((dmStackDerivedPullback τ₀.left hC₀.1 hT.1).obj M₀ ⊞
        ⨁ fun j => (dmStackDerivedPullback (τ j).left (hR j).1 hT.1).obj (N j)) ⊞
      (dmStackDerivedPullback y hKc hP).obj M₂
    ∃ (iso : ((dmStackDerivedPullback x hT.1 hP).obj
            ((dmStackDerivedPullback τ₀.left hC₀.1 hT.1).obj V₀ ⊞
              ⨁ fun j => (dmStackDerivedPullback (τ j).left (hR j).1 hT.1).obj (V j)) ⊞
          (dmStackDerivedPullback y hKc hP).obj V₂) ⊞ M' ≅ Q.obj G.resolution)
      (φ₁ : (dmStackDerivedPullback x hT.1 hP).obj
          ((dmStackDerivedPullback τ₀.left hC₀.1 hT.1).obj V₀ ⊞
            ⨁ fun j => (dmStackDerivedPullback (τ j).left (hR j).1 hT.1).obj (V j)) ⟶
        G.presentation.cotangentObject hP hD)
      (Θ₁ : (dmStackDerivedPullback x hT.1 hP).obj
          ((dmStackDerivedPullback τ₀.left hC₀.1 hT.1).obj V₀ ⊞
            ⨁ fun j => (dmStackDerivedPullback (τ j).left (hR j).1 hT.1).obj (V j)) ≅
        complexDual (⨁ Z))
      (v₁ : (⨁ Z) ⟶ (dmStackDerivedPullback t (dm (schemePower Y (n + 1)).left) hP).obj
        (complexDual Kb)),
      (∀ j, v₁ ≫ F.map (pT j) = (biproduct.π Z j ≫ w j) ≫
        (dmDerivedPullbackCompIso (sm pr(Y,n+1,j)) t (dm Y.left) (dm Zp.left) hP).hom.app (complexDual J)) ∧
      biprod.inl ≫ iso.hom ≫ G.morphism = biprod.desc φ₁
        ((dmStackDerivedPullback y hKc hP).map (biprod.inl ≫ k₂.hom ≫ Ec.morphism) ≫
          (RelativeDmCotangentDescent hKc hP hAc hD ic k y Rc.base Rc.cell Ec.presentation
            G.presentation).val) ∧
      pullbackToDual hP (dm (schemePower Y (n + 1)).left) t Kb ≫ complexDualMap v₁ ≫ Θ₁.inv ≫
          φ₁ =
        (dmStackDerivedPullback t (dm (schemePower Y (n + 1)).left) hP).map φ.hom ≫
          (RelativeDmCotangentDescent (dm (schemePower Y (n + 1)).left) hP bas hD
            (sm (schemePower Y (n + 1)).hom) k t b e Lp G.presentation).val := by
  intro Zp ep F J d pT hp w hw₀ hw M'
  obtain ⟨k₁, hk₁, -⟩ := th.exists_rest_decomposition k₀ kk
  obtain ⟨iso, h1, -⟩ := h.exists_rest_decomposition k₁ k₂
  let H := dmStackDerivedPullback x hT.1 hP
  have hadd : H.Additive := dmStackDerivedPullback_additive x hT.1 hP
  let d₀ := @asIso _ _ _ _ (complexDualMap z₀.inv) (bigJFixed_dual_map_isIso _ inferInstance) ≪≫
    ((dmStackDerivedPullback (x ≫ τ₀.left) hC₀.1 hP).mapIso Θ₀ ≪≫ c₀).symm ≪≫
    (dmDerivedPullbackCompIso τ₀.left x hC₀.1 hT.1 hP).app V₀
  let di := fun j => @asIso _ _ _ _ (complexDualMap (z j).inv) (bigJFixed_dual_map_isIso _ inferInstance) ≪≫
    ((dmStackDerivedPullback (x ≫ (τ j).left) (hR j).1 hP).mapIso (Θ j) ≪≫ c j).symm ≪≫
    (dmDerivedPullbackCompIso (τ j).left x (hR j).1 hT.1 hP).app (V j)
  obtain ⟨Θ₁,key⟩ := bigJFixed_seed_dual_components H
    (X := fun j => (dmStackDerivedPullback (τ j).left (hR j).1 hT.1).obj (V j)) Z d₀ di
  let f₀ := (dmStackDerivedPullback τ₀.left hC₀.1 hT.1).map (biprod.inl ≫ k₀.hom ≫ E₀.morphism) ≫
    (RelativeDmCotangentDescent hC₀.1 hT.1 hA₀.1 th.hD.1 i₀.left th.k.left τ₀.left
      th.seed.base th.seed.cell E₀.presentation th.G.presentation).val
  let f := fun j => (dmStackDerivedPullback (τ j).left (hR j).1 hT.1).map
    (biprod.inl ≫ (kk j).hom ≫ (E j).morphism) ≫
    (RelativeDmCotangentDescent (hR j).1 hT.1 (hA j).1 th.hD.1 (i j).left th.k.left
      (τ j).left (th.arm j).base (th.arm j).cell (E j).presentation th.G.presentation).val
  let g := (RelativeDmCotangentDescent hT.1 hP th.hD.1 hD th.k.left k x L.base L.cell
    th.G.presentation G.presentation).val
  let m := H.map (biprod.desc f₀ (biproduct.desc f)) ≫ g
  obtain ⟨hseed,harm⟩ := key f₀ f g
  have vals := bigJFixed_power_evaluation_coordinates Y (n+1) PY Lp hP hD k G.presentation
    t b e ei φ hU (Θ₁.inv ≫ m) pT hp (fun j => biproduct.π Z j ≫ w j)
  suffices ∃ v₁ : (⨁ Z) ⟶ F.obj (complexDual Kb),
      (∀ j, v₁ ≫ F.map (pT j) = (biproduct.π Z j ≫ w j) ≫
        (dmDerivedPullbackCompIso (sm pr(Y,n+1,j)) t (dm Y.left) (dm Zp.left) hP).hom.app (complexDual J)) ∧
      pullbackToDual hP (dm Zp.left) t Kb ≫ complexDualMap v₁ ≫ Θ₁.inv ≫ m =
        F.map φ.hom ≫ (RelativeDmCotangentDescent (dm Zp.left) hP bas hD
          (sm Zp.hom) k t b e Lp G.presentation).val by
    obtain ⟨v,hv,he⟩ := this
    refine ⟨iso,m,Θ₁,v,hv,?_,he⟩
    exact h1.trans (congrArg (fun z => biprod.desc (H.map z ≫ g) _) hk₁)
  apply vals
  intro j
  refine Fin.lastCases ?_ (fun r => ?_) j
  · have h₀' := bigJFixed_summand_explicit (dm Y.left) bas th.seed L dt₀ PY (Iso.refl J)
      (biprod.inl ≫ k₀.hom ≫ E₀.morphism) Θ₀ a₀ (by
           erw [Iso.refl_hom, CategoryTheory.Functor.map_id,Category.id_comp]
           exact h₀) ε₀ β₀ (ei (Fin.last n)) c₀ hc₀
    erw [complexDualMap_comp,Category.assoc,hseed,hw₀,complexDualMap_comp z₀.hom]
    simp only [d₀,Iso.trans_hom,Iso.symm_hom,asIso_hom,Category.assoc]
    erw [← Category.assoc (complexDualMap z₀.hom),← complexDualMap_comp,Iso.inv_hom_id,
      complexDualMap_id,Category.id_comp]
    simp only [Iso.refl_hom,CategoryTheory.Functor.map_id,Category.id_comp] at h₀'
    exact h₀'
  · have h' := bigJFixed_summand_explicit (dm Y.left) bas (th.arm r) L (dt r) PY (Iso.refl J)
      (biprod.inl ≫ (kk r).hom ≫ (E r).morphism) (Θ r) (a r) (by
           erw [Iso.refl_hom, CategoryTheory.Functor.map_id,Category.id_comp]
           exact ha r)
      (εr r) (β r) (ei r.castSucc) (c r) (hc r)
    erw [complexDualMap_comp,Category.assoc,harm r,hw r,complexDualMap_comp (z r).hom]
    simp only [di,Iso.trans_hom,Iso.symm_hom,asIso_hom,Category.assoc]
    erw [← Category.assoc (complexDualMap (z r).hom),← complexDualMap_comp,Iso.inv_hom_id,
      complexDualMap_id,Category.id_comp]
    simp only [Iso.refl_hom,CategoryTheory.Functor.map_id,Category.id_comp] at h'
    exact h'
end HodgeAtoms
