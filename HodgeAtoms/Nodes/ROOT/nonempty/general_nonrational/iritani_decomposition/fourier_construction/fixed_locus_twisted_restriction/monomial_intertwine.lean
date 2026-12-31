module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_chart.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
open TauCeti.SheafOfModules (ringCatSheaf)
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))

local notation "Torus" => T(ℂ,1)
local notation "SpecC" => Spec (CommRingCat.of ℂ)
open MonoidalClosed MonoidalCategory
local notation "wt" => Fin 1 →₀ ℤ
local notation "sc" M:max p:max b:max => Scheme.Modules.globalSectionsSmul M
  ((p).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ ((b) 0))))

open Opposite


open scoped Classical
set_option warn.classDefReducibility false in
attribute [local instance] _root_.Child1

/-- A monomial pulled back to a scheme with constant value a power of two
acts by the corresponding scalar on every realized module. -/
theorem bigJFixed_monomial_intertwine
    (D : SmoothProjectiveComplexVariety) (V : D.scheme.Modules)
    (b : Fin 1 →₀ ℤ)
    (f : StackInGroupoids.Hom (schemeStack D.scheme) (schemeStack (splitTorusOver SpecC (ULift.{0} (Fin 1))).X.left))
    (s : SpecC ⟶ (splitTorusOver SpecC (ULift.{0} (Fin 1))).X.left)
    (hf : f = schemeStackMap (D.structureMap ≫ s))
    (hs : s.appTop (splitTorusMonomial SpecC (fun i => b i)) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ (b 0)))
    (M : DifferentialStackModules (schemeStack D.scheme))
    (e : M ≅ (normalChartEtaleModule D.scheme).obj V) :
    ((λ_ M).inv ≫ (dmMonomialEndo f (fun i => b i) ▷ M) ≫ (λ_ M).hom) ≫ e.hom =
      e.hom ≫ (normalChartEtaleModule D.scheme).map (sc V D.structureMap b) := by
  set n := 2 ^ (-b 0).toNat with hn_def
  set m := 2 ^ (b 0).toNat with hm_def
  have hnm : (n : ℂ) * (2 : ℂ) ^ (b 0) = (m : ℂ) := by
    rw [hn_def, hm_def]
    have e1 : ((2 ^ (-b 0).toNat : ℕ) : ℂ) = (2 : ℂ) ^ ((-b 0).toNat : ℤ) := by
      push_cast
      rw [zpow_natCast]
    have e2 : ((2 ^ (b 0).toNat : ℕ) : ℂ) = (2 : ℂ) ^ ((b 0).toNat : ℤ) := by
      push_cast
      rw [zpow_natCast]
    rw [e1, e2, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
    congr 1
    omega
  have hn0 : (n : ℂ) ≠ 0 := by
    rw [hn_def]
    have e1 : ((2 ^ (-b 0).toNat : ℕ) : ℂ) = (2 : ℂ) ^ ((-b 0).toNat) := by
      push_cast
      ring
    rw [e1]
    exact pow_ne_zero _ (by norm_num)
  have hpt : ∀ (U : (AlgebraicSpaceEtaleObject (schemeStack D.scheme).toSchPseudofunctor)ᵒᵖ)
      (j : U.unop.V.obj.Elements),
      n • (Scheme.Γ.map
        (((f.app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op)
        (splitTorusMonomial SpecC (fun i => b i)) = m • 1 := by
    intro U j
    have hs' : s.appTop.hom (splitTorusMonomial SpecC (fun i => b i)) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom ((2 : ℂ) ^ (b 0)) := hs
    rw [hf]
    have hpt_eq := schemeStackMap_point_down_as (D.structureMap ≫ s) ⟨j.1⟩
      ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))
    rw [hpt_eq, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
    simp only [ConcreteCategory.comp_apply]
    change n •
      (((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))).down.as.appTop.hom
        (D.structureMap.appTop.hom (s.appTop.hom (splitTorusMonomial SpecC (fun i => b i))))) =
      m • 1
    rw [hs']
    simp only [← map_nsmul]
    simp only [nsmul_eq_mul, hnm, map_natCast, mul_one]
  have hσ : n • dmMonomialEndo f (fun i => b i) = m • 𝟙 _ :=
    dmMonomialEndo_nsmul_eq_of_pullback f (fun i => b i) n m hpt
  have hsmul : ∀ (k : ℕ) (r : Γ(D.scheme, ⊤)),
      k • Scheme.Modules.globalSectionsSmul V r =
        Scheme.Modules.globalSectionsSmul V (k • r) := by
    intro k r
    induction k with
    | zero => simp [Scheme.Modules.globalSectionsSmul_zero]
    | succ k ih => rw [succ_nsmul, succ_nsmul, ih, ← Scheme.Modules.globalSectionsSmul_add]
  have hw : n • (D.structureMap.appTop
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ (b 0)))) = m • 1 := by
    have hs1 : D.structureMap.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ (b 0))) =
        D.structureMap.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom ((2 : ℂ) ^ (b 0))) := rfl
    rw [hs1]
    simp only [← map_nsmul]
    simp only [nsmul_eq_mul, hnm, map_natCast, mul_one]
  have hA : n • ((λ_ M).inv ≫ (dmMonomialEndo f (fun i => b i) ▷ M) ≫ (λ_ M).hom) =
      m • 𝟙 M := by
    have step1 : n • ((λ_ M).inv ≫ (dmMonomialEndo f (fun i => b i) ▷ M) ≫ (λ_ M).hom) =
        (λ_ M).inv ≫ ((n • dmMonomialEndo f (fun i => b i)) ▷ M) ≫ (λ_ M).hom := by
      rw [CategoryTheory.nsmul_whiskerRight]
      simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp]
    rw [step1, hσ, CategoryTheory.nsmul_whiskerRight, id_whiskerRight]
    rw [Preadditive.nsmul_comp]
    change (λ_ M).inv ≫ (m • (𝟙 _ ≫ (λ_ M).hom)) = m • 𝟙 M
    rw [Category.id_comp, Preadditive.comp_nsmul, Iso.inv_hom_id]
  haveI : (normalChartEtaleModule D.scheme).Additive := by
    letI := HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_additive D.scheme
    letI := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism D.scheme)).choose
    infer_instance
  have hB : n • ((normalChartEtaleModule D.scheme).map (sc V D.structureMap b)) =
      m • 𝟙 ((normalChartEtaleModule D.scheme).obj V) := by
    rw [← Functor.map_nsmul, hsmul, hw, ← hsmul, Scheme.Modules.globalSectionsSmul_one,
      Functor.map_nsmul, CategoryTheory.Functor.map_id]
  have hSeq : n • (((λ_ M).inv ≫ (dmMonomialEndo f (fun i => b i) ▷ M) ≫ (λ_ M).hom) ≫ e.hom) =
      n • (e.hom ≫ (normalChartEtaleModule D.scheme).map (sc V D.structureMap b)) := by
    rw [← Preadditive.nsmul_comp, hA, ← Preadditive.comp_nsmul, hB]
    simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]
  have hT : n • (normalChartEtaleModule D.scheme).map (Scheme.Modules.globalSectionsSmul V
      (D.structureMap.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom ((n : ℂ)⁻¹)))) =
      𝟙 ((normalChartEtaleModule D.scheme).obj V) := by
    have hc : n • (D.structureMap.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom ((n : ℂ)⁻¹))) = 1 := by
      simp only [← map_nsmul]
      simp only [nsmul_eq_mul, mul_inv_cancel₀ hn0, map_one]
    rw [← Functor.map_nsmul, hsmul, hc, Scheme.Modules.globalSectionsSmul_one,
      CategoryTheory.Functor.map_id]
  calc ((λ_ M).inv ≫ (dmMonomialEndo f (fun i => b i) ▷ M) ≫ (λ_ M).hom) ≫ e.hom
      = (((λ_ M).inv ≫ (dmMonomialEndo f (fun i => b i) ▷ M) ≫ (λ_ M).hom) ≫ e.hom) ≫
        (n • (normalChartEtaleModule D.scheme).map (Scheme.Modules.globalSectionsSmul V
          (D.structureMap.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom ((n : ℂ)⁻¹))))) := by
        rw [hT, Category.comp_id]
    _ = (n • (((λ_ M).inv ≫ (dmMonomialEndo f (fun i => b i) ▷ M) ≫ (λ_ M).hom) ≫ e.hom)) ≫
        (normalChartEtaleModule D.scheme).map (Scheme.Modules.globalSectionsSmul V
          (D.structureMap.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom ((n : ℂ)⁻¹)))) := by
        rw [Preadditive.comp_nsmul, Preadditive.nsmul_comp]
    _ = (n • (e.hom ≫ (normalChartEtaleModule D.scheme).map (sc V D.structureMap b))) ≫
        (normalChartEtaleModule D.scheme).map (Scheme.Modules.globalSectionsSmul V
          (D.structureMap.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom ((n : ℂ)⁻¹)))) := by
        rw [hSeq]
    _ = (e.hom ≫ (normalChartEtaleModule D.scheme).map (sc V D.structureMap b)) ≫
        (n • (normalChartEtaleModule D.scheme).map (Scheme.Modules.globalSectionsSmul V
          (D.structureMap.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom ((n : ℂ)⁻¹))))) := by
        rw [Preadditive.comp_nsmul, Preadditive.nsmul_comp]
    _ = e.hom ≫ (normalChartEtaleModule D.scheme).map (sc V D.structureMap b) := by
        rw [hT, Category.comp_id]

end HodgeAtoms
