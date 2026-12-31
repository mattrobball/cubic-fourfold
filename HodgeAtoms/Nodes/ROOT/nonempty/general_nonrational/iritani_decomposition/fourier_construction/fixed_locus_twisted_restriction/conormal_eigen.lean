module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_simultaneous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_images
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.conormal_square_fixed
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
open MonoidalClosed CategoryTheory.Limits

/-- One conormal splitting makes the forward cotangent differential
diagonal for every torus point. -/
theorem bigJFixed_conormal_eigen (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V) :
    let K := i.left.conormal.obj
    let z := conormalToPullbackDifferentialsMap F.scheme Y.scheme Y.structureMap i.left
    ∃ (m : ∀ j, (V j).dual.obj ⟶ K) (r : ∀ j, K ⟶ (V j).dual.obj),
      (∀ j, m j ≫ r j = 𝟙 _) ∧ (∑ j, r j ≫ m j = 𝟙 _) ∧
      (∀ j k, j ≠ k → m j ≫ r k = 0) ∧
    ∀ t : 𝟙_ (Over S) ⟶ (T₀).X,
    let a := (SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)
    ∃ ca : i.left ≫ a.left = 𝟙 _ ≫ i.left,
    letI : Y.scheme.Over S := ⟨Y.structureMap⟩
    letI : a.left.IsOver S := ⟨a.w⟩
    let Ω := Y.scheme.relativeDifferentials ℂ
    let Φ := (Scheme.Modules.pullbackCongr (ca.trans (Category.id_comp _)).symm).hom.app Ω ≫
      (Scheme.Modules.pullbackComp i.left a.left).inv.app Ω ≫
      (Scheme.Modules.pullback i.left).map (TauCeti.AlgebraicGeometry.cotangentMap ℂ a.left)
    ∀ j, m j ≫ z ≫ Φ = Scheme.Modules.globalSectionsSmul (V j).dual.obj
      (F.over.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
        ((ClosedPointAction.pointsEquiv t).val ^ (j : ℤ)))) ≫ m j ≫ z := by
  classical
  intro K z
  obtain ⟨hC, v, p, hs, ho, ht, h⟩ := bigJFixed_normal_simultaneous Y F i V hV
  let C : FiniteLocallyFreeSheaf F.scheme := ⟨K, hC⟩
  let r := fun j => (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫ (pre (v j)).app (𝟙_ F.scheme.Modules)
  obtain ⟨m, hm, hsum, hzero⟩ := bigJFixed_dual_splitting C V v p hs ht ho
  refine ⟨m, r, hm, hsum, hzero, ?_⟩
  intro t a
  obtain ⟨ca, cb, T, hT, hr⟩ := h t
  refine ⟨ca, ?_⟩
  let _ : Y.scheme.Over S := ⟨Y.structureMap⟩
  let _ : a.left.IsOver S := ⟨a.w⟩
  intro Ω Φ j
  let u := (Scheme.Modules.pullbackId F.scheme).inv.app K
  have hid : u ≫ conormalSquareMap cb = 𝟙 K := by
    have : IsClosedImmersion (𝟙 Y.scheme) :=
      MorphismProperty.of_isIso (@AlgebraicGeometry.IsClosedImmersion) (𝟙 Y.scheme)
    have := bigJFixed_conormal_epi cb
    apply (cancel_epi (conormalSquareMap cb)).mp
    rw [Category.comp_id]
    exact conormalSquareMap_comp_fixed cb (Category.comp_id _) (Category.id_comp _)
  have hΦ : T ≫ z ≫ Φ = z := by
    have hz : z ≫ Φ = u ≫ conormalSquareMap ca ≫ z := bigJFixed_conormal_naturality Y F i a ca
    rw [hz, ← Category.assoc, ← Category.assoc, Category.assoc T u, hT, hid, Category.id_comp]
  let sc (b : ℤ) := Scheme.Modules.globalSectionsSmul (V j).dual.obj
    (F.over.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
      ((ClosedPointAction.pointsEquiv t).val ^ b)))
  have hj : m j ≫ T = sc (-j.val) ≫ m j := by
    have hh (x : Wt) : (m j ≫ T) ≫ r x = (sc (-j.val) ≫ m j) ≫ r x := by
      rw [Category.assoc, Category.assoc, hr x, ← Category.assoc]
      by_cases hx : j = x
      · subst x
        rw [hm, Category.id_comp, Category.comp_id]
      · rw [hzero j x hx, zero_comp, comp_zero]
    calc
      _ = (m j ≫ T) ≫ ∑ x, r x ≫ m x := by rw [hsum, Category.comp_id]
      _ = (sc (-j.val) ≫ m j) ≫ ∑ x, r x ≫ m x := by
        rw [Preadditive.comp_sum, Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [← Category.assoc, hh, Category.assoc]
      _ = _ := by rw [hsum, Category.comp_id]
  have hinv : sc j.val ≫ sc (-j.val) = 𝟙 _ := by
    let f : ℂ →+* Γ(F.scheme, ⊤) := (F.over.hom.appTop).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
    let x := (ClosedPointAction.pointsEquiv t).val
    have hx : x ≠ 0 := (ClosedPointAction.pointsEquiv t).ne_zero
    change Scheme.Modules.globalSectionsSmul (V j).dual.obj (f (x ^ j.val)) ≫
      Scheme.Modules.globalSectionsSmul (V j).dual.obj (f (x ^ (-j.val))) = _
    rw [← Scheme.Modules.globalSectionsSmul_mul, ← map_mul,
      ← zpow_add₀ hx, neg_add_cancel, zpow_zero, map_one,
      Scheme.Modules.globalSectionsSmul_one]
  change _ = sc j.val ≫ m j ≫ z
  calc
    _ = (sc j.val ≫ sc (-j.val)) ≫ m j ≫ z ≫ Φ := by rw [hinv, Category.id_comp]
    _ = sc j.val ≫ (m j ≫ T) ≫ z ≫ Φ := by rw [hj, Category.assoc, Category.assoc]
    _ = _ := by rw [Category.assoc (m j), hΦ]

end HodgeAtoms
