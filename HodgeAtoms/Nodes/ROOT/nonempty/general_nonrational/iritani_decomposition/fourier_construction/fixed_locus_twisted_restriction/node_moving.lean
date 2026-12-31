module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_spectrum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_splitting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_epi
import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.conormal_square_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_blocks
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms.Stack
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
open MonoidalClosed CategoryTheory.Limits
set_option quotPrecheck false
set_option cleanup.letToHave false
local notation "wt" => Fin 1 →₀ ℤ
local notation "idx" χ:max j:max => Finsupp.embDomain
  (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-((j : ℤ) • χ))

/-- The inverse translation on the restricted cotangent has the opposite normal
characters, with the dual normal bundles as spectral retracts. -/
theorem bigJFixed_node_moving (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [AlgebraicGeometry.IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V)
    (t : 𝟙_ (Over S) ⟶ (T₀).X)
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0)
    (ht2 : (ClosedPointAction.pointsEquiv t).val = (2 : ℂ) ^ (χ ⟨0⟩))
    {U : DifferentialStackModules (schemeStack F.scheme)}
    (α : U ≅ U)
    (x : wt → (U ⟶ U))
    (hscalar : ∀ b, (2 ^ (-b 0).toNat : ℕ) • x b = (2 ^ (b 0).toNat : ℕ) • 𝟙 U) :
    (let a : Y.over ⟶ Y.over := (SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)
    ∃ ca : i.left ≫ a.left = 𝟙 _ ≫ i.left,
    let oy : Y.scheme.Over S := ⟨Y.structureMap⟩
    let oa : a.left.IsOver S := ⟨a.w⟩
    let Ω := Y.scheme.relativeDifferentials ℂ
    let W := (Scheme.Modules.pullback i.left).obj Ω
    let Φ : W ⟶ W := (Scheme.Modules.pullbackCongr (ca.trans (Category.id_comp _)).symm).hom.app Ω ≫
      (Scheme.Modules.pullbackComp i.left a.left).inv.app Ω ≫
      (Scheme.Modules.pullback i.left).map (cotangentMap ℂ a.left)
    ∃ e : U ≅ (normalChartEtaleModule F.scheme).obj W,
      α.inv ≫ e.hom = e.hom ≫ (normalChartEtaleModule F.scheme).map Φ) →
    (∀ j : Wt, ∃ P : Retract ((normalChartEtaleModule F.scheme).obj (V j).dual.obj) U,
      bigJFixed_spectral_retract (α.hom - x (idx χ j)) P) ∧
    ∀ b, b ≠ 0 → b ∉ Set.range (fun j : Wt => idx χ j) → IsIso (α.hom - x b) := by
  intro hchart
  let a := (SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)
  let oy : Y.scheme.Over S := ⟨Y.structureMap⟩
  let oa : a.left.IsOver S := ⟨a.w⟩
  let : F.scheme.Over S := ⟨F.structureMap⟩
  let : i.left.IsOver S := ⟨i.w⟩
  obtain ⟨ca,e,hΦ⟩ := hchart
  let Ω := Y.scheme.relativeDifferentials ℂ
  let W := (Scheme.Modules.pullback i.left).obj Ω
  let Φ : W ⟶ W := (Scheme.Modules.pullbackCongr (ca.trans (Category.id_comp _)).symm).hom.app Ω ≫
      (Scheme.Modules.pullbackComp i.left a.left).inv.app Ω ≫
      (Scheme.Modules.pullback i.left).map (cotangentMap ℂ a.left)

  let κ := fun j : Wt => idx χ j
  have hk (j : Wt) : κ j 0 = χ ⟨0⟩ * (-(j : ℤ)) := by
    change κ j (Equiv.ulift.toEmbedding (ULift.up (0 : Fin 1))) = _
    unfold κ
    rw [Finsupp.embDomain_apply_self, Finsupp.neg_apply, Finsupp.smul_apply, zsmul_eq_mul,
      mul_neg, mul_comm, Int.cast_id]
  have hx : χ ⟨0⟩ ≠ 0 := fun h => hχ (Finsupp.ext fun x => by
    rw [Subsingleton.elim x (ULift.up (0 : Fin 1)), h, Finsupp.zero_apply])
  have ha : Function.Injective κ := by
    intro j k h
    have hh := DFunLike.congr_fun h 0
    rw [hk, hk] at hh
    exact Subtype.ext (neg_injective (mul_left_cancel₀ hx hh))
  have hn (j : Wt) : κ j ≠ 0 := fun h => by
    have hh := DFunLike.congr_fun h 0
    rw [hk, Finsupp.zero_apply] at hh
    exact hWt ((neg_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hx)) ▸ j.property)
  have : Smooth (Y.scheme ↘ S) := Y.smooth
  have hΩ := isFiniteLocallyFree_relativeDifferentials ℂ Y.scheme
  have : Ω.IsLocallyFree := hΩ.1
  have : SheafOfModules.isFinitePresentation Y.scheme.ringCatSheaf Ω := hΩ.2
  have hW : SheafOfModules.isFiniteLocallyFree F.scheme.ringCatSheaf W :=
    ⟨inferInstance, inferInstance⟩
  obtain ⟨_,cb,hC,τ,v,p,hτ,hs,ho,hsum,hr⟩ := bigJFixed_normal_point Y F i V hV t
  let K : F.scheme.Modules := i.left.conormal.obj
  let C : FiniteLocallyFreeSheaf F.scheme := ⟨K, hC⟩
  let u := (Scheme.Modules.pullbackId F.scheme).inv.app K
  obtain ⟨hz, bs, -⟩ := bigJFixed_conormal_splitting Y F i hWt V hV
  let z := conormalToPullbackDifferentialsMap F.scheme Y.scheme Y.structureMap i.left
  let q := TauCeti.AlgebraicGeometry.cotangentMap ℂ i.left
  have hzΦ : z ≫ Φ = u ≫ conormalSquareMap ca ≫ z := bigJFixed_conormal_naturality Y F i a ca
  have hΦq : Φ ≫ q = q := by
    dsimp only [Φ, q, Ω]
    rw [Category.assoc, Category.assoc]
    refine Eq.trans (congrArg ((Scheme.Modules.pullbackCongr (ca.trans (Category.id_comp _)).symm).hom.app Ω ≫ ·) (cotangentMap_comp ℂ i.left a.left).symm) ?_
    exact cotangentMap_congr ℂ (ca.trans (Category.id_comp _)).symm
  have hid : u ≫ conormalSquareMap cb = 𝟙 K := by
    have : AlgebraicGeometry.IsClosedImmersion (𝟙 Y.scheme) := by infer_instance
    have := bigJFixed_conormal_epi cb
    apply (cancel_epi (conormalSquareMap cb)).mp
    exact (conormalSquareMap_comp_fixed cb (Category.comp_id _) (Category.id_comp _)).trans
      (Category.comp_id _).symm
  have hm : Mono z := bs.mono_f
  refine bigJFixed_node_blocks F V κ ha hn hW C v p hs hsum ho z q hz bs.shortExact Φ τ
    ?_ hΦq ?_ α e hΦ x hscalar
  · exact (congrArg (τ ≫ ·) hzΦ).trans ((Category.assoc τ u _).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z) ((Category.assoc τ u _).trans
        (hτ.trans hid))).trans (Category.id_comp _))))
  · intro r j
    have h := hr j
    rw [ht2, ← zpow_mul, ← hk j] at h
    exact h
end HodgeAtoms.Stack
