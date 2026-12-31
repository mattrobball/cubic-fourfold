module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild3.cechCocycleClass_eq_extClass.cechAugment
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild3_public.cechD_neg_eq_zero_of_pairs

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

/-- Under Oka's Čech differential, the degree-one local sections of the extension
of a cocycle `g` have coboundary `-g`. The class of `-g` is the Yoneda class of the
extension. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild3.cechCocycleClass_eq_extClass"]
theorem cechCocycleClass_eq_extClass {Y : Type} [TopologicalSpace Y]
    (F : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0})
    {ι : Type} (U : ι → Opens Y) (hU : ∀ x : Y, ∃ i, x ∈ U i)
    (g : TopCat.Presheaf.CechCochain (X := TopCat.of Y) U F.obj 1)
    (hg : ∀ i j k,
      F.obj.map ((homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left)).op) (cechPair g i j) +
        F.obj.map ((homOfLE (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op) (cechPair g j k) =
      F.obj.map ((homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op) (cechPair g i k)) :
    TopCat.Sheaf.cechToH (X := TopCat.of Y) (U := U) (top_unique fun x _ => Opens.mem_iSup.mpr (hU x)) F (-g)
        (cechD_neg_eq_zero_of_pairs (Y := TopCat.of Y) U _ g hg) =
      (cechCocycleExtension_shortExact F U hU g hg).extClass := by
  have hS : (cechCocycleExtension F U g).ShortExact :=
    cechCocycleExtension_shortExact F U hU g hg
  let J := Opens.grothendieckTopology (TopCat.of Y)
  let P := cechPresheaf F U g
  have hp_mem : ∀ k : ι,
      (1, fun j => cechPair g k j) ∈ (cechSections F U g (U k) : Set (ℤ × ∀ i, F.obj.obj (op ((U k) ⊓ U i)))) := by
    intro k i j
    have h := hg k i j
    have h1 : (U k ⊓ U i ⊓ U j : Opens Y) ≤ U i ⊓ U j :=
      le_inf (inf_le_left.trans inf_le_right) inf_le_right
    have h2 : (U i ⊓ U j : Opens Y) ≤ TopCat.Presheaf.cechOpen (X := TopCat.of Y) U ![i, j] := by
      apply le_iInf
      intro a
      fin_cases a
      · simp [inf_le_left]
      · simp [inf_le_right]
    have h3 : (U k ⊓ U i ⊓ U j : Opens Y) ≤ TopCat.Presheaf.cechOpen (X := TopCat.of Y) U ![i, j] := h1.trans h2
    have e : (F.obj.map ((homOfLE h3).op)) (g ![i, j]) =
        (F.obj.map ((homOfLE h1).op)) (cechPair g i j) := by
      unfold cechPair
      exact (TopCat.Presheaf.map_homOfLE_map_homOfLE F.obj h1 h2 (g ![i, j])).symm
    simp only [one_smul, e] at *
    exact h
  let sigma : ∀ k : ι, P.obj (op (U k)) :=
    fun k => ⟨(1, fun j => cechPair g k j), hp_mem k⟩
  have hσ : ∀ σ : Fin 1 → ι, TopCat.Presheaf.cechOpen (X := TopCat.of Y) U σ = U (σ 0) := by
    intro σ
    unfold TopCat.Presheaf.cechOpen
    simp
  let u : TopCat.Presheaf.CechCochain (X := TopCat.of Y) U P 0 :=
    fun σ => (hσ σ) ▸ sigma (σ 0)
  let t : TopCat.Presheaf.CechCochain (X := TopCat.of Y) U (cechCocycleExtension F U g).X₂.obj 0 :=
    TopCat.Presheaf.cechCochainMap (X := TopCat.of Y) U (toSheafify J P) 0 u
  let s : (cechCocycleExtension F U g).X₃.obj.obj (op (⊤ : Opens (TopCat.of Y))) :=
    (constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat Limits.isTerminalTop).unit.app (AddCommGrpCat.of (ULift.{0} ℤ)) (ULift.up (1 : ℤ))
  -- lift and its composition
  let lift : F.obj ⟶ F.obj ⋙ AddCommGrpCat.uliftFunctor :=
    { app := fun V => AddCommGrpCat.ofHom AddEquiv.ulift.symm.toAddMonoidHom
      naturality := by intro V W h; rfl }
  let L : F.obj ⟶ P := lift ≫ cechIncl F U g
  -- presheaf coboundary of u is L(-g) via child lemma
  have hP : TopCat.Presheaf.cechD (X := TopCat.of Y) U P 0 u =
      TopCat.Presheaf.cechCochainMap (X := TopCat.of Y) U L 1 (-g) :=
    cechPresheaf_coboundary F U g hg
  have hLift : TopCat.Sheaf.IsCechLift (X := TopCat.of Y) (U := U) (cechCocycleExtension F U g)
      (-g) t s := by
    constructor
    · have hSf : (cechCocycleExtension F U g).f.hom = L ≫ toSheafify J P := rfl
      have h1 : TopCat.Presheaf.cechD (X := TopCat.of Y) U (sheafify J P) 0 (TopCat.Presheaf.cechCochainMap (X := TopCat.of Y) U (toSheafify J P) 0 u) = TopCat.Presheaf.cechCochainMap (X := TopCat.of Y) U (toSheafify J P) 1 (TopCat.Presheaf.cechD (X := TopCat.of Y) U P 0 u) :=
        TopCat.Presheaf.cechD_cechCochainMap (X := TopCat.of Y) (toSheafify J P) 0 u
      have h2 : TopCat.Presheaf.cechCochainMap (X := TopCat.of Y) U (cechCocycleExtension F U g).f.hom 1 (-g) = TopCat.Presheaf.cechCochainMap (X := TopCat.of Y) U (toSheafify J P) 1 (TopCat.Presheaf.cechCochainMap (X := TopCat.of Y) U L 1 (-g)) := by
        rw [hSf]
        exact (TopCat.Presheaf.cechCochainMap_comp (X := TopCat.of Y) U L (toSheafify J P) 1 (-g)).symm
      have hEq : TopCat.Presheaf.cechD (X := TopCat.of Y) U (sheafify J P) 0 (TopCat.Presheaf.cechCochainMap (X := TopCat.of Y) U (toSheafify J P) 0 u) = TopCat.Presheaf.cechCochainMap (X := TopCat.of Y) U (cechCocycleExtension F U g).f.hom 1 (-g) := by
        rw [h1, hP, h2]
      change TopCat.Presheaf.cechD (X := TopCat.of Y) U (cechCocycleExtension F U g).X₂.obj 0 t = TopCat.Presheaf.cechCochainMap (X := TopCat.of Y) U (cechCocycleExtension F U g).f.hom 1 (-g)
      exact hEq
    · exact cechAugment F U g hg
  have hCech : TopCat.Sheaf.cechToH (X := TopCat.of Y) (U := U)
      (top_unique fun x _ => Opens.mem_iSup.mpr (hU x)) F (-g)
        (cechD_neg_eq_zero_of_pairs (Y := TopCat.of Y) U _ g hg) =
      TopCat.Sheaf.H.δSections hS s :=
    TopCat.Sheaf.cechToH_eq (X := TopCat.of Y) (U := U)
      (top_unique fun x _ => Opens.mem_iSup.mpr (hU x)) hS
      (cechD_neg_eq_zero_of_pairs (Y := TopCat.of Y) U _ g hg) hLift
  have hExt : TopCat.Sheaf.H.δSections hS s =
      (cechCocycleExtension_shortExact F U hU g hg).extClass := by
    have hX3 : (cechCocycleExtension F U g).X₃ = TopCat.Sheaf.constZ (TopCat.of Y) := rfl
    have haddC : CategoryTheory.Abelian.Ext.addEquiv₀ (CategoryTheory.Abelian.Ext.mk₀ (𝟙 (TopCat.Sheaf.constZ (TopCat.of Y)))) = 𝟙 _ := by
      change CategoryTheory.Abelian.Ext.homEquiv₀ (CategoryTheory.Abelian.Ext.mk₀ (𝟙 (TopCat.Sheaf.constZ (TopCat.of Y)))) = 𝟙 _
      unfold CategoryTheory.Abelian.Ext.homEquiv₀
      simp
    have hadd : CategoryTheory.Abelian.Ext.addEquiv₀ (CategoryTheory.Abelian.Ext.mk₀ (𝟙 (cechCocycleExtension F U g).X₃)) = 𝟙 _ := by
      change CategoryTheory.Abelian.Ext.addEquiv₀ (CategoryTheory.Abelian.Ext.mk₀ (𝟙 (TopCat.Sheaf.constZ (TopCat.of Y)))) = 𝟙 _
      exact haddC
    have h_eqC : TopCat.Sheaf.H.equiv₀ (TopCat.Sheaf.constZ (TopCat.of Y)) (CategoryTheory.Abelian.Ext.mk₀ (𝟙 (TopCat.Sheaf.constZ (TopCat.of Y)))) = s := by
      have h_hom : (constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat Limits.isTerminalTop).homEquiv _ _ (𝟙 (TopCat.Sheaf.constZ (TopCat.of Y))) = (constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat Limits.isTerminalTop).unit.app _ :=
        CategoryTheory.Adjunction.homEquiv_id (constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat Limits.isTerminalTop) (AddCommGrpCat.of (ULift.{0} ℤ))
      have h_homAdd : (constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat Limits.isTerminalTop).homAddEquiv _ _ (𝟙 (TopCat.Sheaf.constZ (TopCat.of Y))) = (constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat Limits.isTerminalTop).unit.app _ := by
        change (constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat Limits.isTerminalTop).homEquiv _ _ (𝟙 (TopCat.Sheaf.constZ (TopCat.of Y))) = _
        exact CategoryTheory.Adjunction.homEquiv_id (constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat Limits.isTerminalTop) (AddCommGrpCat.of (ULift.{0} ℤ))
      unfold TopCat.Sheaf.H.equiv₀ CategoryTheory.Sheaf.H.equiv₀
      simp only [AddEquiv.trans_apply]
      rw [haddC]
      simp only [h_homAdd]
      simp only [AddCommGrpCat.uliftZMultiplesAddEquiv]
      simp
      rfl
    have h_eq : TopCat.Sheaf.H.equiv₀ (cechCocycleExtension F U g).X₃ (CategoryTheory.Abelian.Ext.mk₀ (𝟙 (cechCocycleExtension F U g).X₃)) = s := by
      change TopCat.Sheaf.H.equiv₀ (TopCat.Sheaf.constZ (TopCat.of Y)) (CategoryTheory.Abelian.Ext.mk₀ (𝟙 (TopCat.Sheaf.constZ (TopCat.of Y)))) = s
      exact h_eqC
    have h_symm : (TopCat.Sheaf.H.equiv₀ (cechCocycleExtension F U g).X₃).symm s = CategoryTheory.Abelian.Ext.mk₀ (𝟙 (cechCocycleExtension F U g).X₃) := by
      rw [← h_eq]
      exact AddEquiv.symm_apply_apply _ _
    have h1 : TopCat.Sheaf.H.δSections hS s = TopCat.Sheaf.H.δ hS 0 1 rfl ((TopCat.Sheaf.H.equiv₀ (cechCocycleExtension F U g).X₃).symm s) := rfl
    have h2 : TopCat.Sheaf.H.δ hS 0 1 rfl ((TopCat.Sheaf.H.equiv₀ (cechCocycleExtension F U g).X₃).symm s) = (CategoryTheory.Abelian.Ext.mk₀ (𝟙 (cechCocycleExtension F U g).X₃)).comp (cechCocycleExtension_shortExact F U hU g hg).extClass rfl := by
      rw [h_symm]
      rfl
    have h3 : (CategoryTheory.Abelian.Ext.mk₀ (𝟙 (cechCocycleExtension F U g).X₃)).comp (cechCocycleExtension_shortExact F U hU g hg).extClass rfl = (cechCocycleExtension_shortExact F U hU g hg).extClass := by
      simp
    rw [h1, h2, h3]
  rw [hCech, hExt]

end HodgeAtoms
