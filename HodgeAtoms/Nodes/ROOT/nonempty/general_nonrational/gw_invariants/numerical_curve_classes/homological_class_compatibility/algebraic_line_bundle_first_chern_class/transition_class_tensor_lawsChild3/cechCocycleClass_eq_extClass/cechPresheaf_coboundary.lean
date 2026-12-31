module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1
import Oka.Topology.Sheaves.Cohomology.CechDegreeOne
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1_public.cechIncl

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

section CechPresheafCoboundary

variable {Y : Type} [TopologicalSpace Y]
variable (F : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0})
variable {ι : Type} (U : ι → Opens Y)
variable (g : TopCat.Presheaf.CechCochain (X := TopCat.of Y) U F.obj 1)

variable (hg : ∀ i j k,
  F.obj.map ((homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left)).op) (cechPair g i j) +
    F.obj.map ((homOfLE (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
      le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op) (cechPair g j k) =
  F.obj.map ((homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
      le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op) (cechPair g i k))

variable (P : TopCat.Presheaf AddCommGrpCat (TopCat.of Y) := cechPresheaf F U g)

@[no_expose] noncomputable def hp_mem_lemma (F : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0})
    {ι : Type} (U : ι → Opens Y)
    (g : TopCat.Presheaf.CechCochain (X := TopCat.of Y) U F.obj 1)
    (hg : ∀ i j k,
      F.obj.map ((homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left)).op) (cechPair g i j) +
        F.obj.map ((homOfLE (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op) (cechPair g j k) =
      F.obj.map ((homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op) (cechPair g i k)) :
    ∀ k : ι, (1, fun j => cechPair g k j) ∈ (cechSections F U g (U k) : Set (ℤ × ∀ i, F.obj.obj (op ((U k) ⊓ U i)))) := by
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

noncomputable def sigmaOfG (F : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0})
    {ι : Type} (U : ι → Opens Y)
    (g : TopCat.Presheaf.CechCochain (X := TopCat.of Y) U F.obj 1)
    (hg : ∀ i j k,
      F.obj.map ((homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left)).op) (cechPair g i j) +
        F.obj.map ((homOfLE (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op) (cechPair g j k) =
      F.obj.map ((homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op) (cechPair g i k))
    (k : ι) : (cechPresheaf F U g).obj (op (U k)) :=
  ⟨(1, fun j => cechPair g k j), hp_mem_lemma F U g hg k⟩

set_option backward.isDefEq.respectTransparency false in
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild3.cechCocycleClass_eq_extClass.cechPresheaf_coboundary"]
theorem cechPresheaf_coboundary {Y : Type} [TopologicalSpace Y]
    (F : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0})
    {ι : Type} (U : ι → Opens Y)
    (g : TopCat.Presheaf.CechCochain (X := TopCat.of Y) U F.obj 1)
    (hg : ∀ i j k,
      F.obj.map ((homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left)).op) (cechPair g i j) +
        F.obj.map ((homOfLE (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op) (cechPair g j k) =
      F.obj.map ((homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op) (cechPair g i k)) :
    let P := cechPresheaf F U g
    let sigma : ∀ k : ι, P.obj (op (U k)) := fun k => ⟨(1, fun j => cechPair g k j), hp_mem_lemma F U g hg k⟩
    let hσ : ∀ σ : Fin 1 → ι, TopCat.Presheaf.cechOpen (X := TopCat.of Y) U σ = U (σ 0) := by
      intro σ
      unfold TopCat.Presheaf.cechOpen
      simp
    let u : TopCat.Presheaf.CechCochain (X := TopCat.of Y) U P 0 := fun σ => (hσ σ) ▸ sigma (σ 0)
    let lift : F.obj ⟶ F.obj ⋙ AddCommGrpCat.uliftFunctor :=
      { app := fun V => AddCommGrpCat.ofHom AddEquiv.ulift.symm.toAddMonoidHom
        naturality := by intro V W h; rfl }
    let L : F.obj ⟶ P := lift ≫ cechIncl F U g
    TopCat.Presheaf.cechD (X := TopCat.of Y) U P 0 u =
      TopCat.Presheaf.cechCochainMap (X := TopCat.of Y) U L 1 (-g) := by
  have hfst : ∀ {A B : Opens Y} (h : A = B)
      (p : (cechPresheaf F U g).obj (op B)), ((h ▸ p).1.1 = p.1.1) := by
    intro A B h p
    cases h
    rfl
  have hmap_fst : ∀ {V W : Opens Y} (h : W ≤ V)
      (p : (cechPresheaf F U g).obj (op V)),
      (((cechPresheaf F U g).map (homOfLE h).op p).1.1 = p.1.1) := by
    intro V W h p
    rfl
  have hincl_fst : ∀ {V : Opens Y} (t : ULift (F.obj.obj (op V))),
      (((cechIncl F U g).app (op V) t).1.1 = 0) := by
    intro V t
    rfl
  have hmap_snd : ∀ {V W : Opens Y} (h : W ≤ V)
      (p : (cechPresheaf F U g).obj (op V)) (x : ι),
      (((cechPresheaf F U g).map (homOfLE h).op p).1.2 x =
        (F.obj.map (homOfLE (inf_le_inf_right (U x) h)).op) (p.1.2 x)) := by
    intro V W h p x
    rfl
  have hsnd : ∀ {A B : Opens Y} (h : A = B)
      (p : (cechPresheaf F U g).obj (op B)) (W : Opens Y) (hW : W ≤ A) (x : ι),
      (F.obj.map (homOfLE (inf_le_inf_right (U x) hW)).op) (((h ▸ p).1.2 x) :
        F.obj.obj (op (A ⊓ U x))) =
      (F.obj.map (homOfLE (inf_le_inf_right (U x) (hW.trans (le_of_eq h)))).op)
        (p.1.2 x) := by
    intro A B h p W hW x
    cases h
    rfl
  have hincl_snd : ∀ {V : Opens Y} (t : ULift (F.obj.obj (op V))) (x : ι),
      (((cechIncl F U g).app (op V) t).1.2 x =
        (F.obj.map (homOfLE inf_le_left).op) (t.down)) := by
    intro V t x
    rfl
  have hmapmap : ∀ {A B C : Opens Y} (h1 : A ≤ B) (h2 : B ≤ C)
      (x : F.obj.obj (op C)),
      (F.obj.map (homOfLE h1).op) ((F.obj.map (homOfLE h2).op) x) =
        (F.obj.map (homOfLE (h1.trans h2)).op) x := by
    intro A B C h1 h2 x
    change (F.obj.map (homOfLE h2).op ≫ F.obj.map (homOfLE h1).op).hom x = _
    rw [← F.obj.map_comp]
    rfl
  have hcechOpen_singleton : ∀ s : Fin 1 → ι,
      TopCat.Presheaf.cechOpen (X := TopCat.of Y) U s = U (s 0) := by
    intro s
    have hs : s = fun _ : Fin 1 => s 0 := by
      funext j
      fin_cases j
      rfl
    rw [hs, TopCat.Presheaf.cechOpen_const (X := TopCat.of Y) U (s 0)]
  ext τ
  · rw [TopCat.Presheaf.cechD_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, one_zsmul, AddSubgroup.coe_add, AddSubgroup.coe_zsmul,
      Prod.fst_add, Prod.smul_fst, hmap_fst, hmap_fst, hfst, hfst]
    all_goals
      try rw [TopCat.Presheaf.cechCochainMap_comp]
      simp [hcechOpen_singleton, TopCat.Presheaf.cechCochainMap]
  · rename_i x
    obtain ⟨i, j, hτ⟩ : ∃ i j : ι, τ = ![i, j] := by
      refine ⟨τ 0, τ 1, ?_⟩
      funext k
      fin_cases k <;> rfl
    subst τ
    rw [TopCat.Presheaf.cechD_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, one_zsmul, AddSubgroup.coe_add, AddSubgroup.coe_zsmul,
      Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
    rw [hmap_snd, hmap_snd, hsnd, hsnd]
    all_goals
      try exact iInf_le _ 0
      try exact iInf_le _ 1
      try simp [hcechOpen_singleton]
    dsimp [Function.comp_apply, Fin.succAbove]
    rw [TopCat.Presheaf.cechCochainMap_comp]
    all_goals
      try exact iInf_le _ 0
      try exact iInf_le _ 1
    conv_rhs =>
      change -(ConcreteCategory.hom
        ((cechIncl F U g).app (op (TopCat.Presheaf.cechOpen U ![i, j])))
        (AddEquiv.ulift.symm (g ![i, j]))).val.2 x
    rw [hincl_snd]
    simp
    conv_rhs =>
      change -((ConcreteCategory.hom (F.obj.map (homOfLE inf_le_left).op)) (g ![i, j]))
    have h0 : TopCat.Presheaf.cechOpen (X := TopCat.of Y) U ![i, j] ≤ U i := by
      change (⨅ a : Fin 2, U (![i, j] a)) ≤ U i
      exact iInf_le _ 0
    have h1 : TopCat.Presheaf.cechOpen (X := TopCat.of Y) U ![i, j] ≤ U j := by
      change (⨅ a : Fin 2, U (![i, j] a)) ≤ U j
      exact iInf_le _ 1
    have hTW : (TopCat.Presheaf.cechOpen (X := TopCat.of Y) U ![i, j] ⊓ U x) ≤
        (U i ⊓ U j ⊓ U x) :=
      inf_le_inf_right (U x) (le_inf h0 h1)
    have h := congrArg (F.obj.map (homOfLE hTW).op |>.hom) (hg i j x)
    unfold cechPair at h
    simp only [hmapmap, map_add] at h
    simp only [hmapmap]
    simp only [← h]
    abel

end CechPresheafCoboundary

end HodgeAtoms
