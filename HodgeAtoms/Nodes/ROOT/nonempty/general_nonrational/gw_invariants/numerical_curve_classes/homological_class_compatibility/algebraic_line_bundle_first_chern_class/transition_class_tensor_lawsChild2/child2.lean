module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1_public.cechCocycleExtension

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

/-- For an arbitrary universe `u`, let `Y`, the cover index `ι`, and the coefficient groups of
`F` all lie in `u`. For a cover `U` of `Y` and a Čech 1-cocycle `g_ij ∈ F(U_i ∩ U_j)` on `Y`,
the sequence map `E_g → ℤ_Y` is an epimorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild2.child2"]
theorem cechCocycleExtension_epi_g {Y : Type u} [TopologicalSpace Y]
    (F : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{u})
    {ι : Type u} (U : ι → Opens Y) (_hU : ∀ x : Y, ∃ i, x ∈ U i)
    (g : TopCat.Presheaf.CechCochain (X := TopCat.of Y) U F.obj 1)
    (_hg : ∀ i j k,
      F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left)).op (cechPair g i j) +
        F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair g j k) =
      F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair g i k)) :
    Epi (cechCocycleExtension F U g).g := by
  constructor
  intro Z u v huv
  let J := Opens.grothendieckTopology (TopCat.of Y)
  let P := cechPresheaf F U g
  let Q := (Functor.const (Opens Y)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))
  let β : P ⟶ Q := cechDegree F U g
  let u' : sheafify J Q ⟶ Z.obj := u.hom
  let v' : sheafify J Q ⟶ Z.obj := v.hom
  have hβ : β ≫ (toSheafify J Q ≫ u') = β ≫ (toSheafify J Q ≫ v') := by
    rw [← Category.assoc, ← Category.assoc, toSheafify_naturality J β]
    rw [Category.assoc, Category.assoc]
    have hval : sheafifyMap J β ≫ u' = sheafifyMap J β ≫ v' :=
      congrArg (fun f => f.hom) huv
    exact congrArg (fun f => toSheafify J P ≫ f) hval
  have hQ : toSheafify J Q ≫ u' = toSheafify J Q ≫ v' := by
    apply NatTrans.ext
    funext V
    apply AddCommGrpCat.ext
    intro n
    let W : ι → Opens Y := fun k => V.unop ⊓ U k
    let iWV : ∀ k : ι, W k ⟶ V.unop := fun k => homOfLE inf_le_left
    have hcover : V.unop ≤ iSup W := by
      intro x hx
      obtain ⟨k, hk⟩ := _hU x
      exact Opens.mem_iSup.mpr ⟨k, hx, hk⟩
    refine TopCat.Sheaf.eq_of_locally_eq' (F := (Z : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of Y)))
      (U := W) V.unop iWV hcover _ _ (fun k => ?_)
    change (Z.obj.map (iWV k).op) (((toSheafify J Q ≫ u').app V) n) =
      (Z.obj.map (iWV k).op) (((toSheafify J Q ≫ v').app V) n)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
    change (((toSheafify J Q ≫ u').app V) ≫ Z.obj.map (iWV k).op) n =
      (((toSheafify J Q ≫ v').app V) ≫ Z.obj.map (iWV k).op) n
    rw [← (toSheafify J Q ≫ u').naturality (iWV k).op,
      ← (toSheafify J Q ≫ v').naturality (iWV k).op]
    have res_res : ∀ {A B C : Opens Y} (h₁ : A ≤ B) (h₂ : B ≤ C) (x : F.obj.obj (op C)),
        F.obj.map (homOfLE h₁).op (F.obj.map (homOfLE h₂).op x) =
        F.obj.map (homOfLE (h₁.trans h₂)).op x := by
      intro A B C h₁ h₂ x
      rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp]
      rfl
    let σk : cechSections F U g (W k) :=
      ⟨(1, fun i =>
          F.obj.map (homOfLE (show W k ⊓ U i ≤ U k ⊓ U i from
            inf_le_inf_right (U i) inf_le_right)).op (cechPair g k i)), by
        intro i j
        have htriple : W k ⊓ U i ⊓ U j ≤ U k ⊓ U i ⊓ U j :=
          inf_le_inf_right (U j) (inf_le_inf_right (U i) inf_le_right)
        have hcoc := congrArg (fun x => F.obj.map (homOfLE htriple).op x) (_hg k i j)
        rw [map_add] at hcoc
        dsimp only
        rw [one_zsmul]
        change F.obj.map (homOfLE _).op (F.obj.map (homOfLE _).op (cechPair g k i)) +
          F.obj.map (homOfLE _).op (g ![i, j]) =
          F.obj.map (homOfLE _).op (F.obj.map (homOfLE _).op (cechPair g k j))
        unfold cechPair at hcoc ⊢
        simp only [res_res] at hcoc ⊢
        exact hcoc⟩
    let s : P.obj (op (W k)) := n.down • σk
    have hs : β.app (op (W k)) s = Q.map (iWV k).op n := by
      change ULift.up (n.down • (1 : ℤ)) = n
      rw [smul_eq_mul, mul_one]
      rfl
    change ((toSheafify J Q ≫ u').app (op (W k))) (Q.map (iWV k).op n) =
      ((toSheafify J Q ≫ v').app (op (W k))) (Q.map (iWV k).op n)
    rw [← hs]
    exact ConcreteCategory.congr_hom (congrArg (fun η => η.app (op (W k))) hβ) s
  apply Sheaf.hom_ext
  have hu : u' = sheafifyLift J (toSheafify J Q ≫ u') Z.property :=
    sheafifyLift_unique J (toSheafify J Q ≫ u') Z.property u' rfl
  have hv : v' = sheafifyLift J (toSheafify J Q ≫ u') Z.property :=
    sheafifyLift_unique J (toSheafify J Q ≫ u') Z.property v' hQ.symm
  exact hu.trans hv.symm

end HodgeAtoms
