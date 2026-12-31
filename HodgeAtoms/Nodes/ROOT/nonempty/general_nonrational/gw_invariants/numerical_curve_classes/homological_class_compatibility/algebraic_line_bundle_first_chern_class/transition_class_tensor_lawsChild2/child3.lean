module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1_public.cechCocycleExtension

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

/-- In an arbitrary common universe `u`, for a cover `U` of `Y` and a Čech 1-cocycle
`g_ij ∈ F(U_i ∩ U_j)` on `Y`, the extension short complex
`cechCocycleExtension F U g` is exact: the kernel of the degree map is the image of `F`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild2.child3"]
theorem cechCocycleExtension_exact {Y : Type u} [TopologicalSpace Y]
    (F : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{u})
    {ι : Type u} (U : ι → Opens Y) (_hU : ∀ x : Y, ∃ i, x ∈ U i)
    (g : TopCat.Presheaf.CechCochain (X := TopCat.of Y) U F.obj 1)
    (_hg : ∀ i j k,
      F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left)).op (cechPair g i j) +
        F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair g j k) =
      F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair g i k)) :
    (cechCocycleExtension F U g).Exact := by
  let J := Opens.grothendieckTopology (TopCat.of Y)
  let P := cechPresheaf F U g
  let α := cechIncl F U g
  let β := cechDegree F U g
  let lift : F.obj ⟶ F.obj ⋙ AddCommGrpCat.uliftFunctor.{u, u} :=
    { app := fun _ => AddCommGrpCat.ofHom AddEquiv.ulift.symm.toAddMonoidHom
      naturality := by intro _ _ _; rfl }
  let S : ShortComplex ((Opens Y)ᵒᵖ ⥤ AddCommGrpCat.{u}) :=
    ShortComplex.mk (lift ≫ α) β (by ext V t; rfl)
  -- Step 1: Exactness of the presheaf short complex S at every open V
  have hS_eval : ∀ V : (Opens Y)ᵒᵖ,
      (S.map ((evaluation (Opens Y)ᵒᵖ AddCommGrpCat.{u}).obj V)).Exact := by
    intro V
    rw [ShortComplex.ab_exact_iff]
    intro p hp
    have hn : p.1.1 = 0 := congrArg ULift.down hp
    let W : Opens Y := V.unop
    let s : ∀ i, F.obj.obj (op (W ⊓ U i)) := fun i => p.1.2 i
    have hcomp : TopCat.Presheaf.IsCompatible F.obj (fun i => W ⊓ U i) s := by
      intro i j
      have hsec := p.2 i j
      rw [hn, zero_smul, add_zero] at hsec
      have hle : (W ⊓ U i) ⊓ (W ⊓ U j) ≤ W ⊓ U i ⊓ U j :=
        le_inf inf_le_left (inf_le_right.trans inf_le_right)
      have h := congrArg (F.obj.map (homOfLE hle).op) hsec
      change (F.obj.map (homOfLE _).op ≫ F.obj.map (homOfLE hle).op) (s i) =
        (F.obj.map (homOfLE _).op ≫ F.obj.map (homOfLE hle).op) (s j) at h
      rw [← F.obj.map_comp, ← F.obj.map_comp] at h
      exact h
    have hcover : W ≤ iSup (fun i => W ⊓ U i) := by
      intro x hx
      rw [Opens.mem_iSup]
      obtain ⟨i, hi⟩ := _hU x
      exact ⟨i, hx, hi⟩
    obtain ⟨t, ht, _⟩ := TopCat.Sheaf.existsUnique_gluing' (F := F)
      (U := fun i => W ⊓ U i) W (fun i => homOfLE inf_le_left) hcover s hcomp
    refine ⟨t, Subtype.ext (Prod.ext hn.symm (funext fun i => ht i))⟩
  -- Step 2: Exactness of S in the presheaf category
  have hS : S.Exact := by
    have hJF : JointlyFaithful (fun V : (Opens Y)ᵒᵖ =>
        (evaluation (Opens Y)ᵒᵖ AddCommGrpCat.{u}).obj V) :=
      ⟨fun h => NatTrans.ext (funext h)⟩
    exact (hJF.jointlyReflectsIsomorphisms.exact_iff S).2 hS_eval
  -- Step 3: Exactness of S.map (presheafToSheaf J AddCommGrpCat.{u})
  have hSh : (S.map (presheafToSheaf J AddCommGrpCat.{u})).Exact := by
    exact hS.map (presheafToSheaf J AddCommGrpCat.{u})
  -- Step 4: Isomorphism between S.map (presheafToSheaf ...) and cechCocycleExtension F U g
  let e : S.map (presheafToSheaf J AddCommGrpCat.{u}) ≅ cechCocycleExtension F U g :=
    ShortComplex.isoMk
      (@asIso _ _ _ _ ((sheafificationAdjunction J AddCommGrpCat.{u}).counit.app F)
        (isIso_sheafificationAdjunction_counit F))
      (Iso.refl _)
      (Iso.refl _)
      (by
        apply Sheaf.hom_ext
        have : IsIso (toSheafify J F.obj) := isIso_toSheafify J F.property
        rw [← cancel_epi (toSheafify J F.obj)]
        change toSheafify J F.obj ≫ (((sheafificationAdjunction J AddCommGrpCat.{u}).counit.app F).hom ≫
            (lift ≫ α ≫ toSheafify J P)) =
          toSheafify J F.obj ≫ (sheafifyMap J (lift ≫ α) ≫ 𝟙 _)
        rw [Category.comp_id, ← Category.assoc, sheafificationAdjunction_counit_app_val,
          toSheafify_sheafifyLift, Category.id_comp, ← Category.assoc, toSheafify_naturality]
        rfl)
      (by
        apply Sheaf.hom_ext
        change 𝟙 _ ≫ sheafifyMap J β = sheafifyMap J β ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id])
  exact ShortComplex.exact_of_iso e hSh

end HodgeAtoms
