module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1_public.cechCocycleExtension

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

/-- In an arbitrary common universe `u`, for a cover `U` of `Y` and a Čech 1-cocycle
`g_ij ∈ F(U_i ∩ U_j)` on `Y`, the sequence map `F → E_g` is a monomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild2.child1"]
theorem cechCocycleExtension_mono_f {Y : Type u} [TopologicalSpace Y]
    (F : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{u})
    {ι : Type u} (U : ι → Opens Y) (_hU : ∀ x : Y, ∃ i, x ∈ U i)
    (g : TopCat.Presheaf.CechCochain (X := TopCat.of Y) U F.obj 1)
    (_hg : ∀ i j k,
      F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left)).op (cechPair g i j) +
        F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair g j k) =
      F.obj.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair g i k)) :
    Mono (cechCocycleExtension F U g).f := by
  let J := Opens.grothendieckTopology (TopCat.of Y)
  let P := cechPresheaf F U g
  let lift : F.obj ⟶ F.obj ⋙ AddCommGrpCat.uliftFunctor.{u, u} :=
    { app := fun V => AddCommGrpCat.ofHom AddEquiv.ulift.symm.toAddMonoidHom
      naturality := by intro V W h; rfl }
  let φ : F.obj ⟶ P := lift ≫ cechIncl F U g
  have hφ : Mono φ := by
    have happ : ∀ V, Mono (φ.app V) := by
      intro V
      rw [AddCommGrpCat.mono_iff_injective]
      intro a b hab
      have hres : ∀ i, F.obj.map (homOfLE (inf_le_left : V.unop ⊓ U i ≤ V.unop)).op a =
          F.obj.map (homOfLE (inf_le_left : V.unop ⊓ U i ≤ V.unop)).op b := fun i =>
        congrArg (fun p : cechSections F U g V.unop => p.1.2 i) hab
      refine TopCat.Sheaf.eq_of_locally_eq' (F := F) (fun i => V.unop ⊓ U i) V.unop
        (fun i => homOfLE inf_le_left) ?_ a b hres
      intro x hx
      obtain ⟨i, hi⟩ := _hU x
      exact Opens.mem_iSup.2 ⟨i, ⟨hx, hi⟩⟩
    exact NatTrans.mono_of_mono_app _
  have hval : Mono (lift ≫ cechIncl F U g ≫ toSheafify J P) := by
    rw [← Category.assoc]
    change Mono (φ ≫ toSheafify J P)
    rw [toSheafify_naturality]
    have : IsIso (toSheafify J F.obj) := isIso_toSheafify J F.property
    have h1 : Mono ((presheafToSheaf J AddCommGrpCat.{u}).map φ) := Functor.map_mono _ _
    have h2 : Mono ((sheafToPresheaf J AddCommGrpCat.{u}).map
        ((presheafToSheaf J AddCommGrpCat.{u}).map φ)) := Functor.map_mono _ _
    have : Mono (sheafifyMap J φ) := h2
    exact mono_comp _ _
  have hf : Mono (cechCocycleExtension F U g).f.hom := hval
  apply Sheaf.Hom.mono_of_presheaf_mono

end HodgeAtoms
