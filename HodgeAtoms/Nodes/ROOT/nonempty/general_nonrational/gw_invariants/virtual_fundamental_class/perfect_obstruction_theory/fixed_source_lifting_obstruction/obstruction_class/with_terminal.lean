module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.pseudo_torsor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_presheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms.PseudoTorsor

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{w}] [HasGlobalSectionsFunctor J AddCommGrpCat.{w}]

/-- Extend the abelian coefficient presheaf to the category with a freely adjoined terminal
object by putting global sections at the new object. Extend the pseudo-torsor presheaf by
the empty set there, keeping the action and all restrictions on the original category.
The new category is equipped with the coarsest topology, to regard presheaves as sheaves. -/
@[blueprint "pseudo_torsor_with_terminal"]
def withTerminal (F : Sheaf J AddCommGrpCat.{w})
    (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F)) :
    let F' := HodgeAtoms.siteCechPresheaf.obj F
    let J' : GrothendieckTopology (WithTerminal C) := ⊥
    PseudoTorsor ((abelianSheafToGrpSheaf J').obj ⟨F', Presheaf.isSheaf_bot F'⟩) := by
  let F' : Sheaf (⊥ : GrothendieckTopology (WithTerminal C)) AddCommGrpCat.{w} :=
    ⟨HodgeAtoms.siteCechPresheaf.obj F, Presheaf.isSheaf_bot _⟩
  let G' := (abelianSheafToGrpSheaf ⊥).obj F'
  let G := (abelianSheafToGrpSheaf J).obj F
  let e (U : C) : G'.obj.obj (op (WithTerminal.of U)) ≃* G.obj.obj (op U) :=
    (abelianSheafToGrpSheafObjEquiv F' (op (WithTerminal.of U))).symm.trans
      (abelianSheafToGrpSheafObjEquiv F (op U))
  have equiv_apply (U : C) (a : Multiplicative (F.obj.obj (op U))) :
      e U (abelianSheafToGrpSheafObjEquiv F' (op (WithTerminal.of U)) a) =
        abelianSheafToGrpSheafObjEquiv F (op U) a := by
    exact congrArg (abelianSheafToGrpSheafObjEquiv F (op U))
      ((abelianSheafToGrpSheafObjEquiv F' (op (WithTerminal.of U))).symm_apply_apply a)
  have equiv_map {U V : C}
      (k : op (WithTerminal.of U) ⟶ op (WithTerminal.of V))
      (g : G'.obj.obj (op (WithTerminal.of U))) :
      e V (G'.obj.map k g) = G.obj.map (WithTerminal.down k.unop).op (e U g) := by
    obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv F' _).surjective g
    let r := (WithTerminal.down k.unop).op
    have h₁ := abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv F' k a
    have h₂ := abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv F r a
    have h₃ := congrArg (fun x => G.obj.map r x) (equiv_apply U a)
    exact (congrArg (e V) h₁).trans
      ((equiv_apply V _).trans (h₂.symm.trans h₃.symm))
  change PseudoTorsor G'
  let L := (WithTerminal.opEquiv C).functor ⋙
    WithInitial.lift (Z := PEmpty.{w + 1}) P.sheaf.obj
      (fun _ => ↾fun x => x.elim) (fun _ _ _ =>
        ConcreteCategory.hom_ext _ _ fun x => x.elim)
  refine
    { sheaf := ⟨L, Presheaf.isSheaf_bot _⟩
      mulAction := ?_
      map_smul := ?_
      bijective_action := ?_ }
  · rintro ⟨U | _⟩
    · exact MulAction.compHom (P.sheaf.obj.obj (op U)) (e U).toMonoidHom
    · exact
        { smul := fun _ p => p.elim
          one_smul := fun p => p.elim
          mul_smul := fun _ _ p => p.elim }
  · rintro ⟨U | _⟩ ⟨V | _⟩ k g p
    · let r := (WithTerminal.down k.unop).op
      -- Restriction compatibility is exposed by the bundled torsor condition.
      have h := P.map_smul (op U) (op V) r (e U g) p
      rw [← equiv_map k g] at h
      exact h
    · exact PEmpty.elim k.unop
    · exact p.elim
    · exact p.elim
  · rintro ⟨U | _⟩
    · exact (P.bijective_action (op U)).comp
        ((e U).toEquiv.prodCongr (Equiv.refl _)).bijective
    · exact ⟨fun x => x.2.elim, fun x => x.1.elim⟩

end HodgeAtoms.PseudoTorsor
