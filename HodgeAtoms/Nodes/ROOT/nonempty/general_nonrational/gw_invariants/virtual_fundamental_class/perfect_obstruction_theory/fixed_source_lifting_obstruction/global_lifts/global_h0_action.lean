module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.pseudo_torsor
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH.Basic
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Sites.GlobalSections
import Mathlib.Algebra.Group.Action.TransferInstance

public section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.PseudoTorsor

universe w' w v u z

/-- A nonempty set identified with the sections of an abelian pseudo-torsor carries
the degree-zero cohomology action obtained by acting on each restriction. -/
@[blueprint "pseudo_torsor_global_h0_action"]
theorem exists_globalH0Torsor
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{w}] [HasGlobalSectionsFunctor J AddCommGrpCat.{w}]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
    {F : Sheaf J AddCommGrpCat.{w}} (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F))
    {A : Type z} (e : A ≃ P.sheaf.obj.sections) (base : A) :
    ∃ torsor : AddTorsor (Sheaf.H F 0) A, letI := torsor
      ∀ (a : A) (D : Sheaf.H F 0) (V : Cᵒᵖ),
        let s := AddCommGrpCat.uliftZMultiplesAddEquiv _
          ((constantSheafΓAdj J AddCommGrpCat.{w}).homEquiv _ F (Abelian.Ext.addEquiv₀ D))
        (e (D +ᵥ a)).val V =
          abelianSheafToGrpSheafObjEquiv F V (.ofAdd (F.ΓRes V s)) • (e a).val V := by
  classical
  let G := (abelianSheafToGrpSheaf J).obj F
  let origin := e base
  let T : Sheaf.Torsor G :=
    { sheaf := P.sheaf
      mulAction := P.mulAction
      map_smul := fun {U V} f => P.map_smul U V f
      bijective := P.bijective_action
      coversTop := fun W => by
        apply J.superset_covering _ (J.top_mem W)
        intro Z f _
        exact ⟨⟨Z, ⟨origin.val (op Z)⟩⟩, ⟨𝟙 Z⟩⟩ }
  let φ : G.obj ⋙ forget GrpCat ≅ P.sheaf.obj :=
    T.isoOfSection (𝟭 C) (fun V => origin.val (op V)) (fun {_ _} f => origin.property f.op)
  let orbit : (G.obj ⋙ forget GrpCat).sections ≃ P.sheaf.obj.sections :=
    ((Functor.sectionsFunctor _).mapIso φ).toEquiv
  let coeff := Sheaf.H.zeroMulEquivSections F
  let coord : Sheaf.H F 0 ≃ A :=
    ((Multiplicative.ofAdd.trans coeff.toEquiv).trans orbit).trans e.symm
  have evaluate (D : Sheaf.H F 0) (V : Cᵒᵖ) :
      (e (coord D)).val V =
        (show ((abelianSheafToGrpSheaf J).obj F).obj.obj V from (coeff (.ofAdd D)).val V) •
          origin.val V := by
    exact (congrArg (fun s : P.sheaf.obj.sections => s.val V)
      (e.apply_symm_apply (orbit (coeff (.ofAdd D))))).trans
        (T.isoOfSection_hom_app_apply (𝟭 C) (fun W => origin.val (op W))
          (fun {_ _} f => origin.property f.op) V ((coeff (.ofAdd D)).val V))
  have restriction (D : Sheaf.H F 0) (V : Cᵒᵖ) :
      (coeff (.ofAdd D)).val V = abelianSheafToGrpSheafObjEquiv F V (.ofAdd
        (F.ΓRes V (AddCommGrpCat.uliftZMultiplesAddEquiv _
          ((constantSheafΓAdj J AddCommGrpCat.{w}).homEquiv _ F (Abelian.Ext.addEquiv₀ D))))) := by
    let ψ := (sheafificationAdjunction J AddCommGrpCat.{w}).homEquiv _ F (Abelian.Ext.addEquiv₀ D)
    let k := (constantSheafΓAdj J AddCommGrpCat.{w}).homEquiv _ F (Abelian.Ext.addEquiv₀ D)
    have adj : Sheaf.ΓHomEquiv ψ = k := by simp [Sheaf.ΓHomEquiv, ψ, k]
    have ev : k ≫ F.ΓRes V = ψ.app V :=
      (congrArg (fun h => h ≫ F.ΓRes V) adj.symm).trans
        (F.isLimitConeΓ.fac (Cone.mk _ ψ) V)
    rw [Sheaf.H.zeroMulEquivSections_apply_coe]
    change abelianSheafToGrpSheafObjEquiv F V (.ofAdd (ψ.app V ⟨1⟩)) = _
    rw [← ev]
    rfl
  let torsor : AddTorsor (Sheaf.H F 0) A :=
    { toAddAction := coord.symm.addAction (Sheaf.H F 0)
      vsub := fun a b => coord.symm a - coord.symm b
      nonempty := ⟨base⟩
      vsub_vadd' := fun a b => by
        change coord ((coord.symm a - coord.symm b) + coord.symm b) = a
        simp
      vadd_vsub' := fun d a => by
        change coord.symm (coord (d + coord.symm a)) - coord.symm a = d
        simp }
  refine ⟨torsor, ?_⟩
  intro a D V
  change (e (coord (D + coord.symm a))).val V = _
  have add (E : Sheaf.H F 0) : (coeff (.ofAdd (D + E))).val V =
      (coeff (.ofAdd D)).val V * (coeff (.ofAdd E)).val V := by
    change (coeff (.ofAdd D * .ofAdd E)).val V = _
    rw [map_mul, GrpCat.sections_mul_val]
  rw [evaluate, add, mul_smul, ← evaluate, coord.apply_symm_apply, restriction]

end HodgeAtoms.PseudoTorsor
