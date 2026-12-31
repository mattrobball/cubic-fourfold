module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_scheme
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualizedSquare

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section TautologicalCompatibility

/-- The right-hand side of the core compatibility equation, after composing with
`evalIso`: the definition of `iE'` simplified by evalIso naturality. -/
private theorem schemeTautInclCompat_hRHS {T S' : Scheme.{u}} {E E' : FiniteLocallyFreeSheaf T}
    {θ : E' ⟶ E} {π' : S' ⟶ T} {O1D' : FiniteLocallyFreeSheaf S'} {LD' : FiniteLocallyFreeSheaf S'}
    {h2 : LD' = O1D'.dual} {qE' : (FiniteLocallyFreeSheaf.pullback π').obj E'.dual ⟶ O1D'}
    {iE' : LD' ⟶ (FiniteLocallyFreeSheaf.pullback π').obj E'}
    (hiE'def : iE' = (eqToIso h2).hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map qE'.op ≫
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso π' E').op).symm.hom ≫
      (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π').obj E')).inv) :
    (iE' ≫ (FiniteLocallyFreeSheaf.pullback π').map θ) ≫
        (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π').obj E)).hom =
      (eqToIso h2).hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map qE'.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv.op) ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback π').map θ).op).op := by
  rw [hiE'def, Category.assoc,
    FiniteLocallyFreeSheaf.evalIso_naturality ((FiniteLocallyFreeSheaf.pullback π').map θ)]
  conv_lhs => erw [Category.assoc, Category.assoc, Category.assoc]
  erw [Iso.inv_hom_id_assoc]
  simp only [Iso.symm_hom, Functor.mapIso_inv, Iso.op_inv]
  rfl

/-- Pulling back `evalIso` along `f` and composing with its inverse gives the
pullback-dual comparison conjugated by the dual of the inverse comparison. -/
private theorem pullback_evalIso_inv_comp {T S S' : Scheme.{u}} (f : S' ⟶ S) (π : S ⟶ T)
    (E : FiniteLocallyFreeSheaf T) :
    (FiniteLocallyFreeSheaf.pullback f).map
          (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv ≫
        (FiniteLocallyFreeSheaf.evalIso
          ((FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E))).hom =
      (FiniteLocallyFreeSheaf.pullbackDualIso f
          ((FiniteLocallyFreeSheaf.pullback π).obj E).dual).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (FiniteLocallyFreeSheaf.pullbackDualIso f
            ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv.op := by
  have hpe : (FiniteLocallyFreeSheaf.pullback f).map
        (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π).obj E)).hom ≫
      (FiniteLocallyFreeSheaf.pullbackDualIso f
        ((FiniteLocallyFreeSheaf.pullback π).obj E).dual).hom =
    (FiniteLocallyFreeSheaf.evalIso
      ((FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E))).hom ≫
      FiniteLocallyFreeSheaf.dualFunctor.map
        (X := Opposite.op (FiniteLocallyFreeSheaf.dual
          ((FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E))))
        (Y := Opposite.op ((FiniteLocallyFreeSheaf.pullback f).obj
          ((FiniteLocallyFreeSheaf.pullback π).obj E).dual))
        (FiniteLocallyFreeSheaf.pullbackDualIso f
          ((FiniteLocallyFreeSheaf.pullback π).obj E)).hom.op := by
    rw [dualFunctor_map_op_eq (FiniteLocallyFreeSheaf.pullbackDualIso f
      ((FiniteLocallyFreeSheaf.pullback π).obj E)).hom]
    exact pullback_evalIso_pullbackDualIso f ((FiniteLocallyFreeSheaf.pullback π).obj E)
  apply (cancel_mono (FiniteLocallyFreeSheaf.dualFunctor.map
    (FiniteLocallyFreeSheaf.pullbackDualIso f
      ((FiniteLocallyFreeSheaf.pullback π).obj E)).hom.op)).mp
  conv_lhs => erw [Category.assoc]
  erw [← hpe]
  conv_lhs => erw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  conv_rhs => erw [Category.assoc, ← CategoryTheory.Functor.map_comp, ← op_comp, Iso.hom_inv_id,
    op_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The left-hand side of the core compatibility equation, after composing with
`evalIso`: the pulled-back inclusion simplified via `evalIso` naturality and the
pullback-dual comparisons. -/
private theorem schemeTautInclCompat_hLHS {T S S' : Scheme.{u}} (E : FiniteLocallyFreeSheaf T)
    (f : S' ⟶ S) (π : S ⟶ T) (π' : S' ⟶ T)
    (O1D : FiniteLocallyFreeSheaf S) (O1D' : FiniteLocallyFreeSheaf S')
    (LD : FiniteLocallyFreeSheaf S) (LD' : FiniteLocallyFreeSheaf S')
    (h1 : LD = O1D.dual) (h2 : LD' = O1D'.dual)
    (qE : (FiniteLocallyFreeSheaf.pullback π).obj E.dual ⟶ O1D)
    (iE : LD ⟶ (FiniteLocallyFreeSheaf.pullback π).obj E)
    (hiEdef : iE = (eqToIso h1).hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map qE.op ≫
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso π E).op).symm.hom ≫
      (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv)
    (eO1 : (FiniteLocallyFreeSheaf.pullback f).obj O1D ≅ O1D')
    (eLine : (FiniteLocallyFreeSheaf.pullback f).obj LD ≅ LD')
    (heLine : eLine = (FiniteLocallyFreeSheaf.pullback f).mapIso (eqToIso h1) ≪≫
      FiniteLocallyFreeSheaf.pullbackDualIso f O1D ≪≫
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso eO1.op).symm ≪≫ (eqToIso h2).symm)
    (αE : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E) ≅
      (FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E))
    (P2 : (FiniteLocallyFreeSheaf.pullback f).obj
        ((FiniteLocallyFreeSheaf.pullback π).obj E.dual) ≅
      ((FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E)).dual)
    (hP2def : P2 = (FiniteLocallyFreeSheaf.pullback f).mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso π E) ≪≫
      FiniteLocallyFreeSheaf.pullbackDualIso f ((FiniteLocallyFreeSheaf.pullback π).obj E)) :
    (eLine.inv ≫
        (FiniteLocallyFreeSheaf.pullback f).map iE ≫ αE.inv ≫
        (FiniteLocallyFreeSheaf.pullback π').map ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E)) ≫
      (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π').obj E)).hom =
    (eqToIso h2).hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map eO1.hom.op ≫
      FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback f).map qE).op ≫
      FiniteLocallyFreeSheaf.dualFunctor.map P2.inv.op ≫
      FiniteLocallyFreeSheaf.dualFunctor.map
        (FiniteLocallyFreeSheaf.dualFunctor.map (αE.inv ≫
          (FiniteLocallyFreeSheaf.pullback π').map
            ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E)).op).op := by
  have heval_f := pullback_evalIso_inv_comp f π E
  simp only [Category.assoc, FiniteLocallyFreeSheaf.evalIso_naturality,
    FiniteLocallyFreeSheaf.evalIso_naturality_assoc]
  rw [hiEdef]
  simp only [Functor.map_comp, Category.assoc]
  erw [Functor.map_comp, Functor.map_comp,
    FiniteLocallyFreeSheaf.evalIso_naturality ((FiniteLocallyFreeSheaf.pullback π').map
      ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E)),
    FiniteLocallyFreeSheaf.evalIso_naturality_assoc αE.inv,
    Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc ((FiniteLocallyFreeSheaf.pullback f).map
      (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv),
    heval_f]
  have hnat_pdi1 := FiniteLocallyFreeSheaf.pullbackDualIso_naturality f
    (FiniteLocallyFreeSheaf.pullbackDualIso π E).inv
  have hnat_pdi2 := FiniteLocallyFreeSheaf.pullbackDualIso_naturality f qE
  rw [heLine, hP2def]
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Functor.mapIso_hom,
    Iso.op_hom, Iso.op_inv, Iso.trans_hom, Category.assoc,
    ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp]
  erw [Iso.trans_inv, Iso.symm_inv, Iso.symm_inv, Functor.mapIso_hom, Iso.op_hom,
    Iso.symm_hom, Functor.mapIso_inv, Iso.op_inv]
  conv_lhs => erw [Category.assoc]
  conv_lhs => erw [Category.assoc]
  erw [← Category.assoc ((FiniteLocallyFreeSheaf.pullback f).map
      (FiniteLocallyFreeSheaf.dualFunctor.map (FiniteLocallyFreeSheaf.pullbackDualIso π E).inv.op)),
    hnat_pdi1]
  conv_lhs => erw [Category.assoc]
  erw [← Category.assoc ((FiniteLocallyFreeSheaf.pullback f).map
      (FiniteLocallyFreeSheaf.dualFunctor.map qE.op)),
    hnat_pdi2, Category.assoc, Iso.inv_hom_id_assoc]
  simp only [Category.assoc, op_comp, Functor.map_comp]
  erw [CategoryTheory.Functor.map_comp]
  rfl

/-- Dualizing the core equation: the left side is a single dual map. -/
private theorem schemeTautInclCompat_hdual_eq {T S S' : Scheme.{u}} {E : FiniteLocallyFreeSheaf T}
    {f : S' ⟶ S} {π : S ⟶ T} {π' : S' ⟶ T} {O1D : FiniteLocallyFreeSheaf S}
    {O1D' : FiniteLocallyFreeSheaf S'}
    (qE : (FiniteLocallyFreeSheaf.pullback π).obj E.dual ⟶ O1D)
    (eO1 : (FiniteLocallyFreeSheaf.pullback f).obj O1D ≅ O1D')
    (αE : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E) ≅
      (FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E))
    (P2 : (FiniteLocallyFreeSheaf.pullback f).obj
        ((FiniteLocallyFreeSheaf.pullback π).obj E.dual) ≅
      ((FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E)).dual) :
    FiniteLocallyFreeSheaf.dualFunctor.map eO1.hom.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback f).map qE).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map P2.inv.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (FiniteLocallyFreeSheaf.dualFunctor.map (αE.inv ≫
            (FiniteLocallyFreeSheaf.pullback π').map
              ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E)).op).op =
      FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.dualFunctor.map (αE.inv ≫
            (FiniteLocallyFreeSheaf.pullback π').map
              ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E)).op ≫
          P2.inv ≫ (FiniteLocallyFreeSheaf.pullback f).map qE ≫ eO1.hom).op) := by
  conv_rhs => erw [op_comp, op_comp, op_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  erw [Category.assoc, Category.assoc]
  rfl

/-- Dualizing the simplified right side: it is a single dual map. -/
private theorem schemeTautInclCompat_hdual_eq' {T S' : Scheme.{u}} {E E' : FiniteLocallyFreeSheaf T}
    {π' : S' ⟶ T} {O1D' : FiniteLocallyFreeSheaf S'} (θ : E' ⟶ E)
    (qE' : (FiniteLocallyFreeSheaf.pullback π').obj E'.dual ⟶ O1D') :
    FiniteLocallyFreeSheaf.dualFunctor.map qE'.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback π').map θ).op).op =
      FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback π').map θ).op ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫ qE').op) := by
  conv_rhs => erw [op_comp, op_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]
  erw [Category.assoc]
  rfl

/-- First compared factor in the final dualized equation, via `hαP`: composing
with `P2.inv` cancels `P2.hom` from `hαP`. -/
private theorem schemeTautInclCompat_hL1 {T S S' : Scheme.{u}} {E : FiniteLocallyFreeSheaf T}
    {f : S' ⟶ S} {π : S ⟶ T} {π' : S' ⟶ T} {O1D : FiniteLocallyFreeSheaf S}
    {O1D' : FiniteLocallyFreeSheaf S'}
    (qE : (FiniteLocallyFreeSheaf.pullback π).obj E.dual ⟶ O1D)
    (eO1 : (FiniteLocallyFreeSheaf.pullback f).obj O1D ≅ O1D')
    (αE : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E) ≅
      (FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E))
    (αEd : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual) ≅
      (FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E.dual))
    (P1 : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual) ≅
      ((FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E)).dual)
    (P2 : (FiniteLocallyFreeSheaf.pullback f).obj
        ((FiniteLocallyFreeSheaf.pullback π).obj E.dual) ≅
      ((FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E)).dual)
    (hαP : αEd.hom ≫ P2.hom = P1.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map αE.inv.op) :
    P1.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.pullback π').map ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E)).op ≫
      FiniteLocallyFreeSheaf.dualFunctor.map
        (αE.inv ≫ (FiniteLocallyFreeSheaf.pullback π').map
          ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E)).op ≫
      P2.inv ≫ (FiniteLocallyFreeSheaf.pullback f).map qE ≫ eO1.hom =
    αEd.hom ≫ (FiniteLocallyFreeSheaf.pullback f).map qE ≫ eO1.hom := by
  erw [← Category.assoc (FiniteLocallyFreeSheaf.dualFunctor.map
      ((FiniteLocallyFreeSheaf.pullback π').map ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E)).op),
    ← CategoryTheory.Functor.map_comp, ← op_comp, Category.assoc, ← CategoryTheory.Functor.map_comp,
    Iso.hom_inv_id_app]
  simp only [CategoryTheory.Functor.map_id, Category.comp_id]
  erw [← Category.assoc P1.hom, ← hαP, Category.assoc, Iso.hom_inv_id_assoc]

/-- Second compared factor in the final dualized equation, via `hP1ψ`: composing
with the inverse pullback-dual comparison cancels it from `hP1ψ`. -/
private theorem schemeTautInclCompat_hR1 {T S' : Scheme.{u}} {E E' : FiniteLocallyFreeSheaf T}
    {θ : E' ⟶ E} {π' : S' ⟶ T} {O1D' : FiniteLocallyFreeSheaf S'}
    (qE' : (FiniteLocallyFreeSheaf.pullback π').obj E'.dual ⟶ O1D')
    (ψd : (FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual ⟶ E'.dual)
    (P1 : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual) ≅
      ((FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E)).dual)
    (hP1ψ : (FiniteLocallyFreeSheaf.pullback π').map ψd ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso π' E').hom =
      P1.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback π').map
            ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E)).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback π').map θ).op) :
    P1.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.pullback π').map ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E)).op ≫
      FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback π').map θ).op ≫
      (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫ qE' =
    (FiniteLocallyFreeSheaf.pullback π').map ψd ≫ qE' := by
  have step1 : P1.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.pullback π').map ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E)).op ≫
      FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback π').map θ).op ≫
      (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫ qE' =
    (P1.hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.pullback π').map ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E)).op ≫
      FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback π').map θ).op)) ≫
      ((FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫ qE') :=
    (congrArg (P1.hom ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
  erw [step1, ← hP1ψ, Category.assoc, Iso.hom_inv_id_assoc]

/-- The compared dualized morphisms in the final equation, before applying
`dualFunctor.map (-).op`. -/
private theorem schemeTautInclCompat_hdual {T S S' : Scheme.{u}} (E E' : FiniteLocallyFreeSheaf T)
    (θ : E' ⟶ E) (f : S' ⟶ S) (π : S ⟶ T) (π' : S' ⟶ T)
    (O1D : FiniteLocallyFreeSheaf S) (O1D' : FiniteLocallyFreeSheaf S')
    (qE : (FiniteLocallyFreeSheaf.pullback π).obj E.dual ⟶ O1D)
    (qE' : (FiniteLocallyFreeSheaf.pullback π').obj E'.dual ⟶ O1D')
    (eO1 : (FiniteLocallyFreeSheaf.pullback f).obj O1D ≅ O1D')
    (αE : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E) ≅
      (FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E))
    (αEd : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual) ≅
      (FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E.dual))
    (ψd : (FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual ⟶ E'.dual)
    (P1 : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual) ≅
      ((FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E)).dual)
    (P2 : (FiniteLocallyFreeSheaf.pullback f).obj
        ((FiniteLocallyFreeSheaf.pullback π).obj E.dual) ≅
      ((FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E)).dual)
    (hq : αEd.hom ≫ (FiniteLocallyFreeSheaf.pullback f).map qE ≫ eO1.hom =
      (FiniteLocallyFreeSheaf.pullback π').map ψd ≫ qE')
    (hαP : αEd.hom ≫ P2.hom = P1.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map αE.inv.op)
    (hP1ψ : (FiniteLocallyFreeSheaf.pullback π').map ψd ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso π' E').hom =
      P1.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback π').map
            ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E)).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback π').map θ).op) :
    (FiniteLocallyFreeSheaf.dualFunctor.map (αE.inv ≫
          (FiniteLocallyFreeSheaf.pullback π').map
            ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E)).op ≫
        P2.inv ≫ (FiniteLocallyFreeSheaf.pullback f).map qE ≫ eO1.hom) =
      (FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback π').map θ).op ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫ qE') := by
  apply (cancel_epi (FiniteLocallyFreeSheaf.dualFunctor.map
    ((FiniteLocallyFreeSheaf.pullback π').map
      ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E)).op)).mp
  apply (cancel_epi P1.hom).mp
  have hL1 := schemeTautInclCompat_hL1 qE eO1 αE αEd P1 P2 hαP
  have hR1 := schemeTautInclCompat_hR1 qE' ψd P1 hP1ψ
  exact hL1.trans (hq.trans hR1.symm)

/-- Final dualized comparison in the core compatibility equation, from `hq`,
`hαP` and `hP1ψ`: cancel the pullbackId and `P1` factors and compare. -/
private theorem schemeTautInclCompat_final {T S S' : Scheme.{u}} (E E' : FiniteLocallyFreeSheaf T)
    (θ : E' ⟶ E) (f : S' ⟶ S) (π : S ⟶ T) (π' : S' ⟶ T)
    (O1D : FiniteLocallyFreeSheaf S) (O1D' : FiniteLocallyFreeSheaf S')
    (qE : (FiniteLocallyFreeSheaf.pullback π).obj E.dual ⟶ O1D)
    (qE' : (FiniteLocallyFreeSheaf.pullback π').obj E'.dual ⟶ O1D')
    (eO1 : (FiniteLocallyFreeSheaf.pullback f).obj O1D ≅ O1D')
    (αE : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E) ≅
      (FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E))
    (αEd : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual) ≅
      (FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E.dual))
    (ψd : (FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual ⟶ E'.dual)
    (P1 : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual) ≅
      ((FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E)).dual)
    (P2 : (FiniteLocallyFreeSheaf.pullback f).obj
        ((FiniteLocallyFreeSheaf.pullback π).obj E.dual) ≅
      ((FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E)).dual)
    (hq : αEd.hom ≫ (FiniteLocallyFreeSheaf.pullback f).map qE ≫ eO1.hom =
      (FiniteLocallyFreeSheaf.pullback π').map ψd ≫ qE')
    (hαP : αEd.hom ≫ P2.hom = P1.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map αE.inv.op)
    (hP1ψ : (FiniteLocallyFreeSheaf.pullback π').map ψd ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso π' E').hom =
      P1.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback π').map
            ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E)).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback π').map θ).op) :
    FiniteLocallyFreeSheaf.dualFunctor.map eO1.hom.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback f).map qE).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map P2.inv.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (FiniteLocallyFreeSheaf.dualFunctor.map (αE.inv ≫
            (FiniteLocallyFreeSheaf.pullback π').map
              ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E)).op).op =
      FiniteLocallyFreeSheaf.dualFunctor.map qE'.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback π').map θ).op).op := by
  have hdual_eq := schemeTautInclCompat_hdual_eq qE eO1 αE P2
  have hdual_eq' := schemeTautInclCompat_hdual_eq' θ qE'
  erw [hdual_eq, hdual_eq']
  erw [schemeTautInclCompat_hdual E E' θ f π π' O1D O1D' qE qE' eO1 αE αEd ψd P1 P2 hq hαP hP1ψ]


/-- Core compatibility equation in `FiniteLocallyFreeSheaf`: the pulled-back tautological
inclusion, transported along `eLine` and `αE`, is the other tautological inclusion
composed with `θ`. -/
theorem schemeTautInclCompat_core {T S S' : Scheme.{u}} (E E' : FiniteLocallyFreeSheaf T)
    (θ : E' ⟶ E) (f : S' ⟶ S) (π : S ⟶ T) (π' : S' ⟶ T)
    (O1D : FiniteLocallyFreeSheaf S) (O1D' : FiniteLocallyFreeSheaf S')
    (LD : FiniteLocallyFreeSheaf S) (LD' : FiniteLocallyFreeSheaf S')
    (h1 : LD = O1D.dual) (h2 : LD' = O1D'.dual)
    (qE : (FiniteLocallyFreeSheaf.pullback π).obj E.dual ⟶ O1D)
    (qE' : (FiniteLocallyFreeSheaf.pullback π').obj E'.dual ⟶ O1D')
    (eO1 : (FiniteLocallyFreeSheaf.pullback f).obj O1D ≅ O1D')
    (iE : LD ⟶ (FiniteLocallyFreeSheaf.pullback π).obj E)
    (hiEdef : iE = (eqToIso h1).hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map
        (X := Opposite.op O1D) (Y := Opposite.op ((FiniteLocallyFreeSheaf.pullback π).obj E.dual))
        qE.op ≫
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso π E).op).symm.hom ≫
      (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv)
    (iE' : LD' ⟶ (FiniteLocallyFreeSheaf.pullback π').obj E')
    (hiE'def : iE' = (eqToIso h2).hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map
        (X := Opposite.op O1D') (Y := Opposite.op ((FiniteLocallyFreeSheaf.pullback π').obj E'.dual))
        qE'.op ≫
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso π' E').op).symm.hom ≫
      (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π').obj E')).inv)
    (αE : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E) ≅
      (FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E))
    (αEd : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual) ≅
      (FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E.dual))
    (ψd : (FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual ⟶ E'.dual)
    (eLine : (FiniteLocallyFreeSheaf.pullback f).obj LD ≅ LD')
    (heLine : eLine = (FiniteLocallyFreeSheaf.pullback f).mapIso (eqToIso h1) ≪≫
      FiniteLocallyFreeSheaf.pullbackDualIso f O1D ≪≫
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso eO1.op).symm ≪≫ (eqToIso h2).symm)
    (P1 : (FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual) ≅
      ((FiniteLocallyFreeSheaf.pullback π').obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E)).dual)
    (P2 : (FiniteLocallyFreeSheaf.pullback f).obj
        ((FiniteLocallyFreeSheaf.pullback π).obj E.dual) ≅
      ((FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E)).dual)
    (hP2def : P2 = (FiniteLocallyFreeSheaf.pullback f).mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso π E) ≪≫
      FiniteLocallyFreeSheaf.pullbackDualIso f ((FiniteLocallyFreeSheaf.pullback π).obj E))
    (hq : αEd.hom ≫ (FiniteLocallyFreeSheaf.pullback f).map qE ≫ eO1.hom =
      (FiniteLocallyFreeSheaf.pullback π').map ψd ≫ qE')
    (hαP : αEd.hom ≫ P2.hom = P1.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map αE.inv.op)
    (hP1ψ : (FiniteLocallyFreeSheaf.pullback π').map ψd ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso π' E').hom =
      P1.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback π').map
            ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E)).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback π').map θ).op) :
    eLine.inv ≫ (FiniteLocallyFreeSheaf.pullback f).map iE ≫ αE.inv ≫
        (FiniteLocallyFreeSheaf.pullback π').map ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E) =
      iE' ≫ (FiniteLocallyFreeSheaf.pullback π').map θ := by
  -- Show equality after composing on the right with `evalIso` of `(pullback π').obj E`!
  apply (cancel_mono (FiniteLocallyFreeSheaf.evalIso
    ((FiniteLocallyFreeSheaf.pullback π').obj E)).hom).mp
  -- Simplify RHS:
  have hRHS := schemeTautInclCompat_hRHS (E := E) (θ := θ) hiE'def
  -- Simplify LHS using `pullback_evalIso_pullbackDualIso` and `evalIso_naturality`!
  have hLHS := schemeTautInclCompat_hLHS E f π π' O1D O1D' LD LD' h1 h2 qE iE hiEdef eO1 eLine heLine αE P2 hP2def
  rw [hLHS, hRHS]
  apply (cancel_epi (eqToIso h2).hom).mpr
  exact schemeTautInclCompat_final E E' θ f π π' O1D O1D' qE qE' eO1 αE αEd ψd P1 P2 hq hαP hP1ψ


end TautologicalCompatibility

end HodgeAtoms.Stack
