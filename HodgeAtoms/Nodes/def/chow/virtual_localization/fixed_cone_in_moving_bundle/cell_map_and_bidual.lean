module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualizedSquare
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_carrier_projection_naturality

/-!
# Canonical stack-module cell map, naturality, and biduality carrier isomorphism

1. `stackModuleCellMap` constructs the canonical carrier morphism satisfying
   `IsStackModuleCellMap pW f w pZ cell D` for any `StackFiniteLocallyFreeModule X`.
2. `stackModuleCellMap_natural` shows it commutes with `stackFiniteLocallyFree_pullbackMap`.
3. `stackFiniteLocallyFree_bidualCarrierIso` constructs the canonical carrier isomorphism
   `D.carrier ≅ (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D)).carrier` from
   `FiniteLocallyFreeSheaf.evalIso`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

section CellMap

variable {W F Z X : StackInGroupoids.{u}}
    (pW : W.toSchPseudofunctor ⟶ F.toSchPseudofunctor)
    (f : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (w : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (pZ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (cell : pW ≫ f ≅ w ≫ pZ)

/-- The canonical carrier morphism induced by an invertible modification `cell : pW ≫ f ≅ w ≫ pZ`
on any `StackFiniteLocallyFreeModule X`. -/
def stackModuleCellMap (D : StackFiniteLocallyFreeModule X) :
    (stackFiniteLocallyFree_pullback w (stackFiniteLocallyFree_pullback pZ D)).carrier ⟶
      (stackFiniteLocallyFree_pullback pW (stackFiniteLocallyFree_pullback f D)).carrier := by
  refine ⟨{ app := fun y => ?_, naturality := fun {y' y} k => ?_ }⟩
  · -- `squareCellComponent pW f w pZ cell y.unop` has identity base map, so `D.carrier.val.map`
    -- is linear over the identity ring map.
    exact D.carrier.val.map (squareCellComponent pW f w pZ cell y.unop).op
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have h := congrArg (fun g => D.carrier.val.presheaf.map g.op x)
      (squareCellComponent_naturality pW f w pZ cell k.unop)
    simp only [op_comp, Functor.map_comp] at h
    exact h.symm

/-- `stackModuleCellMap` satisfies `IsStackModuleCellMap`. -/
theorem isStackModuleCellMap_stackModuleCellMap (D : StackFiniteLocallyFreeModule X) :
    IsStackModuleCellMap pW f w pZ cell D (stackModuleCellMap pW f w pZ cell D) := by
  rw [isStackModuleCellMap_iff]
  intro y x
  rfl

/-- Naturality of `stackModuleCellMap` with respect to any carrier morphism `φ : D₁.carrier ⟶ D₂.carrier`. -/
theorem stackModuleCellMap_natural {D₁ D₂ : StackFiniteLocallyFreeModule X}
    (φ : D₁.carrier ⟶ D₂.carrier) :
    stackFiniteLocallyFree_pullbackMap w (stackFiniteLocallyFree_pullbackMap pZ φ) ≫
        stackModuleCellMap pW f w pZ cell D₂ =
      stackModuleCellMap pW f w pZ cell D₁ ≫
        stackFiniteLocallyFree_pullbackMap pW (stackFiniteLocallyFree_pullbackMap f φ) := by
  apply SheafOfModules.hom_ext
  simp only [SheafOfModules.comp_val, stackFiniteLocallyFree_pullbackMap_val]
  apply PresheafOfModules.hom_ext
  intro y
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact (PresheafOfModules.naturality_apply φ.val
    (squareCellComponent pW f w pZ cell y.unop).op x).symm

end CellMap

section Bidual

/-- On any test point `y`, the canonical biduality isomorphism `D.pullback y ≅ (D^∨∨).pullback y`. -/
def stackFiniteLocallyFree_bidualPointIso {Z : StackInGroupoids.{u}}
    (D : StackFiniteLocallyFreeModule Z) (y : Z.toSchPseudofunctor.CoGrothendieck) :
    D.pullback y ≅ (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D)).pullback y :=
  FiniteLocallyFreeSheaf.evalIso (D.pullback y)

/-- The component at a test point `y` of the canonical biduality carrier isomorphism,
transported along `pullbackIso` and evaluation at `⊤`. -/
def stackFiniteLocallyFree_bidualCompIso {Z : StackInGroupoids.{u}}
    (D : StackFiniteLocallyFreeModule Z) (y : Z.toSchPseudofunctor.CoGrothendieck) :
    D.carrier.val.obj (op y) ≅
      (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D)).carrier.val.obj (op y) :=
  (PresheafOfModules.evaluation _ (op (Over.mk (𝟙 y)))).mapIso (D.pullbackIso y) ≪≫
    (SheafOfModules.evaluation y.base.ringCatSheaf (op ⊤)).mapIso
      ((Scheme.Modules.pullback (𝟙 y.base)).mapIso
        ((Scheme.Modules.isFiniteLocallyFree y.base).ι.mapIso
          (FiniteLocallyFreeSheaf.evalIso (D.pullback y)))) ≪≫
    ((PresheafOfModules.evaluation _ (op (Over.mk (𝟙 y)))).mapIso
      ((stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D)).pullbackIso y)).symm

/-- Naturality of biduality along test-point transitions: pulling back `evalIso` and then
applying the transition of the double dual equals the transition followed by `evalIso`. -/
theorem stackFiniteLocallyFree_bidual_trans_naturality {Z : StackInGroupoids.{u}}
    (D : StackFiniteLocallyFreeModule Z) {y' y : Z.toSchPseudofunctor.CoGrothendieck}
    (f : y' ⟶ y) :
    (FiniteLocallyFreeSheaf.pullback f.base).map
        (FiniteLocallyFreeSheaf.evalIso (D.pullback y)).hom ≫
      (stackFiniteLocallyFree_trans
        (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D)) f).hom =
    (stackFiniteLocallyFree_trans D f).hom ≫
      (FiniteLocallyFreeSheaf.evalIso (D.pullback y')).hom := by
  have hdual : ∀ (M : StackFiniteLocallyFreeModule Z)
      {a b : Z.toSchPseudofunctor.CoGrothendieck} (g : a ⟶ b),
      stackFiniteLocallyFree_trans (stackFiniteLocallyFree_dual M) g =
        FiniteLocallyFreeSheaf.pullbackDualIso g.base (M.pullback b) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (stackFiniteLocallyFree_trans M g).op).symm :=
    fun M {_ _} g => stackFiniteLocallyFree_trans_ofTrans _ _
      (stackFiniteLocallyFree_dual_trans_id M)
      (fun f₁ f₂ => stackFiniteLocallyFree_dual_trans_comp M f₁ f₂) g
  have hPd := pullback_evalIso_pullbackDualIso f.base (D.pullback y)
  rw [← dualFunctor_map_op_eq] at hPd
  have hδ : FiniteLocallyFreeSheaf.dualFunctor.map
        (FiniteLocallyFreeSheaf.pullbackDualIso f.base (D.pullback y)).hom.op ≫
      FiniteLocallyFreeSheaf.dualFunctor.map
        (FiniteLocallyFreeSheaf.pullbackDualIso f.base (D.pullback y)).inv.op = 𝟙 _ := by
    simp [← Functor.map_comp, ← op_comp]
  have e1 := congrArg Iso.hom (hdual (stackFiniteLocallyFree_dual D) f)
  have e2 := congrArg Iso.inv (hdual D f)
  have e3 := congrArg (fun η => FiniteLocallyFreeSheaf.dualFunctor.map η.op) e2
  have e4 : FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_dual D) f).inv.op =
      FiniteLocallyFreeSheaf.dualFunctor.map
          (FiniteLocallyFreeSheaf.pullbackDualIso f.base (D.pullback y)).inv.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (FiniteLocallyFreeSheaf.dualFunctor.map
            (stackFiniteLocallyFree_trans D f).hom.op).op :=
    e3.trans (by
      erw [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Iso.op_hom, op_comp,
        Functor.map_comp]
      rfl)
  have e5 := e1.trans (Iso.trans_hom _ _)
  have e6 : ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
        (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_dual D) f).op).symm).hom =
      FiniteLocallyFreeSheaf.dualFunctor.map
          (FiniteLocallyFreeSheaf.pullbackDualIso f.base (D.pullback y)).inv.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (FiniteLocallyFreeSheaf.dualFunctor.map
            (stackFiniteLocallyFree_trans D f).hom.op).op :=
    (Iso.symm_hom _).trans ((Functor.mapIso_inv _ _).trans
      ((congrArg FiniteLocallyFreeSheaf.dualFunctor.map (Iso.op_inv _)).trans e4))
  have s1 := congrArg (fun η => (FiniteLocallyFreeSheaf.pullback f.base).map
    (FiniteLocallyFreeSheaf.evalIso (D.pullback y)).hom ≫ η) e5
  have s1' := congrArg (fun η => (FiniteLocallyFreeSheaf.pullback f.base).map
      (FiniteLocallyFreeSheaf.evalIso (D.pullback y)).hom ≫
    ((FiniteLocallyFreeSheaf.pullbackDualIso f.base (D.pullback y).dual).hom ≫ η)) e6
  have s2 := congrArg (fun η => η ≫ (FiniteLocallyFreeSheaf.dualFunctor.map
        (FiniteLocallyFreeSheaf.pullbackDualIso f.base (D.pullback y)).inv.op ≫
      FiniteLocallyFreeSheaf.dualFunctor.map
        (FiniteLocallyFreeSheaf.dualFunctor.map
          (stackFiniteLocallyFree_trans D f).hom.op).op)) hPd
  have s3 := (Category.assoc _ _ _).trans ((congrArg (fun η =>
      (FiniteLocallyFreeSheaf.evalIso
        ((FiniteLocallyFreeSheaf.pullback f.base).obj (D.pullback y))).hom ≫ η)
        (Category.assoc _ _ _).symm).trans
      ((congrArg (fun η => (FiniteLocallyFreeSheaf.evalIso
            ((FiniteLocallyFreeSheaf.pullback f.base).obj (D.pullback y))).hom ≫
          (η ≫ FiniteLocallyFreeSheaf.dualFunctor.map
            (FiniteLocallyFreeSheaf.dualFunctor.map
              (stackFiniteLocallyFree_trans D f).hom.op).op)) hδ).trans
        ((congrArg (fun η => (FiniteLocallyFreeSheaf.evalIso
              ((FiniteLocallyFreeSheaf.pullback f.base).obj (D.pullback y))).hom ≫ η)
            (Category.id_comp _)).trans
          (FiniteLocallyFreeSheaf.evalIso_naturality
            (stackFiniteLocallyFree_trans D f).hom).symm)))
  exact (s1.trans s1').trans ((Category.assoc _ _ _).symm.trans (s2.trans s3))
  

/-- The underlying presheaf isomorphism `D.carrier.val ≅ (D^∨∨).carrier.val` induced by
`FiniteLocallyFreeSheaf.evalIso`. -/
def stackFiniteLocallyFree_bidualPresheafIso {Z : StackInGroupoids.{u}}
    (D : StackFiniteLocallyFreeModule Z) :
    D.carrier.val ≅
      (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D)).carrier.val := by
  refine PresheafOfModules.isoMk (fun y => stackFiniteLocallyFree_bidualCompIso D y.unop) ?_
  intro y' y k
  apply ModuleCat.hom_ext
  ext s
  show (stackFiniteLocallyFree_bidualCompIso D y.unop).hom (D.carrier.val.map k s) =
    (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D)).carrier.val.map k
      ((stackFiniteLocallyFree_bidualCompIso D y'.unop).hom s)
  -- The top-open section of `D.pullback y'.unop` determined by `s`, and its bidual image.
  set u := (D.pullbackIso y'.unop).hom.app (op (Over.mk (𝟙 y'.unop))) s with hu
  set tD : (D.pullback y'.unop).obj.val.obj (op ⊤) :=
    (((Scheme.Modules.pullbackId y'.unop.base).hom.app
      (D.pullback y'.unop).obj).val.app (op ⊤)) u with htD
  set mid' : (((Scheme.Modules.pullback (𝟙 y'.unop.base)).obj
      (D.pullback y'.unop).dual.dual.obj).val.obj (op ⊤)) :=
    (((Scheme.Modules.pullback (𝟙 y'.unop.base)).map
      (FiniteLocallyFreeSheaf.evalIso (D.pullback y'.unop)).hom.hom).val.app (op ⊤)) u with hmid'
  set tD₂ : (D.pullback y'.unop).dual.dual.obj.val.obj (op ⊤) :=
    (((Scheme.Modules.pullbackId y'.unop.base).hom.app
      (D.pullback y'.unop).dual.dual.obj).val.app (op ⊤)) mid' with htD₂
  have hcan : ∀ {S : Scheme.{u}} {A B : S.Modules} (p : A = B) (w : B.val.obj (op ⊤)),
      ((eqToHom p).val.app (op ⊤)) (((eqToHom p.symm).val.app (op ⊤)) w) = w := by
    intro S A B p w
    cases p
    rfl
  have hcomp : ∀ {w : Z.toSchPseudofunctor.CoGrothendieck} (t : D.carrier.val.obj (op w)),
      (stackFiniteLocallyFree_bidualCompIso D w).hom t =
        (((stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D)).pullbackIso w).inv.app
            (op (Over.mk (𝟙 w))))
          ((((Scheme.Modules.pullback (𝟙 w.base)).map
              (FiniteLocallyFreeSheaf.evalIso (D.pullback w)).hom.hom).val.app (op ⊤))
            ((D.pullbackIso w).hom.app (op (Over.mk (𝟙 w))) t)) := by
    intro w t
    rfl
  have hpidD : (((Scheme.Modules.pullbackId y'.unop.base).inv.app
        (D.pullback y'.unop).obj).val.app (op ⊤)) tD = u := by
    rw [htD]
    exact congrArg (fun η => (η.app (D.pullback y'.unop).obj).val.app (op ⊤) u)
      (Scheme.Modules.pullbackId y'.unop.base).hom_inv_id
  have hpidD₂ : (((Scheme.Modules.pullbackId y'.unop.base).inv.app
        ((stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D)).pullback
          y'.unop).obj).val.app (op ⊤)) tD₂ = mid' := by
    rw [htD₂]
    exact congrArg (fun η => (η.app (D.pullback y'.unop).dual.dual.obj).val.app (op ⊤) mid')
      (Scheme.Modules.pullbackId y'.unop.base).hom_inv_id
  have hDcan := stackFiniteLocallyFree_carrierProjection_naturality D k tD
  rw [hpidD] at hDcan
  have hPy' : ((D.pullbackIso y'.unop).inv.app (op (Over.mk (𝟙 y'.unop)))) u = s := by
    rw [hu]
    exact congrArg (fun η => η.app (op (Over.mk (𝟙 y'.unop))) s)
      (D.pullbackIso y'.unop).hom_inv_id
  rw [hPy'] at hDcan
  have hD₂can := stackFiniteLocallyFree_carrierProjection_naturality
    (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D)) k tD₂
  rw [hpidD₂] at hD₂can
  have hcomp' : (((stackFiniteLocallyFree_dual
        (stackFiniteLocallyFree_dual D)).pullbackIso y'.unop).inv.app
        (op (Over.mk (𝟙 y'.unop)))) mid' =
      (stackFiniteLocallyFree_bidualCompIso D y'.unop).hom s := by
    rw [hcomp s, ← hu, ← hmid']
  rw [hcomp'] at hD₂can
  set ū : (((FiniteLocallyFreeSheaf.pullback k.unop.base).obj
      (D.pullback y'.unop)).obj.val.obj (op ⊤)) :=
    (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k.unop.base
      (D.pullback y'.unop)).symm).val.app (op ⊤))
      (k.unop.base.pullbackSections (D.pullback y'.unop).obj ⊤ tD)) with hūdef
  set ū₂ : (((FiniteLocallyFreeSheaf.pullback k.unop.base).obj
      ((stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D)).pullback
        y'.unop)).obj.val.obj (op ⊤)) :=
    (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k.unop.base
      ((stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D)).pullback
        y'.unop)).symm).val.app (op ⊤))
      (k.unop.base.pullbackSections
        ((stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D)).pullback
          y'.unop).obj ⊤ tD₂)) with hū₂def
  have hPy : ∀ z : (((Scheme.Modules.pullback (𝟙 y.unop.base)).obj
        (D.pullback y.unop).obj).val.obj (op ⊤)),
      ((D.pullbackIso y.unop).hom.app (op (Over.mk (𝟙 y.unop))))
        (((D.pullbackIso y.unop).inv.app (op (Over.mk (𝟙 y.unop)))) z) = z := by
    intro z
    exact congrArg (fun η => η.app (op (Over.mk (𝟙 y.unop))) z)
      (D.pullbackIso y.unop).inv_hom_id
  have hmidY : ∀ w : (D.pullback y.unop).obj.val.obj (op ⊤),
      (((Scheme.Modules.pullback (𝟙 y.unop.base)).map
          (FiniteLocallyFreeSheaf.evalIso (D.pullback y.unop)).hom.hom).val.app (op ⊤))
        (((Scheme.Modules.pullbackId y.unop.base).inv.app
          (D.pullback y.unop).obj).val.app (op ⊤) w) =
      (((Scheme.Modules.pullbackId y.unop.base).inv.app
          (D.pullback y.unop).dual.dual.obj).val.app (op ⊤))
        ((FiniteLocallyFreeSheaf.evalIso (D.pullback y.unop)).hom.hom.val.app (op ⊤) w) := by
    intro w
    have h := congrArg (fun η => η.val.app (op ⊤) w)
      ((Scheme.Modules.pullbackId y.unop.base).inv.naturality
        (FiniteLocallyFreeSheaf.evalIso (D.pullback y.unop)).hom.hom)
    exact h.symm
  have hfinal : (FiniteLocallyFreeSheaf.evalIso (D.pullback y.unop)).hom.hom.val.app (op ⊤)
        ((stackFiniteLocallyFree_trans D k.unop).hom.hom.val.app (op ⊤) ū) =
      (stackFiniteLocallyFree_trans
        (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D))
        k.unop).hom.hom.val.app (op ⊤) ū₂ := by
    have hHA := congrArg (fun η => η.hom.val.app (op ⊤) ū)
      (stackFiniteLocallyFree_bidual_trans_naturality D k.unop)
    have stepL : (((FiniteLocallyFreeSheaf.pullback k.unop.base).map
          (FiniteLocallyFreeSheaf.evalIso (D.pullback y'.unop)).hom ≫
        (stackFiniteLocallyFree_trans
          (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D))
          k.unop).hom).hom.val.app (op ⊤)) ū =
      (stackFiniteLocallyFree_trans
          (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D))
          k.unop).hom.hom.val.app (op ⊤)
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k.unop.base
            (D.pullback y'.unop).dual.dual).symm).val.app (op ⊤))
          ((((Scheme.Modules.pullback k.unop.base).map
              (FiniteLocallyFreeSheaf.evalIso (D.pullback y'.unop)).hom.hom).val.app
                (op ⊤))
            (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k.unop.base
                (D.pullback y'.unop))).val.app (op ⊤)) ū))) :=
      congrArg (fun η : ((FiniteLocallyFreeSheaf.pullback k.unop.base).obj
            (D.pullback y'.unop)).obj ⟶
          ((stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D)).pullback
            y.unop).obj => η.val.app (op ⊤) ū)
        ((ObjectProperty.FullSubcategory.comp_hom _ _ _).trans
          (congrArg (· ≫ _) (FiniteLocallyFreeSheaf.pullback_map_hom _ _)))
    have stepR : (((stackFiniteLocallyFree_trans D k.unop).hom ≫
          (FiniteLocallyFreeSheaf.evalIso (D.pullback y.unop)).hom).hom.val.app
          (op ⊤)) ū =
      (FiniteLocallyFreeSheaf.evalIso (D.pullback y.unop)).hom.hom.val.app (op ⊤)
        ((stackFiniteLocallyFree_trans D k.unop).hom.hom.val.app (op ⊤) ū) :=
      congrArg (fun η : ((FiniteLocallyFreeSheaf.pullback k.unop.base).obj
            (D.pullback y'.unop)).obj ⟶
          (D.pullback y.unop).dual.dual.obj => η.val.app (op ⊤) ū)
        (ObjectProperty.FullSubcategory.comp_hom _ _ _)
    rw [stepL] at hHA
    erw [stepR] at hHA
    have hūeq : ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k.unop.base
          (D.pullback y'.unop))).val.app (op ⊤)) ū =
        k.unop.base.pullbackSections (D.pullback y'.unop).obj ⊤ tD := by
      rw [hūdef]
      exact hcan _ _
    rw [hūeq] at hHA
    erw [Scheme.Hom.pullbackSections_naturality k.unop.base
      (D.pullback y'.unop).obj ⊤
      (FiniteLocallyFreeSheaf.evalIso (D.pullback y'.unop)).hom.hom tD] at hHA
    have htD₂eq : (FiniteLocallyFreeSheaf.evalIso (D.pullback y'.unop)).hom.hom.val.app
        (op ⊤) tD = tD₂ := by
      rw [htD, htD₂, hmid']
      have h := congrArg (fun η => η.app ⊤ u)
        ((Scheme.Modules.pullbackId y'.unop.base).hom.naturality
          (FiniteLocallyFreeSheaf.evalIso (D.pullback y'.unop)).hom.hom)
      exact h.symm
    erw [htD₂eq, ← hū₂def] at hHA
    exact hHA.symm
  rw [← hDcan]
  refine Eq.trans (hcomp (w := y.unop) _) ?_
  refine Eq.trans (congrArg (fun t =>
    (((stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D)).pullbackIso
        y.unop).inv.app (op (Over.mk (𝟙 y.unop))))
      ((((Scheme.Modules.pullback (𝟙 y.unop.base)).map
          (FiniteLocallyFreeSheaf.evalIso (D.pullback y.unop)).hom.hom).val.app
            (op ⊤)) t)) (hPy _)) ?_
  refine Eq.trans (congrArg (fun t =>
    (((stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D)).pullbackIso
        y.unop).inv.app (op (Over.mk (𝟙 y.unop)))) t) (hmidY _)) ?_
  refine Eq.trans (congrArg (fun t :
        ((stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D)).pullback
          y.unop).obj.val.obj (op ⊤) =>
    (((stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D)).pullbackIso
        y.unop).inv.app (op (Over.mk (𝟙 y.unop))))
      ((((Scheme.Modules.pullbackId y.unop.base).inv.app
          ((stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D)).pullback
            y.unop).obj).val.app (op ⊤)) t)) hfinal) ?_
  rw [hD₂can]

/-- The canonical carrier isomorphism `D.carrier ≅ (D^∨∨).carrier` induced by
`FiniteLocallyFreeSheaf.evalIso`. -/
def stackFiniteLocallyFree_bidualCarrierIso {Z : StackInGroupoids.{u}}
    (D : StackFiniteLocallyFreeModule Z) :
    D.carrier ≅ (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_dual D)).carrier :=
  let pIso := stackFiniteLocallyFree_bidualPresheafIso D
  { hom := ⟨pIso.hom⟩
    inv := ⟨pIso.inv⟩
    hom_inv_id := SheafOfModules.hom_ext pIso.hom_inv_id
    inv_hom_id := SheafOfModules.hom_ext pIso.inv_hom_id }

end Bidual

end HodgeAtoms
