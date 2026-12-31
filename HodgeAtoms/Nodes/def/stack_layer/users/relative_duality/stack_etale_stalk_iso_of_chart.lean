module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.CategoryTheory.Sites.Point.Basic
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import TauCeti.RingTheory.StrictHenselization.Map

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.is_etale_chart_germ_at

import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.def.stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.def.stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.def.stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.is_etale_chart_germ_at.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import StacksFrontier.RingTheory.Henselian.Henselization.Defs
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale
import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence
import StacksFrontier.AlgebraicGeometry.Topologies.BigEtale.SmallEtaleFunctoriality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictHenselization
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.NeighborhoodsStalksPoints.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.SchemeLocalRings
import StacksFrontier.RingTheory.Henselian.StrictHenselization.BaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictHenselization
import TauCeti.RingTheory.StrictHenselization.Etale
import TauCeti.RingTheory.StrictHenselization.Henselian
import TauCeti.RingTheory.StrictHenselization.IndEtale
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictHenselizationLimit
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleRingedSite
import StacksFrontier.Algebra.Category.Ring.FilteredColimitComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StrictHenselizationConeLift
import StacksFrontier.CategoryTheory.Sites.Point.UniverseChange
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_map_flat_at_geometric_point
import Mathlib.CategoryTheory.Limits.Types.Colimits
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_point_etale_fiber_value_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.birational_principal_divisor_pushforward.germ_point_transport
import Hironaka.Scheme.Smooth.StandardChart
import StacksFrontier.Deformation.InfinitesimalAutomorphism.TangentTensor

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The étale object of `Y` attached to a scheme `W` with an open immersion `j : W ⟶ V`
followed by the chart `b`. -/
private noncomputable def chartGermObject {Y : StackInGroupoids.{u}} {V : Scheme.{u}}
    (b : StackInGroupoids.Hom (schemeStack V) Y) {W : Scheme.{u}} (j : W ⟶ V)
    (hW : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map j)).vcomp b)) :
    AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
  ⟨AlgSpace.ofScheme.obj W, (ofPresheafHom (yoneda.map j)).vcomp b, hW⟩

/-- An open immersion followed by an étale chart is an étale chart. -/
private lemma chartGermObject_isEtale {Y : StackInGroupoids.{u}} {V : Scheme.{u}}
    (b : StackInGroupoids.Hom (schemeStack V) Y)
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    {W : Scheme.{u}} (j : W ⟶ V) [IsOpenImmersion j] :
    IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map j)).vcomp b) :=
  compositionRepresentableEtale _ b
    (((isEtaleSpaceHom_iff _).1
      ((schemeYoneda_morphism_isEtale_iff V W j).1 inferInstance))) hb

set_option backward.isDefEq.respectTransparency false

/-- The morphism of étale objects of `Y` induced by a morphism `φ : W₁ ⟶ W₂` of schemes
over `V` between the chart objects of open immersions `j₁, j₂`. -/
private noncomputable def chartGermEtaleHom {Y : StackInGroupoids.{u}} {V : Scheme.{u}}
    (b : StackInGroupoids.Hom (schemeStack V) Y)
    {W₁ W₂ : Scheme.{u}} {j₁ : W₁ ⟶ V} {j₂ : W₂ ⟶ V} (φ : W₁ ⟶ W₂)
    (hφj : φ ≫ j₂ = j₁)
    (hW₁ : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map j₁)).vcomp b))
    (hW₂ : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map j₂)).vcomp b)) :
    chartGermObject b j₁ hW₁ ⟶ chartGermObject b j₂ hW₂ :=
  EtaleSiteHom.ofComponents (AlgSpace.ofScheme.map φ)
    (fun c h => (b.app ⟨c⟩).toFunctor.mapIso
      (eqToIso (congrArg (fun w : c.unop ⟶ V => ULift.up (Discrete.mk w))
        ((congrArg (h ≫ ·) hφj).symm.trans (Category.assoc h φ j₂).symm))))
    (by
      intro c c' u h
      have hnat_F₁ : (((chartGermObject b j₁ hW₁).v.naturality u.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk h))) =
          (b.app ⟨c'⟩).toFunctor.map
            (eqToHom (congrArg (fun w : c'.unop ⟶ V => ULift.up (Discrete.mk w))
              (Category.assoc u.unop h j₁))) ≫
          (b.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (h ≫ j₁))) := by
        dsimp only [chartGermObject]
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
        erw [Category.id_comp, Category.id_comp, Category.comp_id]
        change (b.app ⟨c'⟩).toFunctor.map _ ≫ _ = _
        congr 1
      have hnat_F₂ : (((chartGermObject b j₂ hW₂).v.naturality u.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk (h ≫ φ)))) =
          (b.app ⟨c'⟩).toFunctor.map
            (eqToHom (congrArg (fun w : c'.unop ⟶ V => ULift.up (Discrete.mk w))
              (Category.assoc u.unop (h ≫ φ) j₂))) ≫
          (b.naturality u.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((h ≫ φ) ≫ j₂))) := by
        dsimp only [chartGermObject]
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
        erw [Category.id_comp, Category.id_comp, Category.comp_id]
        change (b.app ⟨c'⟩).toFunctor.map _ ≫ _ = _
        congr 1
      erw [hnat_F₁, hnat_F₂]
      have hbase : ∀ (a₁ a₂ : c.unop ⟶ V) (ha : a₁ = a₂)
          (c₁ c₂ : c'.unop ⟶ V) (hc₁ : c₁ = u.unop ≫ a₁) (hc₂ : c₂ = u.unop ≫ a₂)
          (p : (ULift.up (Discrete.mk c₂)) ⟶ (ULift.up (Discrete.mk (u.unop ≫ a₂)))),
          ((b.app ⟨c'⟩).toFunctor.map
              (eqToHom (congrArg (fun w : c'.unop ⟶ V => ULift.up (Discrete.mk w)) hc₁)) ≫
            (b.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk a₁))) ≫
              (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map
                ((b.app ⟨c⟩).toFunctor.map
                  (eqToHom (congrArg (fun w : c.unop ⟶ V => ULift.up (Discrete.mk w)) ha))) =
            (b.app ⟨c'⟩).toFunctor.map
              (eqToHom (congrArg (fun w : c'.unop ⟶ V => ULift.up (Discrete.mk w))
                (hc₁.trans ((congrArg (u.unop ≫ ·) ha).trans hc₂.symm)))) ≫
              (b.app ⟨c'⟩).toFunctor.map p ≫
                (b.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk a₂)) := by
        intro a₁ a₂ ha c₁ c₂ hc₁ hc₂ p
        subst ha; subst hc₁; subst hc₂
        rw [Subsingleton.elim p (eqToHom rfl)]
        simp
      have hB : ((u.unop ≫ h) ≫ φ) ≫ j₂ = u.unop ≫ ((h ≫ φ) ≫ j₂) :=
        (Category.assoc (u.unop ≫ h) φ j₂).trans
          ((Category.assoc u.unop h (φ ≫ j₂)).trans
            (congrArg (u.unop ≫ ·) (Category.assoc h φ j₂).symm))
      have hmerge : ((chartGermObject b j₂ hW₂).v.app ⟨c'⟩).toFunctor.map
            (⟨by exact NatTrans.naturality_apply (AlgSpace.ofScheme.map φ).hom u h⟩ :
              (ULift.up (Discrete.mk ((u.unop ≫ h) ≫ φ))) ⟶
                (ULift.up (Discrete.mk (u.unop ≫ (h ≫ φ))))) ≫
            (b.app ⟨c'⟩).toFunctor.map
              (eqToHom (congrArg (fun w : c'.unop ⟶ V => ULift.up (Discrete.mk w))
                (Category.assoc u.unop (h ≫ φ) j₂))) =
          (b.app ⟨c'⟩).toFunctor.map
            (eqToHom (congrArg (fun w : c'.unop ⟶ V => ULift.up (Discrete.mk w)) hB)) := by
        have hStep : ((chartGermObject b j₂ hW₂).v.app ⟨c'⟩).toFunctor.map
              (⟨by exact NatTrans.naturality_apply (AlgSpace.ofScheme.map φ).hom u h⟩ :
                (ULift.up (Discrete.mk ((u.unop ≫ h) ≫ φ))) ⟶
                  (ULift.up (Discrete.mk (u.unop ≫ (h ≫ φ))))) =
            (b.app ⟨c'⟩).toFunctor.map
              (eqToHom (congrArg (fun w : c'.unop ⟶ V => ULift.up (Discrete.mk w))
                (congrArg (· ≫ j₂) (Category.assoc u.unop h φ)))) := by
          dsimp only [chartGermObject]
          change (b.app ⟨c'⟩).toFunctor.map _ = (b.app ⟨c'⟩).toFunctor.map _
          congr 1
        rw [hStep]
        simp only [← CategoryTheory.Functor.map_comp, eqToHom_trans]
      simp only [Functor.mapIso_hom]
      rw [reassoc_of% hmerge]
      exact hbase (h ≫ j₁) ((h ≫ φ) ≫ j₂)
        ((congrArg (h ≫ ·) hφj).symm.trans (Category.assoc h φ j₂).symm)
        ((u.unop ≫ h) ≫ j₁) (((u.unop ≫ h) ≫ φ) ≫ j₂)
        (Category.assoc _ _ _) hB _)

/-- The pointed value in the geometric fiber attached to a lift `l`. -/
private noncomputable def chartGermPoint {Y : StackInGroupoids.{u}} {x : GeometricPoint Y}
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) Y)
    (t : Spec (CommRingCat.of x.K) ⟶ V)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    {W : Scheme.{u}} (j : W ⟶ V) (hW : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map j)).vcomp b))
    (l : Spec (CommRingCat.of x.K) ⟶ W) (hl : l ≫ j = t) :
    geometricPointEtaleFiberValue x.point (chartGermObject b j hW) :=
  { fst := Discrete.mk ()
    snd := ULift.up (Discrete.mk l)
    iso := ηT.symm ≪≫ (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.mapIso
      (eqToIso (congrArg (fun k => ULift.up (Discrete.mk k)) hl.symm)) }

/-- The image in the stalk at `p` of a global function on a chart open, at the point
attached to the lift `l`. -/
private noncomputable def chartGermImage {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {x : GeometricPoint Y} (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) Y)
    (t : Spec (CommRingCat.of x.K) ⟶ V)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    {W : Scheme.{u}} (j : W ⟶ V)
    (hW : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map j)).vcomp b))
    (l : Spec (CommRingCat.of x.K) ⟶ W) (hl : l ≫ j = t)
    (s : globalFunctions (yoneda.obj W)) :
    ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
      (structureSheafCommRing Y.toSchPseudofunctor)) :=
  let C : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := chartGermObject b j hW
  let z : geometricPointEtaleFiberValue x.point C := chartGermPoint b t ηT j hW l hl
  let q := e.inv.app C (cast (congrArg (fun F => F.obj C)
    (geometricPointEtaleFiber_eq_functor x.point)).symm z)
  (p.toPresheafFiber C q (structureSheafCommRing Y.toSchPseudofunctor).obj).hom
    (((CategoryTheory.toSheafify (etaleTopology Y.toSchPseudofunctor)
      (structurePresheaf Y.toSchPseudofunctor)).app (op C)).hom s)

/-- Transport of the pointed lift along `chartGermEtaleHom` is the pointed lift at the
target chart. -/
private lemma chartGermPoint_map {Y : StackInGroupoids.{u}} {x : GeometricPoint Y}
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) Y)
    (t : Spec (CommRingCat.of x.K) ⟶ V)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    {W₁ W₂ : Scheme.{u}} {j₁ : W₁ ⟶ V} {j₂ : W₂ ⟶ V} (φ : W₁ ⟶ W₂)
    (hφj : φ ≫ j₂ = j₁)
    (hW₁ : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map j₁)).vcomp b))
    (hW₂ : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map j₂)).vcomp b))
    {l₁ : Spec (CommRingCat.of x.K) ⟶ W₁} {l₂ : Spec (CommRingCat.of x.K) ⟶ W₂}
    (hl₁ : l₁ ≫ j₁ = t) (hl₂ : l₂ ≫ j₂ = t) (hφl : l₁ ≫ φ = l₂) :
    geometricPointEtaleFiberMap x.point (chartGermEtaleHom b φ hφj hW₁ hW₂)
      (chartGermPoint b t ηT j₁ hW₁ l₁ hl₁) =
    chartGermPoint b t ηT j₂ hW₂ l₂ hl₂ := by
  have hsnd : (geometricPointEtaleFiberMap x.point (chartGermEtaleHom b φ hφj hW₁ hW₂)
        (chartGermPoint b t ηT j₁ hW₁ l₁ hl₁)).snd =
      (chartGermPoint b t ηT j₂ hW₂ l₂ hl₂).snd := by
    rw [geometricPointEtaleFiberMap_snd]
    have hdown : (chartGermPoint b t ηT j₁ hW₁ l₁ hl₁).snd.down.as = l₁ := rfl
    have hdown₂ : (chartGermPoint b t ηT j₂ hW₂ l₂ hl₂).snd =
        ULift.up (Discrete.mk l₂) := rfl
    rw [hdown, hdown₂]
    congr 2 <;> exact hφl
  apply geometricPointEtaleFiberValue_ext hsnd
  rw [geometricPointEtaleFiberMap_iso_hom]
  have h1iso : (chartGermPoint b t ηT j₁ hW₁ l₁ hl₁).iso.hom =
      ηT.inv ≫ (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map
        (eqToHom (congrArg (fun w : Spec (CommRingCat.of x.K) ⟶ V =>
          ULift.up (Discrete.mk w)) hl₁.symm)) := rfl
  have h2iso : (chartGermPoint b t ηT j₂ hW₂ l₂ hl₂).iso.hom =
      ηT.inv ≫ (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map
        (eqToHom (congrArg (fun w : Spec (CommRingCat.of x.K) ⟶ V =>
          ULift.up (Discrete.mk w)) hl₂.symm)) := rfl
  simp only [h1iso, h2iso]
  have hα : (EtaleSiteHom.α (chartGermEtaleHom b φ hφj hW₁ hW₂)
        (op (Spec (CommRingCat.of x.K)))
        (chartGermPoint b t ηT j₁ hW₁ l₁ hl₁).snd.down.as).hom =
      (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map
        (eqToHom (congrArg (fun w : Spec (CommRingCat.of x.K) ⟶ V =>
          ULift.up (Discrete.mk w))
          ((congrArg ((chartGermPoint b t ηT j₁ hW₁ l₁ hl₁).snd.down.as ≫ ·)
            hφj).symm.trans
            (Category.assoc (chartGermPoint b t ηT j₁ hW₁ l₁ hl₁).snd.down.as φ j₂).symm))) := by
    change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (chartGermEtaleHom b φ hφj hW₁ hW₂).iso
        ⟨op (Spec (CommRingCat.of x.K))⟩)).hom).app
          (ULift.up (Discrete.mk (chartGermPoint b t ηT j₁ hW₁ l₁ hl₁).snd.down.as)) = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  rw [hα]
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, eqToHom_trans]
  have hlast : ((chartGermObject b j₂ hW₂).v.app
        ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map
        (eqToHom ((geometricPointEtaleFiberMap_snd x.point
          (chartGermEtaleHom b φ hφj hW₁ hW₂)
          (chartGermPoint b t ηT j₁ hW₁ l₁ hl₁)).symm.trans hsnd)) =
      (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map
        (eqToHom (congrArg (fun w : Spec (CommRingCat.of x.K) ⟶ W₂ =>
          ULift.up (Discrete.mk (w ≫ j₂))) hφl)) := by
    change (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map
      (((ofPresheafHom (yoneda.map j₂)).app
        ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map (eqToHom _)) = _
    congr 1
  rw [hlast]
  simp only [← CategoryTheory.Functor.map_comp, eqToHom_trans] <;> try congr 3

/-- The chart germ image is compatible with restriction along a morphism of chart opens. -/
private lemma chartGermImage_restrict {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {x : GeometricPoint Y} (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) Y)
    (t : Spec (CommRingCat.of x.K) ⟶ V)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    {W₁ W₂ : Scheme.{u}} {j₁ : W₁ ⟶ V} {j₂ : W₂ ⟶ V} (φ : W₁ ⟶ W₂)
    (hφj : φ ≫ j₂ = j₁)
    (hW₁ : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map j₁)).vcomp b))
    (hW₂ : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map j₂)).vcomp b))
    {l₁ : Spec (CommRingCat.of x.K) ⟶ W₁} {l₂ : Spec (CommRingCat.of x.K) ⟶ W₂}
    (hl₁ : l₁ ≫ j₁ = t) (hl₂ : l₂ ≫ j₂ = t) (hφl : l₁ ≫ φ = l₂)
    (s₂ : globalFunctions (yoneda.obj W₂)) :
    chartGermImage p e b t ηT j₁ hW₁ l₁ hl₁ (globalFunctionsMap (yoneda.map φ) s₂) =
      chartGermImage p e b t ηT j₂ hW₂ l₂ hl₂ s₂ := by
  dsimp only [chartGermImage]
  set C₁ := chartGermObject b j₁ hW₁ with hC₁
  set C₂ := chartGermObject b j₂ hW₂ with hC₂
  set z₁ := chartGermPoint b t ηT j₁ hW₁ l₁ hl₁ with hz₁
  set z₂ := chartGermPoint b t ηT j₂ hW₂ l₂ hl₂ with hz₂
  set α := chartGermEtaleHom b φ hφj hW₁ hW₂ with hαdef
  set q₁ := e.inv.app C₁ (cast (congrArg (fun F => F.obj C₁)
    (geometricPointEtaleFiber_eq_functor x.point)).symm z₁) with hq₁def
  set q₂ := e.inv.app C₂ (cast (congrArg (fun F => F.obj C₂)
    (geometricPointEtaleFiber_eq_functor x.point)).symm z₂) with hq₂def
  have hz : geometricPointEtaleFiberMap x.point α z₁ = z₂ :=
    chartGermPoint_map b t ηT φ hφj hW₁ hW₂ hl₁ hl₂ hφl
  have hq : p.fiber.map α q₁ = q₂ := by
    have hnat := ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) => X)
      (e.inv.naturality α)
      (cast (congrArg (fun F => F.obj C₁)
        (geometricPointEtaleFiber_eq_functor x.point)).symm z₁)
    simp only [ConcreteCategory.comp_apply] at hnat
    have hcast := (Stacks.Deformation.cast_functor_map
      (geometricPointEtaleFiber_eq_functor x.point).symm α z₁).symm
    rw [hcast] at hnat
    have hnat2 : e.inv.app C₂ (cast (congrArg (fun F => F.obj C₂)
          (geometricPointEtaleFiber_eq_functor x.point)).symm
          (geometricPointEtaleFiberMap x.point α z₁)) =
        p.fiber.map α (e.inv.app C₁ (cast (congrArg (fun F => F.obj C₁)
          (geometricPointEtaleFiber_eq_functor x.point)).symm z₁)) := hnat
    rw [hz] at hnat2
    exact hnat2.symm
  have hsh : ((CategoryTheory.toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor)).app (op C₁)).hom
        (globalFunctionsMap (yoneda.map φ) s₂) =
      ((structureSheafCommRing Y.toSchPseudofunctor).obj.map α.op).hom
        (((CategoryTheory.toSheafify (etaleTopology Y.toSchPseudofunctor)
          (structurePresheaf Y.toSchPseudofunctor)).app (op C₂)).hom s₂) := by
    have hnat := ConcreteCategory.congr_hom (CC := fun X : CommRingCat.{u + 1} => X)
      ((CategoryTheory.toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor)).naturality α.op) s₂
    have hmap : ((structurePresheaf Y.toSchPseudofunctor).map α.op).hom s₂ =
        globalFunctionsMap (yoneda.map φ) s₂ := by
      rw [structurePresheaf_map_hom]
      congr 1
    rw [← hmap]
    exact hnat
  have hw := ConcreteCategory.congr_hom (CC := fun X : CommRingCat.{u + 1} => X)
    (p.toPresheafFiber_w α q₁ (structureSheafCommRing Y.toSchPseudofunctor).obj)
    (((CategoryTheory.toSheafify (etaleTopology Y.toSchPseudofunctor)
      (structurePresheaf Y.toSchPseudofunctor)).app (op C₂)).hom s₂)
  rw [hq] at hw
  rw [hsh]
  exact hw

private lemma chartGermCastEqToHom {X Y : CommRingCat.{u}} (h : X = Y) (t : ↥X) :
    (eqToHom h).hom t = cast (congrArg (fun Z : CommRingCat.{u} => ↥Z) h) t := by
  subst h
  rfl

/-- Restriction of sections along an inclusion of opens, transported to the open
subschemes. -/
private lemma chartGermOpensΓMap {V : Scheme.{u}} {A B : V.Opens} (i : A ⟶ B)
    (liftAB : A.toScheme ⟶ B.toScheme) (hliftAB : liftAB ≫ B.ι = A.ι)
    (t : ↥(V.presheaf.obj (op B))) :
    (Scheme.Γ.map liftAB.op).hom
        (cast (congrArg (fun W => ↥(V.presheaf.obj (op W)))
          (Scheme.Opens.ι_image_top (U := B)).symm) t) =
      cast (congrArg (fun W => ↥(V.presheaf.obj (op W)))
        (Scheme.Opens.ι_image_top (U := A)).symm) ((V.presheaf.map i.op).hom t) := by
  have hcast : ∀ (U : V.Opens) (t : ↥(V.presheaf.obj (op U))),
      cast (congrArg (fun W => ↥(V.presheaf.obj (op W)))
          (Scheme.Opens.ι_image_top (U := U)).symm) t =
        ((U.ι).appLE U ⊤ (Scheme.Opens.ι_preimage_self (U := U)).ge).hom t := by
    intro U t
    have step1 : cast (congrArg (fun W => ↥(V.presheaf.obj (op W)))
          (Scheme.Opens.ι_image_top (U := U)).symm) t =
        (eqToHom (congrArg (fun W => V.presheaf.obj (op W))
          (Scheme.Opens.ι_image_top (U := U)).symm)).hom t :=
      (chartGermCastEqToHom _ t).symm
    have h1 : (eqToHom (congrArg (fun W => V.presheaf.obj (op W))
          (Scheme.Opens.ι_image_top (U := U)).symm)) =
        V.presheaf.map (eqToHom (congrArg Opposite.op
          (Scheme.Opens.ι_image_top (U := U)).symm)) :=
      (eqToHom_map V.presheaf _).symm
    rw [step1, h1, Scheme.Opens.ι_appLE]
    congr 2
  rw [hcast B t, hcast A ((V.presheaf.map i.op).hom t), Scheme.Γ_map_op]
  have e₂ : (⊤ : A.toScheme.Opens) ≤ liftAB ⁻¹ᵁ ⊤ := by simp
  have happTop : liftAB.appTop = liftAB.appLE ⊤ ⊤ e₂ := by
    have heq : (liftAB ⁻¹ᵁ (⊤ : B.toScheme.Opens)) = ⊤ := by
      apply TopologicalSpace.Opens.ext
      simp
    rw [Scheme.Hom.appLE,
      show homOfLE e₂ = eqToHom heq.symm from Subsingleton.elim _ _,
      eqToHom_op, eqToHom_map]
    exact (Category.comp_id _).symm
  rw [happTop]
  have hcomp : (liftAB.appLE ⊤ ⊤ e₂).hom
        (((B.ι).appLE B ⊤ (Scheme.Opens.ι_preimage_self (U := B)).ge).hom t) =
      ((liftAB ≫ B.ι).appLE B ⊤
        (e₂.trans
          ((TopologicalSpace.Opens.map liftAB.base).map
            (homOfLE (Scheme.Opens.ι_preimage_self (U := B)).ge)).le)).hom t := by
    have h := ConcreteCategory.congr_hom (CC := fun X : CommRingCat.{u} => X)
      (Scheme.Hom.appLE_comp_appLE liftAB B.ι B ⊤ ⊤
        (Scheme.Opens.ι_preimage_self (U := B)).ge e₂) t
    simpa only [ConcreteCategory.comp_apply] using h
  simp only [hliftAB] at hcomp
  show (liftAB.appLE ⊤ ⊤ e₂).hom
      (((B.ι).appLE B ⊤ (Scheme.Opens.ι_preimage_self (U := B)).ge).hom t) =
    ((A.ι).appLE A ⊤ (Scheme.Opens.ι_preimage_self (U := A)).ge).hom
      ((V.presheaf.map i.op).hom t)
  rw [hcomp, Scheme.Opens.ι_appLE, Scheme.Opens.ι_appLE]
  simp only [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
  congr 2

private lemma chartGermTopIsoInv_eq_cast {V : Scheme.{u}} (U : V.Opens)
    (t : ↥(V.presheaf.obj (op U))) :
    U.topIso.inv.hom t =
      cast (congrArg (fun W : V.Opens => ↥(V.presheaf.obj (op W)))
        (Scheme.Opens.ι_image_top (U := U)).symm) t := by
  rw [Scheme.Opens.topIso_inv, eqToHom_op, eqToHom_map, chartGermCastEqToHom]

private lemma chartGermOpensΓMapTopIso {V : Scheme.{u}} {A B : V.Opens} (i : A ⟶ B)
    (liftAB : A.toScheme ⟶ B.toScheme) (hliftAB : liftAB ≫ B.ι = A.ι)
    (t : ↥(V.presheaf.obj (op B))) :
    (Scheme.Γ.map liftAB.op).hom (B.topIso.inv.hom t) =
      A.topIso.inv.hom ((V.presheaf.map i.op).hom t) := by
  rw [chartGermTopIsoInv_eq_cast B t,
    chartGermTopIsoInv_eq_cast A ((V.presheaf.map i.op).hom t)]
  exact chartGermOpensΓMap i liftAB hliftAB t

/-- For an open immersion `j`, the section over `j.opensRange` obtained from a global
section on the source by `topIso` restricts along `j.appLE` to the original section. -/
private lemma chartGermOpenImmersion_appLE_topIso {W V : Scheme.{u}} (j : W ⟶ V)
    [IsOpenImmersion j] (s : ↥(Scheme.Γ.obj (op W))) :
    (j.appLE j.opensRange ⊤ (by simp : (⊤ : W.Opens) ≤ j ⁻¹ᵁ j.opensRange)).hom
        (j.opensRange.topIso.hom ((Scheme.Γ.map j.isoOpensRange.inv.op).hom s)) = s := by
  set R := j.opensRange with hRdef
  set eR : (⊤ : W.Opens) ≤ j ⁻¹ᵁ R := by simp [hRdef]
  set e1 : (⊤ : R.toScheme.Opens) ≤
      (TopologicalSpace.Opens.map R.ι.base).obj R := by simp
  set e2 : (⊤ : W.Opens) ≤
      (TopologicalSpace.Opens.map j.isoOpensRange.hom.base).obj ⊤ := by simp
  have hcomp := Scheme.Hom.appLE_comp_appLE j.isoOpensRange.hom R.ι R ⊤ ⊤ e1 e2
  have hj : j.isoOpensRange.hom ≫ R.ι = j := Scheme.Hom.isoOpensRange_hom_ι j
  simp only [hj] at hcomp
  have hι : R.ι.appLE R ⊤ e1 = R.topIso.inv := by
    simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]
    congr 1
  have happiso : j.isoOpensRange.hom.appLE ⊤ ⊤ e2 =
      Scheme.Γ.map j.isoOpensRange.hom.op := by
    rw [Scheme.Γ_map_op]
    exact (Scheme.Hom.app_eq_appLE j.isoOpensRange.hom).symm
  rw [hι, happiso] at hcomp
  set xg : ↥(Scheme.Γ.obj (op R.toScheme)) :=
    (Scheme.Γ.map j.isoOpensRange.inv.op).hom s with hxg
  have hΓinv : R.topIso.inv.hom (R.topIso.hom xg) = xg := by
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using
      ConcreteCategory.congr_hom (CC := fun X : CommRingCat.{u} => X) R.topIso.hom_inv_id xg
  have hΓ : (Scheme.Γ.map j.isoOpensRange.hom.op).hom xg = s := by
    have hcompΓ : Scheme.Γ.map j.isoOpensRange.inv.op ≫
        Scheme.Γ.map j.isoOpensRange.hom.op = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, ← op_comp, Iso.hom_inv_id, op_id,
        CategoryTheory.Functor.map_id]
    have h := ConcreteCategory.congr_hom (CC := fun X : CommRingCat.{u} => X) hcompΓ s
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply, hxg] using h
  have hkey := ConcreteCategory.congr_hom (CC := fun X : CommRingCat.{u} => X) hcomp
    (R.topIso.hom xg)
  simp only [ConcreteCategory.comp_apply] at hkey
  rw [hΓinv] at hkey
  exact hkey.symm.trans hΓ

/-- For an open immersion `j`, the stalk map sends the germ over `j.opensRange` of the
transferred global section to the germ of the original global section. -/
private lemma chartGermOpenImmersion_stalkMap_germ_topIso {W V : Scheme.{u}} (j : W ⟶ V)
    [IsOpenImmersion j] (x : ↥W) (s : ↥(Scheme.Γ.obj (op W)))
    (hxR : j x ∈ j.opensRange) :
    (j.stalkMap x).hom
        ((V.presheaf.germ j.opensRange (j x) hxR).hom
          (j.opensRange.topIso.hom ((Scheme.Γ.map j.isoOpensRange.inv.op).hom s))) =
      (W.presheaf.germ ⊤ x (by trivial)).hom s := by
  set R := j.opensRange with hRdef
  set eR : (⊤ : W.Opens) ≤ j ⁻¹ᵁ R := by simp [hRdef]
  set ŝ := R.topIso.hom ((Scheme.Γ.map j.isoOpensRange.inv.op).hom s) with hŝdef
  have happ : (j.appLE R ⊤ eR).hom ŝ = s :=
    chartGermOpenImmersion_appLE_topIso j s
  have hmap : (W.presheaf.map (homOfLE eR).op).hom ((j.app R).hom ŝ) = s := by
    simpa only [Scheme.Hom.appLE, ConcreteCategory.comp_apply] using happ
  calc (j.stalkMap x).hom ((V.presheaf.germ R (j x) hxR).hom ŝ)
      = (W.presheaf.germ (j ⁻¹ᵁ R) x hxR).hom ((j.app R).hom ŝ) :=
        Scheme.Hom.germ_stalkMap_apply j R x hxR ŝ
    _ = (W.presheaf.germ ⊤ x (by trivial)).hom
          ((W.presheaf.map (homOfLE eR).op).hom ((j.app R).hom ŝ)) :=
        (TopCat.Presheaf.germ_res_apply W.presheaf (homOfLE eR) x (by trivial)
          ((j.app R).hom ŝ)).symm
    _ = (W.presheaf.germ ⊤ x (by trivial)).hom s := by rw [hmap]

/-- The chart germ image of a section depends only on its germ at the lift. -/
private lemma chartGermImage_independent {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {x : GeometricPoint Y} (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) Y)
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (t : Spec (CommRingCat.of x.K) ⟶ V)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (ξ : ↥(Spec (CommRingCat.of x.K))) (y : ↥V) (hy₀ : t ξ = y)
    (U : V.Opens) (hU : y ∈ U) (sU : V.presheaf.obj (op U))
    (a : ↥(V.presheaf.stalk y))
    (hgermU : (V.presheaf.germ U y hU).hom sU = a)
    {W : Scheme.{u}} (j : W ⟶ V) [IsOpenImmersion j]
    (l : Spec (CommRingCat.of x.K) ⟶ W) (hl : l ≫ j = t) (hy : j (l ξ) = y)
    (hW : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map j)).vcomp b))
    (s : globalFunctions (yoneda.obj W))
    (H : (j.stalkMap (l ξ)).hom (cast (congrArg (fun v => ↥(V.presheaf.stalk v)) hy.symm) a) =
      (W.presheaf.germ ⊤ (l ξ) (by trivial)).hom
        (s.1 ((yoneda.obj W).elementsMk (op W) (𝟙 W)))) :
    chartGermImage p e b t ηT U.ι (chartGermObject_isEtale b hb U.ι)
        (IsOpenImmersion.lift U.ι t (by
          intro z hz
          obtain ⟨ξ', rfl⟩ := hz
          have hξ' : ξ' = ξ := Subsingleton.elim ξ' ξ
          subst hξ'
          exact ⟨⟨y, hU⟩, hy₀.symm⟩))
        (IsOpenImmersion.lift_fac U.ι t _)
        ((representedGlobalSectionsEvaluation U.toScheme).symm (U.topIso.inv.hom sU)) =
      chartGermImage p e b t ηT j hW l hl s := by
  subst hy
  set s_sect := s.1 ((yoneda.obj W).elementsMk (op W) (𝟙 W)) with hs_sect
  change (j.stalkMap (l ξ)).hom a =
    (W.presheaf.germ ⊤ (l ξ) (by trivial)).hom s_sect at H
  set R := j.opensRange with hRdef
  have hRmem : (j (l ξ)) ∈ R := by
    rw [hRdef, Scheme.Hom.mem_opensRange]
    exact ⟨l ξ, rfl⟩
  set ŝ := R.topIso.hom ((Scheme.Γ.map j.isoOpensRange.inv.op).hom s_sect) with hŝdef
  have hinj : Function.Injective (j.stalkMap (l ξ)).hom := by
    haveI : IsIso (j.stalkMap (l ξ)) :=
      (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 (l ξ)
    exact (ConcreteCategory.isIso_iff_bijective (j.stalkMap (l ξ))).mp inferInstance |>.1
  have hgermR : (V.presheaf.germ R (j (l ξ)) hRmem).hom ŝ = a := by
    apply hinj
    rw [H]
    exact chartGermOpenImmersion_stalkMap_germ_topIso j (l ξ) s_sect hRmem
  obtain ⟨V0, hV0y, iU, iR, heq0⟩ :=
    V.presheaf.germ_eq (j (l ξ)) hU hRmem sU ŝ (hgermU.trans hgermR.symm)
  have heq : (V.presheaf.map iU.op).hom sU = (V.presheaf.map iR.op).hom ŝ := heq0
  set inclR : (Scheme.Opens.toScheme V0) ⟶ R.toScheme := IsOpenImmersion.lift R.ι (Scheme.Opens.ι V0)
    ((Scheme.Opens.range_ι V0).le.trans
      ((SetLike.coe_subset_coe.mpr iR.le).trans (Scheme.Opens.range_ι R).ge)) with hinclR
  set inclU : (Scheme.Opens.toScheme V0) ⟶ U.toScheme := IsOpenImmersion.lift U.ι (Scheme.Opens.ι V0)
    ((Scheme.Opens.range_ι V0).le.trans
      ((SetLike.coe_subset_coe.mpr iU.le).trans (Scheme.Opens.range_ι U).ge)) with hinclU
  have hinclR_fac : inclR ≫ R.ι = (Scheme.Opens.ι V0) := IsOpenImmersion.lift_fac _ _ _
  have hinclU_fac : inclU ≫ U.ι = (Scheme.Opens.ι V0) := IsOpenImmersion.lift_fac _ _ _
  set φ_W : (Scheme.Opens.toScheme V0) ⟶ W := IsOpenImmersion.lift j (Scheme.Opens.ι V0)
    ((Scheme.Opens.range_ι V0).le.trans
      ((SetLike.coe_subset_coe.mpr iR.le).trans
        (fun z hz => Scheme.Hom.mem_opensRange.mp hz))) with hφWdef
  have hφWj : φ_W ≫ j = (Scheme.Opens.ι V0) := IsOpenImmersion.lift_fac _ _ _
  have hφW : φ_W = inclR ≫ j.isoOpensRange.inv :=
    (IsOpenImmersion.lift_uniq j (Scheme.Opens.ι V0) _ (inclR ≫ j.isoOpensRange.inv)
      (by rw [Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]; exact hinclR_fac)).symm
  have hrange_l0 : Set.range (⇑l) ⊆ Set.range (⇑φ_W) := by
    intro z hz
    obtain ⟨ξ', rfl⟩ := hz
    have hξ' : ξ' = ξ := Subsingleton.elim ξ' ξ
    rw [hξ']
    refine ⟨⟨j (l ξ), hV0y⟩, ?_⟩
    have hOpenEmb : Topology.IsOpenEmbedding (⇑j) :=
      (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).1
    apply hOpenEmb.injective
    show (φ_W ≫ j) ⟨j (l ξ), hV0y⟩ = j (l ξ)
    simp only [hφWj, Scheme.Opens.ι_apply]
  set l0 : Spec (CommRingCat.of x.K) ⟶ (Scheme.Opens.toScheme V0) :=
    IsOpenImmersion.lift φ_W l hrange_l0 with hl0def
  have hl0 : l0 ≫ φ_W = l := IsOpenImmersion.lift_fac _ _ _
  have hl0V : l0 ≫ (Scheme.Opens.ι V0) = t := by rw [← hφWj, ← Category.assoc, hl0, hl]
  set sectionU := U.topIso.inv.hom sU with hsectionU
  set sUg := (representedGlobalSectionsEvaluation U.toScheme).symm sectionU with hsUg
  have hŝinv : R.topIso.inv.hom ŝ =
      (Scheme.Γ.map j.isoOpensRange.inv.op).hom s_sect := by
    rw [hŝdef]
    exact ConcreteCategory.congr_hom (CC := fun X : CommRingCat.{u} => X)
      R.topIso.hom_inv_id ((Scheme.Γ.map j.isoOpensRange.inv.op).hom s_sect)
  have hevalW : (Scheme.Γ.map φ_W.op).hom s_sect =
      (Scheme.Opens.topIso V0).inv.hom ((V.presheaf.map iR.op).hom ŝ) := by
    calc (Scheme.Γ.map φ_W.op).hom s_sect
        = (Scheme.Γ.map inclR.op).hom ((Scheme.Γ.map j.isoOpensRange.inv.op).hom s_sect) := by
          rw [hφW]
          simp only [op_comp, CategoryTheory.Functor.map_comp,
            ConcreteCategory.comp_apply] <;> rfl
      _ = (Scheme.Γ.map inclR.op).hom (R.topIso.inv.hom ŝ) := by rw [hŝinv]
      _ = (Scheme.Opens.topIso V0).inv.hom ((V.presheaf.map iR.op).hom ŝ) :=
          chartGermOpensΓMapTopIso iR inclR hinclR_fac ŝ
  have hevalU : (Scheme.Γ.map inclU.op).hom sectionU =
      (Scheme.Opens.topIso V0).inv.hom ((V.presheaf.map iU.op).hom sU) :=
    chartGermOpensΓMapTopIso iU inclU hinclU_fac sU
  have hsect : globalFunctionsMap (yoneda.map φ_W) s =
      globalFunctionsMap (yoneda.map inclU) sUg := by
    apply (representedGlobalSectionsEvaluation (Scheme.Opens.toScheme V0)).injective
    rw [representedGlobalSectionsEvaluation_apply, representedGlobalSectionsEvaluation_apply,
      globalFunctionsMap_apply_val, globalFunctionsMap_apply_val]
    have hmapElW : (NatTrans.mapElements (yoneda.map φ_W)).obj
        ((yoneda.obj (Scheme.Opens.toScheme V0)).elementsMk (op (Scheme.Opens.toScheme V0)) (𝟙 (Scheme.Opens.toScheme V0))) =
        (yoneda.obj W).elementsMk (op (Scheme.Opens.toScheme V0)) φ_W := by
      simp [NatTrans.mapElements]
    have hmapElU : (NatTrans.mapElements (yoneda.map inclU)).obj
        ((yoneda.obj (Scheme.Opens.toScheme V0)).elementsMk (op (Scheme.Opens.toScheme V0)) (𝟙 (Scheme.Opens.toScheme V0))) =
        (yoneda.obj U.toScheme).elementsMk (op (Scheme.Opens.toScheme V0)) inclU := by
      simp [NatTrans.mapElements]
    have eW : s.1 ((NatTrans.mapElements (yoneda.map φ_W)).obj
        ((yoneda.obj (Scheme.Opens.toScheme V0)).elementsMk (op (Scheme.Opens.toScheme V0))
          (𝟙 (Scheme.Opens.toScheme V0)))) =
        s.1 ((yoneda.obj W).elementsMk (op (Scheme.Opens.toScheme V0)) φ_W) := by
      congr 1
    have eU : sUg.1 ((NatTrans.mapElements (yoneda.map inclU)).obj
        ((yoneda.obj (Scheme.Opens.toScheme V0)).elementsMk (op (Scheme.Opens.toScheme V0))
          (𝟙 (Scheme.Opens.toScheme V0)))) =
        sUg.1 ((yoneda.obj U.toScheme).elementsMk (op (Scheme.Opens.toScheme V0)) inclU) := by
      congr 1
    rw [eW, eU]
    have hflatW : (Scheme.Γ.map φ_W.op).hom s_sect =
        s.1 ((yoneda.obj W).elementsMk (op (Scheme.Opens.toScheme V0)) φ_W) :=
      s.2 (j := (yoneda.obj W).elementsMk (op W) (𝟙 W))
        (j' := (yoneda.obj W).elementsMk (op (Scheme.Opens.toScheme V0)) φ_W)
        { hom := φ_W.op, map_val := by simp }
    have hsec : sUg.1 ((yoneda.obj U.toScheme).elementsMk (op U.toScheme)
        (𝟙 U.toScheme)) = sectionU := by
      rw [hsUg, ← representedGlobalSectionsEvaluation_apply]
      exact RingEquiv.apply_symm_apply _ _
    have hflatU : (Scheme.Γ.map inclU.op).hom sectionU =
        sUg.1 ((yoneda.obj U.toScheme).elementsMk (op (Scheme.Opens.toScheme V0)) inclU) := by
      rw [← hsec]
      exact sUg.2 (j := (yoneda.obj U.toScheme).elementsMk (op U.toScheme) (𝟙 U.toScheme))
        (j' := (yoneda.obj U.toScheme).elementsMk (op (Scheme.Opens.toScheme V0)) inclU)
        { hom := inclU.op, map_val := by simp }
    rw [← hflatW, hevalW, ← hflatU, hevalU, heq]
  rw [← chartGermImage_restrict p e b t ηT inclU hinclU_fac
      (chartGermObject_isEtale b hb (Scheme.Opens.ι V0)) (chartGermObject_isEtale b hb U.ι) hl0V
      (IsOpenImmersion.lift_fac U.ι t _)
      (IsOpenImmersion.lift_uniq U.ι t _ (l0 ≫ inclU)
        (by rw [Category.assoc, hinclU_fac, hl0V])) sUg, ← hsect]
  exact chartGermImage_restrict p e b t ηT φ_W hφWj (chartGermObject_isEtale b hb (Scheme.Opens.ι V0)) hW
    hl0V hl hl0 s

/-- The stalk map of an open inclusion sends the germ of a section over `U` to the germ
over the top open of its `topIso.inv` section. -/
private lemma chartGermOpensStalkMapGerm {V : Scheme.{u}} (U : V.Opens)
    (pt : ↥U.toScheme) (sU : ↥(V.presheaf.obj (op U))) :
    (U.ι.stalkMap pt).hom
        ((V.presheaf.germ U (U.ι pt)
          (by rw [Scheme.Opens.ι_apply]; exact pt.2)).hom sU) =
      (U.toScheme.presheaf.germ ⊤ pt (by trivial)).hom (U.topIso.inv.hom sU) := by
  set e : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := by simp
  have hptU : U.ι pt ∈ U := by
    rw [Scheme.Opens.ι_apply]
    exact pt.2
  calc (U.ι.stalkMap pt).hom
        ((V.presheaf.germ U (U.ι pt) hptU).hom sU)
      = (U.toScheme.presheaf.germ (U.ι ⁻¹ᵁ U) pt hptU).hom ((U.ι.app U).hom sU) :=
        Scheme.Hom.germ_stalkMap_apply U.ι U pt hptU sU
    _ = (U.toScheme.presheaf.germ ⊤ pt (by trivial)).hom
          ((U.toScheme.presheaf.map (homOfLE e).op).hom ((U.ι.app U).hom sU)) :=
        (TopCat.Presheaf.germ_res_apply U.toScheme.presheaf (homOfLE e) pt (by trivial)
          ((U.ι.app U).hom sU)).symm
    _ = (U.toScheme.presheaf.germ ⊤ pt (by trivial)).hom (U.topIso.inv.hom sU) := by
        congr 1
        have happ : (U.ι.appLE U ⊤ e).hom sU =
            ((U.toScheme.presheaf.map (homOfLE e).op).hom ((U.ι.app U).hom sU)) := by
          simpa only [Scheme.Hom.appLE, ConcreteCategory.comp_apply]
        rw [← happ]
        rw [AlgebraicGeometry.ι_appLE_top_eq_topIso_inv U e]

/-- Germ condition for an open subscheme chart at a point above `y`, for the global
function represented by a section over the open. -/
lemma chartGermOpensGermCondition {V : Scheme.{u}} (U : V.Opens)
    {y : ↥V} (hU : y ∈ U) (sU : ↥(V.presheaf.obj (op U))) (a : ↥(V.presheaf.stalk y))
    (hgermU : (V.presheaf.germ U y hU).hom sU = a)
    (pt : ↥U.toScheme) (hy : U.ι pt = y) :
    (U.ι.stalkMap pt).hom
        (cast (congrArg (fun v : ↥V => ↥(V.presheaf.stalk v)) hy.symm) a) =
      (U.toScheme.presheaf.germ ⊤ pt (by trivial)).hom
        (((representedGlobalSectionsEvaluation U.toScheme).symm
          (U.topIso.inv.hom sU)).1
            ((yoneda.obj U.toScheme).elementsMk (op U.toScheme)
              (𝟙 U.toScheme))) := by
  have hp : U.ι pt ∈ U := by
    rw [Scheme.Opens.ι_apply]
    exact pt.2
  have hcast : cast (congrArg (fun v : ↥V => ↥(V.presheaf.stalk v)) hy.symm) a =
      (V.presheaf.germ U (U.ι pt) hp).hom sU := by
    rw [← hgermU]
    -- cast germ_y = (germ_y ≫ eqToIso.inv).hom = germ_(ι pt) via germ_point_transport
    refine Eq.trans ?_ (Eq.trans (congrArg (fun f => f.hom sU)
        (HodgeAtoms.germ_point_transport (C := CommRingCat.{u}) V.presheaf U y
          (U.ι pt) hy hU)) ?_)
    · rw [ConcreteCategory.comp_apply]
      subst hy
      rfl
    · rfl
  have heval : ((representedGlobalSectionsEvaluation U.toScheme).symm
        (U.topIso.inv.hom sU)).1
          ((yoneda.obj U.toScheme).elementsMk (op U.toScheme) (𝟙 U.toScheme)) =
      U.topIso.inv.hom sU := by
    rw [← representedGlobalSectionsEvaluation_apply]
    exact RingEquiv.apply_symm_apply _ _
  rw [hcast, heval]
  exact chartGermOpensStalkMapGerm U pt sU

/-- The chart germ image of the global function on an open subscheme represented by a
section over an open neighbourhood of `y`. -/
private noncomputable def chartGermRepImage {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {x : GeometricPoint Y} (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) Y)
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (t : Spec (CommRingCat.of x.K) ⟶ V)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (ξ : ↥(Spec (CommRingCat.of x.K))) (y : ↥V) (hy0 : t ξ = y)
    (U : V.Opens) (hU : y ∈ U) (sU : ↥(V.presheaf.obj (op U))) :
    ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
      (structureSheafCommRing Y.toSchPseudofunctor)) :=
  chartGermImage p e b t ηT U.ι (chartGermObject_isEtale b hb U.ι)
    (IsOpenImmersion.lift U.ι t (by
      intro z hz
      obtain ⟨ξ', rfl⟩ := hz
      have hξ' : ξ' = ξ := Subsingleton.elim ξ' ξ
      subst hξ'
      exact ⟨⟨y, hU⟩, hy0.symm⟩))
    (IsOpenImmersion.lift_fac U.ι t _)
    ((representedGlobalSectionsEvaluation U.toScheme).symm (U.topIso.inv.hom sU))

/-- The chart germ image at an open subscheme depends only on the germ at `y`, by the
independence lemma. -/
private lemma chartGermRepImage_eq {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {x : GeometricPoint Y} (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) Y)
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (t : Spec (CommRingCat.of x.K) ⟶ V)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (ξ : ↥(Spec (CommRingCat.of x.K))) (y : ↥V) (hy0 : t ξ = y)
    (U : V.Opens) (hU : y ∈ U) (sU : ↥(V.presheaf.obj (op U)))
    (a : ↥(V.presheaf.stalk y))
    (hgermU : (V.presheaf.germ U y hU).hom sU = a)
    {W : Scheme.{u}} (j : W ⟶ V) [IsOpenImmersion j]
    (l : Spec (CommRingCat.of x.K) ⟶ W) (hl : l ≫ j = t) (hy : j (l ξ) = y)
    (hW : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map j)).vcomp b))
    (s : globalFunctions (yoneda.obj W))
    (H : (j.stalkMap (l ξ)).hom (cast (congrArg (fun v => ↥(V.presheaf.stalk v)) hy.symm) a) =
      (W.presheaf.germ ⊤ (l ξ) (by trivial)).hom
        (s.1 ((yoneda.obj W).elementsMk (op W) (𝟙 W)))) :
    chartGermRepImage p e b hb t ηT ξ y hy0 U hU sU =
      chartGermImage p e b t ηT j hW l hl s := by
  exact chartGermImage_independent p e b hb t ηT ξ y hy0 U hU sU a hgermU j l hl hy hW s H

/-- The chart germ image at an open subscheme is additive in the representing section. -/
private lemma chartGermRepImage_add {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {x : GeometricPoint Y} (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) Y)
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (t : Spec (CommRingCat.of x.K) ⟶ V)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (ξ : ↥(Spec (CommRingCat.of x.K))) (y : ↥V) (hy0 : t ξ = y)
    (U : V.Opens) (hU : y ∈ U) (s₁ s₂ : ↥(V.presheaf.obj (op U))) :
    chartGermRepImage p e b hb t ηT ξ y hy0 U hU (s₁ + s₂) =
      chartGermRepImage p e b hb t ηT ξ y hy0 U hU s₁ +
        chartGermRepImage p e b hb t ηT ξ y hy0 U hU s₂ := by
  dsimp only [chartGermRepImage, chartGermImage]
  simp only [map_add]

/-- The chart germ image at an open subscheme is multiplicative in the representing
section. -/
private lemma chartGermRepImage_mul {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {x : GeometricPoint Y} (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) Y)
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (t : Spec (CommRingCat.of x.K) ⟶ V)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (ξ : ↥(Spec (CommRingCat.of x.K))) (y : ↥V) (hy0 : t ξ = y)
    (U : V.Opens) (hU : y ∈ U) (s₁ s₂ : ↥(V.presheaf.obj (op U))) :
    chartGermRepImage p e b hb t ηT ξ y hy0 U hU (s₁ * s₂) =
      chartGermRepImage p e b hb t ηT ξ y hy0 U hU s₁ *
        chartGermRepImage p e b hb t ηT ξ y hy0 U hU s₂ := by
  dsimp only [chartGermRepImage, chartGermImage]
  simp only [map_mul]

/-- The chart germ image at the top open of the unit section is the unit. -/
private lemma chartGermRepImage_one {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {x : GeometricPoint Y} (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) Y)
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (t : Spec (CommRingCat.of x.K) ⟶ V)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (ξ : ↥(Spec (CommRingCat.of x.K))) (y : ↥V) (hy0 : t ξ = y) :
    chartGermRepImage p e b hb t ηT ξ y hy0 (⊤ : V.Opens) (by trivial) 1 = 1 := by
  dsimp only [chartGermRepImage, chartGermImage]
  simp only [map_one]

/-- There is a germ map from the chart stalk to the stalk at `p` satisfying the chart
germ condition at a fixed lift point. -/
private lemma exists_isEtaleChartGermAt_of_point {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {x : GeometricPoint Y} (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) Y)
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (t : Spec (CommRingCat.of x.K) ⟶ V)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (ξ : ↥(Spec (CommRingCat.of x.K))) (y : ↥V) (hy0 : t ξ = y) :
    ∃ ι : ↥(V.presheaf.stalk y) →+*
        ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
          (structureSheafCommRing Y.toSchPseudofunctor)),
      IsEtaleChartGermAt p x e V b t ηT ξ y ι := by
  have hex : ∀ a : ↥(V.presheaf.stalk y), ∃ (U : V.Opens) (hU : y ∈ U)
      (sU : ↥(V.presheaf.obj (op U))), (V.presheaf.germ U y hU).hom sU = a := by
    intro a
    obtain ⟨U, hU, sU, hs⟩ := V.presheaf.exists_germ_eq a
    exact ⟨U, hU, sU, hs⟩
  choose Uof hUof sOf hgermOf using hex
  set f : ↥(V.presheaf.stalk y) →
      ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
        (structureSheafCommRing Y.toSchPseudofunctor)) :=
    fun a => chartGermRepImage p e b hb t ηT ξ y hy0 (Uof a) (hUof a) (sOf a) with hfdef
  have hf_germ : ∀ (W : Scheme.{u}) (j : W ⟶ V) [IsOpenImmersion j]
      (l : Spec (CommRingCat.of x.K) ⟶ W) (hl : l ≫ j = t) (hy : j (l ξ) = y)
      (hW : IsRepresentableWith (HoldsViaSome @Etale)
        ((ofPresheafHom (yoneda.map j)).vcomp b))
      (s : globalFunctions (yoneda.obj W)) (a : ↥(V.presheaf.stalk y)),
      (j.stalkMap (l ξ)).hom (cast (congrArg (fun v => ↥(V.presheaf.stalk v)) hy.symm) a) =
        (W.presheaf.germ ⊤ (l ξ) (by trivial)).hom
          (s.1 ((yoneda.obj W).elementsMk (op W) (𝟙 W))) →
      f a = chartGermImage p e b t ηT j hW l hl s := by
    intro W j inst l hl hy hW s a H
    show chartGermRepImage p e b hb t ηT ξ y hy0 (Uof a) (hUof a) (sOf a) =
      chartGermImage p e b t ηT j hW l hl s
    exact chartGermRepImage_eq p e b hb t ηT ξ y hy0 (Uof a) (hUof a) (sOf a) a
      (hgermOf a) j l hl hy hW s H
  have hf_rep : ∀ (a : ↥(V.presheaf.stalk y)) (U : V.Opens) (hU : y ∈ U)
      (sU : ↥(V.presheaf.obj (op U))),
      (V.presheaf.germ U y hU).hom sU = a →
      f a = chartGermRepImage p e b hb t ηT ξ y hy0 U hU sU := by
    intro a U hU sU hgermU
    have hrange : Set.range (⇑t) ⊆ Set.range (⇑U.ι) := by
      intro z hz
      obtain ⟨ξ', rfl⟩ := hz
      have hξ' : ξ' = ξ := Subsingleton.elim ξ' ξ
      subst hξ'
      exact ⟨⟨y, hU⟩, hy0.symm⟩
    set lU := IsOpenImmersion.lift U.ι t hrange with hlUdef
    have hfac : lU ≫ U.ι = t := IsOpenImmersion.lift_fac U.ι t hrange
    have hyU : U.ι (lU ξ) = y := by
      have hpt : (lU ≫ U.ι) ξ = t ξ := by rw [hfac]
      simpa using hpt.trans hy0
    have Hcond := chartGermOpensGermCondition U hU sU a hgermU (lU ξ) hyU
    exact hf_germ U.toScheme U.ι lU hfac hyU (chartGermObject_isEtale b hb U.ι)
      ((representedGlobalSectionsEvaluation U.toScheme).symm (U.topIso.inv.hom sU)) a Hcond
  have hcommon : ∀ a₁ a₂ : ↥(V.presheaf.stalk y), ∃ (U : V.Opens) (hU : y ∈ U)
      (s₁ s₂ : ↥(V.presheaf.obj (op U))),
      (V.presheaf.germ U y hU).hom s₁ = a₁ ∧ (V.presheaf.germ U y hU).hom s₂ = a₂ := by
    intro a₁ a₂
    obtain ⟨U0, hU0le, hm0, s2₀, hs2₀⟩ := V.presheaf.exists_le_germ_eq a₂ (hUof a₁)
    obtain ⟨U, hUle0, hmU, s₁, hs₁⟩ := V.presheaf.exists_le_germ_eq a₁ hm0
    refine ⟨U, hmU, s₁, (V.presheaf.map (homOfLE hUle0).op).hom s2₀, hs₁, ?_⟩
    calc (V.presheaf.germ U y hmU).hom
          ((V.presheaf.map (homOfLE hUle0).op).hom s2₀)
        = (V.presheaf.germ U0 y hm0).hom s2₀ :=
          TopCat.Presheaf.germ_res_apply V.presheaf (homOfLE hUle0) y hmU s2₀
      _ = a₂ := hs2₀
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · refine (hf_rep 1 (⊤ : V.Opens) (by trivial) 1 (map_one _)).trans ?_
    exact chartGermRepImage_one p e b hb t ηT ξ y hy0
  · intro a₁ a₂
    obtain ⟨U, hU, s₁, s₂, hs₁, hs₂⟩ := hcommon a₁ a₂
    refine (hf_rep (a₁ * a₂) U hU (s₁ * s₂) ?_).trans ?_
    · rw [map_mul, hs₁, hs₂]
    · refine (chartGermRepImage_mul p e b hb t ηT ξ y hy0 U hU s₁ s₂).trans ?_
      rw [← hf_rep a₁ U hU s₁ hs₁, ← hf_rep a₂ U hU s₂ hs₂]
  · refine (hf_rep 0 (⊤ : V.Opens) (by trivial) 0 (map_zero _)).trans ?_
    dsimp only [chartGermRepImage, chartGermImage]
    simp only [map_zero]
  · intro a₁ a₂
    obtain ⟨U, hU, s₁, s₂, hs₁, hs₂⟩ := hcommon a₁ a₂
    refine (hf_rep (a₁ + a₂) U hU (s₁ + s₂) ?_).trans ?_
    · rw [map_add, hs₁, hs₂]
    · refine (chartGermRepImage_add p e b hb t ηT ξ y hy0 U hU s₁ s₂).trans ?_
      rw [← hf_rep a₁ U hU s₁ hs₁, ← hf_rep a₂ U hU s₂ hs₂]
  · rw [IsEtaleChartGermAt_def]
    intro W j inst l hl hy hW C T z q s a H
    exact hf_germ W j l hl hy hW s a H

/-- The germ at a point `p` of the étale site of a regular function on an étale object
`D`, seen in the stalk of the structure sheaf at `p`: first the presheaf germ at `p`,
then sheafification. -/
private noncomputable def pointedEtaleGerm {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {D : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (d : p.fiber.obj D)
    (s : ↥((structurePresheaf Y.toSchPseudofunctor).obj (op D))) :
    ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
      (structureSheafCommRing Y.toSchPseudofunctor)) :=
  (p.presheafFiber.map (CategoryTheory.toSheafify (etaleTopology Y.toSchPseudofunctor)
    (structurePresheaf Y.toSchPseudofunctor))).hom
    ((p.toPresheafFiber D d (structurePresheaf Y.toSchPseudofunctor)).hom s)

/-- The pointed germ above is the sheaf germ of the sheafified section. -/
private lemma pointedEtaleGerm_eq {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {D : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (d : p.fiber.obj D)
    (s : ↥((structurePresheaf Y.toSchPseudofunctor).obj (op D))) :
    pointedEtaleGerm p d s =
      (p.toPresheafFiber D d (structureSheafCommRing Y.toSchPseudofunctor).obj).hom
        (((CategoryTheory.toSheafify (etaleTopology Y.toSchPseudofunctor)
          (structurePresheaf Y.toSchPseudofunctor)).app (op D)).hom s) := by
  dsimp only [pointedEtaleGerm]
  exact p.toPresheafFiber_naturality_apply _ D d s

/-- The pointed germ is compatible with restriction along a morphism of étale objects
carrying the chosen point to the chosen point. -/
private lemma pointedEtaleGerm_restrict {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {E D : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (φ : E ⟶ D)
    {e : p.fiber.obj E} {d : p.fiber.obj D} (hφ : p.fiber.map φ e = d)
    (s : ↥((structurePresheaf Y.toSchPseudofunctor).obj (op D))) :
    pointedEtaleGerm p e
        (((structurePresheaf Y.toSchPseudofunctor).map φ.op).hom s) =
      pointedEtaleGerm p d s := by
  have h := p.toPresheafFiber_w_apply φ e (structurePresheaf Y.toSchPseudofunctor) s
  rw [hφ] at h
  dsimp only [pointedEtaleGerm]
  exact congrArg _ h

/-- Sheafification induces a bijection on presheaf fibers at a point of the étale
site, for the structure presheaf. -/
private lemma presheafFiber_map_toSheafify_structure_bijective {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor)) :
    Function.Bijective ⇑(ConcreteCategory.hom
      (p.presheafFiber.map (CategoryTheory.toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor)))) :=
  p.toPresheafFiber_map_bijective _

/-- Any element of the stalk of the structure sheaf at a point `p` of the étale site
has a representative by a regular function on some étale object mapping to any given
pointed étale object `(C, c)`. -/
private lemma exists_pointedEtaleGerm_eq {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {C : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (c : p.fiber.obj C)
    (a : ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
      (structureSheafCommRing Y.toSchPseudofunctor))) :
    ∃ (D : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (φ : D ⟶ C)
      (d : p.fiber.obj D), p.fiber.map φ d = c ∧
      ∃ s : ↥((structurePresheaf Y.toSchPseudofunctor).obj (op D)),
        pointedEtaleGerm p d s = a := by
  obtain ⟨a0, ha0⟩ := (presheafFiber_map_toSheafify_structure_bijective p).2 a
  obtain ⟨D0, d0, s0, hs0⟩ := p.toPresheafFiber_jointly_surjective a0
  obtain ⟨W, fC, fD0, -⟩ := IsCofilteredOrEmpty.cone_objs
    (p.fiber.elementsMk C c) (p.fiber.elementsMk D0 d0)
  refine ⟨W.obj, fC.hom, W.val, fC.map_val,
    ((structurePresheaf Y.toSchPseudofunctor).map fD0.hom.op).hom s0, ?_⟩
  have h1 : pointedEtaleGerm p W.val
        (((structurePresheaf Y.toSchPseudofunctor).map fD0.hom.op).hom s0) =
      pointedEtaleGerm p d0 s0 :=
    pointedEtaleGerm_restrict p fD0.hom fD0.map_val s0
  have h2 : pointedEtaleGerm p d0 s0 = a := by
    dsimp only [pointedEtaleGerm]
    rw [show (p.toPresheafFiber D0 d0 (structurePresheaf Y.toSchPseudofunctor)).hom s0 = a0 from hs0]
    exact ha0
  exact h1.trans h2

/-- Two regular functions at a pointed étale object have equal germs in the stalk of
the structure sheaf at `p` if and only if they become equal after restriction to some
pointed refinement. -/
private lemma pointedEtaleGerm_eq_iff {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {D : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (d : p.fiber.obj D)
    (s₁ s₂ : ↥((structurePresheaf Y.toSchPseudofunctor).obj (op D))) :
    pointedEtaleGerm p d s₁ = pointedEtaleGerm p d s₂ ↔
      ∃ (E : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (φ : E ⟶ D)
        (e : p.fiber.obj E), p.fiber.map φ e = d ∧
        ((structurePresheaf Y.toSchPseudofunctor).map φ.op).hom s₁ =
          ((structurePresheaf Y.toSchPseudofunctor).map φ.op).hom s₂ := by
  constructor
  · intro h
    have hpre : (p.toPresheafFiber D d (structurePresheaf Y.toSchPseudofunctor)).hom s₁ =
        (p.toPresheafFiber D d (structurePresheaf Y.toSchPseudofunctor)).hom s₂ :=
      (presheafFiber_map_toSheafify_structure_bijective p).1 h
    exact (p.toPresheafFiber_eq_iff' D d s₁ s₂).1 hpre
  · rintro ⟨E, φ, e, he, hrest⟩
    rw [← pointedEtaleGerm_restrict p φ he s₁, ← pointedEtaleGerm_restrict p φ he s₂, hrest]

/-- The fiber functor at a point of the étale site sends a composite to the composite
of the fiber maps, on points. -/
private lemma pointFiberMap_comp {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {E D C : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (ψ : E ⟶ D) (φ : D ⟶ C)
    (e : p.fiber.obj E) :
    p.fiber.map (ψ ≫ φ) e = p.fiber.map φ (p.fiber.map ψ e) := by
  rw [Functor.map_comp]
  rfl

/-- Restriction of a regular function along a composite of étale objects is the composite
of the restrictions. -/
private lemma structurePresheaf_map_comp_apply {Y : StackInGroupoids.{u}}
    {E D C : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (ψ : E ⟶ D) (φ : D ⟶ C)
    (s : ↥((structurePresheaf Y.toSchPseudofunctor).obj (op C))) :
    (((structurePresheaf Y.toSchPseudofunctor).map (ψ ≫ φ).op).hom s) =
      (((structurePresheaf Y.toSchPseudofunctor).map ψ.op).hom
        (((structurePresheaf Y.toSchPseudofunctor).map φ.op).hom s)) := by
  rw [op_comp, Functor.map_comp]
  rfl

/-- Every pointed étale object has a pointed refinement by an affine étale object: the
sieve of affine objects is covering, so the point lifts to it by joint surjectivity of
the fiber functor at `p`, and the point is pushed to the intermediate affine object. -/
private lemma exists_affine_pointedEtale_refinement {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {D : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (d : p.fiber.obj D) :
    ∃ (E : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (ψ : E ⟶ D)
      (e : p.fiber.obj E), IsAffineEtaleObject E ∧ p.fiber.map ψ e = d := by
  have hcov := affineEtale_coversByProperty Y.toSchPseudofunctor D
  obtain ⟨Z, f, hf, z, hz⟩ := p.jointly_surjective _ hcov d
  obtain ⟨E, h, g, hE, hfg⟩ := hf
  refine ⟨E, g, p.fiber.map h z, hE, ?_⟩
  rw [← pointFiberMap_comp p h g z, hfg]
  exact hz

/-- Any element of the stalk of the structure sheaf at `p` has a representative by a
regular function on an affine pointed étale object over any given pointed étale object
`(C, c)`. -/
private lemma exists_affine_pointedEtaleGerm_eq {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {C : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (c : p.fiber.obj C)
    (a : ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
      (structureSheafCommRing Y.toSchPseudofunctor))) :
    ∃ (D : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (φ : D ⟶ C)
      (d : p.fiber.obj D), IsAffineEtaleObject D ∧ p.fiber.map φ d = c ∧
      ∃ s : ↥((structurePresheaf Y.toSchPseudofunctor).obj (op D)),
        pointedEtaleGerm p d s = a := by
  obtain ⟨D0, φ0, d0, hd0, s0, hs0⟩ := exists_pointedEtaleGerm_eq p c a
  obtain ⟨E, ψ, e, hE, he⟩ := exists_affine_pointedEtale_refinement p d0
  refine ⟨E, ψ ≫ φ0, e, hE, ?_,
    ((structurePresheaf Y.toSchPseudofunctor).map ψ.op).hom s0, ?_⟩
  · rw [pointFiberMap_comp p ψ φ0 e, he]
    exact hd0
  · exact (pointedEtaleGerm_restrict p ψ he s0).trans hs0

/-- Two regular functions at a pointed étale object have equal germs in the stalk of the
structure sheaf at `p` if and only if they become equal after restriction to some
affine pointed refinement. -/
private lemma pointedEtaleGerm_eq_iff_affine {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {D : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (d : p.fiber.obj D)
    (s₁ s₂ : ↥((structurePresheaf Y.toSchPseudofunctor).obj (op D))) :
    pointedEtaleGerm p d s₁ = pointedEtaleGerm p d s₂ ↔
      ∃ (E : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (φ : E ⟶ D)
        (e : p.fiber.obj E), IsAffineEtaleObject E ∧ p.fiber.map φ e = d ∧
        ((structurePresheaf Y.toSchPseudofunctor).map φ.op).hom s₁ =
          ((structurePresheaf Y.toSchPseudofunctor).map φ.op).hom s₂ := by
  constructor
  · intro h
    obtain ⟨E0, φ0, e0, he0, hrest⟩ := (pointedEtaleGerm_eq_iff p d s₁ s₂).1 h
    obtain ⟨E, ψ, e, hE, he⟩ := exists_affine_pointedEtale_refinement p e0
    refine ⟨E, ψ ≫ φ0, e, hE, ?_, ?_⟩
    · rw [pointFiberMap_comp p ψ φ0 e, he]
      exact he0
    · rw [structurePresheaf_map_comp_apply ψ φ0 s₁,
        structurePresheaf_map_comp_apply ψ φ0 s₂, hrest]
  · rintro ⟨E, φ, e, -, he, hrest⟩
    exact (pointedEtaleGerm_eq_iff p d s₁ s₂).2 ⟨E, φ, e, he, hrest⟩

/-- The chart germ image is the pointed germ at the point of `p` determined by the
lift. -/
private lemma chartGermImage_eq_pointedEtaleGerm {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {x : GeometricPoint Y} (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) Y)
    (t : Spec (CommRingCat.of x.K) ⟶ V)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    {W : Scheme.{u}} (j : W ⟶ V)
    (hW : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map j)).vcomp b))
    (l : Spec (CommRingCat.of x.K) ⟶ W) (hl : l ≫ j = t)
    (s : globalFunctions (yoneda.obj W)) :
    chartGermImage p e b t ηT j hW l hl s =
      pointedEtaleGerm p
        (e.inv.app (chartGermObject b j hW)
          (cast (congrArg (fun F => F.obj (chartGermObject b j hW))
            (geometricPointEtaleFiber_eq_functor x.point)).symm
            (chartGermPoint b t ηT j hW l hl))) s := by
  dsimp only [chartGermImage]
  exact (pointedEtaleGerm_eq p
    (e.inv.app (chartGermObject b j hW)
      (cast (congrArg (fun F => F.obj (chartGermObject b j hW))
        (geometricPointEtaleFiber_eq_functor x.point)).symm
        (chartGermPoint b t ηT j hW l hl))) s).symm

universe v w

/-- The TauCeti strict henselization of a local ring `R` at the separable closure `Ω` of its
residue field is a henselization of `R` with residue field `Ω`, in the StacksFrontier sense:
it is henselian, ind-étale over `R`, and its residue field is `Ω` compatibly with `R`. -/
private theorem strictHenselization_isHenselization {R : Type u} [CommRing R] [IsLocalRing R] :
    Stacks.IsLocalRing.IsHenselization R (SeparableClosure (IsLocalRing.ResidueField R))
      ↥(TauCeti.StrictHenselization.algebra R
        (SeparableClosure (IsLocalRing.ResidueField R))) := by
  apply Stacks.IsLocalRing.IsHenselization.of_ind_etale
  · exact TauCeti.StrictHenselization.henselianLocalRing R _
  · exact TauCeti.Algebra.IndEtale.ind_etale
  · refine ⟨(TauCeti.residueFieldAlgEquivOfSurjective
        (TauCeti.StrictHenselization.toTarget_surjective R
          (SeparableClosure (IsLocalRing.ResidueField R)))).symm.toRingEquiv, fun x => ?_⟩
    have key : TauCeti.residueFieldAlgEquivOfSurjective
          (TauCeti.StrictHenselization.toTarget_surjective R
            (SeparableClosure (IsLocalRing.ResidueField R)))
          (IsLocalRing.residue _ (algebraMap R
            ↥(TauCeti.StrictHenselization.algebra R
              (SeparableClosure (IsLocalRing.ResidueField R))) x)) =
        algebraMap (IsLocalRing.ResidueField R)
          (SeparableClosure (IsLocalRing.ResidueField R)) (IsLocalRing.residue R x) := by
      rw [TauCeti.residueFieldAlgEquivOfSurjective_residue, AlgHom.commutes,
        IsScalarTower.algebraMap_apply R (IsLocalRing.ResidueField R)
          (SeparableClosure (IsLocalRing.ResidueField R)) x]
      rfl
    exact (TauCeti.residueFieldAlgEquivOfSurjective
      (TauCeti.StrictHenselization.toTarget_surjective R
        (SeparableClosure (IsLocalRing.ResidueField R)))).symm_apply_eq.mpr key.symm

/-- Any henselization `A` of a local ring `R` whose residue field is a separable closure `L`
of the residue field of `R` is isomorphic over `R` to the TauCeti strict henselization of `R`
at the separable closure of its residue field. -/
private theorem exists_algEquiv_henselization_strictHenselization {R : Type u} [CommRing R]
    [IsLocalRing R] {L : Type v} [Field L] [Algebra (IsLocalRing.ResidueField R) L]
    [IsSepClosure (IsLocalRing.ResidueField R) L] {A : Type w} [CommRing A] [IsLocalRing A]
    [Algebra R A] [Stacks.IsLocalRing.IsHenselization R L A] :
    Nonempty (A ≃ₐ[R] ↥(TauCeti.StrictHenselization.algebra R
      (SeparableClosure (IsLocalRing.ResidueField R)))) := by
  haveI : Stacks.IsLocalRing.IsHenselization R (SeparableClosure (IsLocalRing.ResidueField R))
      ↥(TauCeti.StrictHenselization.algebra R
        (SeparableClosure (IsLocalRing.ResidueField R))) :=
    strictHenselization_isHenselization
  haveI : HenselianLocalRing A :=
    Stacks.IsLocalRing.IsHenselization.henselian (R := R) (L := L) (Rh := A)
  haveI : HenselianLocalRing ↥(TauCeti.StrictHenselization.algebra R
      (SeparableClosure (IsLocalRing.ResidueField R))) :=
    inferInstance
  obtain ⟨eL, heL⟩ := Stacks.IsLocalRing.IsHenselization.exists_residueFieldEquiv
    (R := R) (L := L) (Rh := A)
  set ε : SeparableClosure (IsLocalRing.ResidueField R) ≃ₐ[IsLocalRing.ResidueField R] L :=
    IsSepClosure.equiv (IsLocalRing.ResidueField R)
      (SeparableClosure (IsLocalRing.ResidueField R)) L with hε
  set eA : SeparableClosure (IsLocalRing.ResidueField R) ≃+*
      IsLocalRing.ResidueField A := ε.toRingEquiv.trans eL with heA
  set εB := TauCeti.residueFieldAlgEquivOfSurjective
    (TauCeti.StrictHenselization.toTarget_surjective R
      (SeparableClosure (IsLocalRing.ResidueField R))) with hεB
  set eB : SeparableClosure (IsLocalRing.ResidueField R) ≃+*
      IsLocalRing.ResidueField ↥(TauCeti.StrictHenselization.algebra R
        (SeparableClosure (IsLocalRing.ResidueField R))) :=
    εB.symm.toRingEquiv with heB
  have hcompat : ∀ r : R, eA.symm (IsLocalRing.residue A (algebraMap R A r)) =
      eB.symm (IsLocalRing.residue
        ↥(TauCeti.StrictHenselization.algebra R
          (SeparableClosure (IsLocalRing.ResidueField R)))
        (algebraMap R ↥(TauCeti.StrictHenselization.algebra R
          (SeparableClosure (IsLocalRing.ResidueField R))) r)) := by
    intro r
    have hB : eB.symm (IsLocalRing.residue
          ↥(TauCeti.StrictHenselization.algebra R
            (SeparableClosure (IsLocalRing.ResidueField R)))
          (algebraMap R ↥(TauCeti.StrictHenselization.algebra R
            (SeparableClosure (IsLocalRing.ResidueField R))) r)) =
        algebraMap (IsLocalRing.ResidueField R)
          (SeparableClosure (IsLocalRing.ResidueField R)) (IsLocalRing.residue R r) := by
      have step1 : eB.symm (IsLocalRing.residue
            ↥(TauCeti.StrictHenselization.algebra R
              (SeparableClosure (IsLocalRing.ResidueField R)))
            (algebraMap R ↥(TauCeti.StrictHenselization.algebra R
              (SeparableClosure (IsLocalRing.ResidueField R))) r)) =
          εB (IsLocalRing.residue
            ↥(TauCeti.StrictHenselization.algebra R
              (SeparableClosure (IsLocalRing.ResidueField R)))
            (algebraMap R ↥(TauCeti.StrictHenselization.algebra R
              (SeparableClosure (IsLocalRing.ResidueField R))) r)) := rfl
      rw [step1, TauCeti.residueFieldAlgEquivOfSurjective_residue, AlgHom.commutes,
        IsScalarTower.algebraMap_apply R (IsLocalRing.ResidueField R)
          (SeparableClosure (IsLocalRing.ResidueField R)) r]
      rfl
    have h1 : eL.symm (IsLocalRing.residue A (algebraMap R A r)) =
        algebraMap (IsLocalRing.ResidueField R) L (IsLocalRing.residue R r) :=
      eL.symm_apply_eq.mpr (heL r).symm
    have h2 : ε.symm (algebraMap (IsLocalRing.ResidueField R) L
          (IsLocalRing.residue R r)) =
        algebraMap (IsLocalRing.ResidueField R)
          (SeparableClosure (IsLocalRing.ResidueField R)) (IsLocalRing.residue R r) :=
      ε.symm_apply_eq.mpr (ε.commutes (IsLocalRing.residue R r)).symm
    have hA : eA.symm (IsLocalRing.residue A (algebraMap R A r)) =
        algebraMap (IsLocalRing.ResidueField R)
          (SeparableClosure (IsLocalRing.ResidueField R)) (IsLocalRing.residue R r) := by
      have step1 : eA.symm (IsLocalRing.residue A (algebraMap R A r)) =
          ε.symm (eL.symm (IsLocalRing.residue A (algebraMap R A r))) := rfl
      rw [step1, h1]
      exact h2
    rw [hA, hB]
  obtain ⟨e, -⟩ := Stacks.IsLocalRing.IsHenselization.exists_algEquiv_of_residueFieldEquiv
    (Stacks.IsLocalRing.IsHenselization.ind_etale (R := R) (L := L) (Rh := A))
    (strictHenselization_isHenselization (R := R)).ind_etale
    eA eB hcompat
  exact ⟨e⟩

/-- The étale local ring of a scheme `V` at a geometric point `s`, as an algebra over the
ordinary local ring at the image of `s`, is isomorphic over that ordinary local ring to the
TauCeti strict henselization of the ordinary local ring at the separable closure of its
residue field. In particular the isomorphism commutes with the algebra maps from the ordinary
local ring. -/
private theorem etaleLocalRing_algEquiv_strictHenselization (B : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) (V : Scheme.{u})
    (hV : B.Contains V) (s : Stacks.AlgebraicGeometry.GeometricPoint V) :
    Nonempty (↥(Stacks.AlgebraicGeometry.etaleLocalRing B V hV s) ≃ₐ[↥(V.presheaf.stalk
        (s.hom (IsLocalRing.closedPoint s.residueField)))]
      ↥(TauCeti.StrictHenselization.algebra
        ↥(V.presheaf.stalk (s.hom (IsLocalRing.closedPoint s.residueField)))
        (SeparableClosure (IsLocalRing.ResidueField
          ↥(V.presheaf.stalk (s.hom (IsLocalRing.closedPoint s.residueField))))))) := by
  obtain ⟨e⟩ := exists_algEquiv_henselization_strictHenselization
    (R := ↥(V.presheaf.stalk (s.hom (IsLocalRing.closedPoint s.residueField))))
    (L := ↥(separableClosure (IsLocalRing.ResidueField
      ↥(V.presheaf.stalk (s.hom (IsLocalRing.closedPoint s.residueField)))) s.residueField))
    (A := (Stacks.AlgebraicGeometry.geometricHenselizationTower V s).strictHenselization)
  exact ⟨(Stacks.AlgebraicGeometry.etaleLocalRingAlgEquivStrictHenselization B V hV s).symm.trans e⟩

/-- Global functions on the etale neighborhoods of a geometric point, forgotten from
commutative rings to rings, are the small etale structure sheaf on those neighborhoods. -/
private lemma etaleNeighborhoodSections_comp_forget₂ (B : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) (V : Scheme.{u})
    (hV : B.Contains V) (s : Stacks.AlgebraicGeometry.GeometricPoint V) :
    Stacks.AlgebraicGeometry.etaleNeighborhoodSections B V hV s ⋙ forget₂ CommRingCat RingCat =
      (Functor.Elements.π (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s)).op ⋙
        (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf B V hV).obj := by
  rw [Stacks.AlgebraicGeometry.SmallEtale.structureSheaf_obj]
  change ((Functor.Elements.π (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s) ⋙
        Stacks.AlgebraicGeometry.SmallEtale.toScheme B V hV).op ⋙ Scheme.Γ) ⋙ forget₂ CommRingCat RingCat =
    (Functor.Elements.π (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s)).op ⋙
      Stacks.Sites.structurePresheaf V
        (Stacks.AlgebraicGeometry.SmallEtale.inclusion B V hV ⋙ Over.post B.inclusion)
  rw [Stacks.AlgebraicGeometry.toScheme_eq_post_comp_forget]
  rfl

/-- The ring homomorphism from the global functions on one etale neighborhood into the
etale local ring, given by the colimit leg of the structure sheaf in `RingCat`. -/
private noncomputable def schemeEtaleColimitRingHom (B : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) (V : Scheme.{u})
    (hV : B.Contains V) (s : Stacks.AlgebraicGeometry.GeometricPoint V)
    (j : (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elementsᵒᵖ) :
    (Stacks.AlgebraicGeometry.etaleNeighborhoodSections B V hV s).obj j →+* ↥(Stacks.AlgebraicGeometry.etaleLocalRing B V hV s) :=
  (CategoryTheory.Limits.colimit.ι
      ((Functor.Elements.π (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s)).op ⋙
        (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf B V hV).obj) j).hom

/-- The colimit legs are compatible with restriction of global functions. -/
private lemma schemeEtaleColimitRingHom_comp (B : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) (V : Scheme.{u})
    (hV : B.Contains V) (s : Stacks.AlgebraicGeometry.GeometricPoint V)
    {j k : (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elementsᵒᵖ} (f : j ⟶ k) :
    (schemeEtaleColimitRingHom B V hV s k).comp
        ((Stacks.AlgebraicGeometry.etaleNeighborhoodSections B V hV s).map f).hom =
      schemeEtaleColimitRingHom B V hV s j := by
  ext a
  simp only [schemeEtaleColimitRingHom, RingHom.comp_apply]
  exact CategoryTheory.Limits.colimit.w_apply
    ((Functor.Elements.π (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s)).op ⋙
      (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf B V hV).obj) f a

/-- The colimit legs of the small etale structure sheaf exhibit the etale local ring as a
colimit, on underlying types, of the diagram of global functions on the etale neighborhoods. -/
private theorem schemeEtaleLocalRing_coconeTypes_isColimit (B : Stacks.AlgebraicGeometry.BigEtaleSite.{u})
    (V : Scheme.{u}) (hV : B.Contains V) (s : Stacks.AlgebraicGeometry.GeometricPoint V) :
    (Stacks.CommRingCat.coconeTypesOfRingHoms (Stacks.AlgebraicGeometry.etaleNeighborhoodSections B V hV s)
      (schemeEtaleColimitRingHom B V hV s)
      (schemeEtaleColimitRingHom_comp B V hV s)).IsColimit := by
  let D := Stacks.AlgebraicGeometry.etaleNeighborhoodSections B V hV s
  let F := (Functor.Elements.π (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s)).op ⋙
    (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf B V hV).obj
  let J := (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elementsᵒᵖ
  haveI : IsFiltered J := inferInstance
  haveI : LocallySmall.{u} J := inferInstance
  haveI : FinallySmall.{u} J := inferInstance
  haveI : CategoryTheory.Limits.PreservesColimit F (forget RingCat.{u}) :=
    Stacks.CategoryTheory.preservesColimit_of_finallySmall (forget RingCat.{u}) F
  let c := (forget RingCat.{u}).mapCocone (CategoryTheory.Limits.colimit.cocone F)
  have hc : CategoryTheory.Limits.IsColimit c :=
    CategoryTheory.Limits.isColimitOfPreserves (forget RingCat.{u})
      (CategoryTheory.Limits.colimit.isColimit F)
  have hty : ((F ⋙ forget RingCat.{u}).coconeTypesEquiv.symm c).IsColimit :=
    (CategoryTheory.Limits.Types.isColimit_iff_coconeTypesIsColimit c).1 ⟨hc⟩
  have hfun : D ⋙ forget CommRingCat = F ⋙ forget RingCat.{u} := by
    change D ⋙ (forget₂ CommRingCat RingCat ⋙ forget RingCat.{u}) = _
    rw [← Functor.assoc, etaleNeighborhoodSections_comp_forget₂ B V hV s]
  cases hfun
  refine hty.of_equiv (Equiv.refl _) ?_
  intro j x
  dsimp only [schemeEtaleColimitRingHom, Stacks.CommRingCat.coconeTypesOfRingHoms,
    Functor.coconeTypesEquiv_symm_apply_ι]
  rfl

/-- The ring homomorphism from the sections of the structure presheaf on one pointed
etale object to the stalk of the structure sheaf at `p`, given by the pointed etale
germ: first the presheaf germ at `p`, then sheafification. -/
private noncomputable def stackEtaleColimitRingHom {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    (j : p.fiber.Elementsᵒᵖ) :
    ((Functor.Elements.π p.fiber).op ⋙
      structurePresheaf Y.toSchPseudofunctor).obj j →+*
      ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
        (structureSheafCommRing Y.toSchPseudofunctor)) :=
  ((p.presheafFiber.map (CategoryTheory.toSheafify
    (etaleTopology Y.toSchPseudofunctor)
    (structurePresheaf Y.toSchPseudofunctor))).hom).comp
    (p.toPresheafFiber j.unop.obj j.unop.val
      (structurePresheaf Y.toSchPseudofunctor)).hom

/-- The ring homomorphism above is the pointed etale germ, as a function. -/
private lemma stackEtaleColimitRingHom_apply {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    (j : p.fiber.Elementsᵒᵖ)
    (s : ↥(((Functor.Elements.π p.fiber).op ⋙
      structurePresheaf Y.toSchPseudofunctor).obj j)) :
    stackEtaleColimitRingHom p j s = pointedEtaleGerm p j.unop.val s :=
  rfl

/-- The pointed germ legs are compatible with restriction of sections. -/
private lemma stackEtaleColimitRingHom_comp {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {j k : p.fiber.Elementsᵒᵖ} (f : j ⟶ k) :
    (stackEtaleColimitRingHom p k).comp
        (((Functor.Elements.π p.fiber).op ⋙
          structurePresheaf Y.toSchPseudofunctor).map f).hom =
      stackEtaleColimitRingHom p j := by
  ext s
  simp only [RingHom.comp_apply, stackEtaleColimitRingHom_apply]
  exact pointedEtaleGerm_restrict p f.unop.hom f.unop.map_val s

/-- Independently of any chart, the pointed etale germ legs exhibit the stalk of the
structure sheaf at `p` as a colimit, on underlying types, of the sections of the
structure presheaf on the pointed etale objects. The index is filtered and finally
small at universe `u + 1`. -/
private theorem stackEtaleStalk_coconeTypes_isColimit {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor)) :
    (Stacks.CommRingCat.coconeTypesOfRingHoms
      ((Functor.Elements.π p.fiber).op ⋙ structurePresheaf Y.toSchPseudofunctor)
      (stackEtaleColimitRingHom p)
      (stackEtaleColimitRingHom_comp p)).IsColimit := by
  let G := (Functor.Elements.π p.fiber).op ⋙ structurePresheaf Y.toSchPseudofunctor
  let J := p.fiber.Elementsᵒᵖ
  haveI : IsFiltered J := inferInstance
  haveI : LocallySmall.{u + 1} J := inferInstance
  haveI : FinallySmall.{u + 1} J := inferInstance
  haveI : CategoryTheory.Limits.PreservesColimit G (forget CommRingCat.{u + 1}) :=
    Stacks.CategoryTheory.preservesColimit_of_finallySmall (forget CommRingCat.{u + 1}) G
  let c := (forget CommRingCat.{u + 1}).mapCocone
    (p.presheafFiberCocone (structurePresheaf Y.toSchPseudofunctor))
  have hc : CategoryTheory.Limits.IsColimit c :=
    CategoryTheory.Limits.isColimitOfPreserves (forget CommRingCat.{u + 1})
      (p.isColimitPresheafFiberCocone (structurePresheaf Y.toSchPseudofunctor))
  have hty : ((G ⋙ forget CommRingCat.{u + 1}).coconeTypesEquiv.symm c).IsColimit :=
    (CategoryTheory.Limits.Types.isColimit_iff_coconeTypesIsColimit c).1 ⟨hc⟩
  refine hty.of_equiv (Equiv.ofBijective _
    (presheafFiber_map_toSheafify_structure_bijective p)) ?_
  intro j x
  dsimp only [stackEtaleColimitRingHom, Stacks.CommRingCat.coconeTypesOfRingHoms,
    Functor.coconeTypesEquiv_symm_apply_ι]
  rfl

/-- The germ legs restricted along an initial functor `Ψ` from the pointed etale
neighborhoods of a scheme geometric point to the pointed etale objects at `p`, composed
with natural ring equivalences `ρ` from the scheme neighborhood sections to the
restricted stack sections, are compatible with restriction: composing the leg at the
target with restriction of scheme sections gives the leg at the source. -/
private lemma restrictedStackEtaleColimitRingHom_comp {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {V : Scheme.{u}} (B : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) (hV : B.Contains V)
    (s : Stacks.AlgebraicGeometry.GeometricPoint V)
    (Ψ : (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elements ⥤ p.fiber.Elements)
    (ρ : ∀ j : (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elementsᵒᵖ,
      ↥((Stacks.AlgebraicGeometry.etaleNeighborhoodSections B V hV s).obj j) ≃+*
        ↥(((Functor.Elements.π p.fiber).op ⋙
          structurePresheaf Y.toSchPseudofunctor).obj (Ψ.op.obj j)))
    (hρ : ∀ {j k : (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elementsᵒᵖ} (f : j ⟶ k),
      (((Functor.Elements.π p.fiber).op ⋙
          structurePresheaf Y.toSchPseudofunctor).map (Ψ.op.map f)).hom.comp
          (ρ j).toRingHom =
        (ρ k).toRingHom.comp ((Stacks.AlgebraicGeometry.etaleNeighborhoodSections B V hV s).map f).hom)
    {j k : (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elementsᵒᵖ} (f : j ⟶ k) :
    ((stackEtaleColimitRingHom p (Ψ.op.obj k)).comp (ρ k).toRingHom).comp
        ((Stacks.AlgebraicGeometry.etaleNeighborhoodSections B V hV s).map f).hom =
      (stackEtaleColimitRingHom p (Ψ.op.obj j)).comp (ρ j).toRingHom := by
  ext a
  have h1 := DFunLike.congr_fun (hρ f) a
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at h1
  have h2 := DFunLike.congr_fun (stackEtaleColimitRingHom_comp p (Ψ.op.map f)) ((ρ j) a)
  simp only [RingHom.comp_apply] at h2
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ← h1]
  exact h2

/-- The abstract comparison of colimits: for any initial functor `Ψ` from the pointed
etale neighborhoods of a geometric point of a scheme `V` to the pointed etale objects
at a point `p` of the etale site of a stack `Y`, and any natural ring equivalences `ρ`
from the scheme neighborhood section rings to the restricted stack section rings, the
etale local ring of `V` at the geometric point is ring-equivalent to the stalk of the
structure sheaf of `Y` at `p`, carrying the scheme colimit leg of a section to its
pointed etale germ at the pointed object selected by `Ψ` of the image section under
`ρ`. No chart is used. -/
private theorem etaleLocalRingEquiv_stackStalk_of_initial {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {V : Scheme.{u}} (B : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) (hV : B.Contains V)
    (s : Stacks.AlgebraicGeometry.GeometricPoint V)
    (Ψ : (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elements ⥤ p.fiber.Elements) [Ψ.Initial]
    (ρ : ∀ j : (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elementsᵒᵖ,
      ↥((Stacks.AlgebraicGeometry.etaleNeighborhoodSections B V hV s).obj j) ≃+*
        ↥(((Functor.Elements.π p.fiber).op ⋙
          structurePresheaf Y.toSchPseudofunctor).obj (Ψ.op.obj j)))
    (hρ : ∀ {j k : (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elementsᵒᵖ} (f : j ⟶ k),
      (((Functor.Elements.π p.fiber).op ⋙
          structurePresheaf Y.toSchPseudofunctor).map (Ψ.op.map f)).hom.comp
          (ρ j).toRingHom =
        (ρ k).toRingHom.comp ((Stacks.AlgebraicGeometry.etaleNeighborhoodSections B V hV s).map f).hom) :
    ∃ E : ↥(Stacks.AlgebraicGeometry.etaleLocalRing B V hV s) ≃+*
        ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
          (structureSheafCommRing Y.toSchPseudofunctor)),
      ∀ (j : (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elementsᵒᵖ)
        (a : ↥((Stacks.AlgebraicGeometry.etaleNeighborhoodSections B V hV s).obj j)),
        E (schemeEtaleColimitRingHom B V hV s j a) =
          pointedEtaleGerm p (Ψ.obj j.unop).val (ρ j a) := by
  have hρnat : ∀ {j k : (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elementsᵒᵖ} (f : j ⟶ k),
      (fun a => ρ k a) ∘
          ((Stacks.AlgebraicGeometry.etaleNeighborhoodSections B V hV s ⋙ forget CommRingCat).map f) =
        ((Ψ.op ⋙ ((Functor.Elements.π p.fiber).op ⋙
            structurePresheaf Y.toSchPseudofunctor) ⋙
          forget CommRingCat.{u + 1}).map f) ∘ (fun a => ρ j a) := by
    intro j k f
    funext a
    have h1 := DFunLike.congr_fun (hρ f) a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at h1
    simp only [Function.comp_apply]
    exact h1.symm
  have hc1 := (Stacks.CategoryTheory.Functor.CoconeTypes.IsColimit.comp_final (stackEtaleStalk_coconeTypes_isColimit p)) Ψ.op
  have hc2 := hc1.precompose
    (G := Stacks.AlgebraicGeometry.etaleNeighborhoodSections B V hV s ⋙ forget CommRingCat)
    (fun j => (ρ j).toEquiv) hρnat
  have hT : (Stacks.CommRingCat.coconeTypesOfRingHoms (Stacks.AlgebraicGeometry.etaleNeighborhoodSections B V hV s)
      (fun j => (stackEtaleColimitRingHom p (Ψ.op.obj j)).comp (ρ j).toRingHom)
      (restrictedStackEtaleColimitRingHom_comp p B hV s Ψ ρ hρ)).IsColimit := by
    refine hc2.of_equiv (Equiv.refl _) ?_
    intro j a
    rfl
  obtain ⟨E, hE⟩ := Stacks.CommRingCat.ringEquivOfIsColimit (Stacks.AlgebraicGeometry.etaleNeighborhoodSections B V hV s)
    (schemeEtaleColimitRingHom B V hV s)
    (fun j => (stackEtaleColimitRingHom p (Ψ.op.obj j)).comp (ρ j).toRingHom)
    (schemeEtaleColimitRingHom_comp B V hV s)
    (restrictedStackEtaleColimitRingHom_comp p B hV s Ψ ρ hρ)
    (schemeEtaleLocalRing_coconeTypes_isColimit B V hV s)
    hT
  refine ⟨E, fun j a => ?_⟩
  rw [hE j a]
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  exact stackEtaleColimitRingHom_apply p (Ψ.op.obj j) (ρ j a)

/-- At a chart whose underlying algebraic space is represented by `W`, the structure
presheaf is the ring of global functions of `W`. -/
private lemma structurePresheaf_obj_of_represented {Y : StackInGroupoids.{u}}
    {X : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} {W : Scheme.{u}}
    (h : X.V = AlgSpace.ofScheme.obj W) :
    (structurePresheaf Y.toSchPseudofunctor).obj (op X) =
      CommRingCat.of (globalFunctions (yoneda.obj W)) := by
  unfold structurePresheaf
  change CommRingCat.of (globalFunctions X.V.obj) = _
  rw [h, AlgSpace.ofScheme_obj_obj]

/-- Sections of the stack structure presheaf at a chart object whose underlying algebraic
space is the one represented by `W` are the global sections of `W`, by inverse evaluation
at the identity. -/
private noncomputable def structurePresheafSectionEquiv {Y : StackInGroupoids.{u}}
    {X : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} {W : Scheme.{u}}
    (h : X.V = AlgSpace.ofScheme.obj W) :
    Γ(W, ⊤) ≃+* ↥((structurePresheaf Y.toSchPseudofunctor).obj (op X)) :=
  (representedGlobalSectionsEvaluation W).symm.trans
    (eqToIso (structurePresheaf_obj_of_represented h).symm).commRingCatIsoToRingEquiv

/-- The section equivalence commutes with restriction along a scheme morphism, once the
underlying algebraic spaces are the represented ones and the chart arrow is that morphism. -/
private lemma structurePresheafSectionEquiv_natural {Y : StackInGroupoids.{u}}
    {X₁ X₂ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    {W₁ W₂ : Scheme.{u}} (f : W₁ ⟶ W₂)
    (h₁ : X₁.V = AlgSpace.ofScheme.obj W₁) (h₂ : X₂.V = AlgSpace.ofScheme.obj W₂)
    (α : X₁ ⟶ X₂) (hα : HEq (EtaleSiteHom.φ α) (AlgSpace.ofScheme.map f))
    (s : Γ(W₂, ⊤)) :
    structurePresheafSectionEquiv h₁ ((Scheme.Γ.map f.op).hom s) =
      ((structurePresheaf Y.toSchPseudofunctor).map α.op).hom
        (structurePresheafSectionEquiv h₂ s) := by
  have spaceHom_heq {A B A' B' : AlgSpace.{u}} (hA : A = A') (hB : B = B')
      (φ : A ⟶ B) (ψ : A' ⟶ B') (hφ : HEq φ ψ) :
      HEq (globalFunctionsMap φ.hom) (globalFunctionsMap ψ.hom) := by
    subst hA
    subst hB
    obtain rfl := eq_of_heq hφ
    rfl
  have ringSquare {A B C D : CommRingCat.{u + 1}} (hAB : A = B) (hCD : C = D)
      (φ : ↥D →+* ↥B) (ψ : ↥C →+* ↥A) (hψ : HEq ψ φ) :
      CommRingCat.ofHom φ ≫ eqToHom hAB.symm =
        eqToHom hCD.symm ≫ CommRingCat.ofHom ψ := by
    subst hAB
    subst hCD
    obtain rfl := eq_of_heq hψ.symm
    simp [eqToHom_refl]
  have hψ : HEq (globalFunctionsMap (EtaleSiteHom.φ α).hom)
      (globalFunctionsMap (yoneda.map f)) :=
    spaceHom_heq h₁ h₂ (EtaleSiteHom.φ α) (AlgSpace.ofScheme.map f) hα
  have hmap : (structurePresheaf Y.toSchPseudofunctor).map α.op =
      CommRingCat.ofHom (globalFunctionsMap (EtaleSiteHom.φ α).hom) := by
    apply CommRingCat.hom_ext
    rw [structurePresheaf_map_hom]
    rfl
  have hsq := ringSquare (structurePresheaf_obj_of_represented h₁)
    (structurePresheaf_obj_of_represented h₂) (globalFunctionsMap (yoneda.map f))
    (globalFunctionsMap (EtaleSiteHom.φ α).hom) hψ
  have happ := ConcreteCategory.congr_hom (CC := fun R : CommRingCat.{u + 1} => (R : Type (u + 1)))
    hsq ((representedGlobalSectionsEvaluation W₂).symm s)
  have happ' :
      (eqToHom (structurePresheaf_obj_of_represented h₁).symm).hom
        (globalFunctionsMap (yoneda.map f)
          ((representedGlobalSectionsEvaluation W₂).symm s)) =
      ((structurePresheaf Y.toSchPseudofunctor).map α.op).hom
        ((eqToHom (structurePresheaf_obj_of_represented h₂).symm).hom
          ((representedGlobalSectionsEvaluation W₂).symm s)) := by
    rw [hmap]
    simpa using happ
  have happly {R S : CommRingCat.{u + 1}} (e : R ≅ S) (x : R) :
      e.commRingCatIsoToRingEquiv x = e.hom.hom x := by
    change (e.commRingCatIsoToRingEquiv : R →+* S) x = e.hom.hom x
    rw [Iso.commRingCatIsoToRingEquiv_toRingHom]
  simp only [structurePresheafSectionEquiv, RingEquiv.trans_apply, happly]
  rw [Scheme.Γ_map_op]
  have htr :
      (representedGlobalSectionsEvaluation W₁).symm
          ((CommRingCat.Hom.hom (Scheme.Hom.appTop f)) s) =
        globalFunctionsMap (yoneda.map f)
          ((representedGlobalSectionsEvaluation W₂).symm s) :=
    (representedGlobalSectionsEvaluation_transport W₂ W₁ f s).symm
  exact (congr_arg
    (fun t => (CommRingCat.Hom.hom
      (eqToIso (structurePresheaf_obj_of_represented h₁).symm).hom) t) htr).trans happ'

/-- The abstract comparison specialized to a bounded initial comparison `Ψ` whose
underlying algebraic spaces are represented by the neighborhood schemes, with `ρ`
the section equivalences at those represented schemes: `hVeq` records the
representations and `hnat` their naturality. The conclusion is the ring equivalence
from the etale local ring to the stack stalk with its leg formula, so a caller
retains all witnesses `Ψ` and its lift formulas. -/
private theorem etaleLocalRingEquiv_stackStalk_of_bounded {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {V : Scheme.{u}} (B : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) (hV : B.Contains V)
    (s : Stacks.AlgebraicGeometry.GeometricPoint V)
    (Ψ : (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elements ⥤ p.fiber.Elements) [Ψ.Initial]
    (hVeq : ∀ U : (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elements,
      ((Ψ.obj U).obj).V =
        AlgSpace.ofScheme.obj ((Stacks.AlgebraicGeometry.etaleNeighborhoodDiagram B V hV s).obj U))
    (hnat : ∀ {U₁ U₂ : (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elements} (f : U₁ ⟶ U₂),
      RingHom.comp
          (structurePresheafSectionEquiv (hVeq U₁)).toRingHom
          (Scheme.Γ.map ((Stacks.AlgebraicGeometry.etaleNeighborhoodDiagram B V hV s).map f).op).hom =
        RingHom.comp
          ((structurePresheaf Y.toSchPseudofunctor).map ((Ψ.map f).hom).op).hom
          (structurePresheafSectionEquiv (hVeq U₂)).toRingHom) :
    ∃ E : ↥(Stacks.AlgebraicGeometry.etaleLocalRing B V hV s) ≃+*
        ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
          (structureSheafCommRing Y.toSchPseudofunctor)),
      ∀ (j : (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elementsᵒᵖ)
        (a : ↥((Stacks.AlgebraicGeometry.etaleNeighborhoodSections B V hV s).obj j)),
        E (schemeEtaleColimitRingHom B V hV s j a) =
          pointedEtaleGerm p (Ψ.obj j.unop).val
            (structurePresheafSectionEquiv (hVeq j.unop) a) :=
  etaleLocalRingEquiv_stackStalk_of_initial p B hV s Ψ
    (fun j => structurePresheafSectionEquiv (hVeq j.unop))
    (fun f => (hnat f.unop).symm)

/-- Initial comparison from the bounded étale neighborhoods of the chart lift `t` to the
fiber of `p`, together with the identification of stack structure sections along that
comparison with the global sections of the underlying schemes. The unbounded comparison
`Φ` and its lift formulas are retained. -/
private theorem exists_boundedChartSectionComparison {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    (x : GeometricPoint Y) (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) Y)
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (t : Spec (CommRingCat.of x.K) ⟶ V)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (B : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) (hV : B.Contains V) :
    let s : Stacks.AlgebraicGeometry.GeometricPoint V := ⟨x.K, t⟩
    ∃ (Φ : ((AlgebraicGeometry.Scheme.pointSmallEtale t).fiber ⋙
          CategoryTheory.uliftFunctor.{u + 1}).Elements ⥤ p.fiber.Elements)
      (Ψ : (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elements ⥤ p.fiber.Elements),
      Φ.Initial ∧ Ψ.Initial ∧
      Ψ = Stacks.AlgebraicGeometry.etaleNeighborhoodForgetCutoff B V hV s ⋙
        (Stacks.CategoryTheory.Functor.Elements.uliftEquiv
          (AlgebraicGeometry.Scheme.pointSmallEtale t).fiber).functor ⋙ Φ ∧
      (∀ d, ((Φ.obj d).obj).V = AlgSpace.ofScheme.obj d.obj.left ∧
        (Φ.obj d).obj.v ≍ (ofPresheafHom (yoneda.map d.obj.hom)).vcomp b ∧
        ∃ z : geometricPointEtaleFiberValue x.point ((Φ.obj d).obj),
          (Φ.obj d).val =
            (e ≪≫ eqToIso (geometricPointEtaleFiber_eq_functor x.point)).inv.app
              ((Φ.obj d).obj) z ∧
          z.snd ≍ (ULift.up (Discrete.mk d.val.down.left) :
            ULift.{u + 1} (Discrete (Spec (CommRingCat.of x.K) ⟶ d.obj.left))) ∧
          z.iso.hom ≍ ηT.inv ≫
            (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map
              (eqToHom (congrArg
                (fun w : Spec (CommRingCat.of x.K) ⟶ V => ULift.up (Discrete.mk w))
                d.val.down.w.symm))) ∧
      (∀ {d₁ d₂} (m : d₁ ⟶ d₂),
        ((Φ.map m).hom).φ ≍ AlgSpace.ofScheme.map m.hom.left) ∧
      (∀ (U : (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elements),
        ((Ψ.obj U).obj).V =
          AlgSpace.ofScheme.obj ((Stacks.AlgebraicGeometry.SmallEtale.toScheme B V hV).obj U.obj) ∧
        (Ψ.obj U).obj.v ≍
          (ofPresheafHom (yoneda.map (B.inclusion.map U.obj.obj.hom))).vcomp b ∧
        ∃ z : geometricPointEtaleFiberValue x.point ((Ψ.obj U).obj),
          (Ψ.obj U).val =
            (e ≪≫ eqToIso (geometricPointEtaleFiber_eq_functor x.point)).inv.app
              ((Ψ.obj U).obj) z ∧
          z.snd ≍ (ULift.up (Discrete.mk U.val.val) :
            ULift.{u + 1} (Discrete (Spec (CommRingCat.of x.K) ⟶
              (Stacks.AlgebraicGeometry.SmallEtale.toScheme B V hV).obj U.obj))) ∧
          z.iso.hom ≍ ηT.inv ≫
            (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map
              (eqToHom (congrArg
                (fun w : Spec (CommRingCat.of x.K) ⟶ V => ULift.up (Discrete.mk w))
                U.val.property.symm))) ∧
      (∀ {U₁ U₂ : (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elements} (f : U₁ ⟶ U₂),
        ((Ψ.map f).hom).φ ≍
          AlgSpace.ofScheme.map ((Stacks.AlgebraicGeometry.etaleNeighborhoodDiagram B V hV s).map f)) ∧
      ∃ hVeq : ∀ U : (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elements,
          ((Ψ.obj U).obj).V =
            AlgSpace.ofScheme.obj ((Stacks.AlgebraicGeometry.etaleNeighborhoodDiagram B V hV s).obj U),
        ∀ {U₁ U₂ : (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elements} (f : U₁ ⟶ U₂),
          RingHom.comp
              (structurePresheafSectionEquiv (hVeq U₁)).toRingHom
              (Scheme.Γ.map ((Stacks.AlgebraicGeometry.etaleNeighborhoodDiagram B V hV s).map f).op).hom =
            RingHom.comp
              ((structurePresheaf Y.toSchPseudofunctor).map ((Ψ.map f).hom).op).hom
              (structurePresheafSectionEquiv (hVeq U₂)).toRingHom := by
  obtain ⟨Φ, hΦI, hObj, hMap⟩ :=
    exists_chartPointToPFiberElements_initial p x e b hb t ηT
  let s : Stacks.AlgebraicGeometry.GeometricPoint V := ⟨x.K, t⟩
  let cutoff := Stacks.AlgebraicGeometry.etaleNeighborhoodForgetCutoff B V hV s
  let uliftF :=
    (Stacks.CategoryTheory.Functor.Elements.uliftEquiv
      (AlgebraicGeometry.Scheme.pointSmallEtale t).fiber).functor
  let Ψ := cutoff ⋙ uliftF ⋙ Φ
  haveI : cutoff.Initial :=
    Stacks.AlgebraicGeometry.initial_etaleNeighborhoodForgetCutoff B V hV s
  haveI : uliftF.IsEquivalence := inferInstance
  haveI : (cutoff ⋙ uliftF).Initial := Functor.initial_comp cutoff uliftF
  haveI : Ψ.Initial := Functor.initial_comp (cutoff ⋙ uliftF) Φ
  have hVeq : ∀ U : (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elements,
      ((Ψ.obj U).obj).V =
        AlgSpace.ofScheme.obj ((Stacks.AlgebraicGeometry.etaleNeighborhoodDiagram B V hV s).obj U) := by
    intro U
    dsimp only [Ψ]
    rw [Functor.comp_obj, Functor.comp_obj, (hObj (uliftF.obj (cutoff.obj U))).1]
    rfl
  refine ⟨Φ, Ψ, hΦI, inferInstance, rfl, hObj, hMap, ?_, ?_, hVeq, ?_⟩
  · intro U
    dsimp only [Ψ]
    rw [Functor.comp_obj, Functor.comp_obj]
    exact hObj (uliftF.obj (cutoff.obj U))
  · intro U₁ U₂ f
    dsimp only [Ψ]
    rw [Functor.comp_map, Functor.comp_map]
    exact hMap (uliftF.map (cutoff.map f))
  · intro U₁ U₂ f
    ext a
    exact structurePresheafSectionEquiv_natural
      ((Stacks.AlgebraicGeometry.etaleNeighborhoodDiagram B V hV s).map f) (hVeq U₁) (hVeq U₂)
      ((Ψ.map f).hom) (by
        dsimp only [Ψ]
        rw [Functor.comp_map, Functor.comp_map]
        exact hMap (uliftF.map (cutoff.map f))) a

/-- Two étale chart objects with equal underlying algebraic spaces and heterogeneously
equal chart morphisms are equal (the remaining field is a proposition). -/
private lemma algebraicSpaceEtaleObject_eq_of_V_eq_v_heq {Y : StackInGroupoids.{u}}
    {X₁ X₂ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (hV : X₁.V = X₂.V) (hv : X₁.v ≍ X₂.v) : X₁ = X₂ := by
  cases X₁ with | mk V₁ v₁ e₁ =>
  cases X₂ with | mk V₂ v₂ e₂ =>
  dsimp only at hV hv
  subst hV
  obtain rfl := eq_of_heq hv
  rfl

/-- The inverse component of `(e ≪≫ eqToIso hF)` applied to a value of the target
functor is the inverse component of `e` applied to the cast of that value. -/
private lemma isoInvApp_trans_eqToIso_cast {C : Type w} [Category.{v} C]
    {A F G : C ⥤ Type u} (hF : F = G) (e : A ≅ F) (c : C) (z : G.obj c) :
    (e ≪≫ eqToIso hF).inv.app c z =
      e.inv.app c (cast (congrArg (fun H => H.obj c) hF.symm) z) := by
  subst hF
  simp

/-- A single lifted chart leg: a pointed étale object whose underlying algebraic space
is represented by `W`, whose chart morphism and pointed value are the ones of the
lift `l` of `t` along `j : W ⟶ V`, has the same pointed germ as the chart germ image
of the corresponding global section. -/
private lemma pointedEtaleGerm_eq_chartGermImage {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    {x : GeometricPoint Y} (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) Y)
    (t : Spec (CommRingCat.of x.K) ⟶ V)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    {W : Scheme.{u}} (j : W ⟶ V)
    (hW : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map j)).vcomp b))
    (l : Spec (CommRingCat.of x.K) ⟶ W) (hl : l ≫ j = t)
    {X : p.fiber.Elements} (hV : X.obj.V = AlgSpace.ofScheme.obj W)
    (hv : X.obj.v ≍ (ofPresheafHom (yoneda.map j)).vcomp b)
    (hz : ∃ z : geometricPointEtaleFiberValue x.point X.obj,
      X.val =
        (e ≪≫ eqToIso (geometricPointEtaleFiber_eq_functor x.point)).inv.app
          X.obj z ∧
      z.snd ≍ (ULift.up (Discrete.mk l) :
        ULift.{u + 1} (Discrete (Spec (CommRingCat.of x.K) ⟶ W))) ∧
      z.iso.hom ≍ ηT.inv ≫
        (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map
          (eqToHom (congrArg
            (fun w : Spec (CommRingCat.of x.K) ⟶ V => ULift.up (Discrete.mk w))
            hl.symm)))
    (a : Γ(W, ⊤)) :
    pointedEtaleGerm p X.val (structurePresheafSectionEquiv hV a) =
      chartGermImage p e b t ηT j hW l hl
        ((representedGlobalSectionsEvaluation W).symm a) := by
  cases X with | mk d =>
  rename_i D
  obtain ⟨z, hzval, hzsnd, hziso⟩ := hz
  have hObj : D = chartGermObject b j hW :=
    algebraicSpaceEtaleObject_eq_of_V_eq_v_heq hV hv
  subst hObj
  cases z with | mk a₁ b₁ e₁ =>
  cases a₁ with | mk u₁ =>
  cases u₁
  have hsnd : b₁ = ULift.up (Discrete.mk l) := eq_of_heq hzsnd
  subst hsnd
  have hz_eq : (⟨Discrete.mk (), ULift.up (Discrete.mk l), e₁⟩ :
        geometricPointEtaleFiberValue x.point (chartGermObject b j hW)) =
      chartGermPoint b t ηT j hW l hl := by
    refine geometricPointEtaleFiberValue_ext (z₂ := chartGermPoint b t ηT j hW l hl) rfl ?_
    have hiso : e₁.hom = ηT.inv ≫
        (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map
          (eqToHom (congrArg
            (fun w : Spec (CommRingCat.of x.K) ⟶ V => ULift.up (Discrete.mk w))
            hl.symm)) := eq_of_heq hziso
    rw [hiso]
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  rw [hzval, hz_eq, isoInvApp_trans_eqToIso_cast,
    chartGermImage_eq_pointedEtaleGerm p e b t ηT j hW l hl
      ((representedGlobalSectionsEvaluation W).symm a)]
  congr 1

/-- Transport of the structure map along a ring equivalence: for `E : X ≃+* S`, an
`R`-algebra equivalence `A : X ≃ₐ[R] H` and an `R`-algebra map `F : H →ₐ[R] Ω`, the
composite of `F` after `A` after `E.symm` after `E` after the structure map `R → X` is
the structure map `R → Ω`. -/
private lemma lam_comp_eq_algebraMap_of_algEquiv {R X H Ω S : Type*} [CommRing R]
    [CommRing X] [Algebra R X] [CommRing H] [Algebra R H] [CommRing Ω] [Algebra R Ω]
    [CommRing S]
    (E : X ≃+* S) (A : X ≃ₐ[R] H) (F : H →ₐ[R] Ω) :
    (F.toRingHom.comp (E.symm.trans A.toRingEquiv).toRingHom).comp
        (E.toRingHom.comp (algebraMap R X)) = algebraMap R Ω := by
  ext r
  simp

/-- One-chart form of the geometric stalk identification: for a single étale representable
scheme chart of a Deligne-Mumford stack and a lift of the geometric point to the chart, the
stalk of the structure sheaf at the corresponding étale site point is isomorphic to the strict
henselization of the chart stalk, compatibly with the germ map from the chart stalk and with
the point map to the separable closure of the chart residue field. -/
@[blueprint "stack_etale_stalk_iso_of_chart"]
theorem stackEtaleStalkIso_of_chart {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    (x : GeometricPoint Y) (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    (V : Scheme.{u}) (b : StackInGroupoids.Hom (schemeStack V) Y)
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (t : Spec (CommRingCat.of x.K) ⟶ V)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))) :
    ∃ (ξ : ↥(Spec (CommRingCat.of x.K))) (y : ↥V), t ξ = y ∧
      ∃ (ι : ↥(V.presheaf.stalk y) →+*
          ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
            (structureSheafCommRing Y.toSchPseudofunctor)))
        (i : ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
            (structureSheafCommRing Y.toSchPseudofunctor)) ≃+*
          ↥(TauCeti.StrictHenselization.algebra ↥(V.presheaf.stalk y)
            (SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y)))))
        (lam : ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
            (structureSheafCommRing Y.toSchPseudofunctor)) →+*
          SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y))),
        IsEtaleChartGermAt p x e V b t ηT ξ y ι ∧
        i.toRingHom.comp ι =
          algebraMap ↥(V.presheaf.stalk y)
            ↥(TauCeti.StrictHenselization.algebra ↥(V.presheaf.stalk y)
              (SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y)))) ∧
        lam.comp ι =
          algebraMap ↥(V.presheaf.stalk y)
            (SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y))) ∧
        (TauCeti.StrictHenselization.toTarget ↥(V.presheaf.stalk y)
          (SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y)))).toRingHom.comp
            i.toRingHom = lam := by
  let s : Stacks.AlgebraicGeometry.GeometricPoint V := ⟨x.K, t⟩
  let ξ : ↥(Spec (CommRingCat.of x.K)) := IsLocalRing.closedPoint x.K
  let y : ↥V := t ξ
  let B : Stacks.AlgebraicGeometry.BigEtaleSite.{u} := Stacks.AlgebraicGeometry.BigEtaleSite.containing V
  let hV : B.Contains V := Stacks.AlgebraicGeometry.BigEtaleSite.contains_containing V
  obtain ⟨Φ, Ψ, hΦI, hΨI, hΨeq, hΦobj, hΦmap, hΨobj, hΨmap, hVeq, hnat⟩ :=
    exists_boundedChartSectionComparison p x e b hb t ηT B hV
  haveI : Ψ.Initial := hΨI
  obtain ⟨E, hEleg⟩ :=
    etaleLocalRingEquiv_stackStalk_of_bounded p B hV s Ψ hVeq hnat
  obtain ⟨A⟩ := etaleLocalRing_algEquiv_strictHenselization B V hV s
  letI : Algebra ↥(V.presheaf.stalk (s.hom (IsLocalRing.closedPoint s.residueField)))
      ↥(Stacks.AlgebraicGeometry.etaleLocalRing B V hV s) :=
    Stacks.AlgebraicGeometry.etaleLocalRingAlgebra B V hV s
  let ι : ↥(V.presheaf.stalk y) →+*
      ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
        (structureSheafCommRing Y.toSchPseudofunctor)) :=
    E.toRingHom.comp
      (algebraMap ↥(V.presheaf.stalk (s.hom (IsLocalRing.closedPoint s.residueField)))
        ↥(Stacks.AlgebraicGeometry.etaleLocalRing B V hV s))
  have hGerm : IsEtaleChartGermAt p x e V b t ηT ξ y ι := by
    rw [IsEtaleChartGermAt_def]
    intro W j inst l hl hy hW C T z q g a H
    have hWsize :=
      (Stacks.AlgebraicGeometry.Scheme.size_le_of_mono_locallyOfFinitePresentation j).trans_lt hV
    let fB : B.obj W hWsize ⟶ B.obj V hV := ObjectProperty.homMk j
    haveI : Etale (B.inclusion.map fB) := by
      change Etale j
      infer_instance
    let Uelem := (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).elementsMk
      (Stacks.AlgebraicGeometry.SmallEtale.ofEtaleHom B fB) ⟨l, hl⟩
    obtain ⟨hVΨ, hvΨ, zΨ, hzval, hzsnd, hziso⟩ := hΨobj Uelem
    have hgerm := Stacks.AlgebraicGeometry.structureSheafStalkFromLocalRing_germ B V hV s (op Uelem) a
      (representedGlobalSectionsEvaluation W g) (by
        have htr : ∀ {u v : ↥V} (h1 h2 : u = v) (a0 : ↥(V.presheaf.stalk u)),
            cast (congrArg (fun v => ↥(V.presheaf.stalk v)) h1) a0 = h2 ▸ a0 := by
          intro u v h1 h2 a0
          cases h1
          cases h2
          rfl
        dsimp only
        rw [representedGlobalSectionsEvaluation_apply, ← htr hy.symm _ a]
        exact H)
    have hleg := pointedEtaleGerm_eq_chartGermImage p e b t ηT j hW l hl
      (hVΨ) hvΨ ⟨zΨ, hzval, hzsnd, hziso⟩
      (representedGlobalSectionsEvaluation W g)
    rw [RingEquiv.symm_apply_apply] at hleg
    have hιa : ι a = E (Stacks.AlgebraicGeometry.structureSheafStalkFromLocalRing B V hV s a) :=
      congrArg E (DFunLike.congr_fun (Stacks.AlgebraicGeometry.algebraMap_etaleLocalRing B V hV s) a)
    refine hιa.trans ?_
    rw [hgerm]
    exact (hEleg (op Uelem) (representedGlobalSectionsEvaluation W g)).trans hleg
  have hιi : ∀ a : ↥(V.presheaf.stalk y), (E.symm.trans A.toRingEquiv) (ι a) =
      (algebraMap ↥(V.presheaf.stalk y)
        ↥(TauCeti.StrictHenselization.algebra ↥(V.presheaf.stalk y)
          (SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y))))) a := by
    intro a
    show A.toRingEquiv (E.symm (E
        ((algebraMap ↥(V.presheaf.stalk (s.hom (IsLocalRing.closedPoint s.residueField)))
          ↥(Stacks.AlgebraicGeometry.etaleLocalRing B V hV s)) a))) = _
    rw [RingEquiv.symm_apply_apply]
    exact A.commutes a
  refine ⟨ξ, y, rfl, ι, E.symm.trans A.toRingEquiv,
    (TauCeti.StrictHenselization.toTarget ↥(V.presheaf.stalk y)
      (SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y)))).toRingHom.comp
      (E.symm.trans A.toRingEquiv).toRingHom, hGerm, ?_, ?_, rfl⟩
  · ext a
    exact hιi a
  · exact lam_comp_eq_algebraMap_of_algEquiv E A
      (TauCeti.StrictHenselization.toTarget ↥(V.presheaf.stalk y)
        (SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y))))

/-- Direct identification of the `StacksFrontier` étale local ring of a scheme étale chart `V`
at a lifted geometric point `⟨x.K, t⟩` with the stack structure-sheaf stalk at the corresponding
small-étale site point `p`, sending every étale-neighborhood colimit leg to the sheafified germ
of the corresponding represented global function on the lifted chart object. -/
theorem stackEtaleStalkEquiv_etaleLocalRing_of_chart {Y : StackInGroupoids.{u}}
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    (x : GeometricPoint Y) (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) Y)
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (t : Spec (CommRingCat.of x.K) ⟶ V)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (B : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) (hV : B.Contains V) :
    let s : Stacks.AlgebraicGeometry.GeometricPoint V := ⟨x.K, t⟩
    ∃ E : ↥(Stacks.AlgebraicGeometry.etaleLocalRing B V hV s) ≃+*
        ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
          (structureSheafCommRing Y.toSchPseudofunctor)),
      ∀ (U : (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s).Elementsᵒᵖ)
        (a : ↥((Stacks.AlgebraicGeometry.etaleNeighborhoodSections B V hV s).obj U))
        (hW : IsRepresentableWith (HoldsViaSome @Etale)
          ((ofPresheafHom (yoneda.map (B.inclusion.map U.unop.obj.obj.hom))).vcomp b)),
        let W := (Stacks.AlgebraicGeometry.SmallEtale.toScheme B V hV).obj U.unop.obj
        let C : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
          ⟨AlgSpace.ofScheme.obj W,
            (ofPresheafHom (yoneda.map (B.inclusion.map U.unop.obj.obj.hom))).vcomp b, hW⟩
        let z : geometricPointEtaleFiberValue x.point C :=
          { fst := Discrete.mk ()
            snd := ULift.up (Discrete.mk U.unop.val.val)
            iso := ηT.symm ≪≫ (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.mapIso
              (eqToIso (congrArg (fun k => ULift.up (Discrete.mk k)) U.unop.val.property.symm)) }
        let q := e.inv.app C (cast (congrArg (fun F => F.obj C)
          (geometricPointEtaleFiber_eq_functor x.point)).symm z)
        E ((CategoryTheory.Limits.colimit.ι
            ((Functor.Elements.π (Stacks.AlgebraicGeometry.geometricPointFiber B V hV s)).op ⋙
              (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf B V hV).obj) U).hom a) =
          (p.toPresheafFiber C q (structureSheafCommRing Y.toSchPseudofunctor).obj).hom
            (((CategoryTheory.toSheafify (etaleTopology Y.toSchPseudofunctor)
              (structurePresheaf Y.toSchPseudofunctor)).app (op C)).hom
              ((representedGlobalSectionsEvaluation W).symm a)) := by
  intro s
  obtain ⟨_, Ψ, _, hΨI, _, _, _, hΨobj, _, hVeq, hnat⟩ :=
    exists_boundedChartSectionComparison p x e b hb t ηT B hV
  have : Ψ.Initial := hΨI
  obtain ⟨E, hEleg⟩ := etaleLocalRingEquiv_stackStalk_of_bounded p B hV s Ψ hVeq hnat
  refine ⟨E, fun U a hW => ?_⟩
  obtain ⟨hVΨ, hvΨ, zΨ, hzval, hzsnd, hziso⟩ := hΨobj U.unop
  exact (hEleg U a).trans
    (pointedEtaleGerm_eq_chartGermImage p e b t ηT
      (B.inclusion.map U.unop.obj.obj.hom) hW U.unop.val.val U.unop.val.property
      hVΨ hvΨ ⟨zΨ, hzval, hzsnd, hziso⟩ a)

end HodgeAtoms.Stack
