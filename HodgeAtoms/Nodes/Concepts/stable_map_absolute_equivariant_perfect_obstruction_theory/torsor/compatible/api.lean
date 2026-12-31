module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.presented.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api

public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.property
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.property
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.cocycle
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.module_naturality
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.module_pullback
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.marking.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory
/-- A bundle with linearization descends with its marking and the map lifting property. -/
theorem effectiveLinearizedModule
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hO : dmTorsorActionTriple c p act O)
    {ht : IsDeligneMumford (tripDom (G := G) X.toBase)}
    (M : DifferentialStackModules X.X) (l : DmStackModuleLinearization S G hX act hGX ht M)
    (hm : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) M)
    (eff : DmEffectiveBundleDescent c hP hZ) :
    let F := dmModulePullback c hZ hP
    let B := dmModulePullback p hX hP
    ∃ (N : DifferentialStackModules Z) (_ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) N)
      (j : F.obj N ≅ B.obj M),
      DmTorsorModuleMarking c p act O hX hP hZ hGX j.hom l.lin ∧
      ∀ (W : DifferentialStackModules Z) (w : F.obj W ⟶ B.obj M),
        DmTorsorModuleMarking c p act O hX hP hZ hGX w l.lin →
        ∃ f : W ⟶ N, F.map f ≫ j.hom = w := by
  intro F B
  unfold DmEffectiveBundleDescent at eff
  have hx := dmModuleTransition_cocycle c p act O hX hP hZ hGX hO M l
  obtain ⟨N, hN, j, hj, lift⟩ := eff (B.obj M)
    (dmModulePullback_preserves_isFiniteLocallyFree p hX hP M hm) _ hx
  exact ⟨N, hN, j, (DmTorsorModuleMarking_iff c p act O hX hP hZ hGX j.hom l.lin).mpr hj,
    fun W w hw => lift W w ((DmTorsorModuleMarking_iff c p act O hX hP hZ hGX w l.lin).mp hw)⟩

/-- Composing a marking with an equivariant map gives a compatible map. -/
theorem DmTorsorModuleMarking_comp
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    {N : DifferentialStackModules Z} {M T : DifferentialStackModules X.X}
    (w : (dmModulePullback c hZ hP).obj N ⟶ (dmModulePullback p hX hP).obj M)
    (d : M ⟶ T)
    (l : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G X) hX hGX).obj M ≅
      (dmModulePullback act.smul hX hGX).obj M)
    (r : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G X) hX hGX).obj T ≅
      (dmModulePullback act.smul hX hGX).obj T)
    (hw : DmTorsorModuleMarking c p act O hX hP hZ hGX w l)
    (hd : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G X) hX hGX).map d ≫ r.hom =
      l.hom ≫ (dmModulePullback act.smul hX hGX).map d) :
    DmTorsorModuleMarking c p act O hX hP hZ hGX (w ≫ (dmModulePullback p hX hP).map d) r := by
  let R := twoFibreProductStack c c
  let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
  let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
  let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
  let s := groupSchemeActionProjectionPseudofunctor G X
  have hd' := fixedModuleDescentIso_naturality p O.transition s act.smul a b O.before O.afterAction
    hX hP hGX hR d l r hd
  have hw' := (DmTorsorModuleMarking_iff c p act O hX hP hZ hGX w l).mp hw
  apply (DmTorsorModuleMarking_iff c p act O hX hP hZ hGX _ r).mpr
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, hd', ← Category.assoc, hw', Category.assoc]

/-- A compatible map between marked pullbacks lifts to a marked arrow if the
second marking receives the composites with the first. -/
theorem arrowIsoWithMarkings {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ D) (B : E ⥤ D) {A T : E} (d : A ⟶ T)
    (V : C → Prop)
    (L : ∀ N : C, (F.obj N ⟶ B.obj A) → Prop)
    (R : ∀ N : C, (F.obj N ⟶ B.obj T) → Prop)
    (l : ∃ (N : C) (_ : V N) (i : F.obj N ≅ B.obj A), L N i.hom ∧
      ∀ (W : C) (w : F.obj W ⟶ B.obj A), L W w → ∃ f : W ⟶ N, F.map f ≫ i.hom = w)
    (r : ∃ (N : C) (_ : V N) (j : F.obj N ≅ B.obj T), R N j.hom ∧
      ∀ (W : C) (w : F.obj W ⟶ B.obj T), R W w → ∃ f : W ⟶ N, F.map f ≫ j.hom = w)
    (comp : ∀ (W : C) (w : F.obj W ⟶ B.obj A), L W w → R W (w ≫ B.map d)) :
    ∃ a : Arrow C, V a.left ∧ V a.right ∧
      ∃ e : F.mapArrow.obj a ≅ B.mapArrow.obj (Arrow.mk d),
        L a.left e.hom.left ∧ R a.right e.hom.right := by
  obtain ⟨N,hN,i,hi,_⟩ := l
  obtain ⟨P,hP,j,hj,lift⟩ := r
  obtain ⟨f,hf⟩ := lift N _ (comp N i.hom hi)
  exact ⟨Arrow.mk f, hN, hP, Arrow.isoMk i j hf.symm, hi, hj⟩

/-- Effective descent on the kernel pair descends an equivariant differential. -/
theorem linearizedDifferentialOfEffective
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hO : dmTorsorActionTriple c p act O)
    (K : DerivedCategory (DifferentialStackModules X.X))
    (A : GlobalTwoTermPresentation X.X hX K)
    (lin : EquivariantTwoTermLinearization S G hX act K A hGX)
    (eff : DmEffectiveBundleDescent c hP hZ) :
    ∃ d : Arrow (DifferentialStackModules Z),
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) d.left ∧
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) d.right ∧
      ∃ e : (dmModulePullback c hZ hP).mapArrow.obj d ≅
          (dmModulePullback p hX hP).mapArrow.obj (Arrow.mk A.differential),
        DmTorsorModuleMarking c p act O hX hP hZ hGX e.hom.left lin.linNeg.lin ∧
        DmTorsorModuleMarking c p act O hX hP hZ hGX e.hom.right lin.linZero.lin := by
  exact arrowIsoWithMarkings (dmModulePullback c hZ hP) (dmModulePullback p hX hP)
    A.differential (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)))
    (fun N w => DmTorsorModuleMarking c p act O hX hP hZ hGX (E := N) (A := A.neg) w lin.linNeg.lin)
    (fun N w => DmTorsorModuleMarking c p act O hX hP hZ hGX (E := N) (A := A.zero) w lin.linZero.lin)
    (effectiveLinearizedModule c p act O hX hP hZ hGX hO A.neg lin.linNeg A.neg_locallyFree eff)
    (effectiveLinearizedModule c p act O hX hP hZ hGX hO A.zero lin.linZero A.zero_locallyFree eff)
    (fun N w hw => DmTorsorModuleMarking_comp c p act O hX hP hZ hGX (N := N) w A.differential
      lin.linNeg.lin lin.linZero.lin hw lin.lin_differential)

end HodgeAtoms
