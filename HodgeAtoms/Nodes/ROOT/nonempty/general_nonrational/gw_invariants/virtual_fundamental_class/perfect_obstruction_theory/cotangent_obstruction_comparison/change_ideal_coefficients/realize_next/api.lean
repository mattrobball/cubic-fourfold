module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.chart_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.realization_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.realization.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.pullback.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image


set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
set_option backward.isDefEq.respectTransparency true

attribute [local instance] HasDerivedCategory.standard

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


universe u
open HodgeAtoms.SchemeEtaleZariski
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Zar" X:arg => Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)
local notation "small" W:arg => op (AsSmall.equiv.functor.obj W)

set_option cleanup.letToHave false in
/-- If two maps of modules agree under the Zariski models, then their
pullbacks agree on all the stored scheme charts of the algebraic space. -/
theorem chartPullbackRealizationIso_map
    {Z : Scheme.{u}} {P : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Z))
    (X : AlgSpace.{u}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (eg : Cell(ofAlgSpace X, schemeStack Z; r.vcomp fP, algebraicSpaceStackMap g))
    {N N' : Z.Modules} (v : N ⟶ N') (hN : N.IsQuasicoherent) (hN' : N'.IsQuasicoherent)
    {A A' : Modules (schemeStack Z)} (a : A ⟶ A')
    (l : uliftModulePresheaf.{u+1} Z.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf Z A)
    (l' : uliftModulePresheaf.{u+1} Z.ringCatSheaf.obj N'.val ≅ schemeEtaleZariskiModulePresheaf Z A')
    (ha : ∀ (W : Z.Opens) (x : Γ(N, W)),
      ((Sheaf.moduleDirectImage (SchemeEtaleZariski.etaleZariskiRingedToposMorphism Z)).map a).val.app
        (op (AsSmall.equiv.functor.obj W)) (l.hom.app (op W) (ULift.up x)) =
          l'.hom.app (op W) (ULift.up (v.app W x))) :
    let RZ := structureSheafCommRing (ofAlgSpace (AlgSpace.ofScheme.obj Z)).toSchPseudofunctor
    let RP := structureSheafCommRing P.toSchPseudofunctor
    let RX := structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor
    let F := modulePullback RZ RP (inducedEtaleRingedToposMorphism (X := ofAlgSpace (AlgSpace.ofScheme.obj Z)) (X' := P) fP (SDM Z) hP)
    let G := modulePullback RP RX (inducedEtaleRingedToposMorphism r hP (algebraicSpace_isDeligneMumford X))
    let M := dmModulePullbackObj hP (algebraicSpace_isDeligneMumford X) r (dmModulePullbackObj (SDM Z) hP fP A)
    let M' := dmModulePullbackObj hP (algebraicSpace_isDeligneMumford X) r (dmModulePullbackObj (SDM Z) hP fP A')
    let w : M ⟶ M' := G.map (F.map a)
    let L := restrictModuleToSchemeCharts X
    ∀ (e : L.obj M ≅ quasiCoherentPullback X Z g N hN)
      (e' : L.obj M' ≅ quasiCoherentPullback X Z g N' hN'),
      isChartPullbackRealizationIso hP fP X r g eg N hN A l e →
      isChartPullbackRealizationIso hP fP X r g eg N' hN' A' l' e' →
      ∀ (U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object))
        (x : (L.obj M).val.obj (op U)),
        (e'.hom.val.app (op U) ((L.map w).val.app (op U) x)).down =
          ((Scheme.Modules.pullback (schemeChartToBase U (algebraicSpaceStackMap g))).map v).app ⊤
            (e.hom.val.app (op U) x).down := by
  intro RZ RP RX F G M M' w L e e' he he' U x
  obtain ⟨c, s, ⟨m, hm, hs⟩, hx⟩ := he U
  obtain ⟨c', s', ⟨m', hm', hs'⟩, hx'⟩ := he' U
  have hc : c = c' := by
    apply Iso.ext
    exact (subsingleton_strongTrans_hom_schemeStack (C := U.U) (T := Z) _ _).elim _ _
  subst c'
  let u := schemeChartToBase U (algebraicSpaceStackMap g)
  let H := modulePullback RX (structureSheafCommRing (ofAlgSpace (AlgSpace.ofScheme.obj U.U)).toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism (X := ofAlgSpace X) (X' := ofAlgSpace (AlgSpace.ofScheme.obj U.U)) U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U))
  have cmp := chartPullbackSectionAgreement_map X g v hN hN' (M := M) (M' := M') w U
  have sec := cmp e e' s s'
  refine sec hx hx' ?_ x
  let B := dmModulePullbackObj (algebraicSpace_isDeligneMumford X) (SDM U.U) U.toX M
  let B' := dmModulePullbackObj (algebraicSpace_isDeligneMumford X) (SDM U.U) U.toX M'
  let b : B ⟶ B' := H.map w
  have natural := chartModulePullbackMap_map u v (B := B) (B' := B') a b l l' s s' ha
  have maps := natural m m' hs hs'
  intro z
  have eqv : ((Zar U.U).map b).val.app (small (⊤ : U.U.Opens))
      (s.hom.app (op ⊤) (ULift.up z)) =
      s'.hom.app (op ⊤) (ULift.up (((Scheme.Modules.pullback u).map v).app ⊤ z)) := by
    refine maps ?_ ⊤ z
    have sq := chartPullbackComparisonHom_square hP fP X r g eg a U.toX u c
    dsimp only at sq
    have ht := sq m m' hm hm'
    dsimp only [b, H, u, w, G, F, RZ, RP, RX, M, M', B, B', dmModulePullbackObj] at ht ⊢
    exact ht
  exact eqv

/-- On the same model the identity map forces any two realizations to agree. -/
theorem chartPullbackRealizationIso_unique
    {Z : Scheme.{u}} {P : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Z))
    (X : AlgSpace.{u}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (eg : Cell(ofAlgSpace X, schemeStack Z; r.vcomp fP, algebraicSpaceStackMap g))
    (N : Z.Modules) (hN : N.IsQuasicoherent) (A : Modules (schemeStack Z))
    (l : uliftModulePresheaf.{u+1} Z.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf Z A) :
    let M := dmModulePullbackObj hP (algebraicSpace_isDeligneMumford X) r
      (dmModulePullbackObj (SDM Z) hP fP A)
    let L := restrictModuleToSchemeCharts X
    ∀ (e e' : L.obj M ≅ quasiCoherentPullback X Z g N hN),
      isChartPullbackRealizationIso hP fP X r g eg N hN A l e →
      isChartPullbackRealizationIso hP fP X r g eg N hN A l e' → e = e' := by
  intro M L e e' he he'
  have hi : ∀ (W : Z.Opens) (x : Γ(N, W)),
      ((Zar Z).map (𝟙 A)).val.app (small W) (l.hom.app (op W) (ULift.up x)) =
        l.hom.app (op W) (ULift.up ((𝟙 N : N ⟶ N).app W x)) := by
    intro W x
    rw [CategoryTheory.Functor.map_id]
    rfl
  let RZ := structureSheafCommRing (ofAlgSpace (AlgSpace.ofScheme.obj Z)).toSchPseudofunctor
  let RP := structureSheafCommRing P.toSchPseudofunctor
  let RX := structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor
  let F := modulePullback RZ RP (inducedEtaleRingedToposMorphism (X := ofAlgSpace (AlgSpace.ofScheme.obj Z)) (X' := P) fP (SDM Z) hP)
  let G := modulePullback RP RX (inducedEtaleRingedToposMorphism r hP (algebraicSpace_isDeligneMumford X))
  have hm := chartPullbackRealizationIso_map hP fP X r g eg (𝟙 N) hN hN (𝟙 A) l l hi e e' he he'
  apply Iso.ext
  ext U x
  have hh := hm (unop U) x
  have hiw : L.map (G.map (F.map (𝟙 A))) = 𝟙 _ := by
    exact (congrArg (fun z => L.map (G.map z)) (F.map_id A)).trans
      ((congrArg L.map (G.map_id (F.obj A))).trans (L.map_id _))
  erw [hiw, (Scheme.Modules.pullback _).map_id] at hh
  exact ULift.ext hh.symm

end HodgeAtoms.Stack
