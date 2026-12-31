module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.lies_over
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare

/-!
# Conormal surjections given by a map onto the conormal module
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Base[" k "]" => (⟨schemeStack Pt[k], 𝟙 (schemeStack Pt[k]).toSchPseudofunctor⟩ :
  StackOver Pt[k])
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Let `i : F ⟶ X` be a morphism of Deligne–Mumford stacks, `N` a finite locally free module on `F`
and `p` a map from the étale module of the dual of `N` to the conormal module of `i`. A surjection `Q`
from the dual of `N` to the conormal sheaf of `i` presents `p` if on every étale scheme chart `T ⟶ X`
with closed base change `U ⟶ T`, a section of the dual of `N` on `U` which `Q` sends to the class of a
function `s` on `T` that vanishes on `U` is sent by `p` to the class of `s`. -/
@[blueprint "conormal_surjection_presents"]
def ConormalSurjectionPresents {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {N : StackFiniteLocallyFreeModule F} (Q : StackConormalSurjection i N)
    (p : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ⟶
        dmConormalModule i hX hF) : Prop :=
  ∀ (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)) (_ : IsDmCartesianChart c)
    (hc : AlgebraicGeometry.IsClosedImmersion c.schemeMap),
    let φ : StackInGroupoids.Hom (ofAlgSpace c.source.object.V) (ofAlgSpace c.target.object.V) :=
      HodgeAtoms.Stack.ofPresheafHom c.square.1.hom
    let y : Pseudofunctor.CoGrothendieck (ofAlgSpace c.source.object.V).toSchPseudofunctor :=
      schemePointObject (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom)
    let j : c.source.object.V.obj.Elements := Functor.elementsMk _ (op c.source.U)
      (c.source.chart.inv.hom.app (op c.source.U) (𝟙 c.source.U))
    let y₂ : Pseudofunctor.CoGrothendieck (ofAlgSpace c.target.object.V).toSchPseudofunctor :=
      schemePointObject (T := c.target.U) (ofPresheafHom c.target.chart.inv.hom)
    let x := (Pseudofunctor.CoGrothendieck.map c.source.object.v).obj y
    ∀ (e : (Pseudofunctor.CoGrothendieck.map φ).obj y ⟶ y₂) (_ : e.base = c.schemeMap)
      (A : ClosedBaseChangeChart i) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t) (a : x ⟶ A.u)
      (b : (Pseudofunctor.CoGrothendieck.map c.target.object.v).obj (y₂) ⟶ schemePointObject A.t)
      (_ : (Pseudofunctor.CoGrothendieck.map i).map a ≫ A.arrow =
        squareCellComponent c.source.object.v i φ c.target.object.v c.square.2.symm y ≫
          (Pseudofunctor.CoGrothendieck.map c.target.object.v).map e ≫ b)
      (sq : IsPullback c.schemeMap (show c.source.U ⟶ A.u.base from a.base)
        (show c.target.U ⟶ A.T from b.base) A.immersion),
      let D := stackFiniteLocallyFree_dual N
      let E : FiniteLocallyFreeSheaf c.source.U := N.pullback x
      let qc : E.dual.obj ⟶ c.schemeMap.conormal.obj :=
        (dualPullbackIsoOfIso (show c.source.U ⟶ A.u.base from a.base) (N.pullback A.u) E
          (stackFiniteLocallyFree_trans N a)).inv ≫
          (Scheme.Modules.pullback (show c.source.U ⟶ A.u.base from a.base)).map (Q.map A hA) ≫
          @conormalCartesianMap A.u.base c.source.U A.T c.target.U A.immersion c.schemeMap
            a.base b.base A.closed hc sq
      let I := c.schemeMap.ker.sheaf
      ∀ (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor D.carrier c.source.object))
        (z : Γ(E.dual.obj, ⊤)) (σ : Γ(I, ⊤))
        (w : (cotangentKernelInSourceRing.{u + 1}
          (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op c.source.object)),
        ((D.pullbackIso x).hom.app (op (Over.mk (𝟙 x)))).hom
            (show D.carrier.val.obj (op x) from
              (show D.carrier.val.obj (op (etaleElemToCoGroth c.source.object
                j)) from s.1 j)) =
          Scheme.Hom.pullbackSections (𝟙 c.source.U) E.dual.obj ⊤ z →
        qc.app ⊤ z =
          Scheme.Modules.Hom.app c.schemeMap.conormalObjIsoPullbackKer.inv ⊤
            (Scheme.Hom.pullbackSections c.schemeMap I ⊤ σ) →
        dmConormalKernelInclusion i hX hF c.source.object w =
          dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF c.square)
            (dmChartFunction c.target (c.schemeMap.ker.sheafι.app ⊤ σ)) →
        p.val.app (op c.source.object)
            (stackFiniteLocallyFree_toEtaleSection D (op c.source.object) s) =
          dmConormalClass i hX hF c.source.object w

end HodgeAtoms
