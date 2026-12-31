module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import StacksFrontier.Cotangent.Spaces.CotangentComplex
public import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpaceYoneda
public import StacksFrontier.CategoryTheory.Sites.Topos.MorphismOfTopoiRing

public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleRepresentableEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_dense_subsite_public.schemeEtaleComparison_denseSubsite
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_scheme_chart_dense_subsite
import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.HenselianPairRepresentedSections
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedModuleComparison
public import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleDenseSubsite
import Mathlib.CategoryTheory.Sites.Sheafification

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open HodgeAtoms TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

local notation "EtaleRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- The functor from the StacksFrontier small étale site of `schemeSpace (siteObject ... rX)`
to the project small étale site `AlgebraicSpaceEtaleObject (schemeStack X).toSchPseudofunctor`. -/
abbrev spaceEtaleToStackFunctor
    {B X : Scheme.{u}} (rX : X ⟶ B)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) :
    Stacks.AlgebraicGeometry.Space.SmallEtale Bsite B hSB
        (Stacks.AlgebraicGeometry.schemeSpace
          (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX)).obj ⥤
      AlgebraicSpaceEtaleObject (schemeStack X).toSchPseudofunctor :=
  (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence Bsite B hSB
      (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX)).functor ⋙
    Stacks.AlgebraicGeometry.SmallEtale.toEtaleSite
      (Stacks.AlgebraicGeometry.associatedBigEtaleSite Bsite) X hSX ⋙
    schemeEtaleComparisonFunctor X ⋙
    inducedFunctor (fun A : SchemeChartEtaleObjectData (schemeStack X).toSchPseudofunctor => A.object)

/-- `spaceEtaleToStackFunctor` is continuous and induces an equivalence on `Type (u + 1)`
sheaf topoi. -/
theorem spaceEtaleToStackFunctor_isContinuous_and_equiv
    {B X : Scheme.{u}} (rX : X ⟶ B)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) :
    let Xobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX
    let KX := Stacks.AlgebraicGeometry.Space.SmallEtale.topology Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Xobj).obj
    let JX := etaleTopology (schemeStack X).toSchPseudofunctor
    let ιX := spaceEtaleToStackFunctor rX Bsite hSB hSX
    ∃ (_ : ιX.IsContinuous KX JX),
      (ιX.sheafPushforwardContinuous (Type (u + 1)) KX JX).IsEquivalence := by
  intro Xobj KX JX ιX
  let E := Stacks.AlgebraicGeometry.associatedBigEtaleSite Bsite
  let K1 := Stacks.AlgebraicGeometry.SmallEtale.topology E X hSX
  let K2 := X.smallEtaleTopology
  let K3 := schemeObjectSite (schemeStack X).toSchPseudofunctor
  let e1 := (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence Bsite B hSB Xobj).functor
  let e2 := Stacks.AlgebraicGeometry.SmallEtale.toEtaleSite E X hSX
  let e3 := schemeEtaleComparisonFunctor X
  let e4 := inducedFunctor
    (fun A : SchemeChartEtaleObjectData (schemeStack X).toSchPseudofunctor => A.object)
  have : e1.IsContinuous KX K1 :=
    Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_functor Bsite B hSB Xobj
  have : e2.IsContinuous K1 K2 := Stacks.AlgebraicGeometry.SmallEtale.isContinuous_toEtaleSite E X hSX
  have : e3.IsDenseSubsite K2 K3 := schemeEtaleComparison_denseSubsite X
  have : e3.IsContinuous K2 K3 := inferInstance
  have : e4.IsDenseSubsite K3 JX := schemeChartsDense (AlgSpace.ofScheme.obj X)
  have : e4.IsContinuous K3 JX := inferInstance
  have : (e3 ⋙ e4).IsContinuous K2 JX := Functor.isContinuous_comp e3 e4 K2 K3 JX
  have : (e2 ⋙ e3 ⋙ e4).IsContinuous K1 JX := Functor.isContinuous_comp e2 (e3 ⋙ e4) K1 K2 JX
  have hC : ιX.IsContinuous KX JX := Functor.isContinuous_comp e1 (e2 ⋙ e3 ⋙ e4) KX K1 JX
  have : (e1.sheafPushforwardContinuous (Type (u + 1)) KX K1).IsEquivalence :=
    Stacks.AlgebraicGeometry.Space.isEquivalence_representedSmallEtaleRestriction Bsite B hSB Xobj
  have : (e2.sheafPushforwardContinuous (Type (u + 1)) K1 K2).IsEquivalence :=
    inferInstanceAs
      ((Stacks.AlgebraicGeometry.SmallEtale.sheafEquiv E X hSX (Type (u + 1))).inverse.IsEquivalence)
  have : (e3.sheafPushforwardContinuous (Type (u + 1)) K2 K3).IsEquivalence :=
    Functor.IsDenseSubsite.instIsEquivalenceSheafSheafPushforwardContinuous e3 K2 K3
  have : (e4.sheafPushforwardContinuous (Type (u + 1)) K3 JX).IsEquivalence :=
    Functor.IsDenseSubsite.instIsEquivalenceSheafSheafPushforwardContinuous e4 K3 JX
  let iso34 : (e4.sheafPushforwardContinuous (Type (u + 1)) K3 JX) ⋙
      (e3.sheafPushforwardContinuous (Type (u + 1)) K2 K3) ≅
      (e3 ⋙ e4).sheafPushforwardContinuous (Type (u + 1)) K2 JX :=
    Functor.sheafPushforwardContinuousComp e3 e4 (Type (u + 1)) K2 K3 JX
  have : ((e3 ⋙ e4).sheafPushforwardContinuous (Type (u + 1)) K2 JX).IsEquivalence :=
    Functor.isEquivalence_of_iso iso34
  let iso234 : ((e3 ⋙ e4).sheafPushforwardContinuous (Type (u + 1)) K2 JX) ⋙
      (e2.sheafPushforwardContinuous (Type (u + 1)) K1 K2) ≅
      (e2 ⋙ e3 ⋙ e4).sheafPushforwardContinuous (Type (u + 1)) K1 JX :=
    Functor.sheafPushforwardContinuousComp e2 (e3 ⋙ e4) (Type (u + 1)) K1 K2 JX
  have : ((e2 ⋙ e3 ⋙ e4).sheafPushforwardContinuous (Type (u + 1)) K1 JX).IsEquivalence :=
    Functor.isEquivalence_of_iso iso234
  let iso1234 : ((e2 ⋙ e3 ⋙ e4).sheafPushforwardContinuous (Type (u + 1)) K1 JX) ⋙
      (e1.sheafPushforwardContinuous (Type (u + 1)) KX K1) ≅
      ιX.sheafPushforwardContinuous (Type (u + 1)) KX JX :=
    Functor.sheafPushforwardContinuousComp e1 (e2 ⋙ e3 ⋙ e4) (Type (u + 1)) KX K1 JX
  exact ⟨hC, @Functor.isEquivalence_of_iso _ _ _ _ _ _ iso1234
    (((e2 ⋙ e3 ⋙ e4).sheafPushforwardContinuous (Type (u + 1)) K1 JX).asEquivalence.trans
      (e1.sheafPushforwardContinuous (Type (u + 1)) KX K1).asEquivalence).isEquivalence_functor⟩

/-- The equivalence morphism of topoi from the project small étale topos of `schemeStack X`
to the StacksFrontier small étale topos of `schemeSpace (siteObject ... rX)`, with pushforward
equal to restriction along `spaceEtaleToStackFunctor`. -/
abbrev spaceEtaleToStackToposHom
    {B X : Scheme.{u}} (rX : X ⟶ B)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) :
    Stacks.MorphismOfTopoi
      (Sheaf (etaleTopology (schemeStack X).toSchPseudofunctor) (Type (u + 1)))
      (Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology Bsite B hSB
        (Stacks.AlgebraicGeometry.schemeSpace
          (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX)).obj) (Type (u + 1))) :=
  letI := (spaceEtaleToStackFunctor_isContinuous_and_equiv rX Bsite hSB hSX).1
  letI := (spaceEtaleToStackFunctor_isContinuous_and_equiv rX Bsite hSB hSX).2
  let P := (spaceEtaleToStackFunctor rX Bsite hSB hSX).sheafPushforwardContinuous (Type (u + 1))
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX)).obj)
    (etaleTopology (schemeStack X).toSchPseudofunctor)
  { pushforward := P
    inverseImage := P.asEquivalence.inverse
    adj := P.asEquivalence.symm.toAdjunction
    preservesFiniteLimits := inferInstance }

/-- The counit of `ringAdjunction` for `spaceEtaleToStackToposHom` is an isomorphism,
because its underlying morphism of topoi is an equivalence. -/
theorem spaceEtaleToStackToposHom_ringCounit_isIso
    {B X : Scheme.{u}} (rX : X ⟶ B)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X)
    (O : Sheaf (etaleTopology (schemeStack X).toSchPseudofunctor) CommRingCat.{u + 1}) :
    IsIso ((spaceEtaleToStackToposHom rX Bsite hSB hSX).ringAdjunction.counit.app O) := by
  let uX := spaceEtaleToStackToposHom rX Bsite hSB hSX
  let JX := etaleTopology (schemeStack X).toSchPseudofunctor
  have h1 : (sheafCompose JX (forget CommRingCat.{u + 1})).map (uX.ringAdjunction.counit.app O) =
      uX.adj.counit.app ((sheafCompose JX (forget CommRingCat.{u + 1})).obj O) := by
    apply (uX.adj.homEquiv _ _).injective
    refine (uX.ringAdjunction_homEquiv_forget (uX.pushforwardRing.obj O) O
      (uX.ringAdjunction.counit.app O)).symm.trans ?_
    rw [uX.ringAdjunction.homEquiv_unit, uX.ringAdjunction.right_triangle_components,
      CategoryTheory.Functor.map_id]
    exact (uX.adj.right_triangle_components ((sheafCompose JX (forget CommRingCat.{u + 1})).obj O)).symm.trans
      (uX.adj.homEquiv_unit _ _ _).symm
  have : IsIso (uX.adj.counit.app ((sheafCompose JX (forget CommRingCat.{u + 1})).obj O)) := by
    dsimp only [uX, spaceEtaleToStackToposHom]
    have := (spaceEtaleToStackFunctor_isContinuous_and_equiv rX Bsite hSB hSX).1
    have := (spaceEtaleToStackFunctor_isContinuous_and_equiv rX Bsite hSB hSX).2
    exact inferInstanceAs (IsIso ((Functor.asEquivalence _).unitIso.inv.app _))
  have : IsIso ((sheafCompose JX (forget CommRingCat.{u + 1})).map (uX.ringAdjunction.counit.app O)) := by
    rw [h1]
    exact this
  exact isIso_of_reflects_iso _ (sheafCompose JX (forget CommRingCat.{u + 1}))

/-- Structure-sheaf identification on the Space small étale site: `smallEtaleStructureSheafULift`
is isomorphic to the pushforward of `EtaleRing (schemeStack X)` along `spaceEtaleToStackToposHom`,
sending `ULift.up s` on chart `U` to `schemeEtaleRingEquiv X _ s`. -/
def spaceEtaleStructureSheafIso
    {B X : Scheme.{u}} (rX : X ⟶ B)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) :
    let Xobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX
    Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift Bsite B hSB
        (Stacks.AlgebraicGeometry.schemeSpace Xobj) ≅
      (spaceEtaleToStackToposHom rX Bsite hSB hSX).pushforwardRing.obj
        (EtaleRing (schemeStack X)) := by
  intro Xobj
  letI := (spaceEtaleToStackFunctor_isContinuous_and_equiv rX Bsite hSB hSX).1
  let KX := Stacks.AlgebraicGeometry.Space.SmallEtale.topology Bsite B hSB
    (Stacks.AlgebraicGeometry.schemeSpace Xobj).obj
  let JX := etaleTopology (schemeStack X).toSchPseudofunctor
  have : HasWeakSheafify JX CommRingCat.{u + 1} :=
    @CategoryTheory.instHasWeakSheafifyOfHasSheafify _ _ JX CommRingCat.{u + 1} _
      (Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_commRingCat.{u + 1, u + 1, u + 1} JX)
  let ιX := spaceEtaleToStackFunctor rX Bsite hSB hSX
  let uX := spaceEtaleToStackToposHom rX Bsite hSB hSX
  let restIso : uX.pushforwardRing.obj (EtaleRing (schemeStack X)) ≅
      (ιX.sheafPushforwardContinuous CommRingCat.{u + 1} KX JX).obj (EtaleRing (schemeStack X)) :=
    Stacks.Sheaves.ToposPullback.restrictionCommRingIso KX JX ιX (EtaleRing (schemeStack X))
  refine ?_ ≪≫ restIso.symm
  let chartHom (U : Stacks.AlgebraicGeometry.Space.SmallEtale Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Xobj).obj) :
      Stacks.AlgebraicGeometry.Space.chartScheme U ⟶ X :=
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB).map (yonedaEquiv U.obj.hom)
  have chartEtale (U : Stacks.AlgebraicGeometry.Space.SmallEtale Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Xobj).obj) :
      Etale (chartHom U) :=
    ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence Bsite B hSB Xobj).functor.obj U).property
  let compIso (U : (Stacks.AlgebraicGeometry.Space.SmallEtale Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Xobj).obj)ᵒᵖ) :
      (Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift Bsite B hSB
        (Stacks.AlgebraicGeometry.schemeSpace Xobj)).obj.obj U ≅
      ((ιX.sheafPushforwardContinuous CommRingCat.{u + 1} KX JX).obj
        (EtaleRing (schemeStack X))).obj.obj U :=
    (ULift.ringEquiv.trans (schemeEtaleRingEquiv X (chartHom U.unop))).toCommRingCatIso
  refine ObjectProperty.isoMk _ (NatIso.ofComponents compIso (fun {U V} k => by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun s => ?_
    let f : Stacks.AlgebraicGeometry.Space.chartScheme V.unop ⟶
        Stacks.AlgebraicGeometry.Space.chartScheme U.unop :=
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB).map k.unop.hom.left
    change schemeEtaleRingEquiv X (chartHom V.unop) (Scheme.Γ.map f.op s.down) =
      (EtaleRing (schemeStack X)).obj.map (ιX.map k.unop).op
        (schemeEtaleRingEquiv X (chartHom U.unop) s.down)
    have := chartEtale U.unop
    have := chartEtale V.unop
    refine (schemeEtaleRingEquiv_apply X (chartHom V.unop)
      (Scheme.Γ.map f.op s.down)).trans ?_
    refine Eq.trans ?_
      (congrArg ((EtaleRing (schemeStack X)).obj.map (ιX.map k.unop).op)
        (schemeEtaleRingEquiv_apply X (chartHom U.unop) s.down).symm)
    have hnat := ConcreteCategory.congr_hom
      ((toSheafify JX (structurePresheaf (schemeStack X).toSchPseudofunctor)).naturality
        (ιX.map k.unop).op)
      ((representedGlobalSectionsEvaluation (Stacks.AlgebraicGeometry.Space.chartScheme U.unop)).symm s.down)
    refine (congrArg ((toSheafify JX (structurePresheaf (schemeStack X).toSchPseudofunctor)).app
      (op (ιX.obj V.unop))) ?_).trans hnat
    apply Subtype.ext
    funext j
    have hgm := globalFunctionsMap_apply_val (ιX.map k.unop).φ.hom
      ((representedGlobalSectionsEvaluation (Stacks.AlgebraicGeometry.Space.chartScheme U.unop)).symm s.down) j
    refine Eq.trans ?_ hgm.symm
    change (Scheme.Γ.map f.op ≫ Scheme.Γ.map j.val.op) s.down =
      Scheme.Γ.map (j.val ≫ f).op s.down
    rw [← Functor.map_comp, op_comp]))

/-- Evaluation of `spaceEtaleStructureSheafIso` on sections at chart `U`. -/
theorem spaceEtaleStructureSheafIso_apply
    {B X : Scheme.{u}} (rX : X ⟶ B)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X)
    (U : Stacks.AlgebraicGeometry.Space.SmallEtale Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX)).obj)
    (s : (Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace
        (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX))).obj.obj (op U)) :
    let chartHom : Stacks.AlgebraicGeometry.Space.chartScheme U ⟶ X :=
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite B hSB).map (yonedaEquiv U.obj.hom)
    letI : Etale chartHom :=
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence Bsite B hSB
        (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX)).functor.obj U).property
    ((spaceEtaleStructureSheafIso rX Bsite hSB hSX).hom.hom.app (op U)) s =
      schemeEtaleRingEquiv X chartHom s.down := by
  intro chartHom
  have := (spaceEtaleToStackFunctor_isContinuous_and_equiv rX Bsite hSB hSX).1
  let KX := Stacks.AlgebraicGeometry.Space.SmallEtale.topology Bsite B hSB
    (Stacks.AlgebraicGeometry.schemeSpace
      (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX)).obj
  let JX := etaleTopology (schemeStack X).toSchPseudofunctor
  let ιX := spaceEtaleToStackFunctor rX Bsite hSB hSX
  have : Etale chartHom :=
    ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence Bsite B hSB
      (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX)).functor.obj U).property
  have hinv := Stacks.Sheaves.ToposPullback.restrictionCommRingIso_inv_forget
    KX JX ιX (EtaleRing (schemeStack X))
  have hpt : ((Stacks.Sheaves.ToposPullback.restrictionCommRingIso
      KX JX ιX (EtaleRing (schemeStack X))).inv.hom.app (op U))
      (schemeEtaleRingEquiv X chartHom s.down) =
      schemeEtaleRingEquiv X chartHom s.down :=
    congrArg (fun f => (f.hom.app (op U)) (schemeEtaleRingEquiv X chartHom s.down)) hinv
  dsimp only [spaceEtaleStructureSheafIso]
  exact hpt

end HodgeAtoms.Stack
