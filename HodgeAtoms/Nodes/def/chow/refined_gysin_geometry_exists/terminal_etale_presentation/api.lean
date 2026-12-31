module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api

import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

open Pseudofunctor.CoGrothendieck
set_option backward.isDefEq.respectTransparency false

local notation3 (prettyPrint := false) "sp(" U "," p ")" =>
  (⟨_, show ULift (Discrete (_ ⟶ U)) from ⟨⟨p⟩⟩⟩ :
    (schemeStack U).toSchPseudofunctor.CoGrothendieck)
local notation3 (prettyPrint := false) "obj(" F "," U "," j "," h ")" =>
  (⟨AlgSpace.ofScheme.obj U, j, h⟩ : AlgebraicSpaceEtaleObject (F).toSchPseudofunctor)
local notation3 (prettyPrint := false) "evalInv(" X "," U "," s ")" =>
  (ι (X).toSchPseudofunctor U).map
    (((s).2.inv.as.app ⟨op U⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 U))))
local notation3 (prettyPrint := false) "tot(" f ")" => Pseudofunctor.CoGrothendieck.map f


/-- Present the centre of an étale closed base change by a scheme chart.
The cell evaluated at the identity gives a terminal arrow over the given immersion. -/
theorem exists_terminal_etale_presentation
    {F X : StackInGroupoids.{u}} (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    {i : StackInGroupoids.Hom F X} (hi : IsClosedImmersion i)
    (A : ClosedBaseChangeChart i) (ht : IsRepresentableWith (HoldsViaSome @Etale) A.t) :
    ∃ (j : StackInGroupoids.Hom (schemeStack A.u.base) F)
      (hj : IsRepresentableWith (HoldsViaSome @Etale) j)
      (p : (sectionPairPresheaf i obj(X,A.T,A.t,ht) hX hF).obj (op obj(F,A.u.base,j,hj)))
      (k : sp(A.T, p.1.hom.app (op A.u.base) (𝟙 A.u.base)) ⟶ sp(A.T, 𝟙 A.T)),
      let c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX) :=
        ⟨⟨obj(F,A.u.base,j,hj), A.u.base, Iso.refl _⟩, ⟨obj(X,A.T,A.t,ht), A.T, Iso.refl _⟩, p⟩
      let δ : (tot(i)).obj (schemePointObject j) ⟶ schemePointObject A.t :=
        evalInv(X,A.u.base,p) ≫ (tot(A.t)).map k
      IsDmCartesianChart c ∧ c.schemeMap = A.immersion ∧ δ.base = c.schemeMap ∧
        Nonempty (IsTerminal (CostructuredArrow.mk δ)) := by
  obtain ⟨j, _, m, -, hm, -, -⟩ := exists_schemePointObject_of_point A.u
  let c := (Pseudofunctor.CoGrothendieck.map i).map m ≫ A.arrow
  have hb : (show A.u.base ⟶ A.T from c.base) = A.immersion := by
    change m.base ≫ A.immersion = A.immersion
    exact (congrArg (fun f : A.u.base ⟶ A.u.base => f ≫ A.immersion) hm).trans
      (Category.id_comp _)
  have hmono : Mono (show A.u.base ⟶ A.T from c.base) := by rw [hb]; infer_instance
  have hc := @terminal_arrow_of_base_eq F X i A.u (schemePointObject j) (schemePointObject A.t)
    A.arrow A.cartesian c (Iso.refl _)
    (hb.symm.trans (Category.id_comp _).symm) hmono
  have hs := isTwoCartesian_of_terminal_arrow hi A.t j c hc
  have hs' : IsTwoCartesian j (schemeStackMap A.immersion) i A.t :=
    Eq.mp (congrArg (fun f : A.u.base ⟶ A.T => IsTwoCartesian j (schemeStackMap f) i A.t) hb) hs

  have hj := isRepresentableWith_fst_of_isTwoCartesian hs' ht
  obtain ⟨r, ha, hf, hg⟩ := hs'
  let S := TwoCartesianSquareAt.mk r ha hf hg
  let p : (sectionPairPresheaf i obj(X,A.T,A.t,ht) hX hF).obj (op obj(F,A.u.base,j,hj)) :=
    ⟨AlgSpace.ofScheme.map A.immersion, S.comm.symm⟩
  obtain ⟨k, hk⟩ := exists_schemeStack_arrow (𝟙 A.u.base ≫ A.immersion) (𝟙 A.T)
    A.immersion ((Category.comp_id _).trans (Category.id_comp _).symm)
  refine ⟨j, hj, p, k, ?_⟩
  intro D δ
  have hd : D.schemeMap = A.immersion := by
    apply yoneda.map_injective
    rw [RelativeDifferentialChart.schemeMap, relativeChartMap_yonedaMap]
    change 𝟙 (yoneda.obj A.u.base) ≫ yoneda.map A.immersion ≫ 𝟙 (yoneda.obj A.T) = _
    rw [Category.id_comp, Category.comp_id]
  have hδ : (show A.u.base ⟶ A.T from δ.base) = A.immersion :=
    (Category.id_comp _).trans hk
  have hmδ : Mono (show A.u.base ⟶ A.T from δ.base) := by rw [hδ]; infer_instance
  refine ⟨?_, hd, hδ.trans hd.symm, ?_⟩
  · unfold IsDmCartesianChart
    exact IsTwoCartesianWithCell.of_square S.square S.apex_eq S.fst_heq S.snd_heq S.comm_heq.symm
  · exact @terminal_arrow_of_base_eq F X i A.u (schemePointObject j) (schemePointObject A.t)
      A.arrow A.cartesian δ (Iso.refl _) (hδ.symm.trans (Category.id_comp _).symm) hmδ

end HodgeAtoms.Stack
