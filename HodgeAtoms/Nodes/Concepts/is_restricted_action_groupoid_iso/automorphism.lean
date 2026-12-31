module

public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.composition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.trivial_action
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.uniqueness
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport

/-!
# The automorphism given by a restricted descent isomorphism

When the action maps are equal to the projections, a descent isomorphism is an automorphism of the
pullback along the projection. If the descent isomorphisms on `L` and on `F ⟶ L` are restrictions of
one descent isomorphism on `X`, the automorphism on `F` is the pullback of the one on `L`.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The unit law of a descent, read through the comparison of the two pullbacks along the unit
section. -/
theorem EquivariantActionGroupoidDescent.mapIso_unit {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X) (action : DmStackGroupAction (S := S) (G := G) X toBase)
    {K : DerivedCategory (DifferentialStackModules X)}
    {hP : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X}
    {hT : IsDeligneMumford (tripDom (G := G) toBase)}
    (desc : EquivariantActionGroupoidDescent S G hX action K hP (smallEtaleHasDerivedCategory _) hT
      (smallEtaleHasDerivedCategory _)) :
    (dmStackDerivedPullback action.unitMap hP hX).mapIso desc.descentIso =
      dmDerivedUnitIso hX hP inferInstance inferInstance action.unitMap_snd action.one_smul K := by
  have h := desc.descentUnit
  rw [actionGroupoidUnitIso_eq] at h
  exact h

/-- If the descent isomorphisms on `L` and on `F` are restrictions of one descent isomorphism on
`X`, and the action maps on `L` and `F` equal the projections, then the automorphism on `F` is the
pullback of the one on `L`. -/
theorem IsRestrictedActionGroupoidIso.automorphism_eq_pullback
    {F L X TF TL TX A U : StackInGroupoids.{u}}
    (j : StackInGroupoids.Hom F L) (i : StackInGroupoids.Hom L X) (m : StackInGroupoids.Hom F X)
    (c : Cell(F, X; j.vcomp i, m)) (w : StackInGroupoids.Hom TF TL)
    {g : StackInGroupoids.Hom TX A} {coord : StackInGroupoids.Hom U A}
    {gL : StackInGroupoids.Hom TL U} {gF : StackInGroupoids.Hom TF U}
    {p a : StackInGroupoids.Hom TX X} {pL aL : StackInGroupoids.Hom TL L}
    {pF aF : StackInGroupoids.Hom TF F}
    {uL : StackInGroupoids.Hom L TL} {uF : StackInGroupoids.Hom F TF}
    (EL : aL = pL) (EF : aF = pF) (hw : w.vcomp gL = gF)
    (b : Cell(TF, L; pF.vcomp j, w.vcomp pL)) (cu : Cell(F, TL; uF.vcomp w, j.vcomp uL))
    (HpL : uL.vcomp pL = Pseudofunctor.StrongTrans.id L.toSchPseudofunctor)
    (HaL : uL.vcomp aL = Pseudofunctor.StrongTrans.id L.toSchPseudofunctor)
    (HpF : uF.vcomp pF = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (HaF : uF.vcomp aF = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (lift : ∀ (m₁ m₂ : StackInGroupoids.Hom TF TX) (_ : m₁.vcomp g = m₂.vcomp g)
      (b : Cell(TF, X; m₁.vcomp p, m₂.vcomp p)), ∃ s : Cell(TF, TX; m₁, m₂),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s p = b)
    (rigid : ∀ α β : Cell(TF, X; aF.vcomp m, aF.vcomp m),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) uF α =
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) uF β → α = β)
    (hX : IsDeligneMumford X) (hL : IsDeligneMumford L) (hF : IsDeligneMumford F)
    (hTX : IsDeligneMumford TX) (hTL : IsDeligneMumford TL) (hTF : IsDeligneMumford TF)
    {K : DerivedCategory (DifferentialStackModules X)}
    {δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K}
    {δL : (dmStackDerivedPullback pL hL hTL).obj ((dmStackDerivedPullback i hX hL).obj K) ≅
      (dmStackDerivedPullback aL hL hTL).obj ((dmStackDerivedPullback i hX hL).obj K)}
    {δF : (dmStackDerivedPullback pF hF hTF).obj ((dmStackDerivedPullback m hX hF).obj K) ≅
      (dmStackDerivedPullback aF hF hTF).obj ((dmStackDerivedPullback m hX hF).obj K)}
    (hdL : IsRestrictedActionGroupoidIso i coord g gL p a pL aL hX hL hTX hTL K δ δL)
    (hdF : IsRestrictedActionGroupoidIso m coord g gF p a pF aF hX hF hTX hTF K δ δF)
    (huL : (dmStackDerivedPullback uL hTL hL).mapIso δL =
      dmDerivedUnitIso hL hTL inferInstance inferInstance HpL HaL _)
    (huF : (dmStackDerivedPullback uF hTF hF).mapIso δF =
      dmDerivedUnitIso hF hTF inferInstance inferInstance HpF HaF _) :
    (δF.hom ≫ (dmStackDerivedPullbackEqualityAppIso aF pF EF hF hTF _).hom) ≫
        (dmStackDerivedPullback pF hF hTF).map (restrictionComparison j i m c hX hL hF K).hom =
      (dmStackDerivedPullback pF hF hTF).map (restrictionComparison j i m c hX hL hF K).hom ≫
        (dmDerivedPullbackSquareOfTwoCell j pF pL w b hL hF hTL hTF).hom.app _ ≫
          (dmStackDerivedPullback w hTL hTF).map
            (δL.hom ≫ (dmStackDerivedPullbackEqualityAppIso aL pL EL hL hTL _).hom) ≫
          (dmDerivedPullbackSquareOfTwoCell j pF pL w b hL hF hTL hTF).inv.app _ := by
  let ε := restrictionComparison j i m c hX hL hF K
  obtain ⟨t, ht, hu⟩ := exists_trivialActionCell j w EL EF b hL hF hTL hTF
    ((dmStackDerivedPullback i hX hL).obj K)
  have hcomp := IsRestrictedActionGroupoidIso.comp j i m c hX hL hF hTX hTL hTF w hw b t hdL
  have hu' := hu cu HpL HaL HpF HaF δL huL
  have heq := IsRestrictedActionGroupoidIso.eq_of_unit lift HaF rigid hdF hcomp
    (huF.trans (dmDerivedUnitIso_conj hF hTF HpF HaF ε _ hu').symm)
  have hd := congrArg Iso.hom heq
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv] at hd
  have hn := dmStackDerivedPullbackEqualityAppIso_naturality aF pF EF hF hTF ε.hom
  have hi : (dmStackDerivedPullback aF hF hTF).map ε.inv ≫
      (dmStackDerivedPullback aF hF hTF).map ε.hom = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ε.inv_hom_id, CategoryTheory.Functor.map_id]
  refine (Category.assoc _ _ _).trans ((congrArg (δF.hom ≫ ·) hn.symm).trans ?_)
  refine (congrArg (· ≫ _) hd).trans ?_
  simp only [Category.assoc]
  refine congrArg ((dmStackDerivedPullback pF hF hTF).map ε.hom ≫ ·) ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hi).trans (Category.id_comp _)))).trans ?_
  exact ht δL

/-- The same statement for automorphisms and a comparison of pullbacks that are only equal to the
ones built from the descent isomorphisms and the 2-cell. -/
theorem IsRestrictedActionGroupoidIso.automorphism_eq_pullback_of_eq
    {F L X TF TL TX A U : StackInGroupoids.{u}}
    (j : StackInGroupoids.Hom F L) (i : StackInGroupoids.Hom L X) (m : StackInGroupoids.Hom F X)
    (c : Cell(F, X; j.vcomp i, m)) (w : StackInGroupoids.Hom TF TL)
    {g : StackInGroupoids.Hom TX A} {coord : StackInGroupoids.Hom U A}
    {gL : StackInGroupoids.Hom TL U} {gF : StackInGroupoids.Hom TF U}
    {p a : StackInGroupoids.Hom TX X} {pL aL : StackInGroupoids.Hom TL L}
    {pF aF : StackInGroupoids.Hom TF F}
    {uL : StackInGroupoids.Hom L TL} {uF : StackInGroupoids.Hom F TF}
    (EL : aL = pL) (EF : aF = pF) (hw : w.vcomp gL = gF)
    (b : Cell(TF, L; pF.vcomp j, w.vcomp pL)) (cu : Cell(F, TL; uF.vcomp w, j.vcomp uL))
    (HpL : uL.vcomp pL = Pseudofunctor.StrongTrans.id L.toSchPseudofunctor)
    (HaL : uL.vcomp aL = Pseudofunctor.StrongTrans.id L.toSchPseudofunctor)
    (HpF : uF.vcomp pF = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (HaF : uF.vcomp aF = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (lift : ∀ (m₁ m₂ : StackInGroupoids.Hom TF TX) (_ : m₁.vcomp g = m₂.vcomp g)
      (b : Cell(TF, X; m₁.vcomp p, m₂.vcomp p)), ∃ s : Cell(TF, TX; m₁, m₂),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s p = b)
    (rigid : ∀ α β : Cell(TF, X; aF.vcomp m, aF.vcomp m),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) uF α =
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) uF β → α = β)
    (hX : IsDeligneMumford X) (hL : IsDeligneMumford L) (hF : IsDeligneMumford F)
    (hTX : IsDeligneMumford TX) (hTL : IsDeligneMumford TL) (hTF : IsDeligneMumford TF)
    {K : DerivedCategory (DifferentialStackModules X)}
    {δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K}
    {δL : (dmStackDerivedPullback pL hL hTL).obj ((dmStackDerivedPullback i hX hL).obj K) ≅
      (dmStackDerivedPullback aL hL hTL).obj ((dmStackDerivedPullback i hX hL).obj K)}
    {δF : (dmStackDerivedPullback pF hF hTF).obj ((dmStackDerivedPullback m hX hF).obj K) ≅
      (dmStackDerivedPullback aF hF hTF).obj ((dmStackDerivedPullback m hX hF).obj K)}
    (hdL : IsRestrictedActionGroupoidIso i coord g gL p a pL aL hX hL hTX hTL K δ δL)
    (hdF : IsRestrictedActionGroupoidIso m coord g gF p a pF aF hX hF hTX hTF K δ δF)
    (huL : (dmStackDerivedPullback uL hTL hL).mapIso δL =
      dmDerivedUnitIso hL hTL inferInstance inferInstance HpL HaL _)
    (huF : (dmStackDerivedPullback uF hTF hF).mapIso δF =
      dmDerivedUnitIso hF hTF inferInstance inferInstance HpF HaF _)
    (AL : (dmStackDerivedPullback pL hL hTL).obj ((dmStackDerivedPullback i hX hL).obj K) ≅
      (dmStackDerivedPullback pL hL hTL).obj ((dmStackDerivedPullback i hX hL).obj K))
    (hAL : AL = δL ≪≫ dmStackDerivedPullbackEqualityAppIso aL pL EL hL hTL _)
    (AF : (dmStackDerivedPullback pF hF hTF).obj ((dmStackDerivedPullback m hX hF).obj K) ≅
      (dmStackDerivedPullback pF hF hTF).obj ((dmStackDerivedPullback m hX hF).obj K))
    (hAF : AF = δF ≪≫ dmStackDerivedPullbackEqualityAppIso aF pF EF hF hTF _)
    (sq : dmStackDerivedPullback j hL hF ⋙ dmStackDerivedPullback pF hF hTF ≅
      dmStackDerivedPullback pL hL hTL ⋙ dmStackDerivedPullback w hTL hTF)
    (hsq : sq = dmDerivedPullbackSquareOfTwoCell j pF pL w b hL hF hTL hTF) :
    AF.hom ≫ (dmStackDerivedPullback pF hF hTF).map
        (restrictionComparison j i m c hX hL hF K).hom =
      (dmStackDerivedPullback pF hF hTF).map (restrictionComparison j i m c hX hL hF K).hom ≫
        sq.hom.app _ ≫ (dmStackDerivedPullback w hTL hTF).map AL.hom ≫ sq.inv.app _ := by
  subst hAL hAF hsq
  exact automorphism_eq_pullback j i m c w EL EF hw b cu HpL HaL HpF HaF lift rigid hX hL hF hTX hTL
    hTF hdL hdF huL huF

end HodgeAtoms
