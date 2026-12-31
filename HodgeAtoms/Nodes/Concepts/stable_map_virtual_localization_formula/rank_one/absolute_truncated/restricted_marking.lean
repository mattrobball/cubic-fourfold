module

public import HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.restricted_marking.overlap_map
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.restricted_marking.cells

/-!
# Restriction of the marking of an object on a torsor
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
/-- Two composites with values in `G × X` are isomorphic if their first components are equal and their second
components are isomorphic. -/
private theorem nonempty_productCell {S : Scheme.{0}} {G : Over S} [GrpObj G] (X : StackOver S)
    {R V W : StackInGroupoids.{0}} {v : StackInGroupoids.Hom R V} {w : StackInGroupoids.Hom R W}
    {h : StackInGroupoids.Hom V (groupSchemeActionProduct G X).X}
    {k : StackInGroupoids.Hom W (groupSchemeActionProduct G X).X} {g : StackInGroupoids.Hom V (schemeStack G.left)}
    (hg : h.vcomp (actFst (G := G) X.toBase) = g)
    (h₁ : v.vcomp g = w.vcomp (k.vcomp (actFst (G := G) X.toBase)))
    (h₂ : Cell(R, X.X; (v.vcomp h).vcomp (groupSchemeActionProjectionPseudofunctor G X),
      (w.vcomp k).vcomp (groupSchemeActionProjectionPseudofunctor G X))) :
    Nonempty (Cell(R, (groupSchemeActionProduct G X).X; v.vcomp h, w.vcomp k)) := by
  subst hg
  exact ⟨twoFibreProductHomIso (groupToBase (S := S) (G := G)) X.toBase
    (Bicategory.associator (B := SchPseudofunctor.{0}) v h (actFst (G := G) X.toBase) ≪≫ eqToIso h₁ ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) w k (actFst (G := G) X.toBase)).symm) h₂⟩

/-- The two maps from the overlap `R'` to `X` through `W` agree, if the other faces of the cube commute. -/
private theorem nonempty_overlapCell {R P R' P' Z X W W' : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom P X} {p' : StackInGroupoids.Hom P' Z}
    {a : StackInGroupoids.Hom R P} {a' : StackInGroupoids.Hom R' P'}
    {t : StackInGroupoids.Hom R W} {t' : StackInGroupoids.Hom R' W'} {r : StackInGroupoids.Hom R' R}
    {κ : StackInGroupoids.Hom P' P} {i : StackInGroupoids.Hom Z X} {h : StackInGroupoids.Hom W' W}
    {s : StackInGroupoids.Hom W X} {s' : StackInGroupoids.Hom W' Z}
    (β : Cell(W', X; h.vcomp s, s'.vcomp i)) (e : Cell(R', Z; t'.vcomp s', a'.vcomp p'))
    (cp : Cell(P', X; κ.vcomp p, p'.vcomp i)) (d : Cell(R', P; a'.vcomp κ, r.vcomp a))
    (before : Cell(R, X; a.vcomp p, t.vcomp s)) :
    Nonempty (Cell(R', X; (t'.vcomp h).vcomp s, (r.vcomp t).vcomp s)) :=
  ⟨Bicategory.associator (B := SchPseudofunctor.{0}) t' h s ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) t' β ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) t' s' i).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e i ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) a' p' i ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a' cp.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) a' κ p).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) d p ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) r a p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) r before ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) r t s).symm⟩

/-- Let `i : Z ⟶ X` be a fully faithful equivariant morphism, let an object `E` on `Y` be marked on
the cover `q : P ⟶ Y` by the descent `α` of an object `K` on `X`, and let `q' : P' ⟶ Y'` be a cover
mapping to `q` whose projection `p'` to `X` factors through `Z`. Then the overlap of `q'` maps to that
of `q`, and if the maps from the overlaps to the group agree, the pullback of `E` to `Y'` is marked on
`q'` by every descent of the restriction of `K` to `Z` whose underlying isomorphism is the restriction
of that of `α`. -/
theorem exists_overlap_restrictedMarking {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {Z X : StackOver S} {i : StackInGroupoids.Hom Z.X X.X}
    {az : DmStackGroupAction (G := G) Z.X Z.toBase} {act : DmStackGroupAction (G := G) X.X X.toBase}
    (m : EquivariantDmStackMorphism Z.X X.X Z.toBase X.toBase i az act)
    (full : ∀ b, (i.app b).toFunctor.Full) (faithful : ∀ b, (i.app b).toFunctor.Faithful)
    {P Y P' Y' : StackInGroupoids.{0}}
    (q : StackInGroupoids.Hom P Y) (p : StackInGroupoids.Hom P X.X)
    (q' : StackInGroupoids.Hom P' Y') (p' : StackInGroupoids.Hom P' Z.X)
    (O : DmTorsorActionOverlap q p act)
    (hO : O.transition.vcomp (groupSchemeActionProjectionPseudofunctor G X) = (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q q).vcomp p)
    (hX : IsDeligneMumford X.X) (hZ : IsDeligneMumford Z.X)
    (hP : IsDeligneMumford P) (hY : IsDeligneMumford Y)
    (hP' : IsDeligneMumford P') (hY' : IsDeligneMumford Y')
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hGZ : IsDeligneMumford (groupSchemeActionProduct G Z).X)
    (hTX : IsDeligneMumford (tripDom (G := G) X.toBase))
    (hTZ : IsDeligneMumford (tripDom (G := G) Z.toBase))
    {E : DerivedCategory (DifferentialStackModules Y)}
    {K : DerivedCategory (DifferentialStackModules X.X)}
    (j : (dmStackDerivedPullback q hY hP).obj E ≅ (dmStackDerivedPullback p hX hP).obj K)
    (α : EquivariantActionGroupoidDescent S G hX act K hGX
      (smallEtaleHasDerivedCategory _) hTX (smallEtaleHasDerivedCategory _))
    (hj : DmEquivariantTorsorObjectMarking q p act O hX hP hY hGX hTX j α)
    -- the map of covers
    (κ : StackInGroupoids.Hom P' P) (ν : StackInGroupoids.Hom Y' Y)
    (cq : Cell(P', Y; q'.vcomp ν, κ.vcomp q)) (cp : Cell(P', X.X; κ.vcomp p, p'.vcomp i))
    {E' : DerivedCategory (DifferentialStackModules Y')}
    (ε : E' ≅ (dmStackDerivedPullback ν hY hY').obj E) :
    ∃ κ₂ : StackInGroupoids.Hom (twoFibreProductStack q' q') (twoFibreProductStack q q),
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q' q').vcomp κ =
        κ₂.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q q) ∧
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q' q').vcomp κ =
        κ₂.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q q) ∧
      ∀ T' : StackInGroupoids.Hom (twoFibreProductStack q' q') (groupSchemeActionProduct G Z).X,
        T'.vcomp (groupSchemeActionProjectionPseudofunctor G Z) =
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q' q').vcomp p' →
        T'.vcomp (actFst (G := G) Z.toBase) =
          κ₂.vcomp (O.transition.vcomp (actFst (G := G) X.toBase)) →
        ∃ O' : DmTorsorActionOverlap q' p' az, O'.transition = T' ∧
          ∀ α' : EquivariantActionGroupoidDescent S G hZ az ((dmStackDerivedPullback i hX hZ).obj K)
              hGZ (smallEtaleHasDerivedCategory _) hTZ (smallEtaleHasDerivedCategory _),
            α'.descentIso = fixedObstructionDescentIso i m.onProduct
              (groupSchemeActionProjectionPseudofunctor G X) act.smul
              (groupSchemeActionProjectionPseudofunctor G Z) az.smul
              (eqToIso m.onProduct_snd.symm) (eqToIso m.smul_hom) hX hZ hGX hGZ K α.descentIso →
            DmEquivariantTorsorObjectMarking q' p' az O' hZ hP' hY' hGZ hTZ
              ((dmStackDerivedPullback q' hY' hP').mapIso ε ≪≫
                (dmDerivedPullbackSquareOfTwoCell ν q' q κ cq hY hY' hP hP').app E ≪≫
                (dmStackDerivedPullback κ hP hP').mapIso j ≪≫
                (dmDerivedPullbackSquareOfTwoCell p κ i p' cp hX hP hZ hP').app K) α' := by
  obtain ⟨r, h₁, h₂, hr⟩ := exists_coverOverlapMap q q' κ ν cq
  refine ⟨r, h₁, h₂, fun T' hT' hG => ?_⟩
  have hR : IsDeligneMumford (twoFibreProductStack q q) := dmStackFibreProduct_isDeligneMumford q q hP hY hP
  have hR' : IsDeligneMumford (twoFibreProductStack q' q') := dmStackFibreProduct_isDeligneMumford q' q' hP' hY' hP'
  -- the comparison of the two maps from the overlap to `G × X`
  obtain ⟨τ₂⟩ := nonempty_overlapCell (eqToIso m.onProduct_snd) (eqToIso hT') cp (eqToIso h₁) O.before
  obtain ⟨τ⟩ := nonempty_productCell (G := G) X m.onProduct_fst hG τ₂
  obtain ⟨before, after, H⟩ := exists_restrictedMarking_cells
    (R := twoFibreProductStack q q) (R' := twoFibreProductStack q' q') (q := q) (q' := q')
    (a := TauCeti.Stack.twoFiberProduct.fst.{1, 0} q q) (b := TauCeti.Stack.twoFiberProduct.snd.{1, 0} q q)
    (a' := TauCeti.Stack.twoFiberProduct.fst.{1, 0} q' q') (b' := TauCeti.Stack.twoFiberProduct.snd.{1, 0} q' q')
    (twoFibreProductComm.{0, 1} q q) (twoFibreProductComm.{0, 1} q' q') cq cp (eqToIso h₁) (eqToIso h₂) τ (eqToIso m.onProduct_snd.symm)
    (eqToIso m.smul_hom) O.before O.afterAction hr full faithful hR hP hY hR' hP' hY' hZ hX hGX hGZ
  refine ⟨⟨T', before, after⟩, rfl, fun α' hα' => ⟨?_⟩⟩
  refine (congrArg (fun z : _ ≅ _ => _ ≫ (dmStackDerivedPullback T' hGZ hR').map z.hom) hα').trans ?_
  exact H j ε α.descentIso hj.w

end HodgeAtoms
