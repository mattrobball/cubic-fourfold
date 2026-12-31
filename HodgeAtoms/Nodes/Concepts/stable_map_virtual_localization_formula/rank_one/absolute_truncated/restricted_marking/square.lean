module

public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.restricted_marking.cube
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.restricted_marking.face
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.restricted_marking.formal

/-!
# The square of a restricted marking
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Let an object `E` on `Y` be identified on `q : P ⟶ Y` with the pullback of `K` along `p : P ⟶ X`,
compatibly on `R` with an isomorphism `δ` between the pullbacks of `K` along `s` and `act`. Then the pullback
of `E` along `Y' ⟶ Y` is identified on `P'` with the pullback of the restriction of `K` to `Z`, compatibly on
`R'` with the restriction of `δ`, if all 2-cells agree. -/
theorem restrictedMarking_square {R P Y R' P' Y' Z X W W' : StackInGroupoids.{u}}
    {q : StackInGroupoids.Hom P Y} {p : StackInGroupoids.Hom P X}
    {q' : StackInGroupoids.Hom P' Y'} {p' : StackInGroupoids.Hom P' Z}
    {a b : StackInGroupoids.Hom R P} {a' b' : StackInGroupoids.Hom R' P'}
    {t : StackInGroupoids.Hom R W} {t' : StackInGroupoids.Hom R' W'} {r : StackInGroupoids.Hom R' R}
    {κ : StackInGroupoids.Hom P' P} {ν : StackInGroupoids.Hom Y' Y}
    {i : StackInGroupoids.Hom Z X} {h : StackInGroupoids.Hom W' W}
    {s act : StackInGroupoids.Hom W X} {s' act' : StackInGroupoids.Hom W' Z}
    (c : Cell(R, Y; a.vcomp q, b.vcomp q)) (c' : Cell(R', Y'; a'.vcomp q', b'.vcomp q'))
    (cq : Cell(P', Y; q'.vcomp ν, κ.vcomp q)) (cp : Cell(P', X; κ.vcomp p, p'.vcomp i))
    (d₁ : Cell(R', P; a'.vcomp κ, r.vcomp a)) (d₂ : Cell(R', P; b'.vcomp κ, r.vcomp b))
    (τ : Cell(R', W; t'.vcomp h, r.vcomp t))
    (β₁ : Cell(W', X; s'.vcomp i, h.vcomp s)) (β₂ : Cell(W', X; act'.vcomp i, h.vcomp act))
    (before : Cell(R, X; a.vcomp p, t.vcomp s)) (after : Cell(R, X; b.vcomp p, t.vcomp act))
    (before' : Cell(R', Z; a'.vcomp p', t'.vcomp s')) (after' : Cell(R', Z; b'.vcomp p', t'.vcomp act'))
    (hc : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c' ν ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) b' q' ν ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) b' cq ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) b' κ q).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) d₂ q ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) r b q =
      Bicategory.associator (B := SchPseudofunctor.{u}) a' q' ν ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a' cq ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) a' κ q).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) d₁ q ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) r a q ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r c)
    (hbefore : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) before' i ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) t' s' i ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t' β₁ ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) t' h s).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) τ s ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) r t s =
      Bicategory.associator (B := SchPseudofunctor.{u}) a' p' i ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a' cp.symm ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) a' κ p).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) d₁ p ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) r a p ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r before)
    (hafter : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) after' i ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) t' act' i ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t' β₂ ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) t' h act).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) τ act ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) r t act =
      Bicategory.associator (B := SchPseudofunctor.{u}) b' p' i ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) b' cp.symm ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) b' κ p).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) d₂ p ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) r b p ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r after)
    (hR : IsDeligneMumford R) (hP : IsDeligneMumford P) (hY : IsDeligneMumford Y)
    (hR' : IsDeligneMumford R') (hP' : IsDeligneMumford P') (hY' : IsDeligneMumford Y')
    (hZ : IsDeligneMumford Z) (hX : IsDeligneMumford X) (hW : IsDeligneMumford W) (hW' : IsDeligneMumford W')
    {E : DerivedCategory (DifferentialStackModules Y)} {K : DerivedCategory (DifferentialStackModules X)}
    {E' : DerivedCategory (DifferentialStackModules Y')}
    (j : (dmStackDerivedPullback q hY hP).obj E ≅ (dmStackDerivedPullback p hX hP).obj K)
    (ε : E' ≅ (dmStackDerivedPullback ν hY hY').obj E)
    (δ : (dmStackDerivedPullback s hX hW).obj K ≅ (dmStackDerivedPullback act hX hW).obj K)
    (mark : ((dmStackDerivedPullback a hP hR).mapIso j ≪≫
          (dmDerivedPullbackSquareOfTwoCell p a s t before hX hP hW hR).app K).hom ≫
        (dmStackDerivedPullback t hW hR).map δ.hom =
      (dmDerivedPullbackSquareOfTwoCell q a q b c hY hP hP hR).hom.app E ≫
        ((dmStackDerivedPullback b hP hR).mapIso j ≪≫
          (dmDerivedPullbackSquareOfTwoCell p b act t after hX hP hW hR).app K).hom) :
    ((dmStackDerivedPullback a' hP' hR').mapIso
          ((dmStackDerivedPullback q' hY' hP').mapIso ε ≪≫
            (dmDerivedPullbackSquareOfTwoCell ν q' q κ cq hY hY' hP hP').app E ≪≫
            (dmStackDerivedPullback κ hP hP').mapIso j ≪≫
            (dmDerivedPullbackSquareOfTwoCell p κ i p' cp hX hP hZ hP').app K) ≪≫
        (dmDerivedPullbackSquareOfTwoCell p' a' s' t' before' hZ hP' hW' hR').app
          ((dmStackDerivedPullback i hX hZ).obj K)).hom ≫
        (dmStackDerivedPullback t' hW' hR').map
          (fixedObstructionDescentIso i h s act s' act' β₁ β₂ hX hZ hW hW' K δ).hom =
      (dmDerivedPullbackSquareOfTwoCell q' a' q' b' c' hY' hP' hP' hR').hom.app E' ≫
        ((dmStackDerivedPullback b' hP' hR').mapIso
          ((dmStackDerivedPullback q' hY' hP').mapIso ε ≪≫
            (dmDerivedPullbackSquareOfTwoCell ν q' q κ cq hY hY' hP hP').app E ≪≫
            (dmStackDerivedPullback κ hP hP').mapIso j ≪≫
            (dmDerivedPullbackSquareOfTwoCell p κ i p' cp hX hP hZ hP').app K) ≪≫
        (dmDerivedPullbackSquareOfTwoCell p' b' act' t' after' hZ hP' hW' hR').app
          ((dmStackDerivedPullback i hX hZ).obj K)).hom := by
  have face₁ := restrictedMarking_face before' before β₁ cp d₁ τ hbefore hR' hP' hW' hR hZ hP hW hX K
    ((dmStackDerivedPullback q' hY' hP').mapIso ε ≪≫
      (dmDerivedPullbackSquareOfTwoCell ν q' q κ cq hY hY' hP hP').app E) j
  have face₂ := restrictedMarking_face after' after β₂ cp d₂ τ hafter hR' hP' hW' hR hZ hP hW hX K
    ((dmStackDerivedPullback q' hY' hP').mapIso ε ≪≫
      (dmDerivedPullbackSquareOfTwoCell ν q' q κ cq hY hY' hP hP').app E) j
  rw [Iso.trans_assoc] at face₁ face₂
  have over := dmDerivedPullbackSquare_cube c' c cq cq d₁ d₂ hc hR' hP' hP' hR hY' hP hP hY E
  have natε := (dmDerivedPullbackSquareOfTwoCell q' a' q' b' c' hY' hP' hP' hR').hom.naturality ε.hom
  have nat := (dmDerivedPullbackSquareOfTwoCell h t' t r τ hW hW' hR hR').hom.naturality δ.hom
  have mark' := (Functor.map_comp (dmStackDerivedPullback r hR hR') _ _).symm.trans
    ((congrArg (dmStackDerivedPullback r hR hR').map mark).trans (Functor.map_comp _ _ _))
  have over' := restrictedOverlap_formal natε over
  have hα : (dmStackDerivedPullback t' hW' hR').map
      (fixedObstructionDescentIso i h s act s' act' β₁ β₂ hX hZ hW hW' K δ).hom =
      (dmStackDerivedPullback t' hW' hR').map
          ((dmDerivedPullbackSquareOfTwoCell i s' s h β₁ hX hZ hW hW').hom.app K) ≫
        (dmStackDerivedPullback t' hW' hR').map ((dmStackDerivedPullback h hW hW').map δ.hom) ≫
        ((dmStackDerivedPullback t' hW' hR').mapIso
          ((dmDerivedPullbackSquareOfTwoCell i act' act h β₂ hX hZ hW hW').app K)).inv := by
    rw [fixedObstructionDescentIso_def]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Functor.map_comp,
      Functor.mapIso_inv]
  refine (congrArg (_ ≫ ·) hα).trans ?_
  refine restrictedMarking_formal
    (e₂ := (dmStackDerivedPullback t' hW' hR').mapIso
      ((dmDerivedPullbackSquareOfTwoCell i act' act h β₂ hX hZ hW hW').app K))
    (τ₂ := (dmDerivedPullbackSquareOfTwoCell h t' t r τ hW hW' hR hR').app
      ((dmStackDerivedPullback act hX hW).obj K)) face₁ face₂ nat ?_ mark'
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc]
  exact over'

end HodgeAtoms
