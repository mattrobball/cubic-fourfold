module

public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.lifted_cell_whisker
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.restricted_marking.square

/-!
# The 2-cells of a restricted marking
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

/-- A 2-cell into the source of a fully faithful map which completes a pasting. -/
private theorem exists_cell_of_pasting {R' Z X W' : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom Z X} (full : ∀ b, (i.app b).toFunctor.Full)
    (faithful : ∀ b, (i.app b).toFunctor.Faithful)
    {f : StackInGroupoids.Hom R' Z} {t' : StackInGroupoids.Hom R' W'} {s' : StackInGroupoids.Hom W' Z}
    {g : StackInGroupoids.Hom R' X} (l : Cell(R', X; (t'.vcomp s').vcomp i, g))
    (z : Cell(R', X; f.vcomp i, g)) :
    ∃ c' : Cell(R', Z; f, t'.vcomp s'),
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c' i ≪≫ l = z := by
  obtain ⟨c', h⟩ := exists_whiskerRightIso_eq_of_fullyFaithful full faithful (z ≪≫ l.symm)
  exact ⟨c', by rw [h, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]⟩

/-- Let an object `E` on `Y` be identified on `q : P ⟶ Y` with the pullback of `K` along `p : P ⟶ X`,
compatibly on `R` with an isomorphism `δ` between the pullbacks of `K` along `s` and `act`, and let `i : Z ⟶ X`
be fully faithful. Then the maps from `R'` to `Z` through `P'` and through `W'` are joined by 2-cells for which
the pullback of `E` along `Y' ⟶ Y` is identified on `P'` with the pullback of the restriction of `K` to `Z`,
compatibly on `R'` with the restriction of `δ`. -/
theorem exists_restrictedMarking_cells {R P Y R' P' Y' Z X W W' : StackInGroupoids.{u}}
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
    (full : ∀ b, (i.app b).toFunctor.Full) (faithful : ∀ b, (i.app b).toFunctor.Faithful)
    (hR : IsDeligneMumford R) (hP : IsDeligneMumford P) (hY : IsDeligneMumford Y)
    (hR' : IsDeligneMumford R') (hP' : IsDeligneMumford P') (hY' : IsDeligneMumford Y')
    (hZ : IsDeligneMumford Z) (hX : IsDeligneMumford X) (hW : IsDeligneMumford W) (hW' : IsDeligneMumford W') :
    ∃ (before' : Cell(R', Z; a'.vcomp p', t'.vcomp s')) (after' : Cell(R', Z; b'.vcomp p', t'.vcomp act')),
    ∀ {E : DerivedCategory (DifferentialStackModules Y)} {K : DerivedCategory (DifferentialStackModules X)}
    {E' : DerivedCategory (DifferentialStackModules Y')}
    (j : (dmStackDerivedPullback q hY hP).obj E ≅ (dmStackDerivedPullback p hX hP).obj K)
    (ε : E' ≅ (dmStackDerivedPullback ν hY hY').obj E)
    (δ : (dmStackDerivedPullback s hX hW).obj K ≅ (dmStackDerivedPullback act hX hW).obj K)
    (_ : ((dmStackDerivedPullback a hP hR).mapIso j ≪≫
          (dmDerivedPullbackSquareOfTwoCell p a s t before hX hP hW hR).app K).hom ≫
        (dmStackDerivedPullback t hW hR).map δ.hom =
      (dmDerivedPullbackSquareOfTwoCell q a q b c hY hP hP hR).hom.app E ≫
        ((dmStackDerivedPullback b hP hR).mapIso j ≪≫
          (dmDerivedPullbackSquareOfTwoCell p b act t after hX hP hW hR).app K).hom),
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
  obtain ⟨before', hbefore⟩ := exists_cell_of_pasting full faithful (f := a'.vcomp p') (t' := t') (s' := s')
    (Bicategory.associator (B := SchPseudofunctor.{u}) t' s' i ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t' β₁ ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) t' h s).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) τ s ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) r t s)
    (Bicategory.associator (B := SchPseudofunctor.{u}) a' p' i ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a' cp.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) a' κ p).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) d₁ p ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) r a p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r before)
  obtain ⟨after', hafter⟩ := exists_cell_of_pasting full faithful (f := b'.vcomp p') (t' := t') (s' := act')
    (Bicategory.associator (B := SchPseudofunctor.{u}) t' act' i ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t' β₂ ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) t' h act).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) τ act ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) r t act)
    (Bicategory.associator (B := SchPseudofunctor.{u}) b' p' i ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) b' cp.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) b' κ p).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) d₂ p ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) r b p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r after)
  exact ⟨before', after', fun j ε δ mark => restrictedMarking_square c c' cq cp d₁ d₂ τ β₁ β₂ before after
    before' after' hc hbefore hafter hR hP hY hR' hP' hY' hZ hX hW hW' j ε δ mark⟩

end HodgeAtoms
