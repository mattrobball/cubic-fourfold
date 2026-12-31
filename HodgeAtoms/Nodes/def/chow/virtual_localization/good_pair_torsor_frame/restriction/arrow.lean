module

public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.lifted_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.restriction.truncated
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.stage_arrow
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation.precomp
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms



attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The marking square for a truncated arrow pulls back to the smaller torsor. -/
theorem exists_restrictedTruncatedTorsorArrow
    {Y B Y' B' P P' : StackInGroupoids.{0}} {V : Scheme.{0}}
    {f : StackInGroupoids.Hom Y B} {f' : StackInGroupoids.Hom Y' B'}
    {hY : IsDeligneMumford Y} {hY' : IsDeligneMumford Y'}
    (hP : IsDeligneMumford P) (hP' : IsDeligneMumford P')
    {hB : IsAlgebraicStack B} {hB' : IsAlgebraicStack B'} (hU : IsAlgebraicStack (schemeStack V))
    {ν : StackInGroupoids.Hom Y' Y} {l : StackInGroupoids.Hom B' B}
    {e : (ν ≫ f : Y'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ f' ≫ l}
    (q : StackInGroupoids.Hom P Y) (u : StackInGroupoids.Hom P (schemeStack V))
    (b : StackInGroupoids.Hom (schemeStack V) B)
    (c : (q ≫ f : P.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ u ≫ b)
    (q' : StackInGroupoids.Hom P' Y') (κ : StackInGroupoids.Hom P' P)
    (u' : StackInGroupoids.Hom P' (schemeStack V)) (hu : κ.vcomp u = u')
    (cq : Cell(P', Y; q'.vcomp ν, κ.vcomp q))
    (hl : l.IsFiberwiseEquiv) {T : Scheme.{0}} (zB : StackInGroupoids.Hom B (schemeStack T))
    (hzB : zB.IsFiberwiseEquiv)
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
    {E : DerivedCategory (DifferentialStackModules Y)}
    (ψ : E ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (A.cotangentObject hY hB))
    (C : RelativeDmCotangentPresentation u) (C' : RelativeDmCotangentPresentation (u'))
    -- the arrow on `X` and its restriction to `Z`
    {S : Scheme.{0}} {X Z : StackInGroupoids.{0}} {x : StackInGroupoids.Hom X (schemeStack S)}
    {z : StackInGroupoids.Hom Z (schemeStack S)} (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (hS : IsAlgebraicStack (schemeStack S))
    (CX : RelativeDmCotangentPresentation x) (CZ : RelativeDmCotangentPresentation z)
    (i : StackInGroupoids.Hom Z X)
    (ci : (i ≫ x : Z.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      z ≫ 𝟙 (schemeStack S).toSchPseudofunctor)
    (p : StackInGroupoids.Hom P X) (t : StackInGroupoids.Hom (schemeStack V) (schemeStack S))
    (cx : (p ≫ x : P.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
    (p' : StackInGroupoids.Hom P' Z) (cp : Cell(P', X; κ.vcomp p, p'.vcomp i))
    (cz : (p' ≫ z : P'.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u' ≫ t)
    {K : DerivedCategory (DifferentialStackModules X)}
    (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (CX.cotangentObject hX hS))
    (j : (dmStackDerivedPullback q hY hP).obj E ≅
      (dmStackDerivedPullback p hX hP).obj K)
    (hj : dmTruncatedPullback q hY hP ψ ≫ (DerivedCategory.TStructure.t.truncGE (-1)).map
        (RelativeDmCotangentDescent hY hP hB hU f u q b c A C).val =
      j.hom ≫ dmTruncatedPullback p hX hP φ ≫ (DerivedCategory.TStructure.t.truncGE (-1)).map
        (RelativeDmCotangentDescent hX hP hS hU x u p t cx CX C).val) :
    ∃ (b' : StackInGroupoids.Hom (schemeStack V) B')
      (_ : Nonempty (Cell(schemeStack V, B; b'.vcomp l, b)))
      (c' : (q' ≫ f' : P'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor) ≅ u' ≫ b'),
    dmTruncatedPullback q' hY' hP'
      (dmTruncatedPullback ν hY hY' ψ ≫ (DerivedCategory.TStructure.t.truncGE (-1)).map
        (RelativeDmCotangentDescent hY hY' hB hB' f f' ν l e A A').val) ≫
        (DerivedCategory.TStructure.t.truncGE (-1)).map
        (RelativeDmCotangentDescent hY' hP' hB' hU f' u' q' b' c' A' C').val =
      ((dmStackDerivedPullback q' hY' hP').mapIso (Iso.refl ((dmStackDerivedPullback ν hY hY').obj E)) ≪≫
        (dmDerivedPullbackSquareOfTwoCell ν q' q κ cq hY hY' hP hP').app
          E ≪≫
        (dmStackDerivedPullback κ hP hP').mapIso j ≪≫
        (dmDerivedPullbackSquareOfTwoCell p κ i p' cp hX hP hZ hP').app K).hom ≫
      dmTruncatedPullback p' hZ hP'
        (dmTruncatedPullback i hX hZ φ ≫ (DerivedCategory.TStructure.t.truncGE (-1)).map
          (RelativeDmCotangentDescent hX hZ hS hS x z i (𝟙 (schemeStack S).toSchPseudofunctor) ci
            CX CZ).val) ≫
      (DerivedCategory.TStructure.t.truncGE (-1)).map
        (RelativeDmCotangentDescent hZ hP' hS hU z (u') p' t cz CZ C').val := by
  subst hu
  obtain ⟨b', β, c', h⟩ := exists_liftedCell l hl b f' q' (κ.vcomp u)
    (Bicategory.associator (B := SchPseudofunctor.{0}) q' f' l ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q' e.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) q' ν f).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) cq f ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) κ q f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) κ c ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) κ u b).symm)

  have uniq {F : StackInGroupoids.{0}} {v w : StackInGroupoids.Hom F B}
      (α β : Cell(F, B; v, w)) : α = β := by
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro x
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext y
    letI : (zB.app x).toFunctor.IsEquivalence := (StackInGroupoids.Hom.isFiberwiseEquiv_iff zB).mp hzB x.as.unop
    apply (zB.app x).toFunctor.map_injective
    exact Discrete.hom_eq (X := ((zB.app x).toFunctor.obj ((v.app x).toFunctor.obj y)).down)
      (Y := ((zB.app x).toFunctor.obj ((w.app x).toFunctor.obj y)).down)
  have h₁ := truncatedArrow_comp_eq_comp hY hY' hP hP' hB hB' hU hU
    (e₁ := e) (e₁' := c') (e₂ := c) (e₂' := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (κ.vcomp u)).symm)
    cq (β ≪≫ (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) b).symm) (uniq _ _) A A' C C' ψ
  have h₂ := truncatedArrow_comp_eq_comp hX hP hZ hP' hS hU hS hU
    (e₁ := cx) (e₁' := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (κ.vcomp u)).symm)
    (e₂ := ci) (e₂' := cz) cp
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) t ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) t).symm)
    (stackHomToScheme_ext _ _) CX C CZ C' φ
  refine ⟨b', ⟨β⟩, c', ?_⟩
  rw [h₁, hj, dmTruncatedPullback_precomp, Category.assoc _ (dmTruncatedPullback κ _ _ _), h₂]
  simp only [CategoryTheory.Functor.mapIso_refl, Iso.refl_trans, Iso.trans_hom,
    CategoryTheory.Functor.mapIso_hom, Iso.app_hom, Category.assoc]

end HodgeAtoms
