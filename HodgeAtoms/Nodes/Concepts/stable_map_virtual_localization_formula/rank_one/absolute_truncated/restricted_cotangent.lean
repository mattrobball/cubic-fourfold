module

public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.restricted_cotangent_etale_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale

/-!
# The cotangent comparison of a restricted torsor square
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Let the square of a cover `P ⟶ Y` and a torsor `U ⟶ B` have an invertible comparison of relative
cotangent complexes. Restrict it along étale maps `Y' ⟶ Y` and `P' ⟶ P` and an equivalence `B' ⟶ B`.
Then the restricted square has an invertible comparison as well. -/
theorem isIso_restrictedTorsorCotangent
    {Y B Y' B' P P' U : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom Y B} {f' : StackInGroupoids.Hom Y' B'}
    {hY : IsDeligneMumford Y} {hY' : IsDeligneMumford Y'}
    (hP : IsDeligneMumford P) (hP' : IsDeligneMumford P')
    {hB : IsAlgebraicStack B} {hB' : IsAlgebraicStack B'} (hU : IsAlgebraicStack U)
    {ν : StackInGroupoids.Hom Y' Y} {l : StackInGroupoids.Hom B' B}
    {e : (ν ≫ f : Y'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ f' ≫ l}
    (q : StackInGroupoids.Hom P Y) (u : StackInGroupoids.Hom P U) (b : StackInGroupoids.Hom U B)
    (c : (q ≫ f : P.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ u ≫ b)
    (q' : StackInGroupoids.Hom P' Y') (κ : StackInGroupoids.Hom P' P)
    (b' : StackInGroupoids.Hom U B') (β : Cell(U, B; b'.vcomp l, b))
    (c' : (q' ≫ f' : P'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor) ≅ κ.vcomp u ≫ b')
    (cq : Cell(P', Y; q'.vcomp ν, κ.vcomp q))
    (hc : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cq f ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) κ q f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) κ c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) κ u b).symm =
      Bicategory.associator (B := SchPseudofunctor.{u}) q' ν f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q' e ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) q' f' l).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c' l ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) (κ.vcomp u) b' l ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (κ.vcomp u) β)
    (hν : IsRepresentableWith (HoldsViaSome @Etale) ν)
    (hκ : IsRepresentableWith (HoldsViaSome @Etale) κ) (hl : l.IsFiberwiseEquiv)
    (D : RelativeDmCotangentPresentation f) (D' : RelativeDmCotangentPresentation f')
    (C : RelativeDmCotangentPresentation u) (C' : RelativeDmCotangentPresentation (κ.vcomp u))
    (hZ : IsIso (RelativeDmCotangentDescent hY hP hB hU f u q b c D C).val) :
    IsIso (RelativeDmCotangentDescent hY' hP' hB' hU f' (κ.vcomp u) q' b' c' D' C').val := by
  have hκiso : IsIso (RelativeDmCotangentDescent hP hP' hU hU u (κ.vcomp u) κ
      (𝟙 U.toSchPseudofunctor)
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (κ.vcomp u)).symm C C').val :=
    relativeDmCotangent_etale_isIso hP hP' hU u κ hκ C C'
  have hνiso : IsIso (RelativeDmCotangentDescent hY hY' hB hB' f f' ν l e D D').val :=
    isIso_relativeDmCotangentDescent_etale_equiv hY hY' hB hB' hν hl D D'
  have hθ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cq.symm f ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) q' ν f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q' e ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) q' f' l).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c' l ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) (κ.vcomp u) b' l) =
      (Bicategory.associator (B := SchPseudofunctor.{u}) κ q f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) κ c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) κ u b).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (κ.vcomp u)).symm b ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) (κ.vcomp u)
          (𝟙 U.toSchPseudofunctor) b) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (κ.vcomp u)
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) b ≪≫ β.symm) := by
    have hsuffix : ∀ {𝓑 : Type (u + 2)} [Bicategory 𝓑] {x y z : 𝓑} (f : x ⟶ y) (g : y ⟶ z)
        {g₁ : y ⟶ z} (β : g₁ ≅ g),
        (f ◁ β.hom) ≫ ((Bicategory.rightUnitor f).inv ▷ g) ≫
          (Bicategory.associator f (𝟙 y) g).hom ≫
          (f ◁ ((Bicategory.leftUnitor g).hom ≫ β.inv)) = 𝟙 _ := by
      intro 𝓑 _ x y z f g g₁ β
      have keyhom : ((Bicategory.rightUnitor f).inv ▷ g) ≫
          (Bicategory.associator f (𝟙 y) g).hom ≫ (f ◁ (Bicategory.leftUnitor g).hom) =
          𝟙 _ := by bicategory
      rw [Bicategory.whiskerLeft_comp]
      rw [reassoc_of% keyhom]
      simp only [Category.id_comp, ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id,
        Bicategory.whiskerLeft_id]
    have hh := congrArg Iso.hom hc
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_inv] at hh
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_inv]
    apply (cancel_epi (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cq f).hom).mp
    simp only [Bicategory.whiskerRightIso_hom, Category.assoc]
    rw [reassoc_of% hh]
    rw [← Category.assoc, ← Bicategory.comp_whiskerRight,
      Iso.hom_inv_id, Bicategory.id_whiskerRight, Category.id_comp]
    rw [hsuffix, Category.comp_id]
  have hEq := relativeDmCotangentDescent_comp_eq_comp hY hP hY' hP' hB hU hB' hU
    (f := f) (f₁ := u) (f₂ := f') (f₃ := (κ.vcomp u))
    (g₁ := q) (h₁ := b) (k₁ := κ) (l₁ := (𝟙 U.toSchPseudofunctor))
    (g₂ := ν) (h₂ := l) (k₂ := q') (l₂ := b')
    (e₁ := c)
    (e₁' := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (κ.vcomp u)).symm)
    (e₂ := e) (e₂' := c')
    (θ := cq.symm)
    (β := Bicategory.leftUnitor (B := SchPseudofunctor.{u}) b ≪≫ β.symm)
    hθ D C D' C'
  have hLHS : IsIso ((dmDerivedPullbackCompIso q κ hY hP hP').hom.app
        (D.cotangentObject hY hB) ≫
      (dmStackDerivedPullback κ hP hP').map
        (RelativeDmCotangentDescent hY hP hB hU f u q b c D C).val ≫
      (RelativeDmCotangentDescent hP hP' hU hU u (κ.vcomp u) κ
        (𝟙 U.toSchPseudofunctor)
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (κ.vcomp u)).symm C C').val) := by
    haveI := hZ
    haveI := hκiso
    infer_instance
  rw [hEq] at hLHS
  exact (isIso_comp_left_iff _ _).mp ((isIso_comp_left_iff _ _).mp
    ((isIso_comp_left_iff _ _).mp hLHS))

end HodgeAtoms
