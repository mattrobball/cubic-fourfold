module

public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.pasted_arrow
import HodgeAtoms.Nodes.Concepts.relative_obstruction_pullback_resolution
import HodgeAtoms.Nodes.Concepts.relative_obstruction_etale_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison

/-!
# The common pullback of two restricted obstruction theories
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- One side of `exists_restrictedCommonPullback`: if `F` is a pullback of `E`, `E'` is a
restriction of `E` along `j₁` over the same base, and `G` is a restriction of `F` along an étale
`j` commuting with `k` and with `j₁` along `k'`, then `G` is a pullback of `E'` along `k'`. -/
private theorem restrictedCommonPullback_side
    {Y₁ C₁ Y C Z₁ Z : StackInGroupoids.{u}}
    {f₁ : StackInGroupoids.Hom Y₁ C₁} {f : StackInGroupoids.Hom Y C}
    {hY₁ : IsDeligneMumford Y₁} {hY : IsDeligneMumford Y}
    {hZ₁ : IsDeligneMumford Z₁} (hZ : IsDeligneMumford Z)
    {hC₁ : IsAlgebraicStack C₁} {hC : IsAlgebraicStack C}
    (E : RelativePerfectObstructionTheory f₁ hY₁ hC₁)
    (F : RelativePerfectObstructionTheory f hY hC)
    {k : StackInGroupoids.Hom Y Y₁} {l : StackInGroupoids.Hom C C₁}
    {e : (k ≫ f₁ : Y.toSchPseudofunctor ⟶ C₁.toSchPseudofunctor) ≅ f ≫ l}
    (a : E.Pullback F k l e)
    {j₁ : StackInGroupoids.Hom Z₁ Y₁}
    (E' : RelativePerfectObstructionTheory (j₁.vcomp f₁) hZ₁ hC₁)
    (b₁ : E.Pullback E' j₁ (𝟙 C₁.toSchPseudofunctor : StackInGroupoids.Hom C₁ C₁)
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (j₁.vcomp f₁)).symm)
    {j : StackInGroupoids.Hom Z Y}
    (G : RelativePerfectObstructionTheory (j.vcomp f) hZ hC)
    (b : F.Pullback G j (𝟙 C.toSchPseudofunctor : StackInGroupoids.Hom C C)
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (j.vcomp f)).symm)
    {k' : StackInGroupoids.Hom Z Z₁} {θ : Cell(Z, Y₁; k'.vcomp j₁, j.vcomp k)} :
    Nonempty (E'.Pullback G k' l
      ((Bicategory.associator (B := SchPseudofunctor.{u}) k' j₁ f₁).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ f₁ ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) j k f₁ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j e ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) j f l).symm)) := by
  have H_F := pulledBackArrow_comp (j.vcomp f) hZ hC E F a j
    (𝟙 C.toSchPseudofunctor : StackInGroupoids.Hom C C)
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (j.vcomp f)).symm
    (j.vcomp k) l
    (Bicategory.associator (B := SchPseudofunctor.{u}) j k f₁ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j e ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) j f l).symm)
    (Iso.refl _) (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) l)
    (by apply Iso.ext; simp) G.presentation
  have H_E' := pulledBackArrow_comp (j.vcomp f) hZ hC E E' b₁ k' l
    ((Bicategory.associator (B := SchPseudofunctor.{u}) k' j₁ f₁).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ f₁ ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) j k f₁ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j e ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) j f l).symm)
    (j.vcomp k) l
    (Bicategory.associator (B := SchPseudofunctor.{u}) j k f₁ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j e ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) j f l).symm)
    θ.symm (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) l)
    (by apply Iso.ext; ext S x; simp; show (f₁.app S).toFunctor.map ((θ.inv.as.app S).toNatTrans.app x) ≫ 𝟙 ((f₁.app S).toFunctor.obj ((j₁.app S).toFunctor.obj ((k'.app S).toFunctor.obj x))) ≫ 𝟙 ((f₁.app S).toFunctor.obj ((j₁.app S).toFunctor.obj ((k'.app S).toFunctor.obj x))) ≫ 𝟙 ((f₁.app S).toFunctor.obj ((j₁.app S).toFunctor.obj ((k'.app S).toFunctor.obj x))) ≫ 𝟙 ((f₁.app S).toFunctor.obj ((j₁.app S).toFunctor.obj ((k'.app S).toFunctor.obj x))) ≫ (f₁.app S).toFunctor.map ((θ.hom.as.app S).toNatTrans.app x) ≫ 𝟙 ((f₁.app S).toFunctor.obj ((k.app S).toFunctor.obj ((j.app S).toFunctor.obj x))) ≫ (e.hom.as.app S).toNatTrans.app ((j.app S).toFunctor.obj x) = 𝟙 ((f₁.app S).toFunctor.obj ((k.app S).toFunctor.obj ((j.app S).toFunctor.obj x))) ≫ (e.hom.as.app S).toNatTrans.app ((j.app S).toFunctor.obj x); simp [← Functor.map_comp, ← NatTrans.comp_app]; show (f₁.app S).toFunctor.map ((θ.inv.as.app S).toNatTrans.app x) ≫ 𝟙 ((f₁.app S).toFunctor.obj (((Pseudofunctor.StrongTrans.vcomp k' j₁).app S).toFunctor.obj x)) ≫ (f₁.app S).toFunctor.map ((θ.hom.as.app S).toNatTrans.app x) ≫ 𝟙 ((f₁.app S).toFunctor.obj (((Pseudofunctor.StrongTrans.vcomp j k).app S).toFunctor.obj x)) ≫ (e.hom.as.app S).toNatTrans.app ((j.app S).toFunctor.obj x) = (e.hom.as.app S).toNatTrans.app ((j.app S).toFunctor.obj x); simp; rw [← Category.assoc, ← Functor.map_comp]; have hcomp : ((θ.inv.as.app S).toNatTrans.app x) ≫ ((θ.hom.as.app S).toNatTrans.app x) = 𝟙 _ := congrArg (fun Γ => (Γ.as.app S).toNatTrans.app x) (Iso.inv_hom_id θ); rw [hcomp]; simp) G.presentation
  let M' := pulledBackMarking k' j₁ (j.vcomp k) hY₁ hZ₁ hZ θ.symm b₁.comparison.symm
  let M := pulledBackMarking j k (j.vcomp k) hY₁ hY hZ (Iso.refl _) a.comparison.symm
  refine ⟨⟨?_, M' ≪≫ M.symm ≪≫ b.comparison, ?_⟩⟩
  · haveI := a.cotangentIsIso
    haveI := b.cotangentIsIso
    haveI := b₁.cotangentIsIso
    have hEq := relativeDmCotangentDescent_comp_eq_comp hY₁ hY hZ₁ hZ hC₁ hC hC₁ hC
      (f := f₁) (f₁ := f) (f₂ := (j₁.vcomp f₁)) (f₃ := (j.vcomp f))
      (g₁ := k) (h₁ := l) (k₁ := j)
      (l₁ := (𝟙 C.toSchPseudofunctor : StackInGroupoids.Hom C C))
      (g₂ := j₁) (h₂ := (𝟙 C₁.toSchPseudofunctor : StackInGroupoids.Hom C₁ C₁))
      (k₂ := k') (l₂ := l)
      (e₁ := e)
      (e₁' := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (j.vcomp f)).symm)
      (e₂ := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (j₁.vcomp f₁)).symm)
      (e₂' := ((Bicategory.associator (B := SchPseudofunctor.{u}) k' j₁ f₁).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ f₁ ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) j k f₁ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j e ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) j f l).symm))
      (θ := θ.symm)
      (β := Bicategory.leftUnitor (B := SchPseudofunctor.{u}) l ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) l).symm)
      (by apply Iso.ext; ext S x; simp; show (f₁.app S).toFunctor.map ((θ.inv.as.app S).toNatTrans.app x) ≫ 𝟙 ((f₁.app S).toFunctor.obj ((j₁.app S).toFunctor.obj ((k'.app S).toFunctor.obj x))) ≫ 𝟙 ((f₁.app S).toFunctor.obj ((j₁.app S).toFunctor.obj ((k'.app S).toFunctor.obj x))) ≫ 𝟙 ((f₁.app S).toFunctor.obj ((j₁.app S).toFunctor.obj ((k'.app S).toFunctor.obj x))) ≫ (f₁.app S).toFunctor.map ((θ.hom.as.app S).toNatTrans.app x) ≫ 𝟙 ((f₁.app S).toFunctor.obj ((k.app S).toFunctor.obj ((j.app S).toFunctor.obj x))) ≫ (e.hom.as.app S).toNatTrans.app ((j.app S).toFunctor.obj x) = (e.hom.as.app S).toNatTrans.app ((j.app S).toFunctor.obj x) ≫ 𝟙 ((l.app S).toFunctor.obj ((f.app S).toFunctor.obj ((j.app S).toFunctor.obj x))); simp [← Functor.map_comp, ← NatTrans.comp_app]; show (f₁.app S).toFunctor.map ((θ.inv.as.app S).toNatTrans.app x) ≫ 𝟙 ((f₁.app S).toFunctor.obj (((Pseudofunctor.StrongTrans.vcomp k' j₁).app S).toFunctor.obj x)) ≫ (f₁.app S).toFunctor.map ((θ.hom.as.app S).toNatTrans.app x) ≫ 𝟙 ((f₁.app S).toFunctor.obj (((Pseudofunctor.StrongTrans.vcomp j k).app S).toFunctor.obj x)) ≫ (e.hom.as.app S).toNatTrans.app ((j.app S).toFunctor.obj x) = (e.hom.as.app S).toNatTrans.app ((j.app S).toFunctor.obj x); simp; rw [← Category.assoc, ← Functor.map_comp]; have hcomp : ((θ.inv.as.app S).toNatTrans.app x) ≫ ((θ.hom.as.app S).toNatTrans.app x) = 𝟙 _ := congrArg (fun Γ => (Γ.as.app S).toNatTrans.app x) (Iso.inv_hom_id θ); rw [hcomp]; simp)
      E.presentation F.presentation E'.presentation G.presentation
    have hRHS : IsIso ((dmEtaleDerivedTwoMorphism hY₁ hZ θ.symm).hom.app
          (E.presentation.cotangentObject hY₁ hC₁) ≫
        (dmDerivedPullbackCompIso j₁ k' hY₁ hZ₁ hZ).hom.app
          (E.presentation.cotangentObject hY₁ hC₁) ≫
        (dmStackDerivedPullback k' hZ₁ hZ).map
          (RelativeDmCotangentDescent hY₁ hZ₁ hC₁ hC₁ f₁ (j₁.vcomp f₁) j₁
            (𝟙 C₁.toSchPseudofunctor : StackInGroupoids.Hom C₁ C₁)
            (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (j₁.vcomp f₁)).symm
            E.presentation E'.presentation).val ≫
          (RelativeDmCotangentDescent hZ₁ hZ hC₁ hC (j₁.vcomp f₁) (j.vcomp f) k' l
            ((Bicategory.associator (B := SchPseudofunctor.{u}) k' j₁ f₁).symm ≪≫
              Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ f₁ ≪≫
              Bicategory.associator (B := SchPseudofunctor.{u}) j k f₁ ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j e ≪≫
              (Bicategory.associator (B := SchPseudofunctor.{u}) j f l).symm)
            E'.presentation G.presentation).val) := by
      rw [← hEq]
      infer_instance
    exact (isIso_comp_left_iff _ _).mp ((isIso_comp_left_iff _ _).mp
      ((isIso_comp_left_iff _ _).mp hRHS))
  · rw [H_E']
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [b.commutes, H_F, Iso.inv_hom_id_assoc]


/-- Let `F` be a common pullback of the theories `E₁` and `E₂`, let `E₁'` and `E₂'` be their
restrictions along maps `j₁` and `j₂` over the same bases, and let `j` be an étale map to the stack
of `F` which commutes with them. Then the restriction of `F` along `j` is a common pullback of `E₁'`
and `E₂'`. -/
theorem exists_restrictedCommonPullback
    {Y₁ Y₂ Y C₁ C₂ C Z₁ Z₂ Z : StackInGroupoids.{u}}
    {f₁ : StackInGroupoids.Hom Y₁ C₁} {f₂ : StackInGroupoids.Hom Y₂ C₂} {f : StackInGroupoids.Hom Y C}
    {hY₁ : IsDeligneMumford Y₁} {hY₂ : IsDeligneMumford Y₂} {hY : IsDeligneMumford Y}
    {hZ₁ : IsDeligneMumford Z₁} {hZ₂ : IsDeligneMumford Z₂} (hZ : IsDeligneMumford Z)
    {hC₁ : IsAlgebraicStack C₁} {hC₂ : IsAlgebraicStack C₂} {hC : IsAlgebraicStack C}
    (E₁ : RelativePerfectObstructionTheory f₁ hY₁ hC₁)
    (E₂ : RelativePerfectObstructionTheory f₂ hY₂ hC₂)
    (F : RelativePerfectObstructionTheory f hY hC)
    {k₁ : StackInGroupoids.Hom Y Y₁} {l₁ : StackInGroupoids.Hom C C₁}
    {e₁ : (k₁ ≫ f₁ : Y.toSchPseudofunctor ⟶ C₁.toSchPseudofunctor) ≅ f ≫ l₁}
    (a₁ : E₁.Pullback F k₁ l₁ e₁)
    {k₂ : StackInGroupoids.Hom Y Y₂} {l₂ : StackInGroupoids.Hom C C₂}
    {e₂ : (k₂ ≫ f₂ : Y.toSchPseudofunctor ⟶ C₂.toSchPseudofunctor) ≅ f ≫ l₂}
    (a₂ : E₂.Pullback F k₂ l₂ e₂)
    {j₁ : StackInGroupoids.Hom Z₁ Y₁} {j₂ : StackInGroupoids.Hom Z₂ Y₂}
    (E₁' : RelativePerfectObstructionTheory (j₁.vcomp f₁) hZ₁ hC₁)
    (E₂' : RelativePerfectObstructionTheory (j₂.vcomp f₂) hZ₂ hC₂)
    (b₁ : E₁.Pullback E₁' j₁ (𝟙 C₁.toSchPseudofunctor : StackInGroupoids.Hom C₁ C₁)
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (j₁.vcomp f₁)).symm)
    (b₂ : E₂.Pullback E₂' j₂ (𝟙 C₂.toSchPseudofunctor : StackInGroupoids.Hom C₂ C₂)
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (j₂.vcomp f₂)).symm)
    (j : StackInGroupoids.Hom Z Y) (hj : IsRepresentableWith (HoldsViaSome @Etale) j)
    (k₁' : StackInGroupoids.Hom Z Z₁) (k₂' : StackInGroupoids.Hom Z Z₂)
    (θ₁ : Cell(Z, Y₁; k₁'.vcomp j₁, j.vcomp k₁)) (θ₂ : Cell(Z, Y₂; k₂'.vcomp j₂, j.vcomp k₂)) :
    ∃ G : RelativePerfectObstructionTheory (j.vcomp f) hZ hC,
      Nonempty (E₁'.Pullback G k₁' l₁
        ((Bicategory.associator (B := SchPseudofunctor.{u}) k₁' j₁ f₁).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ₁ f₁ ≪≫
          Bicategory.associator (B := SchPseudofunctor.{u}) j k₁ f₁ ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j e₁ ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) j f l₁).symm)) ∧
      Nonempty (E₂'.Pullback G k₂' l₂
        ((Bicategory.associator (B := SchPseudofunctor.{u}) k₂' j₂ f₂).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ₂ f₂ ≪≫
          Bicategory.associator (B := SchPseudofunctor.{u}) j k₂ f₂ ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j e₂ ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) j f l₂).symm)) ∧
      ∀ s₁ s₀ : ℕ, F.HasRanks s₁ s₀ → G.HasRanks s₁ s₀ := by
  obtain ⟨R, hRge, hRle, hRf1, hRf0, m, hRranks⟩ :=
    F.exists_pulledBackResolution (hX' := hZ) j
  obtain ⟨G, -, hGranks, b, -⟩ :=
    F.exists_etaleRestrictionResolution (hM := hZ) j hj R hRge hRle hRf1 hRf0 m
  exact ⟨G, restrictedCommonPullback_side (k' := k₁') (θ := θ₁) hZ E₁ F a₁ E₁' b₁ G b,
    restrictedCommonPullback_side (k' := k₂') (θ := θ₂) hZ E₂ F a₂ E₂' b₂ G b,
    fun s₁ s₀ hF => (hGranks s₁ s₀).mp (hRranks s₁ s₀ hF)⟩

end HodgeAtoms
