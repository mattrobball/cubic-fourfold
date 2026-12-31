module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback

public section

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "Ps" Z:max => StackInGroupoids.toSchPseudofunctor Z

section coherence
variable {𝓑 : Type*} [Bicategory 𝓑]

theorem pastedCell_coherence {W P X B : 𝓑} (j : W ⟶ P) (i : P ⟶ X) (p : X ⟶ B) (q : W ⟶ B)
    (e' : j ≫ (i ≫ p) ≅ q ≫ 𝟙 B) :
    (α_ j i p ≪≫ whiskerLeftIso j (ρ_ (i ≫ p)).symm ≪≫ (α_ j (i ≫ p) (𝟙 B)).symm ≪≫
      whiskerRightIso e' (𝟙 B) ≪≫ α_ q (𝟙 B) (𝟙 B)) ≪≫ whiskerLeftIso q (λ_ (𝟙 B)) =
    α_ j i p ≪≫ e' := by
  apply Iso.ext
  simp

end coherence

namespace RelativePerfectObstructionTheory
variable {X X' X'' B : StackInGroupoids.{0}} {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'}
  {hX'' : IsDeligneMumford X''} {hB : IsAlgebraicStack B}
  {p : Ps X ⟶ Ps B} {p' : Ps X' ⟶ Ps B} {p'' : Ps X'' ⟶ Ps B}

/-- C1 -/
theorem IsBaseChangeCompatible.trans
    {E : RelativePerfectObstructionTheory p hX hB} {E' : RelativePerfectObstructionTheory p' hX' hB}
    {E'' : RelativePerfectObstructionTheory p'' hX'' hB}
    {g : Ps X' ⟶ Ps X} {g' : Ps X'' ⟶ Ps X'}
    {e : g ≫ p ≅ p' ≫ 𝟙 (Ps B)} {e' : g' ≫ p' ≅ p'' ≫ 𝟙 (Ps B)}
    (e'' : (g' ≫ g) ≫ p ≅ p'' ≫ 𝟙 (Ps B))
    (he : (α_ g' g p ≪≫
      whiskerLeftIso g' e ≪≫
      (α_ g' p' (𝟙 (Ps B))).symm ≪≫
      whiskerRightIso e' (𝟙 (Ps B)) ≪≫ α_ p'' (𝟙 (Ps B)) (𝟙 (Ps B))) ≪≫
        whiskerLeftIso p'' (λ_ (𝟙 (Ps B))) = e'')
    (h : E.IsBaseChangeCompatible E' g (𝟙 (Ps B)) e)
    (h' : E'.IsBaseChangeCompatible E'' g' (𝟙 (Ps B)) e') :
    E.IsBaseChangeCompatible E'' (g' ≫ g) (𝟙 (Ps B)) e'' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  have hp := (relativeDmCotangent_pasting hX hX' hX'' hB hB hB g (𝟙 (Ps B)) g' (𝟙 (Ps B)) e e' E.presentation E'.presentation E''.presentation).2.1
  have hb := relativeDmCotangentDescent_val_congr_bottom _ _ _ E.presentation E''.presentation
    hX hX'' hB hB he
  let K := dmDerivedPullbackCompIso g g' hX hX' hX''
  refine ⟨K.app _ ≪≫ (dmStackDerivedPullback g' hX' hX'').mapIso c ≪≫ c', ?_⟩
  have hn := K.hom.naturality E.morphism
  have hq := hb.symm.trans hp
  refine Eq.trans ?_ (congrArg (_ ≫ ·) hq).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) hn).symm
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc, Functor.comp_map]
  refine congrArg (K.hom.app _ ≫ ·) ?_
  refine (congrArg (_ ≫ ·) hc').trans ?_
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hc]

/-- C2 -/
theorem IsBaseChangeCompatible.congr_left
    {E : RelativePerfectObstructionTheory p hX hB} {E' : RelativePerfectObstructionTheory p' hX' hB}
    {g g₂ : Ps X' ⟶ Ps X} (σ : g ≅ g₂)
    {e : g ≫ p ≅ p' ≫ 𝟙 (Ps B)} {e₂ : g₂ ≫ p ≅ p' ≫ 𝟙 (Ps B)}
    (he : whiskerRightIso σ p ≪≫ e₂ = e)
    (h : E.IsBaseChangeCompatible E' g (𝟙 (Ps B)) e) :
    E.IsBaseChangeCompatible E' g₂ (𝟙 (Ps B)) e₂ := by
  obtain ⟨c, hc⟩ := h
  have hl := relativeDmCotangentDescent_val_congr_left g (𝟙 (Ps B)) e E.presentation E'.presentation
    hX hX' hB hB he
  let T := dmEtaleDerivedTwoMorphism hX hX' σ
  refine ⟨(T.app _).symm ≪≫ c, ?_⟩
  have hn := T.hom.naturality E.morphism
  refine (Category.assoc _ _ _).trans ((Iso.inv_comp_eq (T.app _)).mpr ?_)
  refine hc.trans ((congrArg (_ ≫ ·) hl.symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans (Category.assoc _ _ _))

/-- C3 -/
theorem IsBaseChangeCompatible.of_source_iso
    {E F : RelativePerfectObstructionTheory p hX hB} {E' : RelativePerfectObstructionTheory p' hX' hB}
    (hPres : E.presentation = F.presentation)
    (c : DerivedCategory.Q.obj E.resolution ≅ DerivedCategory.Q.obj F.resolution)
    (hc : c.hom ≫ F.morphism = E.morphism ≫
      eqToHom (congrArg (fun P => P.cotangentObject hX hB) hPres))
    {g : Ps X' ⟶ Ps X} {e : g ≫ p ≅ p' ≫ 𝟙 (Ps B)}
    (h : F.IsBaseChangeCompatible E' g (𝟙 (Ps B)) e) :
    E.IsBaseChangeCompatible E' g (𝟙 (Ps B)) e := by
  obtain ⟨d, hd⟩ := h
  have key : ∀ (A A' : RelativeDmCotangentPresentation p) (hA : A = A'),
      (dmStackDerivedPullback g hX hX').map
        (eqToHom (congrArg (fun P => P.cotangentObject hX hB) hA)) ≫
      (RelativeDmCotangentDescent hX hX' hB hB p p' g (𝟙 (Ps B)) e A' E'.presentation).val =
      (RelativeDmCotangentDescent hX hX' hB hB p p' g (𝟙 (Ps B)) e A E'.presentation).val := by
    intro A A' hA
    subst hA
    exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)
  refine ⟨(dmStackDerivedPullback g hX hX').mapIso c ≪≫ d, ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hd).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
    ((congrArg _ hc).trans (CategoryTheory.Functor.map_comp _ _ _)))).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (key _ _ hPres))

/-- C4 -/
theorem IsBaseChangeCompatible.compare
    {E : RelativePerfectObstructionTheory p hX hB} {F G : RelativePerfectObstructionTheory p' hX' hB}
    {g : Ps X' ⟶ Ps X} {e : g ≫ p ≅ p' ≫ 𝟙 (Ps B)}
    (hF : E.IsBaseChangeCompatible F g (𝟙 (Ps B)) e)
    (hG : E.IsBaseChangeCompatible G g (𝟙 (Ps B)) e) :
    ∃ c : DerivedCategory.Q.obj F.resolution ≅ DerivedCategory.Q.obj G.resolution,
      c.hom ≫ G.morphism = F.morphism ≫
        (dmCotangentIdentitySquareIso hX' hB p' F.presentation G.presentation).hom := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨d, hd⟩ := hG
  refine ⟨c.symm ≪≫ d, ?_⟩
  refine (Category.assoc _ _ _).trans ((Iso.inv_comp_eq c).mpr ?_)
  refine hd.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine Eq.trans ?_ (congrArg (· ≫ _) hc).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (_ ≫ ·) (dmCotangentComparisonChangeTarget hX hX' hB hB g (𝟙 (Ps B)) e
    E.presentation F.presentation G.presentation).symm

end RelativePerfectObstructionTheory

section overlapCells
variable {𝓑 : Type*} [Bicategory 𝓑] {W P₁ P₂ X B : 𝓑}

/-- The structure cell of the first theory on the overlap. -/
def overlapCellLeft (j₁ : W ⟶ P₁) (i₁ : P₁ ⟶ X) (p : X ⟶ B) :
    j₁ ≫ (i₁ ≫ p) ≅ (j₁ ≫ (i₁ ≫ p)) ≫ 𝟙 B := (Bicategory.rightUnitor _).symm

/-- The structure cell of the second theory on the overlap, through the overlap square `σ`. -/
def overlapCellRight {j₁ : W ⟶ P₁} {i₁ : P₁ ⟶ X} {j₂ : W ⟶ P₂} {i₂ : P₂ ⟶ X}
    (σ : j₂ ≫ i₂ ≅ j₁ ≫ i₁) (p : X ⟶ B) :
    j₂ ≫ (i₂ ≫ p) ≅ (j₁ ≫ (i₁ ≫ p)) ≫ 𝟙 B :=
  (Bicategory.associator j₂ i₂ p).symm ≪≫ Bicategory.whiskerRightIso σ p ≪≫
    Bicategory.associator j₁ i₁ p ≪≫ (Bicategory.rightUnitor _).symm

theorem overlapCell_change {j₁ : W ⟶ P₁} {i₁ : P₁ ⟶ X} {j₂ : W ⟶ P₂} {i₂ : P₂ ⟶ X}
    (σ : j₂ ≫ i₂ ≅ j₁ ≫ i₁) (p : X ⟶ B) :
    Bicategory.whiskerRightIso σ p ≪≫ (Bicategory.associator j₁ i₁ p ≪≫ overlapCellLeft j₁ i₁ p) =
      Bicategory.associator j₂ i₂ p ≪≫ overlapCellRight σ p := by
  apply Iso.ext
  simp [overlapCellLeft, overlapCellRight]
end overlapCells

/-- GAP C -/
theorem overlap_theories_compare
    {X B W P₁ P₂ : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hW : IsDeligneMumford W) (hP₁ : IsDeligneMumford P₁) (hP₂ : IsDeligneMumford P₂)
    (p : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (pot₁ pot₂ : RelativePerfectObstructionTheory p hX hB)
    (hPres : pot₁.presentation = pot₂.presentation)
    (e : DerivedCategory.Q.obj pot₁.resolution ≅ DerivedCategory.Q.obj pot₂.resolution)
    (hComm : e.hom ≫ pot₂.morphism = pot₁.morphism ≫
      eqToHom (congrArg (fun P => P.cotangentObject hX hB) hPres))
    (i₁ : P₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (i₂ : P₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (E₁ : RelativePerfectObstructionTheory (i₁ ≫ p) hP₁ hB)
    (E₂ : RelativePerfectObstructionTheory (i₂ ≫ p) hP₂ hB)
    (h₁ : Nonempty (pot₁.Pullback E₁ i₁ (𝟙 B.toSchPseudofunctor)
      (Bicategory.rightUnitor (i₁ ≫ p)).symm))
    (h₂ : Nonempty (pot₂.Pullback E₂ i₂ (𝟙 B.toSchPseudofunctor)
      (Bicategory.rightUnitor (i₂ ≫ p)).symm))
    (j₁ : W.toSchPseudofunctor ⟶ P₁.toSchPseudofunctor)
    (j₂ : W.toSchPseudofunctor ⟶ P₂.toSchPseudofunctor)
    (σ : j₂ ≫ i₂ ≅ j₁ ≫ i₁)
    (EU FU : RelativePerfectObstructionTheory (j₁ ≫ (i₁ ≫ p)) hW hB)
    (hEU : E₁.IsBaseChangeCompatible EU j₁ (𝟙 B.toSchPseudofunctor) (overlapCellLeft j₁ i₁ p))
    (hFU : E₂.IsBaseChangeCompatible FU j₂ (𝟙 B.toSchPseudofunctor) (overlapCellRight σ p)) :
    ∃ c : DerivedCategory.Q.obj EU.resolution ≅ DerivedCategory.Q.obj FU.resolution,
      c.hom ≫ FU.morphism = EU.morphism ≫
        (dmCotangentIdentitySquareIso hW hB (j₁ ≫ (i₁ ≫ p))
          EU.presentation FU.presentation).hom := by
  obtain ⟨P₁'⟩ := h₁
  obtain ⟨P₂'⟩ := h₂
  have a₁ : pot₁.IsBaseChangeCompatible EU (j₁ ≫ i₁) (𝟙 (Ps B))
      (Bicategory.associator j₁ i₁ p ≪≫ overlapCellLeft j₁ i₁ p) :=
    RelativePerfectObstructionTheory.IsBaseChangeCompatible.trans _
      (pastedCell_coherence j₁ i₁ p _ _) ⟨P₁'.comparison, P₁'.commutes⟩ hEU
  have a₂ : pot₂.IsBaseChangeCompatible FU (j₂ ≫ i₂) (𝟙 (Ps B))
      (Bicategory.associator j₂ i₂ p ≪≫ overlapCellRight σ p) :=
    RelativePerfectObstructionTheory.IsBaseChangeCompatible.trans _
      (pastedCell_coherence j₂ i₂ p _ _) ⟨P₂'.comparison, P₂'.commutes⟩ hFU
  exact a₁.compare ((a₂.congr_left σ (overlapCell_change σ p)).of_source_iso hPres e hComm)

end HodgeAtoms.Stack
