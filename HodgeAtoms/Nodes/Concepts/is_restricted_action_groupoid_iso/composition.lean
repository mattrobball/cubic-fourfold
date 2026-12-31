module

public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.definition.api
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.cell_change
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso.api
import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

/-!
# Restriction of a restricted descent isomorphism

If a descent isomorphism is restricted along `i : L ⟶ X` and the result is restricted along
`j : F ⟶ L`, then, read through the comparison of the pullback along `m ≅ j ≫ i` with the iterated
pullback, it is a restriction of the original descent isomorphism along `m`.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The diagram chase for two pasted pullback squares. -/
theorem pasted_square_comp {C : Type*} [Category* C]
    {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ A₁₀ A₁₁ A₁₂ A₁₃ A₁₄ A₁₅ A₁₆ : C}
    (cm : A₁ ≅ A₀) (ec : A₁ ⟶ A₂) (cji : A₂ ⟶ A₃) (mec : A₀ ⟶ A₃)
    (h₁ : ec ≫ cji = cm.hom ≫ mec)
    (as₁ : A₅ ≅ A₂) (mcij : A₃ ⟶ A₄) (cj : A₆ ≅ A₄) (cij : A₅ ⟶ A₆)
    (h₂ : as₁.hom ≫ cji ≫ mcij = cij ≫ cj.hom)
    (eb : A₆ ⟶ A₇) (ebw : A₅ ⟶ A₈) (ciw : A₈ ⟶ A₇) (h₃ : ebw ≫ ciw = cij ≫ eb)
    (as₂ : A₈ ⟶ A₉) (cpw : A₉ ⟶ A₁₀) (mcip : A₁₀ ≅ A₁₁) (cplw : A₇ ⟶ A₁₁)
    (h₄ : as₂ ≫ cpw ≫ mcip.hom = ciw ≫ cplw)
    (mb : A₁₀ ⟶ A₁₃) (wb : A₉ ⟶ A₁₂) (chp : A₁₂ ⟶ A₁₃) (h₅ : wb ≫ chp = cpw ≫ mb)
    (mcp : A₁₃ ⟶ A₁₄) (as₃ : A₁₅ ⟶ A₁₂) (cph : A₁₅ ⟶ A₁₆) (chw : A₁₆ ⟶ A₁₄)
    (h₆ : as₃ ≫ chp ≫ mcp = cph ≫ chw)
    (bef : A₁ ⟶ A₁₅) (h₇ : bef ≫ as₃ = ec ≫ as₁.inv ≫ ebw ≫ as₂ ≫ wb) :
    cm.inv ≫ bef ≫ cph ≫ chw =
      mec ≫ mcij ≫ cj.inv ≫ eb ≫ cplw ≫ mcip.inv ≫ mb ≫ mcp := by
  have h₂' : cji ≫ mcij = as₁.inv ≫ cij ≫ cj.hom := (Iso.eq_inv_comp as₁).mpr h₂
  rw [Iso.inv_comp_eq, ← h₆, reassoc_of% h₇, ← reassoc_of% h₁, reassoc_of% h₂',
    Iso.hom_inv_id_assoc, ← reassoc_of% h₃, ← reassoc_of% h₄, Iso.hom_inv_id_assoc,
    ← reassoc_of% h₅]

section

variable {F L X TF TL TX : StackInGroupoids.{u}}
  (j : StackInGroupoids.Hom F L) (i : StackInGroupoids.Hom L X) (m : StackInGroupoids.Hom F X)
  (c : Cell(F, X; j.vcomp i, m))
  (hX : IsDeligneMumford X) (hL : IsDeligneMumford L) (hF : IsDeligneMumford F)
  (hTX : IsDeligneMumford TX) (hTL : IsDeligneMumford TL) (hTF : IsDeligneMumford TF)

/-- The comparison of the pullback along `m ≅ j ≫ i` with the iterated pullback. -/
noncomputable def restrictionComparison (K : DerivedCategory (DifferentialStackModules X)) :
    (dmStackDerivedPullback m hX hF).obj K ≅
      (dmStackDerivedPullback j hL hF).obj ((dmStackDerivedPullback i hX hL).obj K) :=
  (dmEtaleDerivedTwoMorphism hX hF c.symm).app K ≪≫ (dmDerivedPullbackCompIso i j hX hL hF).app K

/-- The comparison of the pullback along `m ≅ j ≫ i` with the iterated pullback, as a composite. -/
theorem restrictionComparison_hom (K : DerivedCategory (DifferentialStackModules X)) :
    (restrictionComparison j i m c hX hL hF K).hom =
      (dmEtaleDerivedTwoMorphism hX hF c.symm).hom.app K ≫
        (dmDerivedPullbackCompIso i j hX hL hF).hom.app K := by
  rfl

/-- The two pasted cells `q' ≫ m ≅ q' ≫ j ≫ i ≅ w ≫ qL ≫ i ≅ w ≫ h ≫ q`. -/
def pastedRestrictionCell (w : StackInGroupoids.Hom TF TL) (h : StackInGroupoids.Hom TL TX)
    {q' : StackInGroupoids.Hom TF F} {qL : StackInGroupoids.Hom TL L}
    {q : StackInGroupoids.Hom TX X}
    (b₁ : Cell(TF, L; q'.vcomp j, w.vcomp qL)) (b : Cell(TL, X; qL.vcomp i, h.vcomp q)) :
    Cell(TF, X; q'.vcomp m, (w.vcomp h).vcomp q) :=
  Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q' c.symm ≪≫
    (Pseudofunctor.StrongTrans.associator q' j i).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) b₁ i ≪≫
    Pseudofunctor.StrongTrans.associator w qL i ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) w b ≪≫
    (Pseudofunctor.StrongTrans.associator w h q).symm

/-- The derived pullback square of the pasted cells is the composite of the two squares. -/
theorem dmDerivedPullbackSquareOfTwoCell_pasted
    (w : StackInGroupoids.Hom TF TL) (h : StackInGroupoids.Hom TL TX)
    {q' : StackInGroupoids.Hom TF F} {qL : StackInGroupoids.Hom TL L}
    {q : StackInGroupoids.Hom TX X}
    (b₁ : Cell(TF, L; q'.vcomp j, w.vcomp qL)) (b : Cell(TL, X; qL.vcomp i, h.vcomp q))
    (K : DerivedCategory (DifferentialStackModules X)) :
    (dmDerivedPullbackSquareOfTwoCell m q' q (w.vcomp h)
        (pastedRestrictionCell j i m c w h b₁ b) hX hF hTX hTF).hom.app K ≫
        (dmDerivedPullbackCompIso h w hTX hTL hTF).hom.app ((dmStackDerivedPullback q hX hTX).obj K) =
      (dmStackDerivedPullback q' hF hTF).map (restrictionComparison j i m c hX hL hF K).hom ≫
        (dmDerivedPullbackSquareOfTwoCell j q' qL w b₁ hL hF hTL hTF).hom.app
            ((dmStackDerivedPullback i hX hL).obj K) ≫
          (dmStackDerivedPullback w hTL hTF).map
            ((dmDerivedPullbackSquareOfTwoCell i qL q h b hX hL hTX hTL).hom.app K) := by
  have key := pasted_square_comp
    ((dmDerivedPullbackCompIso m q' hX hF hTF).app K)
    ((dmEtaleDerivedTwoMorphism hX hTF
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q' c.symm)).hom.app K)
    ((dmDerivedPullbackCompIso (j.vcomp i) q' hX hF hTF).hom.app K)
    ((dmStackDerivedPullback q' hF hTF).map ((dmEtaleDerivedTwoMorphism hX hF c.symm).hom.app K))
    (dmDerivedPullbackCompIso_whiskerLeft_app hX hF hTF q' c.symm K)
    ((dmEtaleDerivedTwoMorphism hX hTF (Pseudofunctor.StrongTrans.associator q' j i)).app K)
    ((dmStackDerivedPullback q' hF hTF).map ((dmDerivedPullbackCompIso i j hX hL hF).hom.app K))
    ((dmDerivedPullbackCompIso j q' hL hF hTF).app ((dmStackDerivedPullback i hX hL).obj K))
    ((dmDerivedPullbackCompIso i (q'.vcomp j) hX hL hTF).hom.app K)
    (dmDerivedPullbackCompIso_assoc_app hX hL hF hTF i j q' K)
    ((dmEtaleDerivedTwoMorphism hL hTF b₁).hom.app ((dmStackDerivedPullback i hX hL).obj K))
    ((dmEtaleDerivedTwoMorphism hX hTF
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) b₁ i)).hom.app K)
    ((dmDerivedPullbackCompIso i (w.vcomp qL) hX hL hTF).hom.app K)
    (dmDerivedPullbackCompIso_whiskerRight_app hX hL hTF i b₁ K)
    ((dmEtaleDerivedTwoMorphism hX hTF (Pseudofunctor.StrongTrans.associator w qL i)).hom.app K)
    ((dmDerivedPullbackCompIso (qL.vcomp i) w hX hTL hTF).hom.app K)
    ((dmStackDerivedPullback w hTL hTF).mapIso ((dmDerivedPullbackCompIso i qL hX hL hTL).app K))
    ((dmDerivedPullbackCompIso qL w hL hTL hTF).hom.app ((dmStackDerivedPullback i hX hL).obj K))
    (dmDerivedPullbackCompIso_assoc_app hX hL hTL hTF i qL w K)
    ((dmStackDerivedPullback w hTL hTF).map ((dmEtaleDerivedTwoMorphism hX hTL b).hom.app K))
    ((dmEtaleDerivedTwoMorphism hX hTF
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) w b)).hom.app K)
    ((dmDerivedPullbackCompIso (h.vcomp q) w hX hTL hTF).hom.app K)
    (dmDerivedPullbackCompIso_whiskerLeft_app hX hTL hTF w b K)
    ((dmStackDerivedPullback w hTL hTF).map ((dmDerivedPullbackCompIso q h hX hTX hTL).hom.app K))
    ((dmEtaleDerivedTwoMorphism hX hTF (Pseudofunctor.StrongTrans.associator w h q)).hom.app K)
    ((dmDerivedPullbackCompIso q (w.vcomp h) hX hTX hTF).hom.app K)
    ((dmDerivedPullbackCompIso h w hTX hTL hTF).hom.app ((dmStackDerivedPullback q hX hTX).obj K))
    (dmDerivedPullbackCompIso_assoc_app hX hTX hTL hTF q h w K)
    ((dmEtaleDerivedTwoMorphism hX hTF (pastedRestrictionCell j i m c w h b₁ b)).hom.app K) ?_
  · rw [dmDerivedPullbackSquareOfTwoCell_hom_app, dmDerivedPullbackSquareOfTwoCell_hom_app,
      dmDerivedPullbackSquareOfTwoCell_hom_app, restrictionComparison_hom, Functor.map_comp,
      Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
    exact key
  · have hs : (dmEtaleDerivedTwoMorphism hX hTF
          (Pseudofunctor.StrongTrans.associator q' j i).symm).hom.app K =
        ((dmEtaleDerivedTwoMorphism hX hTF
          (Pseudofunctor.StrongTrans.associator q' j i)).app K).inv := by
      rw [← cancel_epi ((dmEtaleDerivedTwoMorphism hX hTF
        (Pseudofunctor.StrongTrans.associator q' j i)).app K).hom, Iso.hom_inv_id]
      refine (dmEtaleDerivedTwoMorphism_trans_app hX hTF _ _ K).symm.trans ?_
      rw [Iso.self_symm_id]
      exact dmEtaleDerivedTwoMorphism_refl_app hX hTF _ K
    have hp : pastedRestrictionCell j i m c w h b₁ b ≪≫
          Pseudofunctor.StrongTrans.associator w h q =
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q' c.symm ≪≫
          (Pseudofunctor.StrongTrans.associator q' j i).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) b₁ i ≪≫
          Pseudofunctor.StrongTrans.associator w qL i ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) w b := by
      simp only [pastedRestrictionCell, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
    rw [← hs, ← dmEtaleDerivedTwoMorphism_trans_app, hp]
    simp only [dmEtaleDerivedTwoMorphism_trans_app]

/-- A restriction of a restricted descent isomorphism is a restriction of the original one, when
it is read through the comparison of the pullback along `m ≅ j ≫ i` with the iterated pullback. -/
theorem IsRestrictedActionGroupoidIso.comp {U V : StackInGroupoids.{u}}
    {coord : StackInGroupoids.Hom U V}
    {g : StackInGroupoids.Hom TX V} {gL : StackInGroupoids.Hom TL U} {gF : StackInGroupoids.Hom TF U}
    {p a : StackInGroupoids.Hom TX X} {pL aL : StackInGroupoids.Hom TL L}
    {pF aF : StackInGroupoids.Hom TF F}
    (w : StackInGroupoids.Hom TF TL) (hw : w.vcomp gL = gF)
    (b₁ : Cell(TF, L; pF.vcomp j, w.vcomp pL)) (c₁ : Cell(TF, L; aF.vcomp j, w.vcomp aL))
    {K : DerivedCategory (DifferentialStackModules X)}
    {δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K}
    {δL : (dmStackDerivedPullback pL hL hTL).obj ((dmStackDerivedPullback i hX hL).obj K) ≅
      (dmStackDerivedPullback aL hL hTL).obj ((dmStackDerivedPullback i hX hL).obj K)}
    (hδ : IsRestrictedActionGroupoidIso i coord g gL p a pL aL hX hL hTX hTL K δ δL) :
    IsRestrictedActionGroupoidIso m coord g gF p a pF aF hX hF hTX hTF K δ
      ((dmStackDerivedPullback pF hF hTF).mapIso (restrictionComparison j i m c hX hL hF K) ≪≫
        fixedObstructionDescentIso j w pL aL pF aF b₁ c₁ hL hF hTL hTF
          ((dmStackDerivedPullback i hX hL).obj K) δL ≪≫
        ((dmStackDerivedPullback aF hF hTF).mapIso
          (restrictionComparison j i m c hX hL hF K)).symm) := by
  obtain ⟨h, hg, b, c', rfl⟩ := (isRestrictedActionGroupoidIso_iff ..).mp hδ
  refine (isRestrictedActionGroupoidIso_iff ..).mpr ⟨w.vcomp h, ?_, pastedRestrictionCell j i m c w h b₁ b,
    pastedRestrictionCell j i m c w h c₁ c', ?_⟩
  · calc (w.vcomp h).vcomp g = w.vcomp (h.vcomp g) := HodgeAtoms.Stack.strongTrans_vcomp_assoc _ _ _
      _ = w.vcomp (gL.vcomp coord) := congrArg _ hg
      _ = (w.vcomp gL).vcomp coord := (HodgeAtoms.Stack.strongTrans_vcomp_assoc _ _ _).symm
      _ = gF.vcomp coord := by rw [hw]
  · rw [fixedObstructionDescentIso_def, fixedObstructionDescentIso_def,
      fixedObstructionDescentIso_def]
    apply Iso.ext
    have key := comp_eq_of_middle_change
      ((dmDerivedPullbackSquareOfTwoCell m pF p (w.vcomp h)
        (pastedRestrictionCell j i m c w h b₁ b) hX hF hTX hTF).app K)
      ((dmStackDerivedPullback pF hF hTF).mapIso (restrictionComparison j i m c hX hL hF K) ≪≫
        (dmDerivedPullbackSquareOfTwoCell j pF pL w b₁ hL hF hTL hTF).app
          ((dmStackDerivedPullback i hX hL).obj K) ≪≫
        (dmStackDerivedPullback w hTL hTF).mapIso
          ((dmDerivedPullbackSquareOfTwoCell i pL p h b hX hL hTX hTL).app K))
      ((dmDerivedPullbackCompIso h w hTX hTL hTF).hom.app _)
      ((dmStackDerivedPullback (w.vcomp h) hTX hTF).map δ.hom)
      ((dmStackDerivedPullback w hTL hTF).map ((dmStackDerivedPullback h hTX hTL).map δ.hom))
      ((dmDerivedPullbackCompIso h w hTX hTL hTF).hom.app _)
      ((dmDerivedPullbackSquareOfTwoCell m aF a (w.vcomp h)
        (pastedRestrictionCell j i m c w h c₁ c') hX hF hTX hTF).app K)
      ((dmStackDerivedPullback aF hF hTF).mapIso (restrictionComparison j i m c hX hL hF K) ≪≫
        (dmDerivedPullbackSquareOfTwoCell j aF aL w c₁ hL hF hTL hTF).app
          ((dmStackDerivedPullback i hX hL).obj K) ≪≫
        (dmStackDerivedPullback w hTL hTF).mapIso
          ((dmDerivedPullbackSquareOfTwoCell i aL a h c' hX hL hTX hTL).app K))
      (dmDerivedPullbackSquareOfTwoCell_pasted j i m c hX hL hF hTX hTL hTF w h b₁ b K).symm
      (dmDerivedPullbackSquareOfTwoCell_pasted j i m c hX hL hF hTX hTL hTF w h c₁ c' K).symm
      ((dmDerivedPullbackCompIso h w hTX hTL hTF).hom.naturality δ.hom)
    refine Eq.trans ?_ key
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
      Functor.map_comp, Category.assoc]

end

end HodgeAtoms
