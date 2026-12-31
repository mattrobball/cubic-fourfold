module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] smallEtaleHasDerivedCategory

/-- A compatible comparison of two obstruction theories realizing the same obstruction
complex gives a pullback datum over the étale square. -/
@[blueprint "obstruction_theory_pullback_of_compatible_realizations"]
theorem pullbackDatumOfCompatible {X B Z : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom X B} {g : StackInGroupoids.Hom Z X}
    {s : StackInGroupoids.Hom Z B}
    {hX : IsDeligneMumford X} {hZ : IsDeligneMumford Z} {hB : IsAlgebraicStack B}
    (E Dpot : RelativePerfectObstructionTheory f hX hB)
    (E' : RelativePerfectObstructionTheory s hZ hB)
    (I : RelativeDmCotangentPresentation f) (hPres : E.presentation = I)
    (hPresD : Dpot.presentation = I)
    {Eobj : DerivedCategory (SheafOfModules.{1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))}
    (φ : Eobj ⟶ I.cotangentObject hX hB)
    (eE : DerivedCategory.Q.obj E.resolution ≅ Eobj)
    (eED : DerivedCategory.Q.obj Dpot.resolution ≅ Eobj)
    (hcomm : eE.hom ≫ φ = E.morphism ≫
      eqToHom (congrArg (fun P => P.cotangentObject hX hB) hPres))
    (hcommD : eED.hom ≫ φ = Dpot.morphism ≫
      eqToHom (congrArg (fun P => P.cotangentObject hX hB) hPresD))
    (eSquare : (g ≫ f : Z.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅
      s ≫ (𝟙 B : StackInGroupoids.Hom B B))
    (hs : s = g.vcomp f)
    (heSquare : HEq eSquare (Bicategory.rightUnitor (a := Z.toSchPseudofunctor)
      (b := B.toSchPseudofunctor) (g.vcomp f)).symm)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (e : (dmStackDerivedPullback g hX hZ).obj (DerivedCategory.Q.obj Dpot.resolution) ≅
      DerivedCategory.Q.obj E'.resolution)
    (he : e.hom ≫ E'.morphism = (dmStackDerivedPullback g hX hZ).map Dpot.morphism ≫
      (RelativeDmCotangentDescent hX hZ hB hB f s g (𝟙 B.toSchPseudofunctor) eSquare
        Dpot.presentation E'.presentation).val) :
    Nonempty (E.Pullback E' g (𝟙 B) eSquare) := by
  subst hs
  have heSquare' : eSquare = (Bicategory.rightUnitor (a := Z.toSchPseudofunctor)
      (b := B.toSchPseudofunctor) (g.vcomp f)).symm := eq_of_heq heSquare
  have hdescCongr : ∀ {A₁ A₂ : RelativeDmCotangentPresentation f} (h : A₁ = A₂),
      (dmStackDerivedPullback g hX hZ).map
        (eqToHom (congrArg (fun P => P.cotangentObject hX hB) h)) ≫
        (RelativeDmCotangentDescent hX hZ hB hB f (g.vcomp f) g (𝟙 B.toSchPseudofunctor)
          eSquare A₂ E'.presentation).val =
      (RelativeDmCotangentDescent hX hZ hB hB f (g.vcomp f) g (𝟙 B.toSchPseudofunctor)
          eSquare A₁ E'.presentation).val := by
    intro A₁ A₂ h
    subst h
    simp
  have step1 : φ = eED.inv ≫ Dpot.morphism ≫
      eqToHom (congrArg (fun P => P.cotangentObject hX hB) hPresD) := by
    rw [← hcommD, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hcc : eqToHom (congrArg (fun P => P.cotangentObject hX hB) hPresD) ≫
      eqToHom (congrArg (fun P => P.cotangentObject hX hB) hPresD.symm) = 𝟙 _ := by
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  have step2 : eED.inv ≫ Dpot.morphism =
      φ ≫ eqToHom (congrArg (fun P => P.cotangentObject hX hB) hPresD.symm) := by
    calc eED.inv ≫ Dpot.morphism
        = eED.inv ≫ Dpot.morphism ≫ (eqToHom (congrArg (fun P => P.cotangentObject hX hB) hPresD) ≫
            eqToHom (congrArg (fun P => P.cotangentObject hX hB) hPresD.symm)) := by
          rw [hcc, Category.comp_id]
      _ = φ ≫ eqToHom (congrArg (fun P => P.cotangentObject hX hB) hPresD.symm) := by
          rw [step1]; simp only [Category.assoc]
  have hkey : eE.hom ≫ eED.inv ≫ Dpot.morphism =
      E.morphism ≫ eqToHom (congrArg (fun P => P.cotangentObject hX hB)
        (hPres.trans hPresD.symm)) := by
    calc eE.hom ≫ eED.inv ≫ Dpot.morphism
        = (eE.hom ≫ φ) ≫ eqToHom (congrArg (fun P => P.cotangentObject hX hB) hPresD.symm) := by
          rw [step2, ← Category.assoc]
      _ = E.morphism ≫ eqToHom (congrArg (fun P => P.cotangentObject hX hB) hPres) ≫
          eqToHom (congrArg (fun P => P.cotangentObject hX hB) hPresD.symm) := by rw [hcomm, Category.assoc]
      _ = E.morphism ≫ eqToHom (congrArg (fun P => P.cotangentObject hX hB) (hPres.trans hPresD.symm)) := by
          exact congrArg (E.morphism ≫ ·) (eqToHom_trans _ _)
  refine ⟨⟨?_, (dmStackDerivedPullback g hX hZ).mapIso (eE ≪≫ eED.symm) ≪≫ e, ?_⟩⟩
  · rw [heSquare']
    exact relativeDmCotangent_etale_isIso hX hZ hB f g hg E.presentation E'.presentation
  · calc ((dmStackDerivedPullback g hX hZ).mapIso (eE ≪≫ eED.symm) ≪≫ e).hom ≫ E'.morphism
        = (dmStackDerivedPullback g hX hZ).map (eE.hom ≫ eED.inv) ≫
          ((dmStackDerivedPullback g hX hZ).map Dpot.morphism ≫
          (RelativeDmCotangentDescent hX hZ hB hB f (g.vcomp f) g (𝟙 B.toSchPseudofunctor)
            eSquare Dpot.presentation E'.presentation).val) := by
          simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
          rw [he]
      _ = (dmStackDerivedPullback g hX hZ).map (eE.hom ≫ eED.inv ≫ Dpot.morphism) ≫
          (RelativeDmCotangentDescent hX hZ hB hB f (g.vcomp f) g (𝟙 B.toSchPseudofunctor)
            eSquare Dpot.presentation E'.presentation).val := by
          simp only [Functor.map_comp, Category.assoc]
      _ = (dmStackDerivedPullback g hX hZ).map E.morphism ≫
          ((dmStackDerivedPullback g hX hZ).map
            (eqToHom (congrArg (fun P => P.cotangentObject hX hB)
              (hPres.trans hPresD.symm))) ≫
          (RelativeDmCotangentDescent hX hZ hB hB f (g.vcomp f) g (𝟙 B.toSchPseudofunctor)
            eSquare Dpot.presentation E'.presentation).val) := by
          simp only [hkey, Functor.map_comp, Category.assoc]
      _ = (dmStackDerivedPullback g hX hZ).map E.morphism ≫
          (RelativeDmCotangentDescent hX hZ hB hB f (g.vcomp f) g (𝟙 B.toSchPseudofunctor)
            eSquare E.presentation E'.presentation).val := by
          rw [hdescCongr (hPres.trans hPresD.symm)]

end HodgeAtoms.Stack
