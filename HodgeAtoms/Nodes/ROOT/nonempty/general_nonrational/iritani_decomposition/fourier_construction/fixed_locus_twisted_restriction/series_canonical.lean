module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_arrow.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
open CategoryTheory.Bicategory

open TauCeti.AlgebraicGeometry.Spaces
local notation "base" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β




variable {Y : SmoothProjectiveComplexVariety} {k : ℕ} {β : H₂(Y)}
    {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    (A : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φY : K ≅ A.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    (P : PrestableTheory Y k β) (g : StackOver.Hom Q M(Y,k,β))
    (v : Cell(Q.X,P.B;g.left.vcomp P.p,g.left.vcomp P.p))
    (H : RelativeDmCotangentPresentation Q.toBase)

    (L : RelativeDmCotangentPresentation (g.left.vcomp P.p))
    (F : RelativeDmCotangentPresentation ((g.left.vcomp P.p).vcomp P.theory.b))
    (T : StackCotangentTransitivityForComposite (g.left.vcomp P.p) P.theory.b hQ.1
      P.theory.hB (SDM base).isAlgebraicStack L F)

seal stableMapDMRealization in
/-- For specified comparison cells keep both absolute maps of the
marked transitivity triangle, including its own boundary. -/
theorem bigJFixed_series_canonical (hF : F.base = schemeStackSmoothAtlas base) :
    let f := g.left.vcomp P.p
    let R := dmStackDerivedPullback g.left P.theory.hM hQ.1
    let π : St (twoFibreProductStack P.p P.q) ⟶ St M(Y,k,β).X := fst(P.p,P.q)
    let N := (R*(π,P.theory.hM,P.theory.hU)).obj
      ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))
    ∀ (Θ : _)
      (i : R.obj (complexDual N) ≅ complexDual (R.obj N)),
      bigJFixed_curve_recovery P.theory A φY Θ →
      i.hom = dualPullback P.theory.hM hQ.1 g.left N →
    let l := bigJFixed_loop_map (X := Q.X) (C := P.B) (D := P.B) (p := f) (q := f)
      hQ.1 P.theory.hB P.theory.hB (𝟙 _)
      ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) f) ≪≫ v ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) f).symm) L L
    let ψ := (R.mapIso Θ ≪≫ i).inv ≫ R.map P.theory.pot.morphism ≫
      (RelativeDmCotangentDescent P.theory.hM hQ.1 P.theory.hB P.theory.hB
        P.p f g.left (𝟙 _) (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) f).symm P.theory.pot.presentation L).val
    ∀ (e : Cell(Q.X,schemeStack base;
        (Pseudofunctor.StrongTrans.id (St Q.X)).vcomp Q.toBase,f.vcomp P.theory.b))
      (d : Cell(Q.X,schemeStack base;
        (Pseudofunctor.StrongTrans.id (St Q.X)).vcomp (f.vcomp P.theory.b),
        Q.toBase.vcomp (Pseudofunctor.StrongTrans.id (St (schemeStack base))))),
    let p := bigJFixed_loop_map (X := Q.X) (C := schemeStack base) (D := P.B)
      (p := Q.toBase) (q := f) hQ.1 (SDM base).isAlgebraicStack P.theory.hB P.theory.b e H L
    let m := T.middle ≫ (shiftFunctor D[Q.X] (1 : ℤ)).map
      (bigJFixed_loop_map (X := Q.X) (C := schemeStack base) (D := schemeStack base)
        (p := f.vcomp P.theory.b) (q := Q.toBase) hQ.1 (SDM base).isAlgebraicStack
        (SDM base).isAlgebraicStack (𝟙 _) d F H)
    bigJFixed_based_model hQ A φY P g (Iso.refl _) v T.transitivity l ψ H p m := by
  intro f R π N Θ i hΘ hi l ψ e d p m
  refine (bigJFixed_based_model_iff ..).mpr ⟨L,F,T,Iso.refl _,Iso.refl _,hF,?_,?_,?_,e,d,?_,?_⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  ·
    have hd : IsIso (dualPullback P.theory.hM hQ.1 g.left N) := hi ▸ i.isIso_hom
    refine (bigJFixed_test_arrow_iff ..).mpr ⟨Θ,hd,hΘ,?_⟩
    have hin : @inv _ _ _ _ (dualPullback P.theory.hM hQ.1 g.left N) hd = i.inv :=
      (IsIso.inv_eq_of_hom_inv_id (by rw [← hi]; exact i.hom_inv_id))
    let b := (RelativeDmCotangentDescent P.theory.hM hQ.1 P.theory.hB P.theory.hB
      P.p f g.left (𝟙 _) (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) f).symm P.theory.pot.presentation L).val
    have paste {A B C D E : D[Q.X]} (x : A ⟶ B) (y : B ⟶ C)
        (z : C ⟶ D) (b : D ⟶ E) (u : A ⟶ B) (hu : u = x)
        (w : A ⟶ A) (hw : w = 𝟙 A) (q : B ⟶ D) (hq : q = y ≫ z) :
        ((x ≫ y) ≫ z ≫ b) ≫ 𝟙 E = w ≫ u ≫ q ≫ b := by
      rw [hu,hw,hq,Category.comp_id,Category.id_comp,Category.assoc,Category.assoc]
    exact paste i.inv (R.map Θ.inv) (R.map P.theory.pot.morphism) b _ hin _
      (complexDualMap_id (R.obj N)) _ (R.map_comp Θ.inv P.theory.pot.morphism)
  · exact Category.comp_id _
  · exact (Category.id_comp _).symm

end HodgeAtoms.Stack
