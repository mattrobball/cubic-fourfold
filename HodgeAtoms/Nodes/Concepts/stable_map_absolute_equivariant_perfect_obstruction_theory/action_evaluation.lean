module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension


public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.evaluation_law
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.affine_evaluation.api
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.ringed_map
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.adjoint_model
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.action_form
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.coinduced_homology
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.faces_affine_flat
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.derived_linearization.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.linearized_homology
public section
open CategoryTheory.Sheaf
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Translation linearizes termwise coinduction, and its evaluation detects maps. -/
theorem actionCoinductionEvaluation
    (T : Grp (Over (Spec (.of ℂ)))) [IsAffineHom T.X.hom] [Smooth T.X.hom]
    {X : StackInGroupoids.{0}} {toBase : StackInGroupoids.Hom X (schemeStack (Spec (.of ℂ)))}
    (hX : IsDeligneMumford X)
    (a : DmStackGroupAction (G := T.X) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct T.X ⟨X, toBase⟩).X)
    (hT : IsDeligneMumford (tripDom (G := T.X) toBase))
    (D : CochainComplex (DifferentialStackModules X) ℤ)
    (hD : ∀ i, (D.X i).IsQuasicoherent)
    [D.IsStrictlyGE (-1)] [D.IsStrictlyLE 0]
    {K : DerivedCategory (DifferentialStackModules X)}
    (e : DerivedCategory.Q.obj D ≅ K) :
    let p := groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩
    ∀ (k : (@dmStackDerivedPullback X (groupSchemeActionProduct T.X ⟨X, toBase⟩).X p hX hG (smallEtaleHasDerivedCategory X)
      (smallEtaleHasDerivedCategory (groupSchemeActionProduct T.X ⟨X, toBase⟩).X)).obj K ⟶ (@dmStackDerivedPullback X (groupSchemeActionProduct T.X ⟨X, toBase⟩).X a.smul hX hG
        (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory (groupSchemeActionProduct T.X ⟨X, toBase⟩).X)).obj K)
    (J : CochainComplex (DifferentialStackModules X) ℤ) (h : K ⟶ DerivedCategory.Q.obj J),
    @IsAffineCoinducedMap X (groupSchemeActionProduct T.X ⟨X, toBase⟩).X p a.smul hX hG D K e k J h →
    ∃
    (lin : ∀ n : ℤ, DmStackModuleLinearization (Spec (.of ℂ)) T.X hX a hG hT (J.X n))
    (diff : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) hX hG).map
          (J.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫ (dmModulePullback a.smul hX hG).map (J.d n (n + 1))),
    let θ := linearizedCochainDescentIso (K := DerivedCategory.Q.obj J) hX a hG hT J lin diff
      (Iso.refl (DerivedCategory.Q.obj J))
    let b := Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker
    let Q := dmModulePullback a.faceDrop hG hT
    let M := dmModulePullback a.mulWhisker hG hT
    let B := dmModulePullback b hG hT
    let m := (dmModulePullbackSquare hT hG hG hX a.mulWhisker p a.faceDrop p
      (a.mulWhisker_snd.trans a.faceDrop_snd.symm)).symm
    let w := (dmModulePullbackSquare hT hG hG hX b p a.faceDrop a.smul
      (equivariantLinearization_hbq (Spec (.of ℂ)) T.X a)).symm
    let z := dmModulePullbackSquare hT hG hG hX a.mulWhisker a.smul b a.smul a.mul_smul
    let P := dmModulePullback p hX hG
    let A := dmModulePullback a.smul hX hG
    ∀ j : ℤ,
    let H := @DerivedCategory.homologyFunctor (DifferentialStackModules X) _ _ (smallEtaleHasDerivedCategory X) j
    let N := H.obj K
    ∃ x : DmStackModuleLinearization (Spec (.of ℂ)) T.X hX a hG hT (H.obj (DerivedCategory.Q.obj J)),
      @IsInducedCohomologyLinearization (groupSchemeActionProduct T.X ⟨X, toBase⟩).X X
          p a.smul hX hG (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory _) (DerivedCategory.Q.obj J) θ.hom j x.lin.hom ∧
      ∀ y : P.obj N ≅ A.obj N, @IsInducedCohomologyLinearization (groupSchemeActionProduct T.X ⟨X, toBase⟩).X X
          p a.smul hX hG (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory _) K k j y.hom →
        IsCoinductionEvaluation (P := P) (A := A) (M := M) (Q := Q) (B := B)
          m w z y x.lin (H.map h) := by
  dsimp only
  intro k J h hh
  have hp := actionProjection_flat (G := T.X) (tB := toBase)
  have ha := actionMap_flat a
  obtain ⟨hp₀, hp₁, hp₂⟩ := dmModulePullback_exact_of_flat _ hX hG hp
  obtain ⟨ha₀, ha₁, ha₂⟩ := dmModulePullback_exact_of_flat _ hX hG ha
  have hR := moduleDirectImage_additive
    (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) hX hG
  obtain ⟨hJ, ht⟩ := hh.exists_eq
  subst hJ
  rw [eqToHom_refl, Category.comp_id] at ht
  obtain ⟨lin, diff, hl⟩ := exists_coinducedComplex_linearization hX a hG hT D hD
  refine ⟨lin, diff, fun n => ?_⟩
  obtain ⟨ev, x', he, hx', hev, hxe⟩ := hl n
  have hE : IsActionCoinducedEvaluation hX a hG hT
      (((dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) hX hG).map
        ((DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) n).hom.app _) ≫ ev) ≫
          (dmModulePullback a.smul hX hG).map
            ((DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) n).inv.app D ≫
              (DerivedCategory.homologyFunctor (DifferentialStackModules X) n).map e.hom)) :=
    (hev.of_iso ((DerivedCategory.homologyFunctorFactors
      (DifferentialStackModules X) n).app _)).comp_iso
        (((DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) n).app D).symm ≪≫
          (DerivedCategory.homologyFunctor (DifferentialStackModules X) n).mapIso e)
  obtain ⟨x, hx⟩ := hE.exists_linearization
  have hn := hev.naturality x.lin.hom x'.lin.hom hx hxe
    ((DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) n).hom.app _)
    ((DerivedCategory.homologyFunctor (DifferentialStackModules X) n).map e.inv ≫
      (DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) n).hom.app D) (by
        rw [Category.assoc, ← Functor.map_comp]
        refine (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) ?_)
        refine (CategoryTheory.Functor.map_id _ _).symm.trans (congrArg _ ?_)
        simp only [Category.assoc]
        rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Iso.inv_hom_id_app]
        rfl)
  refine ⟨x, ?_, fun y hy => ?_⟩
  · exact linearizedCochainDescentIso_on_homology hX a hG hT _ lin diff n x'.lin.hom hx' x.lin.hom hn
  · have := dmPullbackCochain_isIso a.smul hX hG ha D
    have h₁ := coinduced_evaluation_on_homology e k h ht he y.hom hy
    exact isCoinductionEvaluation_of_action hX a hG hT y x _ _ h₁ hx hE

end HodgeAtoms
