module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_average
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_realization
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_comparison
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_projections
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso

public section
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Equip a perfect fibre with a compatible model and replace its projections
by equivariant ones, allowing an identification of the second target. -/
theorem stableMapFibreForDescent
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β) :
    letI := degreeStableMapProperty_isClosed Y n β
    let S := Spec (CommRingCat.of ℂ)
    let M := stableMapDMRealization Y n β
    let a := act.descendedAction
    let projection := groupSchemeActionProjectionPseudofunctor T.X M
    ∀ (hM : IsDeligneMumford M.X)
      (hG : IsDeligneMumford (groupSchemeActionProduct T.X M).X)
      (hTriple : IsDeligneMumford (tripDom (G := T.X) M.toBase))
      (K E L₀ L B : DerivedCategory (DifferentialStackModules M.X))
      (et : L₀ = L)
      (dE : EquivariantActionGroupoidDescent S T.X hM a E hG (smallEtaleHasDerivedCategory _)
        hTriple (smallEtaleHasDerivedCategory _))
      (dL : EquivariantActionGroupoidDescent S T.X hM a L hG (smallEtaleHasDerivedCategory _)
        hTriple (smallEtaleHasDerivedCategory _))
      (dB : EquivariantActionGroupoidDescent S T.X hM a B hG (smallEtaleHasDerivedCategory _)
        hTriple (smallEtaleHasDerivedCategory _))
      (i : K ⟶ E) (u : K ⟶ L₀)
      (φ : E ⟶ B) (r : L₀ ⟶ B)
      (δ : B ⟶ K⟦(1 : ℤ)⟧)
      (ht : Triangle.mk (biprod.lift i u) (biprod.desc φ (-r)) δ ∈ distTriang _)
      (hm : ∀ j, Mono ((DerivedCategory.homologyFunctor _ j).map (biprod.lift i u)))
      (hp : PerfectAmplitudeComplex M.X hM K)
      (hφ : IsEquivariantDerivedHom hM a dE dB φ)
      (hr : IsEquivariantDerivedHom hM a dL dB (eqToHom et.symm ≫ r)),
      ∃ (i' : K ⟶ E) (u' : K ⟶ L₀) (δ' : B ⟶ K⟦(1 : ℤ)⟧)
      (desc : EquivariantActionGroupoidDescent S T.X hM a K hG (smallEtaleHasDerivedCategory _)
        hTriple (smallEtaleHasDerivedCategory _))
      (C : CochainComplex (DifferentialStackModules M.X) ℤ)
      (linearization : ∀ j : ℤ, DmStackModuleLinearization S T.X hM a hG hTriple (C.X j))
      (naturality : ∀ j : ℤ,
        (dmModulePullback projection hM hG).map (C.d j (j + 1)) ≫
            (linearization (j + 1)).lin.hom =
          (linearization j).lin.hom ≫ (dmModulePullback a.smul hM hG).map (C.d j (j + 1)))
      (marking : DerivedCategory.Q.obj C ≅ K),
      (∀ j, (SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))) (C.X j)) ∧
      (∃ j : ℤ, C.IsStrictlyLE j) ∧
      CochainPresentationCompatSquare hM a hG hTriple desc C linearization naturality marking ∧
      Triangle.mk (biprod.lift i' u') (biprod.desc φ (-r)) δ' ∈ distTriang _ ∧
      IsEquivariantDerivedHom hM a desc dE i' ∧
      IsEquivariantDerivedHom hM a desc dL (u' ≫ eqToHom et) := by
  refine fun hM hG hTriple K E L₀ L B et dE dL dB i u φ r δ ht hm hp hφ hr => ?_
  subst L₀
  rw [eqToHom_refl, Category.id_comp] at hr
  refine (dmStackDerivedPullback_isTriangulated_isLE act.descendedAction.smul hM hG).1.elim fun cs tr => ?_
  refine (dmStackDerivedPullback_isTriangulated_isLE (groupSchemeActionProjectionPseudofunctor T.X ⟨(stableMapDMRealization Y n β).X, (stableMapDMRealization Y n β).toBase⟩) hM hG).1.elim fun cp tp => ?_
  have hcomp := stableMapFibreComparison
    (@dmStackDerivedPullback (stableMapDMRealization Y n β).X (groupSchemeActionProduct T.X ⟨(stableMapDMRealization Y n β).X, (stableMapDMRealization Y n β).toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor T.X ⟨(stableMapDMRealization Y n β).X, (stableMapDMRealization Y n β).toBase⟩) hM hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)) (@dmStackDerivedPullback (stableMapDMRealization Y n β).X (groupSchemeActionProduct T.X ⟨(stableMapDMRealization Y n β).X, (stableMapDMRealization Y n β).toBase⟩).X
          act.descendedAction.smul hM hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _))
    i u φ r δ ht dE.descentIso dL.descentIso dB.descentIso
    ((isEquivariantDerivedHom_iff ..).mp hφ) ((isEquivariantDerivedHom_iff ..).mp hr)
  refine hcomp.elim fun k hw => ?_
  have hi := hw.1
  have hu := hw.2
  have hmodel :=
    stableMapFibreRealization Y T hT n β act hM hG hTriple K E L dE dL i u hm hp k.hom k.isIso_hom hi hu
  refine hmodel.elim fun desc hC => ?_
  refine hC.elim fun C hl => ?_
  refine hl.elim fun lin hn => ?_
  refine hn.elim fun nat he => ?_
  refine he.elim fun mark hc => ?_
  have hk := hc.2.2.2
  have hs : i ≫ φ = u ≫ r := by
    have h := comp_distTriang_mor_zero₁₂ _ ht
    simpa only [Triangle.mk_mor₁, Triangle.mk_mor₂, biprod.lift_desc, Preadditive.comp_neg,
      ← sub_eq_add_neg, sub_eq_zero] using h
  have havg :=
    stableMapFibreAverage Y T hT n β act hM hG hTriple K E L B desc dE dL dB i u φ r hφ hr hs
      (fun j => by rw [hi, Functor.map_comp, Functor.map_comp, hk j])
      (fun j => by rw [hu, Functor.map_comp, Functor.map_comp, hk j])
  refine havg.elim fun i' h => ?_
  refine h.elim fun u' hh => ?_
  refine (stableMapFibreProjections i u φ r δ ht hm i' u' hh.1 hh.2.1 hh.2.2.1).elim fun δ' ht' => ?_
  refine ⟨i', u', δ', desc, C, lin, nat, mark, hc.1, hc.2.1, hc.2.2.1, ht', hh.2.2.2.1, ?_⟩
  rw [eqToHom_refl, Category.comp_id]
  exact hh.2.2.2.2

end HodgeAtoms
