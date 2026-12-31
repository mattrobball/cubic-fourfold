module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.algebraic_cech_comparison.ordered_complex_identification
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.ENatToNat
import Mathlib.AlgebraicGeometry.Modules.Tilde

@[expose] public section

noncomputable section

open TauCeti.CategoryTheory (strictMonoCechComplexFunctor)
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- On the homology of the ordered Čech complex of `O_P(k)` on `P = Proj ℂ[x_0,...,x_5]` for the
standard cover, multiplication by a complex number `r` is the map induced by multiplication on
`O_P(k)` by the global function that is the image of `r` under the structure map of `P`. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.algebraic_cech_comparison.ordered_scalar_action"]
theorem ordered_scalar_action (k : ℤ) (q : ℕ) (r : ℂ) :
    let gradedC := fun n => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ n
    let P : Scheme.{0} := Proj gradedC
    let p : P ⟶ Spec (CommRingCat.of ℂ) :=
      Proj.toSpecZero gradedC ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (gradedC 0)))
    letI : P.Over (Spec (CommRingCat.of ℂ)) := ⟨p⟩
    let L : P.Modules := Proj.twistingSheaf gradedC k
    let F_sh : CategoryTheory.Sheaf (Opens.grothendieckTopology P.toTopCat) AddCommGrpCat.{0} :=
      (SheafOfModules.toSheaf P.ringCatSheaf).obj L
    let U : Fin 6 → Opens P.toTopCat := fun i => Proj.basicOpen gradedC (MvPolynomial.X i)
    letI : Module ℂ ↑(((strictMonoCechComplexFunctor U).obj F_sh.obj).homology q) :=
      Eq.mpr (congrArg (fun C : CochainComplex AddCommGrpCat ℕ =>
        Module ℂ ↑(C.homology q)) (ordered_complex_identification k))
        (orderedCechAlgebraicHomologyModule k q)
    ∀ x : ↑(((strictMonoCechComplexFunctor U).obj F_sh.obj).homology q),
      r • x = (HomologicalComplex.homologyMap ((strictMonoCechComplexFunctor U).map
        ((SheafOfModules.toSheaf P.ringCatSheaf).map (L.globalSectionsSmul
          (Scheme.Modules.baseRingToGlobalSections ℂ P r))).hom) q).hom x := by
  intro gradedC P p L F_sh U x
  let _ : P.Over (Spec (CommRingCat.of ℂ)) := ⟨p⟩
  let m := (SheafOfModules.toSheaf P.ringCatSheaf).map
    (L.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections ℂ P r))
  let c : Γ(P, ⊤) := p.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv r)
  have hc : Scheme.Modules.baseRingToGlobalSections ℂ P r = c :=
    Scheme.Modules.baseRingToGlobalSections_apply ℂ P r
  let act (V : P.Opens) (y : ↑(L.val.obj (op V))) : ↑(L.val.obj (op V)) :=
    (show P.ringCatSheaf.obj.obj (op V) from P.presheaf.map V.leTop.op c) • y
  have hm (V : P.Opens) (y : ↑(L.val.obj (op V))) :
      (m.hom.app (op V)).hom y = act V y := by
    have h := Scheme.Modules.globalSectionsSmul_app L
      (Scheme.Modules.baseRingToGlobalSections ℂ P r) V
    change ((L.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections ℂ P r)).app V).hom y = _
    rw [h, hc]
    rfl
  have hchain : ∀ dsmul, scalarChainEndomorphismGeneric (orderedCechUnitDegreeFamily k).source
      (orderedCechUnitDegreeFamily k).sourceModules dsmul r =
      (strictMonoCechComplexFunctor U).map m.hom := by
    intro dsmul
    apply HomologicalComplex.hom_ext
    intro n
    let e := orderedCechDegreeIso F_sh.obj U n
    have hinj : Function.Injective e.inv.hom :=
      (ConcreteCategory.bijective_of_isIso e.inv).1
    ext z
    apply hinj
    funext t
    let w : ∀ t' : Fin (n + 1) ↪o Fin 6, F_sh.obj.obj (op (⨅ j : Fin (n + 1), U (t' j))) :=
      fun t' => act _ (e.inv.hom z t')
    have hw : ((scalarChainEndomorphismGeneric (orderedCechUnitDegreeFamily k).source
        (orderedCechUnitDegreeFamily k).sourceModules dsmul r).f n).hom z = e.hom.hom w := by
      change e.hom.hom _ = e.hom.hom w
      refine congrArg e.hom.hom (funext fun t' => ?_)
      let S : RingCat.of ℂ ⟶ P.ringCatSheaf.obj.obj (op (⨅ j : Fin (n + 1), U (t' j))) :=
        (forget₂ CommRingCat RingCat).map ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
          Scheme.Hom.appTop (Proj.toSpecCoeff gradedC) ≫
          P.presheaf.map (homOfLE (show (⨅ j : Fin (n + 1), U (t' j)) ≤ ⊤ from le_top)).op)
      have h0 := ModuleCat.restrictScalars.smul_def (RingCat.Hom.hom S)
        (M := L.val.obj (op (⨅ j : Fin (n + 1), U (t' j)))) r (e.inv.hom z t')
      have hS : RingCat.Hom.hom S r =
          (show P.ringCatSheaf.obj.obj (op (⨅ j : Fin (n + 1), U (t' j))) from
            P.presheaf.map (Opens.leTop _).op c) := by
        have hp : Proj.toSpecCoeff gradedC = p := Proj.toSpecCoeff_def gradedC
        change P.presheaf.map _ (Scheme.Hom.appTop (Proj.toSpecCoeff gradedC)
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv r)) = P.presheaf.map _ c
        rw [hp]
        rfl
      refine Eq.trans h0 ?_
      exact congrArg (fun s : P.ringCatSheaf.obj.obj (op (⨅ j : Fin (n + 1), U (t' j))) =>
        (s • (show ↑(L.val.obj (op (⨅ j : Fin (n + 1), U (t' j)))) from e.inv.hom z t') :
          ↑(L.val.obj (op (⨅ j : Fin (n + 1), U (t' j)))))) hS
    have hL : e.inv.hom (e.hom.hom w) = w := ConcreteCategory.congr_hom e.hom_inv_id w
    let ρ : (op (∏ᶜ fun j : Fin (n + 1) => U (t j))) ⟶ op (⨅ j : Fin (n + 1), U (t j)) :=
      (homOfLE (Pi.lift (fun j => homOfLE (iInf_le (fun i => U (t i)) j)) :
        (⨅ i, U (t i)) ⟶ ∏ᶜ fun j => U (t j)).le).op
    let π' := TauCeti.CategoryTheory.strictMonoCechComplexπ U F_sh.obj
      (⟨t, t.strictMono⟩ : {a : Fin (n + 1) → Fin 6 // StrictMono a})
    have h1 : ((strictMonoCechComplexFunctor U).map m.hom).f n ≫ π' ≫ F_sh.obj.map ρ =
        π' ≫ F_sh.obj.map ρ ≫ m.hom.app _ := by
      rw [← Category.assoc, TauCeti.CategoryTheory.strictMonoCechComplexFunctor_map_f_π,
        Category.assoc, m.hom.naturality]
    have hR : e.inv.hom ((((strictMonoCechComplexFunctor U).map m.hom).f n).hom z) t = w t :=
      (ConcreteCategory.congr_hom h1 z).trans (hm _ _)
    rw [hw, hL]
    exact hR.symm
  exact congrArg (fun φ : (strictMonoCechComplexFunctor U).obj F_sh.obj ⟶
      (strictMonoCechComplexFunctor U).obj F_sh.obj =>
      (HomologicalComplex.homologyMap φ q).hom x) (hchain _)

end HodgeAtoms
end
