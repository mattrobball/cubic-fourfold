module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant

public section

open CategoryTheory AlgebraicGeometry Opposite
open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackObjUnitIso
  pullbackExteriorPowerComparison)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- Unfolding of the ordered conormal determinant condition into its two equations. -/
theorem isOrderedConormalDeterminant_iff
    {C P : Scheme.{u}} (i : C ⟶ P) [IsClosedImmersion i]
    {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A)
    (a : Spec (CommRingCat.of A) ⟶ P)
    (k : Spec (CommRingCat.of (A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶ C)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (eI : (pullback a).obj i.ker.sheaf ≅ tilde (ModuleCat.of A
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
    (eC : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _) :
    IsOrderedConormalDeterminant i r a k sq eI eC ↔
      let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
      let X := Spec (CommRingCat.of A)
      let Y := Spec (CommRingCat.of (A ⧸ I))
      let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
      let E : Scheme.Modules _ := i.conormal.obj
      let v : (pullback q).obj ((pullback a).obj i.ker.sheaf) ≅ (pullback k).obj E :=
        (pullbackComp q a).app _ ≪≫ (pullbackCongr sq.w.symm).app _ ≪≫
          ((pullbackComp k i).app _).symm ≪≫
          (pullback k).mapIso i.conormalObjIsoPullbackKer.symm
      let F := tilde.functor (CommRingCat.of A)
      let unitX := SheafOfModules.unit X.ringCatSheaf
      let u : tilde (ModuleCat.of A A) ≅ unitX := tildeSelf
      let mk (j : Fin c) : unitX ⟶ (pullback a).obj i.ker.sheaf :=
        let rI : I := ⟨r j, by
          change r j ∈ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
          rw [koszulSequenceIdeal_eq_functionalRange]
          exact Ideal.subset_span (by simp [List.mem_ofFn])⟩
        u.inv ≫ F.map (ModuleCat.ofHom (LinearMap.toSpanSingleton A I rI)) ≫ eI.inv
      let s (j : Fin c) : ((pullback k).obj E).val.obj (op ⊤) :=
        let m := (pullbackObjUnitIso q).inv ≫ (pullback q).map (mk j) ≫ v.hom
        m.val.app (op ⊤) (1 : Γ(Y, ⊤))
      let N := (pullback k).obj E
      let unit := (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower c).obj N.val)
      let V := PresheafOfModulesOfCommRing.obj (R := Y.presheaf) N.val (op ⊤)
      let w := (SheafOfModules.exteriorPowerIso c N).inv.val.app (op ⊤)
        (unit.app (op ⊤) (ModuleCat.exteriorPower.mk (M := V) (n := c) s))
      let cmp := (pullbackExteriorPowerComparison k c).app E
      (eI.hom ≫ F.map (ModuleCat.ofHom (Submodule.subtype I)) ≫ u.hom =
          (pullback a).map i.ker.sheafι ≫ (pullbackObjUnitIso a).hom) ∧
        ((eC.inv ≫ cmp).val.app (op ⊤) (1 : Γ(Y, ⊤)) = w) := by
  unfold IsOrderedConormalDeterminant
  rfl

end HodgeAtoms
