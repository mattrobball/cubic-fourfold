module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_lift_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stable_symmetry
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.isogeny_presheaf.api

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

theorem stableMapFixed_lift_of_isogeny
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    (hT : IsSplitTorusOver T) (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ (R : ReparametrizedHomotopyFixedData X.stack X.action)
      (Z : FppfSliceStack S) (α : Z.val ⟶ X.stack.val) (c : T ⟶ T),
      TauCeti.GroupScheme.IsIsogeny c →
      (∀ (U : Over S) (x : Z.val.obj ⟨op U⟩) (V : Over S) (π : V ⟶ U) (g : V ⟶ (T).X),
        let B := (markedMapPull Y.over.hom n π).obj (((α.app ⟨op U⟩).toFunctor.obj x).obj)
        ∃ σ : B.of.obj.curve ≅ B.of.obj.curve, σ.hom.hom ≫ B.of.obj.map =
          B.of.obj.map ≫ ((TargetPresheafAction.ofModObj T Y.over).act V (g ≫ c.hom.hom)).hom) →
      ∃ ψ : StackOver.Hom (StackOver.ofSlice Z.val Z.property.1 Z.property.2) R.stackOver,
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (ψ.left.vcomp R.toOriginalOver.left)
          (StackOver.ofSliceMap Z.property.1 X.stack.property.1 Z.property.2 X.stack.property.2 α).left) := by
  intro X R Z α c hc h
  let i := TorusReparametrizations.ofIsogeny c hT hc
  have fac : ∃ p : i.presheaf ⟶ yonedaGrp.obj T, i.overTarget = p ≫ yonedaGrp.map c := by
    have eq := TorusReparametrizations.ofIsogeny_presheafIso_inv_overTarget c hT hc
    have aux : ∀ (H : Grp (Over S)) (e : H = T),
        ∃ q : yonedaGrp.obj H ⟶ yonedaGrp.obj T,
        cast (congrArg (fun K => yonedaGrp.obj K ⟶ yonedaGrp.obj T) e.symm)
          (yonedaGrp.map c) = q ≫ yonedaGrp.map c := by
      rintro _ rfl
      exact ⟨𝟙 _, (Category.id_comp _).symm⟩
    obtain ⟨q,hq⟩ := aux _ (TorusReparametrizations.source_ofIsogeny c hT hc)
    refine ⟨i.presheafIso.hom ≫ q, ?_⟩
    rw [Category.assoc, ← hq, ← eq]
    exact (Iso.hom_inv_id_assoc i.presheafIso _).symm
  obtain ⟨p,hp⟩ := fac
  apply stableMapFixed_lift_of_slice Y hT n β R Z α
  intro U x
  refine ⟨i, stableMapFixed_of_symmetry Y hT n β U _ i ?_⟩
  intro V π g
  rw [hp]
  exact h U x V π ((p.app (op V)).hom g)
end HodgeAtoms
