module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.def.algebraic_vector_bundle_total_space_zero_section
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.conormal_class_detects
import HodgeAtoms.Nodes.def.vector_bundle_projective_completion_chart_package.stack_carrier_projection_naturality
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
variable {W : StackInGroupoids.{u}} {hW : IsDeligneMumford W}
    {r : ℕ} {Q : StackFiniteLocallyFreeModule W}
    (D : AlgebraicVectorBundleTotalSpaceZeroSection W hW r Q)

abbrev verticalSection (y : D.total.toSchPseudofunctor.CoGrothendieck) :
    Γ((Q.pullback ((map D.proj).obj y)).obj, ⊤) :=
  let x := (map D.proj).obj y
  ((Scheme.Modules.pullbackId x.base).hom.app (Q.pullback x).obj).app ⊤
    ((Q.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) (D.universal.1 (op y)))

abbrev verticalEvaluation {T : Scheme.{u}} (V : FiniteLocallyFreeSheaf T) (s : Γ(V.obj, ⊤)) :
    V.dual.obj ⟶ SheafOfModules.unit T.ringCatSheaf :=
  (MonoidalClosed.pre (C := T.Modules) (B := 𝟙_ T.Modules) ((Scheme.Modules.unitHomEquivTop V.obj).symm s)).app (𝟙_ T.Modules) ≫
    (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit T.ringCatSheaf)).hom

abbrev verticalChartArrow (A : ClosedBaseChangeChart D.zero) :
    A.u ⟶ (map D.proj).obj (schemePointObject A.t) :=
  let e₀ : map D.zero ⋙ map D.proj = 𝟭 _ :=
    (Pseudofunctor.CoGrothendieck.map_comp_eq D.zero D.proj).symm.trans
      ((congrArg map D.proj_zero).trans (Pseudofunctor.CoGrothendieck.map_id_eq _))
  eqToHom (Functor.congr_obj e₀ A.u).symm ≫ (map D.proj).map A.arrow

theorem verticalChartArrow_base (A : ClosedBaseChangeChart D.zero) :
    (verticalChartArrow D A).base = A.immersion := by
  have aux {x y : W.toSchPseudofunctor.CoGrothendieck} (h : x = y) :
      (eqToHom h).base = eqToHom (congrArg (fun z => z.base) h) := by subst h; rfl
  unfold verticalChartArrow
  dsimp only
  have cb {x y z : W.toSchPseudofunctor.CoGrothendieck} (a : x ⟶ y) (b : y ⟶ z) :
      (a ≫ b).base = a.base ≫ b.base := rfl
  rw [cb, aux]
  exact (Category.id_comp A.immersion)

theorem verticalSection_naturality {y' y : D.total.toSchPseudofunctor.CoGrothendieck} (b : y' ⟶ y) :
    let k := (map D.proj).map b
    let V := Q.pullback ((map D.proj).obj y)
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k.base V).symm ≫
      (stackFiniteLocallyFree_trans Q k).hom.hom).app ⊤
        (Scheme.Hom.pullbackSections k.base V.obj ⊤ (verticalSection D y)) = verticalSection D y' := by

  intro k V
  let c (x : W.toSchPseudofunctor.CoGrothendieck) :
      Γ((Q.pullback x).obj, ⊤) ≃ Q.carrier.val.obj (op x) :=
    { toFun := fun s => (Q.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))
        (((Scheme.Modules.pullbackId x.base).inv.app (Q.pullback x).obj).app ⊤ s)
      invFun := fun t => ((Scheme.Modules.pullbackId x.base).hom.app (Q.pullback x).obj).app ⊤
        ((Q.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) t)
      left_inv := by
        intro s
        have h := congrArg (fun a => a.app (op (Over.mk (𝟙 x)))
          (((Scheme.Modules.pullbackId x.base).inv.app (Q.pullback x).obj).app ⊤ s)) (Q.pullbackIso x).inv_hom_id
        exact (congrArg (fun z => ((Scheme.Modules.pullbackId x.base).hom.app (Q.pullback x).obj).app ⊤ z) h).trans
          (congrArg (fun a => Scheme.Modules.Hom.app a ⊤ s)
            ((Scheme.Modules.pullbackId x.base).inv_hom_id_app _))
      right_inv := by
        intro t
        have h := congrArg (fun a => Scheme.Modules.Hom.app a ⊤
          ((Q.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) t))
            ((Scheme.Modules.pullbackId x.base).hom_inv_id_app (Q.pullback x).obj)
        exact (congrArg (fun z => (Q.pullbackIso x).inv.app (op (Over.mk (𝟙 x))) z) h).trans
          (congrArg (fun a => a.app (op (Over.mk (𝟙 x))) t) (Q.pullbackIso x).hom_inv_id) }
  apply (c ((map D.proj).obj y')).injective
  refine (stackFiniteLocallyFree_carrierProjection_naturality Q k.op (verticalSection D y)).trans ?_
  change Q.carrier.val.map k.op (c _ ((c _).symm (D.universal.1 (op y)))) =
    c _ ((c _).symm (D.universal.1 (op y')))
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact D.universal.2 b.op

end HodgeAtoms.Stack
