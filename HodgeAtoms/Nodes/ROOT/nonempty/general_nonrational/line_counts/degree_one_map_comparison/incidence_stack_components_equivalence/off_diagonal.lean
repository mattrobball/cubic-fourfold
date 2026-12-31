module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

/-- If a morphism from the second fiber power of `Y` over `S` to a fiber product `P ×_S P`
intertwines the two projections with a morphism `i : Y ⟶ P`, then the preimage of the
off-diagonal locus of `P ×_S P` is disjoint from the range of the diagonal lift
`Y ⟶ Y^{[2]}`. -/
theorem offDiagonal_schemePower_two {S P : Scheme.{0}} (Y : Over S)
    (p : P ⟶ S) (i : Y.left ⟶ P)
    (i₂ : (schemePower Y 2).left ⟶ pullback p p)
    (h₀ : i₂ ≫ pullback.fst p p = WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ i)
    (h₁ : i₂ ≫ pullback.snd p p = WidePullback.π (fun _ : Fin 2 => Y.hom) 1 ≫ i) :
    Disjoint {x | i₂ x ∉ Set.range (pullback.diagonal p)}
      (Set.range (schemePowerLift Y 2 (fun _ => 𝟙 Y)).left) := by
  have hproj : ∀ j : Fin 2,
      (schemePowerLift Y 2 (fun _ => 𝟙 Y)).left ≫
        WidePullback.π (fun _ : Fin 2 => Y.hom) j = 𝟙 Y.left := by
    intro j
    change WidePullback.lift Y.hom (fun _ : Fin 2 => 𝟙 Y.left)
        (fun _ : Fin 2 => Over.w (𝟙 Y)) ≫
        WidePullback.π (fun _ : Fin 2 => Y.hom) j = 𝟙 Y.left
    rw [WidePullback.lift_π]
  have hdiagFst : (i ≫ pullback.diagonal p) ≫ pullback.fst p p = i := by
    rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
  have hdiagSnd : (i ≫ pullback.diagonal p) ≫ pullback.snd p p = i := by
    rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]
  have hd : (schemePowerLift Y 2 (fun _ => 𝟙 Y)).left ≫ i₂ =
      i ≫ pullback.diagonal p := by
    apply pullback.hom_ext
    · calc
        ((schemePowerLift Y 2 (fun _ => 𝟙 Y)).left ≫ i₂) ≫ pullback.fst p p
            = (schemePowerLift Y 2 (fun _ => 𝟙 Y)).left ≫
                (i₂ ≫ pullback.fst p p) := Category.assoc _ _ _
        _ = (schemePowerLift Y 2 (fun _ => 𝟙 Y)).left ≫
                (WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ i) :=
              congrArg ((schemePowerLift Y 2 (fun _ => 𝟙 Y)).left ≫ ·) h₀
        _ = ((schemePowerLift Y 2 (fun _ => 𝟙 Y)).left ≫
                WidePullback.π (fun _ : Fin 2 => Y.hom) 0) ≫ i :=
              (Category.assoc _ _ _).symm
        _ = 𝟙 Y.left ≫ i := congrArg (· ≫ i) (hproj 0)
        _ = i := Category.id_comp i
        _ = (i ≫ pullback.diagonal p) ≫ pullback.fst p p := hdiagFst.symm
    · calc
        ((schemePowerLift Y 2 (fun _ => 𝟙 Y)).left ≫ i₂) ≫ pullback.snd p p
            = (schemePowerLift Y 2 (fun _ => 𝟙 Y)).left ≫
                (i₂ ≫ pullback.snd p p) := Category.assoc _ _ _
        _ = (schemePowerLift Y 2 (fun _ => 𝟙 Y)).left ≫
                (WidePullback.π (fun _ : Fin 2 => Y.hom) 1 ≫ i) :=
              congrArg ((schemePowerLift Y 2 (fun _ => 𝟙 Y)).left ≫ ·) h₁
        _ = ((schemePowerLift Y 2 (fun _ => 𝟙 Y)).left ≫
                WidePullback.π (fun _ : Fin 2 => Y.hom) 1) ≫ i :=
              (Category.assoc _ _ _).symm
        _ = 𝟙 Y.left ≫ i := congrArg (· ≫ i) (hproj 1)
        _ = i := Category.id_comp i
        _ = (i ≫ pullback.diagonal p) ≫ pullback.snd p p := hdiagSnd.symm
  rw [Set.disjoint_left]
  rintro x hx ⟨y, hy⟩
  rw [← hy] at hx
  refine hx ⟨i y, ?_⟩
  simpa only [Scheme.Hom.comp_apply] using
    congrArg (fun m : Y.left ⟶ pullback p p => m y) hd.symm

end HodgeAtoms
