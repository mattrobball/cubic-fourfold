module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.curve_lift
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system_modules

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
variable {B : Scheme.{0}} {n : ℕ} {Y G : Over B} [GrpObj G] [ModObj G Y]
  {L K : MarkedLineSystem Y n}

/-- A finite direct sum of linearized systems of modules on bases of marked maps inherits a linearization. -/
theorem frameLiftSum {I : Type} [Finite I] (M : I → MarkedModuleSystem Y n)
    (V : ∀ i, Nonempty (FrameModuleLift G (M i))) :
    Nonempty (FrameModuleLift G (MarkedModuleSystem.directSum M)) := by
  let W : ∀ i, FrameModuleLift G (M i) := fun i => Classical.choice (V i)
  have hext : ∀ {S : Over B} {v : MarkedMapObject Y.hom S.hom n} {P : S.left.Modules}
      {f h : P ⟶ (MarkedModuleSystem.directSum M).obj S v},
      (∀ i, f ≫ MarkedModuleSystem.directSumProj M S v i =
        h ≫ MarkedModuleSystem.directSumProj M S v i) → f = h := by
    intro S v P f h hh
    refine (cancel_mono (MarkedModuleSystem.directSumIso M S v).hom).mp ?_
    refine Limits.biproduct.hom_ext _ _ fun i => ?_
    rw [Category.assoc, Category.assoc, MarkedModuleSystem.directSumIso_hom_π]
    exact hh i
  have hproj : ∀ {S : Over B} {C : PointedPrestableFamily S.left n} (g : S ⟶ G)
      (x y : FrameCurvePoint Y S C) (e : FrameCurvePoint.Moves g x y) (i : I),
      ((MarkedModuleSystem.directSumIso M S y.marked ≪≫
          Limits.biproduct.mapIso (fun j => (W j).iso g x y e) ≪≫
            (MarkedModuleSystem.directSumIso M S x.marked).symm).hom ≫
        MarkedModuleSystem.directSumProj M S x.marked i) =
      MarkedModuleSystem.directSumProj M S y.marked i ≫ ((W i).iso g x y e).hom := by
    intro S C g x y e i
    have hinv : (MarkedModuleSystem.directSumIso M S x.marked).inv ≫
        MarkedModuleSystem.directSumProj M S x.marked i = Limits.biproduct.π _ i := by
      rw [← MarkedModuleSystem.directSumIso_hom_π, ← Category.assoc, Iso.inv_hom_id,
        Category.id_comp]
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Limits.biproduct.mapIso_hom,
      Category.assoc, Category.assoc, hinv, Limits.biproduct.map_π, ← Category.assoc,
      MarkedModuleSystem.directSumIso_hom_π]
  refine ⟨{ iso := ?_, unit := ?_, mul := ?_, natural := ?_ }⟩
  · intro S C g x y e
    exact MarkedModuleSystem.directSumIso M S y.marked ≪≫
      Limits.biproduct.mapIso (fun j => (W j).iso g x y e) ≪≫
        (MarkedModuleSystem.directSumIso M S x.marked).symm
  · intro S C x e
    refine Iso.ext (hext fun i => ?_)
    rw [hproj, (W i).unit x e]
    simp
  · intro S C g h x y z ex ey ez
    refine Iso.ext (hext fun i => ?_)
    rw [hproj, Iso.trans_hom, Category.assoc, hproj, ← Category.assoc, hproj,
      (W i).mul g h x y z ex ey ez, Iso.trans_hom, Category.assoc]
  · intro S T C D a g h hg x y u v e e' k sq hm ex ey
    refine hext fun i => ?_
    have hnat : (Scheme.Modules.pullback a.left).map ((W i).iso g x y e).hom ≫
        (M i).map (⟨k, sq, hm, ex⟩ : MarkedCartesianMap a u.marked x.marked) =
      (M i).map (⟨k, sq, hm, ey⟩ : MarkedCartesianMap a v.marked y.marked) ≫
        ((W i).iso h u v e').hom := (W i).natural hg e e' k sq hm ex ey
    conv_lhs =>
      rw [Category.assoc, MarkedModuleSystem.directSum_map_proj, ← Category.assoc,
        ← Functor.map_comp, hproj, Functor.map_comp, Category.assoc]
    conv_rhs =>
      rw [Category.assoc, hproj, ← Category.assoc,
        MarkedModuleSystem.directSum_map_proj, Category.assoc]
    exact congrArg
      ((Scheme.Modules.pullback a.left).map (MarkedModuleSystem.directSumProj M T y.marked i) ≫ ·)
      hnat

end HodgeAtoms
